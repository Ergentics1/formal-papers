module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCRP

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Ruelle Cascade Schwinger Functions and Uniform Bounds

Decomposes `ruelleTotalZ ^ n` into ultrametric leaf-block weights `leafBlockWeight`, establishes the
product formula for `ruelleSchwingerLaplace`, bridges the weight-only Laplace transform to
`RuelleTree` (`ruelleWeight_laplace_iteratedLim`), and proves uniform small- and large-`t` bounds
for `ruelleSchwingerLaplace`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Good Pareto-weight event, measurability, and leaf-block decomposition -/

section LeafBlockDecomposition

instance instIsProbRuelleWeight (k : ℕ) (B : Fin k → ℕ) :
    IsProbabilityMeasure (ruelleWeightMeasure k B) :=
  instIsProbabilityMeasureRuelleWeightMeasure k B

private lemma probReal_univ_ruelleWeight (k : ℕ) (B : Fin k → ℕ) :
    (ruelleWeightMeasure k B).real Set.univ = 1 := by
  rw [Measure.real_def, (instIsProbabilityMeasureRuelleWeightMeasure k B).measure_univ]
  simp

private lemma integrable_of_bound_ruelleWeight {k : ℕ} (B : Fin k → ℕ)
    {f : RuelleWeightState k B → ℝ} (hf : AEStronglyMeasurable f (ruelleWeightMeasure k B))
    (C : ℝ) (hC : ∀ᵐ x ∂ruelleWeightMeasure k B, ‖f x‖ ≤ C) :
    Integrable f (ruelleWeightMeasure k B) :=
  Integrable.of_bound hf C hC

private lemma integrable_const_ruelleWeight {k : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    Integrable (fun _ : RuelleWeightState k B ↦ c) (ruelleWeightMeasure k B) :=
  integrable_of_bound_ruelleWeight B aestronglyMeasurable_const ‖c‖ (ae_of_all _ fun _ ↦ le_rfl)

private lemma integral_const_ruelleWeight {k : ℕ} (B : Fin k → ℕ) (c : ℝ) :
    ∫ _ : RuelleWeightState k B, c ∂ruelleWeightMeasure k B = c := by
  rw [integral_const, probReal_univ_ruelleWeight k B, one_smul]

/-- Good event on `RuelleWeightState k B` where all `Unif(0, 1)` Pareto draws lie in `(0, 1)`. -/
def RuelleWeightGood : {k : ℕ} → {B : Fin k → ℕ} → RuelleWeightState k B → Prop
  | 0, _, _ => True
  | _ + 1, _, ωW => ∀ i, (ωW i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleWeightGood (ωW i).2

@[simp]
lemma RuelleWeightGood_zero {B : Fin 0 → ℕ} (ωW : RuelleWeightState 0 B) :
    RuelleWeightGood ωW ↔ True := Iff.rfl

@[simp]
lemma RuelleWeightGood_succ {k : ℕ} {B : Fin (k + 1) → ℕ} (ωW : RuelleWeightState (k + 1) B) :
    RuelleWeightGood ωW ↔
      ∀ i, (ωW i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleWeightGood (ωW i).2 := Iff.rfl

lemma ae_ruelleWeightGood : ∀ {k : ℕ} (B : Fin k → ℕ),
    ∀ᵐ ωW ∂(ruelleWeightMeasure k B), RuelleWeightGood ωW
  | 0, _ => ae_of_all _ fun _ ↦ trivial
  | k + 1, B => by
    let μ₀ : Measure (ℝ × RuelleWeightState k (B ∘ Fin.succ)) :=
      unitIntervalMeasure.prod (ruelleWeightMeasure k (B ∘ Fin.succ))
    have hchild : ∀ᵐ x ∂μ₀, x.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleWeightGood x.2 := by
      have h1 : ∀ᵐ x ∂μ₀, x.1 ∈ Set.Ioo (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
      have h2 : ∀ᵐ x ∂μ₀, RuelleWeightGood x.2 :=
        Measure.quasiMeasurePreserving_snd.ae (ae_ruelleWeightGood (B ∘ Fin.succ))
      exact h1.and h2
    change ∀ᵐ ωW ∂(Measure.pi fun _ : Fin (B 0) ↦ μ₀), ∀ i : Fin (B 0),
      (ωW i).1 ∈ Set.Ioo (0 : ℝ) 1 ∧ RuelleWeightGood (ωW i).2
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin (B 0) ↦ μ₀) i).quasiMeasurePreserving.ae hchild

lemma nonempty_ruelleLeaf :
    ∀ {k : ℕ} {B : Fin k → ℕ}, PosBranching B → Nonempty (RuelleLeaf k B)
  | 0, _, _ => ⟨()⟩
  | _ + 1, B, hB => by
    have ⟨α'⟩ := nonempty_ruelleLeaf (posBranching_succ hB)
    exact ⟨(⟨0, Nat.pos_of_ne_zero (by have := hB 0; omega)⟩, α')⟩

lemma leafWeight_pos_of_good :
    ∀ {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) {ωW : RuelleWeightState k B},
      PosBranching B → RuelleWeightGood ωW → ∀ α : RuelleLeaf k B, 0 < leafWeight m B ωW α
  | 0, m, B, _, _, _, _ => by rw [leafWeight_zero]; exact zero_lt_one
  | _ + 1, m, B, ωW, hB, hgood, α => by
    rw [leafWeight_succ]
    have hw := paretoWeight_pos (α := m 0) (hB 0) (hgood α.1).1.1
    have hsub := leafWeight_pos_of_good (fun r ↦ m r.succ) (B ∘ Fin.succ)
      (posBranching_succ hB) (hgood α.1).2 α.2
    exact mul_pos hw hsub

lemma ruelleTotalZ_pos_of_good {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    {ωW : RuelleWeightState k B} (hB : PosBranching B) (hgood : RuelleWeightGood ωW) :
    0 < ruelleTotalZ m B ωW := by
  obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
  have hne : (Finset.univ : Finset (RuelleLeaf k B)).Nonempty := ⟨α₀, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun α _ ↦ leafWeight_pos_of_good m B hB hgood α) hne

lemma ae_ruelleTotalZ_pos {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (hB : PosBranching B) :
    ∀ᵐ ωW ∂(ruelleWeightMeasure k B), 0 < ruelleTotalZ m B ωW :=
  (ae_ruelleWeightGood B).mono fun _ hωW ↦ ruelleTotalZ_pos_of_good m B hB hωW

@[fun_prop]
lemma measurable_leafWeight :
    ∀ {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) (α : RuelleLeaf k B),
      Measurable (fun ωW : RuelleWeightState k B ↦ leafWeight m B ωW α)
  | 0, _, _, _ => measurable_const
  | _ + 1, m, B, α => by
    have hw : Measurable (fun ωW : RuelleWeightState _ B ↦
        paretoWeight (m 0) (B 0) (ωW α.1).1) :=
      (measurable_const.mul (measurable_fst.comp (measurable_pi_apply α.1))).pow_const (-1 / m 0)
    have hsub : Measurable (fun ωW : RuelleWeightState _ B ↦
        leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW α.1).2 α.2) :=
      (measurable_leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) α.2).comp
        (measurable_snd.comp (measurable_pi_apply α.1))
    exact hw.mul hsub

@[fun_prop]
lemma measurable_ruelleTotalZ {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ) :
    Measurable (ruelleTotalZ m B) :=
  Finset.measurable_sum Finset.univ fun α _ ↦ measurable_leafWeight m B α

/-- Sum of `∏ u ∈ S, leafWeight m B ωW (α u)` over `S`-tuples of leaves having exact
pairwise `meetDepth` matrix `d` on `S`. -/
noncomputable def leafBlockWeight {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) (ωW : RuelleWeightState k B) (S : Finset V) (d : V → V → Fin (k + 1)) : ℝ :=
  ∑ α : S → RuelleLeaf k B,
    if ∀ u v : S, meetDepth (α u) (α v) = d u.1 v.1 then
      ∏ u : S, leafWeight m B ωW (α u)
    else 0

@[fun_prop]
lemma measurable_leafBlockWeight {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) (S : Finset V) (d : V → V → Fin (k + 1)) :
    Measurable (fun ωW : RuelleWeightState k B ↦ leafBlockWeight m B ωW S d) := by
  classical
  refine Finset.measurable_sum Finset.univ fun α _ ↦ ?_
  by_cases h : ∀ u v : S, meetDepth (α u) (α v) = d u.1 v.1
  · simp_rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    exact Finset.measurable_prod Finset.univ fun u _ ↦ measurable_leafWeight m B (α u)
  · simp_rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; exact measurable_const

@[simp]
lemma leafBlockWeight_zero {V : Type*} [DecidableEq V] (m : Fin 0 → ℝ) (B : Fin 0 → ℕ)
    (ωW : RuelleWeightState 0 B) (S : Finset V) (d : V → V → Fin 1) :
    leafBlockWeight m B ωW S d = 1 := by
  dsimp only [leafBlockWeight]
  have hite (α : S → RuelleLeaf 0 B) :
      (if ∀ u v : S, meetDepth (α u) (α v) = d u.1 v.1 then
        ∏ u : S, leafWeight m B ωW (α u) else 0) = 1 := by
    have hcond : ∀ u v : S, meetDepth (α u) (α v) = d u.1 v.1 :=
      fun u v ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    simp [leafWeight_zero]
  simp_rw [hite, Finset.sum_const, Finset.card_univ, Fintype.card_fun]
  have hcard : Fintype.card (RuelleLeaf 0 B) = 1 := by
    change Fintype.card Unit = 1
    exact Fintype.card_unit
  rw [hcard, one_pow, one_smul]

lemma leafBlockWeight_nonneg_of_good {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) {ωW : RuelleWeightState k B} (hB : PosBranching B)
    (hgood : RuelleWeightGood ωW) (S : Finset V) (d : V → V → Fin (k + 1)) :
    0 ≤ leafBlockWeight m B ωW S d := by
  refine Finset.sum_nonneg fun α _ ↦ ?_
  split_ifs
  · exact Finset.prod_nonneg fun u _ ↦ (leafWeight_pos_of_good m B hB hgood (α u)).le
  · exact le_rfl

lemma leafBlockWeight_le_totalZ_pow_of_good {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) {ωW : RuelleWeightState k B} (hB : PosBranching B)
    (hgood : RuelleWeightGood ωW) (S : Finset V) (d : V → V → Fin (k + 1)) :
    leafBlockWeight m B ωW S d ≤ (ruelleTotalZ m B ωW) ^ S.card := by
  have hsum : leafBlockWeight m B ωW S d ≤
      ∑ α : S → RuelleLeaf k B, ∏ u : S, leafWeight m B ωW (α u) := by
    refine Finset.sum_le_sum fun α _ ↦ ?_
    split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun u _ ↦ (leafWeight_pos_of_good m B hB hgood (α u)).le
  refine hsum.trans_eq ?_
  rw [← Fintype.prod_sum fun (_ : S) (β : RuelleLeaf k B) ↦ leafWeight m B ωW β]
  change ∏ _ : S, ruelleTotalZ m B ωW = (ruelleTotalZ m B ωW) ^ S.card
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

lemma leafBlockWeight_eq_zero_of_not_ultrametric {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin k → ℝ) (B : Fin k → ℕ) (ωW : RuelleWeightState k B) {S : Finset V}
    {d : V → V → Fin (k + 1)} (hd : ¬ IsUltrametricOn S d) :
    leafBlockWeight m B ωW S d = 0 := by
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  split_ifs with h
  · exfalso
    apply hd
    refine ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ?_, fun u hu w hw v hv ↦ ?_⟩
    · rw [← h ⟨u, hu⟩ ⟨v, hv⟩, ← h ⟨v, hv⟩ ⟨u, hu⟩]
      exact meetDepth_symm _ _
    · rw [← h ⟨u, hu⟩ ⟨u, hu⟩]
      exact meetDepth_self _
    · rw [← h ⟨u, hu⟩ ⟨w, hw⟩, ← h ⟨w, hw⟩ ⟨v, hv⟩, ← h ⟨u, hu⟩ ⟨v, hv⟩]
      exact min_meetDepth_le _ _ _
  · rfl

lemma sum_leafBlockWeight_univ {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) (ωW : RuelleWeightState k B) :
    ∑ d : V → V → Fin (k + 1), leafBlockWeight m B ωW Finset.univ d =
      (ruelleTotalZ m B ωW) ^ Fintype.card V := by
  classical
  dsimp only [leafBlockWeight]
  rw [Finset.sum_comm]
  have hterm (α : ↥(Finset.univ : Finset V) → RuelleLeaf k B) :
      (∑ d : V → V → Fin (k + 1),
        if ∀ u v : ↥(Finset.univ : Finset V), meetDepth (α u) (α v) = d u.1 v.1 then
          ∏ u : ↥(Finset.univ : Finset V), leafWeight m B ωW (α u)
        else 0) =
      ∏ u : ↥(Finset.univ : Finset V), leafWeight m B ωW (α u) := by
    let d₀ : V → V → Fin (k + 1) :=
      fun u v ↦ meetDepth (α ⟨u, Finset.mem_univ u⟩) (α ⟨v, Finset.mem_univ v⟩)
    rw [Finset.sum_eq_single d₀]
    · have hok : ∀ u v : ↥(Finset.univ : Finset V), meetDepth (α u) (α v) = d₀ u.1 v.1 :=
        fun _ _ ↦ rfl
      rw [ite_eq_left_of_eq_true _ _ (eq_true hok)]
    · intro d _ hd
      have hne : ¬ ∀ u v : ↥(Finset.univ : Finset V), meetDepth (α u) (α v) = d u.1 v.1 := by
        intro h
        apply hd
        funext u v
        exact (h ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · intro hmem; exact absurd (Finset.mem_univ d₀) hmem
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (_ : ↥(Finset.univ : Finset V)) (β : RuelleLeaf k B) ↦
    leafWeight m B ωW β]
  change ∏ _ : ↥(Finset.univ : Finset V), ruelleTotalZ m B ωW =
    (ruelleTotalZ m B ωW) ^ Fintype.card V
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_univ]

private lemma sum_filter_subtype_eq {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    (∑ x : {a : α // P a}, f x.1) = ∑ x : α, if P x then f x else 0 := by
  let e_sub : {a : α // P a} ≃ ↥(Finset.univ.filter P) :=
    Equiv.subtypeEquivRight fun x ↦
      (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ x))).symm
  exact (Fintype.sum_equiv e_sub (fun x ↦ f x.1) (fun y ↦ f y.1) (fun _ ↦ rfl)).trans
    ((Finset.sum_coe_sort (Finset.univ.filter P) f).trans (Finset.sum_filter P f))

lemma leafBlockWeight_succ_eq_sum_embedding {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ) (ωW : RuelleWeightState (k + 1) B)
    {S : Finset V} {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) :
    leafBlockWeight m B ωW S d =
      ∑ ι : ↥(level0Blocks S d) ↪ Fin (B 0),
        ∏ T : ↥(level0Blocks S d),
          paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
            leafBlockWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW (ι T)).2 T.1
              (depthDrop d) := by
  classical
  let blocks := level0Blocks S d
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let B' : Fin k → ℕ := B ∘ Fin.succ
  let ValidAlpha :=
    {α : S → RuelleLeaf (k + 1) B // ∀ u v : S, meetDepth (α u) (α v) = d u.1 v.1}
  let ValidSub (T : blocks) :=
    {β : T.1 → RuelleLeaf k B' // ∀ u v : T.1, meetDepth (β u) (β v) = depthDrop d u.1 v.1}
  let ValidBeta := (blocks ↪ Fin (B 0)) × ((T : blocks) → ValidSub T)
  let blockOf (u : S) : blocks := ⟨level0Class S d u.1, Finset.mem_image_of_mem _ u.2⟩
  have hmem_blockOf (u : S) : u.1 ∈ (blockOf u).1 := mem_level0Class_self hd u.2
  have hblockOf_eq (u v : S) : blockOf u = blockOf v ↔ 1 ≤ (d u.1 v.1 : ℕ) := by
    constructor
    · intro h
      have heq : level0Class S d u.1 = level0Class S d v.1 := congrArg Subtype.val h
      exact (level0Class_eq_iff hd u.2 v.2).mp heq
    · intro h
      exact Subtype.ext ((level0Class_eq_iff hd u.2 v.2).mpr h)
  let repOf (T : blocks) : S :=
    let u₀ := Classical.choose (mem_level0Blocks_nonempty hd T.2)
    ⟨u₀, mem_level0Blocks_subset T.2 (Classical.choose_spec (mem_level0Blocks_nonempty hd T.2))⟩
  have hrep_mem (T : blocks) : (repOf T).1 ∈ T.1 :=
    Classical.choose_spec (mem_level0Blocks_nonempty hd T.2)
  have hblockOf_rep (T : blocks) : blockOf (repOf T) = T := by
    obtain ⟨a, ha, hTa⟩ := Finset.mem_image.mp T.2
    have hrep : (repOf T).1 ∈ level0Class S d a := hTa.symm ▸ hrep_mem T
    have heq := (level0Class_eq_iff hd ha (repOf T).2).mpr (Finset.mem_filter.mp hrep).2
    exact Subtype.ext (heq.symm.trans hTa)
  have htoFun_inj (α : ValidAlpha) :
      Function.Injective (fun T : blocks ↦ (α.1 (repOf T)).1) := by
    intro T₁ T₂ heq
    have hmeet : meetDepth (α.1 (repOf T₁)) (α.1 (repOf T₂)) =
        (meetDepth (α.1 (repOf T₁)).2 (α.1 (repOf T₂)).2).succ := by
      change (if (α.1 (repOf T₁)).1 = (α.1 (repOf T₂)).1 then _ else 0) = _
      simp only [heq, ↓reduceIte]
    have hd_pos : 1 ≤ (d (repOf T₁).1 (repOf T₂).1 : ℕ) := by
      rw [← α.2 (repOf T₁) (repOf T₂), hmeet, Fin.val_succ]
      omega
    rw [← hblockOf_rep T₁, ← hblockOf_rep T₂]
    exact (hblockOf_eq (repOf T₁) (repOf T₂)).mpr hd_pos
  have halpha_fst (α : ValidAlpha) (u : S) :
      (α.1 u).1 = (α.1 (repOf (blockOf u))).1 := by
    have h1 : 1 ≤ (d u.1 (repOf (blockOf u)).1 : ℕ) := by
      rw [← hblockOf_eq u (repOf (blockOf u)), hblockOf_rep]
    rw [← α.2 u (repOf (blockOf u))] at h1
    by_contra hne
    have hm0 : meetDepth (α.1 u) (α.1 (repOf (blockOf u))) = 0 := by
      change (if (α.1 u).1 = (α.1 (repOf (blockOf u))).1 then _ else 0) = 0
      simp only [hne, ↓reduceIte]
    rw [hm0, Fin.val_zero] at h1
    omega
  have hblockOf_mem {T : blocks} {u : V} (hu : u ∈ T.1) :
      blockOf ⟨u, mem_level0Blocks_subset T.2 hu⟩ = T := by
    obtain ⟨a, ha, hTa⟩ := Finset.mem_image.mp T.2
    have hu' : u ∈ level0Class S d a := hTa.symm ▸ hu
    have hr' : (repOf T).1 ∈ level0Class S d a := hTa.symm ▸ hrep_mem T
    have heq1 := (level0Class_eq_iff hd ha (mem_level0Blocks_subset T.2 hu)).mpr
      (Finset.mem_filter.mp hu').2
    exact Subtype.ext (heq1.symm.trans hTa)
  have hsub_cond (α : ValidAlpha) (T : blocks) (u v : T.1) :
      meetDepth (α.1 ⟨u.1, mem_level0Blocks_subset T.2 u.2⟩).2
          (α.1 ⟨v.1, mem_level0Blocks_subset T.2 v.2⟩).2 = depthDrop d u.1 v.1 := by
    let uS : S := ⟨u.1, mem_level0Blocks_subset T.2 u.2⟩
    let vS : S := ⟨v.1, mem_level0Blocks_subset T.2 v.2⟩
    have hf : (α.1 uS).1 = (α.1 vS).1 := by
      rw [halpha_fst α uS, halpha_fst α vS, hblockOf_mem u.2, hblockOf_mem v.2]
    have hmeet : meetDepth (α.1 uS) (α.1 vS) =
        (meetDepth (α.1 uS).2 (α.1 vS).2).succ := by
      change (if (α.1 uS).1 = (α.1 vS).1 then _ else 0) = _
      simp only [hf, ↓reduceIte]
    have hd_succ := d_eq_succ_depthDrop_of_mem_block hd T.2 u.2 v.2
    apply Fin.succ_injective
    rw [← hmeet, α.2 uS vS, hd_succ]
  have hsub_cast (β : (T : blocks) → ValidSub T) (a b : blocks) (hab : a = b) (x : b.1) :
      (β b).1 x = (β a).1 ⟨x.1, hab ▸ x.2⟩ := by
    subst hab; rfl
  have hheq_sub (a b : blocks) (hab : a = b) (x : a.1) (y : b.1) (hxy : x.1 = y.1) :
      HEq x y := by
    subst hab; exact heq_of_eq (Subtype.ext hxy)
  let e : ValidAlpha ≃ ValidBeta :=
    { toFun α :=
        (⟨fun T ↦ (α.1 (repOf T)).1, htoFun_inj α⟩,
         fun T ↦ ⟨fun u ↦ (α.1 ⟨u.1, mem_level0Blocks_subset T.2 u.2⟩).2, hsub_cond α T⟩)
      invFun p :=
        ⟨fun u ↦ ((p.1 (blockOf u), (p.2 (blockOf u)).1 ⟨u.1, hmem_blockOf u⟩) :
            RuelleLeaf (k + 1) B),
          fun u v ↦ by
            by_cases hbuv : blockOf u = blockOf v
            · have hv_mem : v.1 ∈ (blockOf u).1 := hbuv ▸ hmem_blockOf v
              let a1 : RuelleLeaf (k + 1) B :=
                (p.1 (blockOf u), (p.2 (blockOf u)).1 ⟨u.1, hmem_blockOf u⟩)
              let a2 : RuelleLeaf (k + 1) B :=
                (p.1 (blockOf v), (p.2 (blockOf v)).1 ⟨v.1, hmem_blockOf v⟩)
              have hmeet : meetDepth a1 a2 =
                  (meetDepth ((p.2 (blockOf u)).1 ⟨u.1, hmem_blockOf u⟩)
                    ((p.2 (blockOf u)).1 ⟨v.1, hv_mem⟩)).succ := by
                have heq_i : p.1 (blockOf u) = p.1 (blockOf v) := congrArg p.1 hbuv
                change (if p.1 (blockOf u) = p.1 (blockOf v) then _ else 0) = _
                simp only [heq_i, ↓reduceIte]
                have h_rhs :
                    ((p.2 (blockOf v)).1 ⟨v.1, hmem_blockOf v⟩ : RuelleLeaf k B') =
                      (p.2 (blockOf u)).1 ⟨v.1, hv_mem⟩ :=
                  hsub_cast p.2 (blockOf u) (blockOf v) hbuv ⟨v.1, hmem_blockOf v⟩
                change (meetDepth ((p.2 (blockOf u)).1 ⟨u.1, hmem_blockOf u⟩)
                    ((p.2 (blockOf v)).1 ⟨v.1, hmem_blockOf v⟩)).succ = _
                rw [h_rhs]
              change meetDepth a1 a2 = d u.1 v.1
              rw [hmeet, (p.2 (blockOf u)).2 ⟨u.1, hmem_blockOf u⟩ ⟨v.1, hv_mem⟩]
              exact (d_eq_succ_depthDrop_of_mem_block hd (blockOf u).2 (hmem_blockOf u)
                hv_mem).symm
            · have hne_i : p.1 (blockOf u) ≠ p.1 (blockOf v) := fun h ↦ hbuv (p.1.injective h)
              let a1 : RuelleLeaf (k + 1) B :=
                (p.1 (blockOf u), (p.2 (blockOf u)).1 ⟨u.1, hmem_blockOf u⟩)
              let a2 : RuelleLeaf (k + 1) B :=
                (p.1 (blockOf v), (p.2 (blockOf v)).1 ⟨v.1, hmem_blockOf v⟩)
              have hmeet : meetDepth a1 a2 = 0 := by
                change (if p.1 (blockOf u) = p.1 (blockOf v) then _ else 0) = 0
                simp only [hne_i, ↓reduceIte]
              have hd0 := d_eq_zero_of_ne_block hd (blockOf u).2 (blockOf v).2
                (fun h ↦ hbuv (Subtype.ext h)) (hmem_blockOf u) (hmem_blockOf v)
              change meetDepth a1 a2 = d u.1 v.1
              rw [hmeet, hd0]⟩
      left_inv α := by
        ext u
        exact Prod.ext (halpha_fst α u).symm rfl
      right_inv p := by
        rcases p with ⟨ι, β⟩
        refine Prod.ext (DFunLike.ext _ _ fun T ↦ ?_)
          (funext fun T ↦ Subtype.ext (funext fun u ↦ ?_))
        · change ι (blockOf (repOf T)) = ι T
          rw [hblockOf_rep T]
        · exact (hsub_cast β (blockOf ⟨u.1, mem_level0Blocks_subset T.2 u.2⟩) T
            (hblockOf_mem u.2) u).symm }
  let eS : (Σ T : blocks, T.1) ≃ S :=
    { toFun p := ⟨p.2.1, mem_level0Blocks_subset p.1.2 p.2.2⟩
      invFun u := ⟨blockOf u, ⟨u.1, hmem_blockOf u⟩⟩
      left_inv p := by
        rcases p with ⟨T, u⟩
        have hb := hblockOf_mem u.2
        exact Sigma.ext hb (hheq_sub _ T hb _ u rfl)
      right_inv u := rfl }
  have hsum_val :
      leafBlockWeight m B ωW S d = ∑ α : ValidAlpha, ∏ u : S, leafWeight m B ωW (α.1 u) :=
    (sum_filter_subtype_eq (fun α : S → RuelleLeaf (k + 1) B ↦
        ∀ u v : S, meetDepth (α u) (α v) = d u.1 v.1)
      (fun α ↦ ∏ u : S, leafWeight m B ωW (α u))).symm
  rw [hsum_val, Fintype.sum_equiv e _ (fun p ↦ ∏ T : blocks,
      paretoWeight (m 0) (B 0) (ωW (p.1 T)).1 ^ T.1.card *
        ∏ u : T.1, leafWeight m' B' (ωW (p.1 T)).2 ((p.2 T).1 u)) (fun α ↦ ?_)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    rw [← Fintype.prod_sum fun T (β : ValidSub T) ↦
      paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
        ∏ u : T.1, leafWeight m' B' (ωW (ι T)).2 (β.1 u)]
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    exact sum_filter_subtype_eq (fun β : T.1 → RuelleLeaf k B' ↦
        ∀ u v : T.1, meetDepth (β u) (β v) = depthDrop d u.1 v.1)
      (fun β ↦ ∏ u : T.1, leafWeight m' B' (ωW (ι T)).2 (β u))
  · rw [← eS.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun T _ ↦ ?_
    have hT_wt (u : T.1) : leafWeight m B ωW (α.1 (eS ⟨T, u⟩)) =
        paretoWeight (m 0) (B 0) (ωW ((e α).1 T)).1 *
          leafWeight m' B' (ωW ((e α).1 T)).2 (((e α).2 T).1 u) := by
      rw [leafWeight_succ]
      have hf : (α.1 (eS ⟨T, u⟩)).1 = ((e α).1 T) := by
        calc (α.1 (eS ⟨T, u⟩)).1
            = (α.1 (repOf (blockOf (eS ⟨T, u⟩)))).1 := halpha_fst α (eS ⟨T, u⟩)
          _ = (α.1 (repOf (blockOf ⟨u.1, mem_level0Blocks_subset T.2 u.2⟩))).1 := rfl
          _ = (α.1 (repOf T)).1 := by rw [hblockOf_mem u.2]
          _ = ((e α).1 T) := rfl
      rw [hf]
      rfl
    simp_rw [hT_wt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]

end LeafBlockDecomposition

/-! ### Laplace-weighted Schwinger functional and product factorization -/

section SchwingerProduct

/-- Laplace-weighted Schwinger functional `𝔼[leafBlockWeight * exp (-t * ruelleTotalZ)]`. -/
noncomputable def ruelleSchwingerLaplace {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) (S : Finset V) (d : V → V → Fin (k + 1)) (t : ℝ) : ℝ :=
  ∫ ωW : RuelleWeightState k B,
    leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW)
      ∂ruelleWeightMeasure k B

lemma pow_mul_exp_neg_mul_le {n : ℕ} {t z : ℝ} (ht : 0 < t) (hz : 0 ≤ z) :
    z ^ n * Real.exp (-t * z) ≤ (n.factorial : ℝ) * t ^ (-(n : ℝ)) := by
  have h1 : (t * z) ^ n / (n.factorial : ℝ) ≤ Real.exp (t * z) :=
    Real.pow_div_factorial_le_exp (t * z) (mul_nonneg ht.le hz) n
  have hexp_pos : 0 < Real.exp (t * z) := Real.exp_pos _
  have hfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2 : (t * z) ^ n * Real.exp (-t * z) ≤ (n.factorial : ℝ) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hexp_pos]
    calc (t * z) ^ n = (n.factorial : ℝ) * ((t * z) ^ n / (n.factorial : ℝ)) := by
          field_simp [hfac_pos.ne']
      _ ≤ (n.factorial : ℝ) * Real.exp (t * z) :=
          mul_le_mul_of_nonneg_left h1 hfac_pos.le
  rw [mul_pow] at h2
  have htn : 0 < t ^ n := pow_pos ht n
  calc z ^ n * Real.exp (-t * z)
      = ((t ^ n * z ^ n) * Real.exp (-t * z)) / t ^ n := by field_simp [htn.ne']
    _ ≤ (n.factorial : ℝ) / t ^ n := div_le_div_of_nonneg_right h2 htn.le
    _ = (n.factorial : ℝ) * t ^ (-(n : ℝ)) := by
        rw [Real.rpow_neg ht.le, Real.rpow_natCast, div_eq_mul_inv]

lemma integrable_leafBlockWeight_mul_exp {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) (hB : PosBranching B) (S : Finset V) (d : V → V → Fin (k + 1)) {t : ℝ}
    (ht : 0 < t) :
    Integrable (fun ωW : RuelleWeightState k B ↦
      leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW))
      (ruelleWeightMeasure k B) := by
  have hm : Measurable (fun ωW : RuelleWeightState k B ↦
      leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW)) :=
    (measurable_leafBlockWeight m B S d).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_ruelleTotalZ m B)))
  refine integrable_of_bound_ruelleWeight B hm.aestronglyMeasurable
    ((S.card.factorial : ℝ) * t ^ (-(S.card : ℝ))) ?_
  filter_upwards [ae_ruelleWeightGood B] with ωW hωW
  have hnn : 0 ≤ leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW) :=
    mul_nonneg (leafBlockWeight_nonneg_of_good m B hB hωW S d)
      (Real.exp_pos (-t * ruelleTotalZ m B ωW)).le
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  have hle := mul_le_mul_of_nonneg_right
    (leafBlockWeight_le_totalZ_pow_of_good m B hB hωW S d)
    (Real.exp_pos (-t * ruelleTotalZ m B ωW)).le
  exact hle.trans (pow_mul_exp_neg_mul_le ht (ruelleTotalZ_pos_of_good m B hB hωW).le)

lemma ruelleSchwingerLaplace_nonneg {k : ℕ} {V : Type*} [DecidableEq V] (m : Fin k → ℝ)
    (B : Fin k → ℕ) (hB : PosBranching B) (S : Finset V) (d : V → V → Fin (k + 1)) (t : ℝ) :
    0 ≤ ruelleSchwingerLaplace m B S d t := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_ruelleWeightGood B] with ωW hωW
  exact mul_nonneg (leafBlockWeight_nonneg_of_good m B hB hωW S d)
    (Real.exp_pos (-t * ruelleTotalZ m B ωW)).le

lemma ruelleSchwingerLaplace_le_factorial_div_pow {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin k → ℝ) (B : Fin k → ℕ) (hB : PosBranching B) (S : Finset V)
    (d : V → V → Fin (k + 1)) {t : ℝ} (ht : 0 < t) :
    ruelleSchwingerLaplace m B S d t ≤ (S.card.factorial : ℝ) * t ^ (-(S.card : ℝ)) := by
  refine (integral_mono_ae (integrable_leafBlockWeight_mul_exp m B hB S d ht)
    (integrable_const_ruelleWeight B _) ?_).trans_eq (integral_const_ruelleWeight B _)
  filter_upwards [ae_ruelleWeightGood B] with ωW hωW
  have hle := mul_le_mul_of_nonneg_right
    (leafBlockWeight_le_totalZ_pow_of_good m B hB hωW S d)
    (Real.exp_pos (-t * ruelleTotalZ m B ωW)).le
  exact hle.trans (pow_mul_exp_neg_mul_le ht (ruelleTotalZ_pos_of_good m B hB hωW).le)

@[simp]
lemma ruelleSchwingerLaplace_zero {V : Type*} [DecidableEq V] (m : Fin 0 → ℝ) (B : Fin 0 → ℕ)
    (S : Finset V) (d : V → V → Fin 1) (t : ℝ) :
    ruelleSchwingerLaplace m B S d t = Real.exp (-t) := by
  have htot : ∀ ωW : RuelleWeightState 0 B, ruelleTotalZ m B ωW = 1 := by
    intro ωW
    change ∑ α : RuelleLeaf 0 B, leafWeight m B ωW α = 1
    have h1 : ∀ α : RuelleLeaf 0 B, leafWeight m B ωW α = 1 := fun α ↦ leafWeight_zero m B ωW α
    simp_rw [h1, Finset.sum_const, Finset.card_univ]
    have hcard : Fintype.card (RuelleLeaf 0 B) = 1 := by
      change Fintype.card Unit = 1
      exact Fintype.card_unit
    rw [hcard, one_smul]
  dsimp only [ruelleSchwingerLaplace]
  simp_rw [leafBlockWeight_zero, htot, one_mul, mul_one]
  exact integral_const_ruelleWeight B _

private lemma ruelleTotalZ_succ {k : ℕ} (m : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ)
    (ωW : RuelleWeightState (k + 1) B) :
    ruelleTotalZ m B ωW =
      ∑ i : Fin (B 0), paretoWeight (m 0) (B 0) (ωW i).1 *
        ruelleTotalZ (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW i).2 := by
  change (∑ α : RuelleLeaf (k + 1) B, leafWeight m B ωW α) = _
  rw [show (∑ α : RuelleLeaf (k + 1) B, leafWeight m B ωW α) =
      ∑ i : Fin (B 0), ∑ β : RuelleLeaf k (B ∘ Fin.succ), leafWeight m B ωW (i, β) from
    Fintype.sum_prod_type _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpt (β : RuelleLeaf k (B ∘ Fin.succ)) :
      leafWeight m B ωW (i, β) =
        paretoWeight (m 0) (B 0) (ωW i).1 *
          leafWeight (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW i).2 β := rfl
  simp_rw [hpt, ← Finset.mul_sum]; rfl

private lemma integrable_ruelleTotalZ_exp_neg {k : ℕ} (m : Fin k → ℝ) (B : Fin k → ℕ)
    (hB : PosBranching B) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ωW : RuelleWeightState k B ↦ Real.exp (-t * ruelleTotalZ m B ωW))
      (ruelleWeightMeasure k B) := by
  have hm : Measurable (fun ωW : RuelleWeightState k B ↦ Real.exp (-t * ruelleTotalZ m B ωW)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_ruelleTotalZ m B))
  refine integrable_of_bound_ruelleWeight B hm.aestronglyMeasurable 1 ?_
  filter_upwards [ae_ruelleTotalZ_pos m B hB] with ωW hωW
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

lemma ruelleSchwingerLaplace_succ_eq {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ) (hB : PosBranching B) {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {t : ℝ} (ht : 0 < t)
    (hK₀ : (level0Blocks S d).card ≤ B 0) :
    let blocks := level0Blocks S d
    let K₀ := blocks.card
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let B' : Fin k → ℕ := B ∘ Fin.succ
    let I₀ := ∫ u : ℝ, (∫ ωW' : RuelleWeightState k B',
      Real.exp (-t * paretoWeight (m 0) (B 0) u * ruelleTotalZ m' B' ωW')
        ∂ruelleWeightMeasure k B') ∂unitIntervalMeasure
    let J := fun T : Finset V ↦ ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
      ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) (B 0) u)
        ∂unitIntervalMeasure
    ruelleSchwingerLaplace m B S d t =
      (∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B 0 : ℝ))) * I₀ ^ (B 0 - K₀) *
        ∏ T ∈ blocks, ((B 0 : ℝ) * J T) := by
  classical
  let blocks := level0Blocks S d
  let K₀ := blocks.card
  let m' : Fin k → ℝ := fun r ↦ m r.succ
  let B' : Fin k → ℕ := B ∘ Fin.succ
  let μ₀ : Measure (ℝ × RuelleWeightState k B') :=
    unitIntervalMeasure.prod (ruelleWeightMeasure k B')
  let I₀ := ∫ u : ℝ, (∫ ωW' : RuelleWeightState k B',
    Real.exp (-t * paretoWeight (m 0) (B 0) u * ruelleTotalZ m' B' ωW')
      ∂ruelleWeightMeasure k B') ∂unitIntervalMeasure
  let J : Finset V → ℝ := fun T ↦ ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
    ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) (B 0) u)
      ∂unitIntervalMeasure
  have hpi : ruelleWeightMeasure (k + 1) B = Measure.pi fun _ : Fin (B 0) ↦ μ₀ := rfl
  have hexp_prod (ωW : RuelleWeightState (k + 1) B) :
      Real.exp (-t * ruelleTotalZ m B ωW) =
        ∏ i : Fin (B 0), Real.exp (-t * paretoWeight (m 0) (B 0) (ωW i).1 *
          ruelleTotalZ m' B' (ωW i).2) := by
    rw [ruelleTotalZ_succ, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1; ring
  let term : (↥blocks ↪ Fin (B 0)) → RuelleWeightState (k + 1) B → ℝ := fun ι ωW ↦
    (∏ T : ↥blocks, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
      leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d)) *
      Real.exp (-t * ruelleTotalZ m B ωW)
  have hterm_int (ι : ↥blocks ↪ Fin (B 0)) :
      Integrable (term ι) (ruelleWeightMeasure (k + 1) B) := by
    have hmeas : Measurable (term ι) := by
      have hp1 : Measurable (fun ωW : RuelleWeightState (k + 1) B ↦
          ∏ T : ↥blocks, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
            leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d)) := by
        refine Finset.measurable_prod Finset.univ fun T _ ↦ Measurable.mul ?_ ?_
        · exact (((measurable_const.mul (measurable_fst.comp
            (measurable_pi_apply (ι T)))).pow_const (-1 / m 0)).pow_const _)
        · exact (measurable_leafBlockWeight m' B' T.1 (depthDrop d)).comp
            (measurable_snd.comp (measurable_pi_apply (ι T)))
      exact hp1.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_ruelleTotalZ m B)))
    refine integrable_of_bound_ruelleWeight B hmeas.aestronglyMeasurable
      ((S.card.factorial : ℝ) * t ^ (-(S.card : ℝ))) ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hωW
    have hw_nn (T : ↥blocks) : 0 ≤ paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
        leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d) :=
      mul_nonneg (pow_nonneg (paretoWeight_pos (hB 0) (hωW (ι T)).1.1).le _)
        (leafBlockWeight_nonneg_of_good m' B' (posBranching_succ hB) (hωW (ι T)).2 _ _)
    have hnn : 0 ≤ term ι ωW :=
      mul_nonneg (Finset.prod_nonneg fun T _ ↦ hw_nn T)
        (Real.exp_pos (-t * ruelleTotalZ m B ωW)).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hle_prod : (∏ T : ↥blocks, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
        leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d)) ≤
        (ruelleTotalZ m B ωW) ^ S.card := by
      have hterm_le (T : ↥blocks) :
          paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
            leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d) ≤
            (ruelleTotalZ m B ωW) ^ T.1.card := by
        have hsub_le := leafBlockWeight_le_totalZ_pow_of_good m' B' (posBranching_succ hB)
          (hωW (ι T)).2 T.1 (depthDrop d)
        have hmul := mul_le_mul_of_nonneg_left hsub_le
          (pow_nonneg (paretoWeight_pos (α := m 0) (hB 0) (hωW (ι T)).1.1).le T.1.card)
        rw [← mul_pow] at hmul
        refine hmul.trans (pow_le_pow_left₀ (mul_nonneg
            (paretoWeight_pos (α := m 0) (hB 0) (hωW (ι T)).1.1).le
            (ruelleTotalZ_pos_of_good m' B' (posBranching_succ hB) (hωW (ι T)).2).le)
          ?_ T.1.card)
        rw [ruelleTotalZ_succ]
        refine Finset.single_le_sum (f := fun j ↦ paretoWeight (m 0) (B 0) (ωW j).1 *
            ruelleTotalZ (fun r ↦ m r.succ) (B ∘ Fin.succ) (ωW j).2)
          (fun j _ ↦ mul_nonneg (paretoWeight_pos (α := m 0) (hB 0) (hωW j).1.1).le
            (ruelleTotalZ_pos_of_good m' B' (posBranching_succ hB) (hωW j).2).le)
          (Finset.mem_univ (ι T))
      have hprod_le : ∀ s : Finset ↥blocks,
          (∏ T ∈ s, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
            leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d)) ≤
            ∏ T ∈ s, (ruelleTotalZ m B ωW) ^ T.1.card := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert T s hTs ih =>
          rw [Finset.prod_insert hTs, Finset.prod_insert hTs]
          exact mul_le_mul (hterm_le T) ih (Finset.prod_nonneg fun U _ ↦ hw_nn U)
            (pow_nonneg (ruelleTotalZ_pos_of_good m B hB hωW).le _)
      calc (∏ T : ↥blocks, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
            leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d))
          ≤ ∏ T : ↥blocks, (ruelleTotalZ m B ωW) ^ T.1.card := hprod_le Finset.univ
        _ = (ruelleTotalZ m B ωW) ^ (∑ T : ↥blocks, T.1.card) := by
            rw [Finset.prod_pow_eq_pow_sum]
        _ = (ruelleTotalZ m B ωW) ^ S.card := by
            congr 1
            rw [Finset.sum_coe_sort blocks (fun T ↦ T.card)]
            exact sum_card_level0Blocks hd
    exact (mul_le_mul_of_nonneg_right hle_prod
      (Real.exp_pos (-t * ruelleTotalZ m B ωW)).le).trans
      (pow_mul_exp_neg_mul_le ht (ruelleTotalZ_pos_of_good m B hB hωW).le)
  have hsum_int :
      ruelleSchwingerLaplace m B S d t =
        ∑ ι : ↥blocks ↪ Fin (B 0), ∫ ωW, term ι ωW ∂ruelleWeightMeasure (k + 1) B := by
    dsimp only [ruelleSchwingerLaplace]
    simp_rw [leafBlockWeight_succ_eq_sum_embedding m B _ hd, Finset.sum_mul]
    exact integral_finsetSum _ fun ι _ ↦ hterm_int ι
  have h_emb_val (ι : ↥blocks ↪ Fin (B 0)) :
      ∫ ωW, term ι ωW ∂ruelleWeightMeasure (k + 1) B =
        I₀ ^ (B 0 - K₀) * ∏ T ∈ blocks, J T := by
    let g_in (T : ↥blocks) (p : ℝ × RuelleWeightState k B') : ℝ :=
      paretoWeight (m 0) (B 0) p.1 ^ T.1.card *
        leafBlockWeight m' B' p.2 T.1 (depthDrop d) *
        Real.exp (-t * paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2)
    let g_out (p : ℝ × RuelleWeightState k B') : ℝ :=
      Real.exp (-t * paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2)
    let f_i (i : Fin (B 0)) (p : ℝ × RuelleWeightState k B') : ℝ :=
      if h : ∃ T : ↥blocks, ι T = i then g_in (Classical.choose h) p else g_out p
    have hterm_eq (ωW : RuelleWeightState (k + 1) B) :
        term ι ωW = ∏ i : Fin (B 0), f_i i (ωW i) := by
      dsimp only [term]
      rw [hexp_prod]
      let s_img : Finset (Fin (B 0)) := Finset.univ.image ι
      have hprod_blocks :
          (∏ T : ↥blocks, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
              leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d)) *
            (∏ i ∈ s_img, Real.exp (-t * paretoWeight (m 0) (B 0) (ωW i).1 *
              ruelleTotalZ m' B' (ωW i).2)) =
          ∏ i ∈ s_img, f_i i (ωW i) := by
        have hinj : Set.InjOn ι (Finset.univ : Finset ↥blocks) :=
          fun a _ b _ h ↦ ι.injective h
        rw [Finset.prod_image hinj, Finset.prod_image hinj, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun T _ ↦ ?_
        have hex : ∃ T' : ↥blocks, ι T' = ι T := ⟨T, rfl⟩
        have hch : Classical.choose hex = T := ι.injective (Classical.choose_spec hex)
        dsimp only [f_i]
        simp only [hex, ↓reduceDIte, hch]
        rfl
      have hprod_compl :
          (∏ i ∈ Finset.univ \ s_img, Real.exp (-t * paretoWeight (m 0) (B 0) (ωW i).1 *
              ruelleTotalZ m' B' (ωW i).2)) =
            ∏ i ∈ Finset.univ \ s_img, f_i i (ωW i) := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hnex : ¬ ∃ T : ↥blocks, ι T = i := by
          rintro ⟨T, rfl⟩
          exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image_of_mem _ (Finset.mem_univ T))
        dsimp only [f_i]
        simp only [hnex, ↓reduceDIte]
        rfl
      have hsplit_exp := (Finset.prod_sdiff (Finset.subset_univ s_img)
        (f := fun i ↦ Real.exp (-t * paretoWeight (m 0) (B 0) (ωW i).1 *
          ruelleTotalZ m' B' (ωW i).2))).symm
      have hsplit_fi := (Finset.prod_sdiff (Finset.subset_univ s_img)
        (f := fun i ↦ f_i i (ωW i))).symm
      rw [hsplit_exp, hsplit_fi]
      calc _ = ((∏ T : ↥blocks, paretoWeight (m 0) (B 0) (ωW (ι T)).1 ^ T.1.card *
              leafBlockWeight m' B' (ωW (ι T)).2 T.1 (depthDrop d)) *
            ∏ i ∈ s_img, Real.exp (-t * paretoWeight (m 0) (B 0) (ωW i).1 *
              ruelleTotalZ m' B' (ωW i).2)) *
            ∏ i ∈ Finset.univ \ s_img, Real.exp (-t * paretoWeight (m 0) (B 0) (ωW i).1 *
              ruelleTotalZ m' B' (ωW i).2) := by ring
        _ = (∏ i ∈ s_img, f_i i (ωW i)) * ∏ i ∈ Finset.univ \ s_img, f_i i (ωW i) := by
            rw [hprod_blocks, hprod_compl]
        _ = (∏ i ∈ Finset.univ \ s_img, f_i i (ωW i)) * ∏ i ∈ s_img, f_i i (ωW i) :=
            mul_comm _ _
    simp_rw [hterm_eq]
    rw [hpi, integral_fintype_prod_eq_prod]
    let s_img : Finset (Fin (B 0)) := Finset.univ.image ι
    rw [← Finset.prod_sdiff (Finset.subset_univ s_img)]
    have hcard_img : s_img.card = K₀ := by
      rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_coe]
    have hcard_diff : (Finset.univ \ s_img).card = B 0 - K₀ := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ s_img), Finset.card_univ,
        Fintype.card_fin, hcard_img]
    have h_out : ∀ i ∈ Finset.univ \ s_img, ∫ p, f_i i p ∂μ₀ = I₀ := by
      intro i hi
      have hnex : ¬ ∃ T : ↥blocks, ι T = i := by
        rintro ⟨T, rfl⟩
        exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_image_of_mem _ (Finset.mem_univ T))
      have hfeq : f_i i = g_out := funext fun p ↦ by dsimp only [f_i]; simp only [hnex, ↓reduceDIte]
      rw [hfeq]
      have hg_int : Integrable g_out μ₀ := by
        refine Integrable.of_bound
          (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul
            measurable_fst).pow_const (-1 / m 0))).mul
            ((measurable_ruelleTotalZ m' B').comp measurable_snd))).aestronglyMeasurable 1 ?_
        have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        have h2 : ∀ᵐ p ∂μ₀, 0 < ruelleTotalZ m' B' p.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_ruelleTotalZ_pos m' B' (posBranching_succ hB))
        filter_upwards [h1, h2] with p hp1 hp2
        have hw := paretoWeight_pos (α := m 0) (hB 0) hp1.1
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        nlinarith [mul_pos hw hp2]
      exact integral_prod _ hg_int
    have h_in : ∀ T : ↥blocks, ∫ p, f_i (ι T) p ∂μ₀ = J T.1 := by
      intro T
      have hex : ∃ T' : ↥blocks, ι T' = ι T := ⟨T, rfl⟩
      have hch : Classical.choose hex = T := ι.injective (Classical.choose_spec hex)
      have hfeq : f_i (ι T) = g_in T := funext fun p ↦ by
        dsimp only [f_i]
        simp only [hex, ↓reduceDIte, hch]
      rw [hfeq]
      have hg_int : Integrable (g_in T) μ₀ := by
        have hmeas : Measurable (g_in T) :=
          (((measurable_const.mul measurable_fst).pow_const (-1 / m 0)).pow_const _).mul
            ((measurable_leafBlockWeight m' B' T.1 (depthDrop d)).comp measurable_snd) |>.mul
            (Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul
              measurable_fst).pow_const (-1 / m 0))).mul
              ((measurable_ruelleTotalZ m' B').comp measurable_snd)))
        refine Integrable.of_bound hmeas.aestronglyMeasurable
          ((T.1.card.factorial : ℝ) * t ^ (-(T.1.card : ℝ))) ?_
        have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
        have h2 : ∀ᵐ p ∂μ₀, RuelleWeightGood p.2 :=
          Measure.quasiMeasurePreserving_snd.ae (ae_ruelleWeightGood B')
        filter_upwards [h1, h2] with p hp1 hp2
        have hw := paretoWeight_pos (α := m 0) (hB 0) hp1.1
        have hz := ruelleTotalZ_pos_of_good m' B' (posBranching_succ hB) hp2
        have hlb_nn := leafBlockWeight_nonneg_of_good m' B' (posBranching_succ hB) hp2
          T.1 (depthDrop d)
        have hlb_le := leafBlockWeight_le_totalZ_pow_of_good m' B' (posBranching_succ hB) hp2
          T.1 (depthDrop d)
        have hnn : 0 ≤ g_in T p := mul_nonneg (mul_nonneg (pow_nonneg hw.le _) hlb_nn)
          (Real.exp_pos (-t * paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2)).le
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc g_in T p
            ≤ (paretoWeight (m 0) (B 0) p.1 ^ T.1.card * ruelleTotalZ m' B' p.2 ^ T.1.card) *
                Real.exp (-t * paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlb_le (pow_nonneg hw.le _))
                (Real.exp_pos (-t * paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2)).le
          _ = (paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2) ^ T.1.card *
                Real.exp (-t * (paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' B' p.2)) := by
              rw [mul_pow]; congr 1; ring_nf
          _ ≤ (T.1.card.factorial : ℝ) * t ^ (-(T.1.card : ℝ)) :=
              pow_mul_exp_neg_mul_le ht (mul_pos hw hz).le
      rw [integral_prod _ hg_int]
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      dsimp only [g_in, J, ruelleSchwingerLaplace]
      simp_rw [mul_assoc]
      rw [integral_const_mul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ωW' ↦ ?_)
      ring_nf
    rw [Finset.prod_congr rfl h_out, Finset.prod_const, hcard_diff,
      Finset.prod_image (fun a _ b _ h ↦ ι.injective h), Finset.prod_congr rfl fun T _ ↦ h_in T]
    congr 1
    exact Finset.prod_coe_sort blocks J
  rw [hsum_int]
  simp_rw [h_emb_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard_emb : (Fintype.card (↥blocks ↪ Fin (B 0)) : ℝ) =
      ((B 0).descFactorial K₀ : ℝ) := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  have hBp : (0 : ℝ) < B 0 := Nat.cast_pos.mpr (hB 0)
  have hdesc : ((B 0).descFactorial K₀ : ℝ) =
      (B 0 : ℝ) ^ K₀ * ∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B 0 : ℝ)) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    calc ∏ i ∈ Finset.range K₀, ((B 0 - i : ℕ) : ℝ)
        = ∏ i ∈ Finset.range K₀, ((B 0 : ℝ) * (1 - (i : ℝ) / (B 0 : ℝ))) := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hiK : i < K₀ := Finset.mem_range.mp hi
          have hiB : i ≤ B 0 := hiK.le.trans hK₀
          rw [Nat.cast_sub hiB]
          field_simp [hBp.ne']
      _ = (B 0 : ℝ) ^ K₀ * ∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B 0 : ℝ)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [hcard_emb, hdesc]
  have hpow_prod : (B 0 : ℝ) ^ K₀ * ∏ T ∈ blocks, J T =
      ∏ T ∈ blocks, ((B 0 : ℝ) * J T) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const]
  calc ((B 0 : ℝ) ^ K₀ * ∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B 0 : ℝ))) *
          (I₀ ^ (B 0 - K₀) * ∏ T ∈ blocks, J T)
      = (∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B 0 : ℝ))) * I₀ ^ (B 0 - K₀) *
          ((B 0 : ℝ) ^ K₀ * ∏ T ∈ blocks, J T) := by ring
    _ = (∏ a ∈ Finset.range K₀, (1 - (a : ℝ) / (B 0 : ℝ))) * I₀ ^ (B 0 - K₀) *
          ∏ T ∈ blocks, ((B 0 : ℝ) * J T) := by rw [hpow_prod]

end SchwingerProduct

/-! ### Bridge to `RuelleTree` and uniform Schwinger bounds -/

section UniformSchwingerBounds

lemma admissibleLeaf_const_one : AdmissibleLeaf (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := by
  refine ⟨continuous_const, le_rfl, fun y ↦ ?_⟩
  simp

lemma cascadeExp_zero_const_one :
    ∀ {k : ℕ} (m : Fin k → ℝ) (x : ℝ),
      cascadeExp m (0 : Fin k → ℝ) (fun _ ↦ 1) x = 1
  | 0, _, _ => rfl
  | k' + 1, m, x => by
    simp only [cascadeExp]
    have hsub : ∀ z : ℝ,
        cascadeExp (fun r ↦ m r.succ) (fun r ↦ (0 : Fin (k' + 1) → ℝ) r.succ)
          (fun _ ↦ 1) (x + (0 : Fin (k' + 1) → ℝ) 0 * z) ^ m 0 = 1 := by
      intro z
      rw [show (fun r ↦ (0 : Fin (k' + 1) → ℝ) r.succ) = (0 : Fin k' → ℝ) from rfl,
        cascadeExp_zero_const_one, Real.one_rpow]
    simp_rw [hsub, integral_const, probReal_univ, one_smul, Real.one_rpow]

lemma integral_ruelleWeight_eq_integral_ruelle {k : ℕ} (B : Fin k → ℕ)
    {f : RuelleWeightState k B → ℝ} (hf : AEStronglyMeasurable f (ruelleWeightMeasure k B)) :
    (∫ ωW : RuelleWeightState k B, f ωW ∂ruelleWeightMeasure k B) =
      ∫ ω : RuelleState k B, f (stateWeight ω) ∂ruelleMeasure k B := by
  have hmp := measurePreserving_stateWeight k B
  rw [← hmp.map_eq]
  exact integral_map (measurable_stateWeight B).aemeasurable (hmp.map_eq ▸ hf)

lemma ruelleWeight_exp_neg_le {k : ℕ} (m : Fin k → ℝ) (hm : StrictRuelleWeights m) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B : Fin k → ℕ), PosBranching B → ∀ {t : ℝ}, 0 < t →
      (∫ ωW : RuelleWeightState k B, Real.exp (-t * ruelleTotalZ m B ωW)
        ∂ruelleWeightMeasure k B) ≤ K * t ^ (-1 : ℝ) := by
  obtain ⟨K, M, hK_nn, _, hle⟩ :=
    ruelle_exp_neg_le m (0 : Fin k → ℝ) hm admissibleLeaf_const_one 1 zero_le_one
  refine ⟨K, hK_nn, fun B hB t ht ↦ ?_⟩
  have hmeas : Measurable (fun ωW : RuelleWeightState k B ↦
      Real.exp (-t * ruelleTotalZ m B ωW)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_ruelleTotalZ m B))
  rw [integral_ruelleWeight_eq_integral_ruelle B hmeas.aestronglyMeasurable]
  have hbridge : (fun ω : RuelleState k B ↦ Real.exp (-t * ruelleTotalZ m B (stateWeight ω))) =
      fun ω ↦ Real.exp (-t * ruelleTreeZ m (0 : Fin k → ℝ) B (fun _ ↦ 1) 0 ω) := by
    ext ω
    rw [ruelleTreeZ_const_one]
  rw [hbridge]
  simpa using hle B hB 0 t ht

lemma ruelleWeight_laplace_iteratedLim {k : ℕ} (m : Fin k → ℝ) (hm : StrictRuelleWeights m)
    {t : ℝ} (ht : 0 ≤ t) :
    IteratedLim k (fun B ↦ ∫ ωW : RuelleWeightState k B, Real.exp (-t * ruelleTotalZ m B ωW)
        ∂ruelleWeightMeasure k B)
      (Real.exp (-t ^ topWeight k m * ruelleTau k m)) := by
  have hlim := ruelle_laplace_iteratedLim m (0 : Fin k → ℝ) hm admissibleLeaf_const_one 0 t ht
  rw [cascadeExp_zero_const_one, mul_one] at hlim
  refine iteratedLim_congr (fun B _ ↦ ?_) hlim
  have hmeas : Measurable (fun ωW : RuelleWeightState k B ↦
      Real.exp (-t * ruelleTotalZ m B ωW)) :=
    Real.measurable_exp.comp (measurable_const.mul (measurable_ruelleTotalZ m B))
  rw [integral_ruelleWeight_eq_integral_ruelle B hmeas.aestronglyMeasurable]
  congr 1
  ext ω
  rw [ruelleTreeZ_const_one]

lemma ruelleSchwingerLaplace_le_const_div_t_pow_add_one {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin k → ℝ) (hm : StrictRuelleWeights m) (S : Finset V) (d : V → V → Fin (k + 1)) :
    ∃ C_hi : ℝ, 0 ≤ C_hi ∧ ∀ (B : Fin k → ℕ), PosBranching B → ∀ {t : ℝ}, 0 < t →
      t ^ S.card * ruelleSchwingerLaplace m B S d t ≤ C_hi * t ^ (-1 : ℝ) := by
  obtain ⟨K, hK_nn, hK⟩ := ruelleWeight_exp_neg_le m hm
  set C_hi : ℝ := (S.card.factorial : ℝ) * 2 ^ (S.card + 1) * K
  refine ⟨C_hi, by positivity, fun B hB t ht ↦ ?_⟩
  have ht2 : 0 < t / 2 := half_pos ht
  have hint_prod : Integrable (fun ωW : RuelleWeightState k B ↦
      ((S.card.factorial : ℝ) * (t / 2) ^ (-(S.card : ℝ))) *
        Real.exp (-(t / 2) * ruelleTotalZ m B ωW)) (ruelleWeightMeasure k B) :=
    (integrable_ruelleTotalZ_exp_neg m B hB ht2.le).const_mul _
  have hle_int : ruelleSchwingerLaplace m B S d t ≤
      ((S.card.factorial : ℝ) * (t / 2) ^ (-(S.card : ℝ))) *
        ∫ ωW : RuelleWeightState k B, Real.exp (-(t / 2) * ruelleTotalZ m B ωW)
          ∂ruelleWeightMeasure k B := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_leafBlockWeight_mul_exp m B hB S d ht) hint_prod ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hωW
    have hz_pos := ruelleTotalZ_pos_of_good m B hB hωW
    have hsplit : Real.exp (-t * ruelleTotalZ m B ωW) =
        Real.exp (-(t / 2) * ruelleTotalZ m B ωW) *
          Real.exp (-(t / 2) * ruelleTotalZ m B ωW) := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 := mul_le_mul_of_nonneg_right
      (leafBlockWeight_le_totalZ_pow_of_good m B hB hωW S d)
      (Real.exp_pos (-(t / 2) * ruelleTotalZ m B ωW)).le
    have h2 := h1.trans (pow_mul_exp_neg_mul_le ht2 hz_pos.le)
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have hexp := hK B hB ht2
  have hmul_le : ruelleSchwingerLaplace m B S d t ≤
      ((S.card.factorial : ℝ) * (t / 2) ^ (-(S.card : ℝ))) * (K * (t / 2) ^ (-1 : ℝ)) :=
    hle_int.trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hpow1 : (t / 2) ^ (-(S.card : ℝ)) = 2 ^ S.card * t ^ (-(S.card : ℝ)) := by
    rw [Real.rpow_neg ht2.le, Real.rpow_neg ht.le, Real.rpow_natCast, Real.rpow_natCast,
      div_pow, inv_div, div_eq_mul_inv, mul_comm (2 ^ S.card)]
  have hpow2 : (t / 2) ^ (-1 : ℝ) = 2 * t ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, Real.rpow_neg_one, inv_div, div_eq_mul_inv, mul_comm (2 : ℝ)]
  have hcancel : t ^ S.card * t ^ (-(S.card : ℝ)) = 1 := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_pos ht _).ne']
  calc t ^ S.card * ruelleSchwingerLaplace m B S d t
      ≤ t ^ S.card *
          (((S.card.factorial : ℝ) * (t / 2) ^ (-(S.card : ℝ))) * (K * (t / 2) ^ (-1 : ℝ))) :=
        mul_le_mul_of_nonneg_left hmul_le (pow_nonneg ht.le _)
    _ = (S.card.factorial : ℝ) * 2 ^ S.card * 2 * K *
          (t ^ S.card * t ^ (-(S.card : ℝ))) * t ^ (-1 : ℝ) := by
        rw [hpow1, hpow2]; ring
    _ = C_hi * t ^ (-1 : ℝ) := by
        rw [hcancel, mul_one]; dsimp only [C_hi]; rw [pow_succ]; ring

lemma ruelleSchwingerLaplace_eq_zero_of_lt_card {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin (k + 1) → ℝ) (B : Fin (k + 1) → ℕ) {S : Finset V} {d : V → V → Fin (k + 2)}
    (hd : IsUltrametricOn S d) (hlt : B 0 < (level0Blocks S d).card) (t : ℝ) :
    ruelleSchwingerLaplace m B S d t = 0 := by
  have hemp : IsEmpty (↥(level0Blocks S d) ↪ Fin (B 0)) := ⟨fun ι ↦ by
    have hle := Fintype.card_le_of_injective ι ι.injective
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    omega⟩
  have hlb (ωW : RuelleWeightState (k + 1) B) : leafBlockWeight m B ωW S d = 0 := by
    rw [leafBlockWeight_succ_eq_sum_embedding m B ωW hd]
    exact Finset.sum_eq_zero fun ι _ ↦ False.elim (hemp.false ι)
  dsimp only [ruelleSchwingerLaplace]
  simp_rw [hlb, zero_mul, integral_zero]

lemma continuousOn_ruelleSchwingerLaplace {k : ℕ} {V : Type*} [DecidableEq V]
    (m : Fin k → ℝ) (B : Fin k → ℕ) (hB : PosBranching B) (S : Finset V)
    (d : V → V → Fin (k + 1)) :
    ContinuousOn (ruelleSchwingerLaplace m B S d) (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  refine (continuousAt_of_dominated
    (F := fun t ωW ↦ leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW))
    (bound := fun ωW ↦
      leafBlockWeight m B ωW S d * Real.exp (-(t₀ / 2) * ruelleTotalZ m B ωW))
    ?_ ?_ (integrable_leafBlockWeight_mul_exp m B hB S d (half_pos ht₀_pos)) ?_).continuousWithinAt
  · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos ht₀_pos)] with t ht
    have ht_pos : 0 < t := by
      have h1 : |t - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using ht
      linarith [(abs_lt.mp h1).1]
    exact (integrable_leafBlockWeight_mul_exp m B hB S d ht_pos).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ (half_pos ht₀_pos)] with t ht
    have ht_pos : 0 < t := by
      have h1 : |t - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using ht
      linarith [(abs_lt.mp h1).1]
    have htle : t₀ / 2 ≤ t := by
      have h1 : |t - t₀| < t₀ / 2 := by simpa [Real.dist_eq] using ht
      linarith [(abs_lt.mp h1).1]
    filter_upwards [ae_ruelleWeightGood B] with ωW hωW
    have hlb_nn := leafBlockWeight_nonneg_of_good m B hB hωW S d
    have hz_pos := ruelleTotalZ_pos_of_good m B hB hωW
    have hnn : 0 ≤ leafBlockWeight m B ωW S d * Real.exp (-t * ruelleTotalZ m B ωW) :=
      mul_nonneg hlb_nn (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [hz_pos.le])) hlb_nn
  · filter_upwards with ωW
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).continuousAt

lemma ruelleSchwingerLaplace_le_const_t_pow_topWeight {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ), StrictRuelleWeights m →
      ∀ (S : Finset V), S.Nonempty → ∀ (d : V → V → Fin (k + 1)), IsUltrametricOn S d →
        ∃ C_lo : ℝ, 0 ≤ C_lo ∧ ∀ (B : Fin k → ℕ), PosBranching B →
          ∀ {t : ℝ}, 0 < t → t ≤ 1 →
            t ^ S.card * ruelleSchwingerLaplace m B S d t ≤ C_lo * t ^ topWeight k m
  | 0, m, _, S, hS, d, _ => by
    refine ⟨1, zero_le_one, fun B _ t ht0 ht1 ↦ ?_⟩
    rw [ruelleSchwingerLaplace_zero, topWeight_zero, Real.rpow_one, one_mul]
    have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpow : t ^ S.card ≤ t := by
      have h1 : S.card = (S.card - 1) + 1 := by have := hS.card_pos; omega
      rw [h1, pow_succ]
      exact mul_le_of_le_one_left ht0.le (pow_le_one₀ ht0.le ht1)
    exact (mul_le_mul_of_nonneg_left hexp (pow_nonneg ht0.le _)).trans (by simpa using hpow)
  | k + 1, m, hm, S, hS, d, hd => by
    classical
    let blocks := level0Blocks S d
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    have hm' : StrictRuelleWeights m' := strictRuelleWeights_succ hm
    have hm0 : 0 < m 0 := (hm.1 0).1
    have hm0_lt : m 0 < topWeight k m' := by
      cases k with
      | zero => simpa [topWeight_zero] using (hm.1 0).2
      | succ k' => exact hm.2 (Fin.succ_pos 0)
    have hint_diff : IntegrableOn (fun x : ℝ ↦ x ^ (topWeight k m' - m 0 - 1))
        (Set.Ioc 0 1) volume :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < topWeight k m' - m 0 - 1)).1
    have hint_tail : IntegrableOn (fun x : ℝ ↦ x ^ (-m 0 - 2)) (Set.Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hT_bound : ∀ T ∈ blocks, ∃ C_T : ℝ, 0 ≤ C_T ∧
        ∀ (B' : Fin k → ℕ), PosBranching B' → ∀ (B₀ : ℕ), 1 ≤ B₀ → ∀ {t : ℝ}, 0 < t →
          t ^ T.card * ((B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ T.card *
            ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) B₀ u)
              ∂unitIntervalMeasure) ≤ C_T * t ^ m 0 := by
      intro T hT
      have hT_ne := mem_level0Blocks_nonempty hd hT
      have hT_ultra := isUltrametricOn_depthDrop hd hT
      obtain ⟨C_loT, hC_loT, hloT⟩ :=
        ruelleSchwingerLaplace_le_const_t_pow_topWeight m' hm' T hT_ne (depthDrop d) hT_ultra
      obtain ⟨C_hiT, hC_hiT, hhiT⟩ :=
        ruelleSchwingerLaplace_le_const_div_t_pow_add_one m' hm' T (depthDrop d)
      let M₁ : ℝ := ∫ x in Set.Ioc (0 : ℝ) 1, x ^ (topWeight k m' - m 0 - 1)
      let M₂ : ℝ := ∫ x in Set.Ioi (1 : ℝ), x ^ (-m 0 - 2)
      let h : ℝ → ℝ := fun x ↦
        if x ≤ 1 then C_loT * x ^ topWeight k m' else C_hiT * x ^ (-1 : ℝ)
      let g : ℝ → ℝ := fun x ↦
        if x ≤ 1 then C_loT * x ^ (topWeight k m' - m 0 - 1) else C_hiT * x ^ (-m 0 - 2)
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]; constructor
        · intro hx; exact (le_or_gt x 1).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ h)
        · rintro (⟨hx, _⟩ | hx) <;> linarith
      have hg1 : IntegrableOn g (Set.Ioc 0 1) volume :=
        (hint_diff.const_mul C_loT).congr
          (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ by dsimp only [g]; simp [hx.2])
      have hg2 : IntegrableOn g (Set.Ioi 1) volume :=
        (hint_tail.const_mul C_hiT).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
            dsimp only [g]; simp [not_le.mpr hx])
      have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) volume := by
        rw [hsplit]; exact hg1.union hg2
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
        Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, Set.mem_Ioi.mp hx2]
      have hg_val : ∫ x in Set.Ioi (0 : ℝ), g x = C_loT * M₁ + C_hiT * M₂ := by
        have hv1 : ∫ x in Set.Ioc (0 : ℝ) 1, g x = C_loT * M₁ := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by dsimp only [g]; simp [hx.2]
        have hv2 : ∫ x in Set.Ioi (1 : ℝ), g x = C_hiT * M₂ := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
            dsimp only [g]; simp [not_le.mpr hx]
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hg1 hg2, hv1, hv2]
      have hg_nn : 0 ≤ C_loT * M₁ + C_hiT * M₂ := by
        have hM₁_nn : 0 ≤ M₁ := setIntegral_nonneg measurableSet_Ioc fun x hx ↦
          Real.rpow_nonneg hx.1.le _
        have hM₂_nn : 0 ≤ M₂ := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
          Real.rpow_nonneg (zero_lt_one.trans hx).le _
        positivity
      refine ⟨m 0 * (C_loT * M₁ + C_hiT * M₂), mul_nonneg hm0.le hg_nn,
          fun B' hB' B₀ hB₀ t ht ↦ ?_⟩
      let L_T : ℝ → ℝ := fun y ↦ y ^ T.card * ruelleSchwingerLaplace m' B' T (depthDrop d) y
      have hcv := pareto_change_of_var hm0 hB₀ ht L_T
      have hL_le : ∀ x ∈ Set.Ioi (0 : ℝ), L_T x ≤ h x := by
        intro x hx
        have hx0 : 0 < x := hx
        dsimp only [L_T, h]
        split_ifs with hx1
        · exact hloT B' hB' hx0 hx1
        · exact hhiT B' hB' hx0
      have hL_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ L_T x := fun x hx ↦
        mul_nonneg (pow_nonneg hx.le _) (ruelleSchwingerLaplace_nonneg m' B' hB' T (depthDrop d) x)
      have h_eq_g : ∀ x ∈ Set.Ioi (0 : ℝ), x ^ (-m 0 - 1) * h x = g x := by
        intro x hx
        have hx0 : 0 < x := hx
        dsimp only [h, g]
        split_ifs
        · rw [← mul_assoc, mul_comm (x ^ (-m 0 - 1)), mul_assoc, ← Real.rpow_add hx0]
          congr 2; ring
        · rw [← mul_assoc, mul_comm (x ^ (-m 0 - 1)), mul_assoc, ← Real.rpow_add hx0]
          congr 2; ring
      let c₀ : ℝ := t * (B₀ : ℝ) ^ (-1 / m 0)
      have hc₀_pos : 0 < c₀ := mul_pos ht (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _)
      have hsub_ioi : Set.Ioi c₀ ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hc₀_pos.le
      have hcont_L : ContinuousOn L_T (Set.Ioi 0) :=
        (continuousOn_id.pow _).mul (continuousOn_ruelleSchwingerLaplace m' B' hB' T (depthDrop d))
      have hcont_xL : ContinuousOn (fun x : ℝ ↦ x ^ (-m 0 - 1) * L_T x) (Set.Ioi 0) :=
        (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)).mul hcont_L
      have hmeas_xL : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-m 0 - 1) * L_T x)
          (volume.restrict (Set.Ioi c₀)) :=
        (hcont_xL.mono hsub_ioi).aestronglyMeasurable measurableSet_Ioi
      have hint_xL : IntegrableOn (fun x : ℝ ↦ x ^ (-m 0 - 1) * L_T x) (Set.Ioi c₀) volume := by
        refine (hg_int.mono_set hsub_ioi).mono' hmeas_xL
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
        have hx0 : 0 < x := hsub_ioi hx
        have hnn : 0 ≤ x ^ (-m 0 - 1) * L_T x :=
          mul_nonneg (Real.rpow_nonneg hx0.le _) (hL_nn x hx0)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, ← h_eq_g x hx0]
        exact mul_le_mul_of_nonneg_left (hL_le x hx0) (Real.rpow_nonneg hx0.le _)
      have h_int_mono :
          ∫ x in Set.Ioi c₀, x ^ (-m 0 - 1) * L_T x ≤ ∫ x in Set.Ioi (0 : ℝ), g x := by
        have h1 : ∫ x in Set.Ioi c₀, x ^ (-m 0 - 1) * L_T x ≤ ∫ x in Set.Ioi c₀, g x := by
          refine setIntegral_mono_on hint_xL (hg_int.mono_set hsub_ioi) measurableSet_Ioi
            fun x hx ↦ ?_
          have hx0 : 0 < x := hsub_ioi hx
          rw [← h_eq_g x hx0]
          exact mul_le_mul_of_nonneg_left (hL_le x hx0) (Real.rpow_nonneg hx0.le _)
        have h2 : ∫ x in Set.Ioi c₀, g x ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
          setIntegral_mono_set hg_int (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
            have hx0 : 0 < x := hx
            dsimp only [g]
            split_ifs
            · exact mul_nonneg hC_loT (Real.rpow_nonneg hx0.le _)
            · exact mul_nonneg hC_hiT (Real.rpow_nonneg hx0.le _))
            (Eventually.of_forall hsub_ioi)
        exact h1.trans h2
      have hrew : t ^ T.card * ((B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ T.card *
            ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) B₀ u)
              ∂unitIntervalMeasure) =
          (B₀ : ℝ) * ∫ u in Set.Ioo (0 : ℝ) 1, L_T (t * paretoWeight (m 0) B₀ u) := by
        rw [unitIntervalMeasure_def]
        simp_rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
        dsimp only [L_T]
        rw [mul_pow]
        ring
      rw [hrew, hcv.2]
      calc m 0 * t ^ m 0 * ∫ x in Set.Ioi c₀, x ^ (-m 0 - 1) * L_T x
          ≤ m 0 * t ^ m 0 * ∫ x in Set.Ioi (0 : ℝ), g x :=
            mul_le_mul_of_nonneg_left h_int_mono (mul_nonneg hm0.le (Real.rpow_nonneg ht.le _))
        _ = m 0 * (C_loT * M₁ + C_hiT * M₂) * t ^ m 0 := by rw [hg_val]; ring
    have hprod_bound : ∀ s : Finset (Finset V), s ⊆ blocks →
        ∃ C_s : ℝ, 0 ≤ C_s ∧ ∀ (B' : Fin k → ℕ), PosBranching B' → ∀ (B₀ : ℕ), 1 ≤ B₀ →
          ∀ {t : ℝ}, 0 < t →
            (∏ T ∈ s, t ^ T.card * ((B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ T.card *
              ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) B₀ u)
                ∂unitIntervalMeasure)) ≤ C_s * (t ^ m 0) ^ s.card := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => exact ⟨1, zero_le_one, fun _ _ _ _ _ _ ↦ by simp⟩
      | @insert T s hTs ih =>
        have hT_mem : T ∈ blocks := hs (Finset.mem_insert_self T s)
        have hs_sub : s ⊆ blocks := fun U hU ↦ hs (Finset.mem_insert_of_mem hU)
        obtain ⟨C_T, hC_T, hT_le⟩ := hT_bound T hT_mem
        obtain ⟨C_s, hC_s, hs_le⟩ := ih hs_sub
        refine ⟨C_T * C_s, mul_nonneg hC_T hC_s, fun B' hB' B₀ hB₀ t ht ↦ ?_⟩
        rw [Finset.prod_insert hTs, Finset.card_insert_of_notMem hTs, pow_succ']
        have hterm_nn : 0 ≤ t ^ T.card * ((B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ T.card *
            ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) B₀ u)
              ∂unitIntervalMeasure) := by
          refine mul_nonneg (pow_nonneg ht.le _) (mul_nonneg (Nat.cast_nonneg B₀)
            (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_))
          exact mul_nonneg (pow_nonneg (paretoWeight_pos (α := m 0) hB₀ hu.1).le _)
            (ruelleSchwingerLaplace_nonneg m' B' hB' T (depthDrop d) _)
        have hprod_nn : 0 ≤ ∏ U ∈ s, t ^ U.card * ((B₀ : ℝ) *
            ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ U.card *
              ruelleSchwingerLaplace m' B' U (depthDrop d) (t * paretoWeight (m 0) B₀ u)
                ∂unitIntervalMeasure) :=
          Finset.prod_nonneg fun U _ ↦ by
            refine mul_nonneg (pow_nonneg ht.le _) (mul_nonneg (Nat.cast_nonneg B₀)
              (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ ?_))
            exact mul_nonneg (pow_nonneg (paretoWeight_pos (α := m 0) hB₀ hu.1).le _)
              (ruelleSchwingerLaplace_nonneg m' B' hB' U (depthDrop d) _)
        calc (t ^ T.card * ((B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ T.card *
                ruelleSchwingerLaplace m' B' T (depthDrop d) (t * paretoWeight (m 0) B₀ u)
                  ∂unitIntervalMeasure)) *
              ∏ U ∈ s, t ^ U.card * ((B₀ : ℝ) * ∫ u : ℝ, paretoWeight (m 0) B₀ u ^ U.card *
                ruelleSchwingerLaplace m' B' U (depthDrop d) (t * paretoWeight (m 0) B₀ u)
                  ∂unitIntervalMeasure)
            ≤ (C_T * t ^ m 0) * (C_s * (t ^ m 0) ^ s.card) :=
              mul_le_mul (hT_le B' hB' B₀ hB₀ ht) (hs_le B' hB' B₀ hB₀ ht) hprod_nn (by positivity)
          _ = C_T * C_s * (t ^ m 0 * (t ^ m 0) ^ s.card) := by ring
    obtain ⟨C_lo, hC_lo, hprod⟩ := hprod_bound blocks Set.Subset.rfl
    refine ⟨C_lo, hC_lo, fun B hB t ht0 ht1 ↦ ?_⟩
    by_cases hK₀ : blocks.card ≤ B 0
    · have hsucc := ruelleSchwingerLaplace_succ_eq m B hB hd ht0 hK₀
      dsimp only at hsucc
      rw [hsucc]
      set I₀ : ℝ := ∫ u : ℝ, (∫ ωW' : RuelleWeightState k (B ∘ Fin.succ),
        Real.exp (-t * paretoWeight (m 0) (B 0) u *
          ruelleTotalZ m' (B ∘ Fin.succ) ωW') ∂ruelleWeightMeasure k (B ∘ Fin.succ))
        ∂unitIntervalMeasure
      have hI₀_nn : 0 ≤ I₀ :=
        integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le
      have hI₀_le : I₀ ≤ 1 := by
        let μ₀ : Measure (ℝ × RuelleWeightState k (B ∘ Fin.succ)) :=
          unitIntervalMeasure.prod (ruelleWeightMeasure k (B ∘ Fin.succ))
        let g_out : ℝ × RuelleWeightState k (B ∘ Fin.succ) → ℝ := fun p ↦
          Real.exp (-t * paretoWeight (m 0) (B 0) p.1 * ruelleTotalZ m' (B ∘ Fin.succ) p.2)
        have hg_meas : Measurable g_out :=
          Real.measurable_exp.comp ((measurable_const.mul ((measurable_const.mul
            measurable_fst).pow_const (-1 / m 0))).mul
            ((measurable_ruelleTotalZ m' (B ∘ Fin.succ)).comp measurable_snd))
        have hg_int : Integrable g_out μ₀ := by
          refine Integrable.of_bound hg_meas.aestronglyMeasurable 1 ?_
          have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
          have h2 : ∀ᵐ p ∂μ₀, 0 < ruelleTotalZ m' (B ∘ Fin.succ) p.2 :=
            Measure.quasiMeasurePreserving_snd.ae
              (ae_ruelleTotalZ_pos m' (B ∘ Fin.succ) (posBranching_succ hB))
          filter_upwards [h1, h2] with p hp1 hp2
          have hw := paretoWeight_pos (α := m 0) (hB 0) hp1.1
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          nlinarith [mul_pos hw hp2]
        rw [show I₀ = ∫ p, g_out p ∂μ₀ from (integral_prod g_out hg_int).symm]
        have h1_int : Integrable (fun _ : ℝ × RuelleWeightState k (B ∘ Fin.succ) ↦ (1 : ℝ)) μ₀ :=
          integrable_const (1 : ℝ)
        refine (integral_mono_ae hg_int h1_int ?_).trans_eq ?_
        · have h1 : ∀ᵐ p ∂μ₀, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
          have h2 : ∀ᵐ p ∂μ₀, 0 < ruelleTotalZ m' (B ∘ Fin.succ) p.2 :=
            Measure.quasiMeasurePreserving_snd.ae
              (ae_ruelleTotalZ_pos m' (B ∘ Fin.succ) (posBranching_succ hB))
          filter_upwards [h1, h2] with p hp1 hp2
          have hw := paretoWeight_pos (α := m 0) (hB 0) hp1.1
          rw [Real.exp_le_one_iff]
          nlinarith [mul_pos hw hp2]
        · rw [integral_const, smul_eq_mul, mul_one]
          have hprod_one : μ₀ Set.univ = 1 := by
            rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, measure_univ, mul_one]
          rw [Measure.real_def, hprod_one, ENNReal.toReal_one]
      have hdesc_le : ∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ)) ≤ 1 := by
        have hsub_le : ∀ s : Finset ℕ, (∀ a ∈ s, a < B 0) →
            ∏ a ∈ s, (1 - (a : ℝ) / (B 0 : ℝ)) ≤ 1 := by
          intro s hs
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha]
            have haB : a < B 0 := hs a (Finset.mem_insert_self _ _)
            have ha_nn : 0 ≤ 1 - (a : ℝ) / (B 0 : ℝ) :=
              sub_nonneg.mpr (div_le_one_of_le₀ (Nat.cast_le.mpr haB.le) (Nat.cast_nonneg _))
            have ha_le : 1 - (a : ℝ) / (B 0 : ℝ) ≤ 1 :=
              sub_le_self 1 (div_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg _))
            have hs_nn : 0 ≤ ∏ x ∈ s, (1 - (x : ℝ) / (B 0 : ℝ)) :=
              Finset.prod_nonneg fun x hx ↦ sub_nonneg.mpr (div_le_one_of_le₀
                (Nat.cast_le.mpr (hs x (Finset.mem_insert_of_mem hx)).le) (Nat.cast_nonneg _))
            exact (mul_le_of_le_one_left hs_nn ha_le).trans
              (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))
        exact hsub_le _ fun a ha ↦ (Finset.mem_range.mp ha).trans_le hK₀
      have hI₀_pow_le : I₀ ^ (B 0 - blocks.card) ≤ 1 := pow_le_one₀ hI₀_nn hI₀_le
      have hpref_le : (∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
          I₀ ^ (B 0 - blocks.card) ≤ 1 :=
        (mul_le_of_le_one_left (pow_nonneg hI₀_nn _) hdesc_le).trans hI₀_pow_le
      have hJ_nn : 0 ≤ ∏ T ∈ blocks, (B 0 : ℝ) *
          ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
            ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
              (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure :=
        Finset.prod_nonneg fun T _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg
            (pow_nonneg (paretoWeight_pos (α := m 0) (hB 0) hu.1).le _)
            (ruelleSchwingerLaplace_nonneg m' (B ∘ Fin.succ) (posBranching_succ hB)
              T (depthDrop d) _))
      have h_mul_eq : t ^ S.card * ((∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
            I₀ ^ (B 0 - blocks.card) * ∏ T ∈ blocks, (B 0 : ℝ) *
              ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
                ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
                  (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure) =
          ((∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
            I₀ ^ (B 0 - blocks.card)) *
          ∏ T ∈ blocks, t ^ T.card * ((B 0 : ℝ) *
            ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
              ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
                (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure) := by
        have hS_prod : t ^ S.card = ∏ T ∈ blocks, t ^ T.card := by
          rw [Finset.prod_pow_eq_pow_sum, sum_card_level0Blocks hd]
        rw [hS_prod]
        calc (∏ T ∈ blocks, t ^ T.card) *
              (((∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
                I₀ ^ (B 0 - blocks.card)) *
              ∏ T ∈ blocks, (B 0 : ℝ) *
                ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
                  ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
                    (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure)
            = ((∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
                I₀ ^ (B 0 - blocks.card)) *
              ((∏ T ∈ blocks, t ^ T.card) *
                ∏ T ∈ blocks, (B 0 : ℝ) *
                  ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
                    ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
                      (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure) := by ring
          _ = ((∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
                I₀ ^ (B 0 - blocks.card)) *
              ∏ T ∈ blocks, t ^ T.card * ((B 0 : ℝ) *
                ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
                  ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
                    (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure) := by
                rw [← Finset.prod_mul_distrib]
      have hblocks_pos : 1 ≤ blocks.card := by
        by_contra hlt
        have hzero : blocks.card = 0 := by omega
        have hemp : blocks = ∅ := Finset.card_eq_zero.mp hzero
        have hsum0 := sum_card_level0Blocks hd
        change ∑ T ∈ blocks, T.card = S.card at hsum0
        rw [hemp, Finset.sum_empty] at hsum0
        exact hS.card_pos.ne' hsum0.symm
      have ht_m0_pow : (t ^ m 0) ^ blocks.card ≤ t ^ m 0 := by
        have h1 : blocks.card = (blocks.card - 1) + 1 := by omega
        rw [h1, pow_succ]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _)
          (pow_le_one₀ (Real.rpow_nonneg ht0.le _) (Real.rpow_le_one ht0.le ht1 hm0.le))
      rw [h_mul_eq, topWeight_succ]
      calc ((∏ a ∈ Finset.range blocks.card, (1 - (a : ℝ) / (B 0 : ℝ))) *
              I₀ ^ (B 0 - blocks.card)) *
            ∏ T ∈ blocks, t ^ T.card * ((B 0 : ℝ) *
              ∫ u : ℝ, paretoWeight (m 0) (B 0) u ^ T.card *
                ruelleSchwingerLaplace m' (B ∘ Fin.succ) T (depthDrop d)
                  (t * paretoWeight (m 0) (B 0) u) ∂unitIntervalMeasure)
          ≤ 1 * (C_lo * (t ^ m 0) ^ blocks.card) := by
            refine mul_le_mul hpref_le (hprod (B ∘ Fin.succ) (posBranching_succ hB) (B 0)
              (hB 0) ht0) (Finset.prod_nonneg fun T _ ↦ ?_) zero_le_one
            refine mul_nonneg (pow_nonneg ht0.le _) (mul_nonneg (Nat.cast_nonneg _)
              (setIntegral_nonneg measurableSet_Ioo fun u hu ↦ mul_nonneg
                (pow_nonneg (paretoWeight_pos (α := m 0) (hB 0) hu.1).le _)
                (ruelleSchwingerLaplace_nonneg m' (B ∘ Fin.succ) (posBranching_succ hB)
                  T (depthDrop d) _)))
        _ = C_lo * (t ^ m 0) ^ blocks.card := one_mul _
        _ ≤ C_lo * t ^ m 0 := mul_le_mul_of_nonneg_left ht_m0_pow hC_lo
    · have hlt : B 0 < blocks.card := Nat.lt_of_not_ge hK₀
      rw [ruelleSchwingerLaplace_eq_zero_of_lt_card m B hd hlt t, mul_zero]
      exact mul_nonneg hC_lo (Real.rpow_nonneg ht0.le _)

end UniformSchwingerBounds

end ProbabilityTheory
