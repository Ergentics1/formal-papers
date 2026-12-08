module

public import PaperLib.Probability.SpinGlassConformalKPZ.RuelleCascade

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Chinese Restaurant Process Distribution for Finite-`B` Ruelle Cascades

Defines discrete ultrametric depth arrays `IsUltrametricOn`, nested equivalence-class partitions
`level0Blocks`, and the recursive Chinese Restaurant Process (CRP) weights `crpRaw` and
probabilities `crpProb`, establishes their nonnegativity and continuity in the cascade weights,
and proves the one-step Ghirlanda–Guerra insertion identities `crpRaw_insert` and `crpProb_insert`.
-/

@[expose] public section

open MeasureTheory Filter Finset Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### Ultrametric depth arrays and level-0 partitions -/

section UltrametricPartition

/-- A `Fin (k + 1)`-valued similarity/depth matrix `d` is ultrametric on `S : Finset V` if it is
symmetric, attains `Fin.last k` on the diagonal, and satisfies `min (d u w) (d w v) ≤ d u v`. -/
def IsUltrametricOn {k : ℕ} {V : Type*} (S : Finset V) (d : V → V → Fin (k + 1)) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, d u v = d v u) ∧
  (∀ u ∈ S, d u u = Fin.last k) ∧
  (∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, min (d u w) (d w v) ≤ d u v)

lemma isUltrametricOn_iff {k : ℕ} {V : Type*} (S : Finset V) (d : V → V → Fin (k + 1)) :
    IsUltrametricOn S d ↔
      (∀ u ∈ S, ∀ v ∈ S, d u v = d v u) ∧
      (∀ u ∈ S, d u u = Fin.last k) ∧
      (∀ u ∈ S, ∀ w ∈ S, ∀ v ∈ S, min (d u w) (d w v) ≤ d u v) := Iff.rfl

/-- Global ultrametricity predicate `IsUltrametricOn Finset.univ d`. -/
abbrev IsUltrametricDepth {k : ℕ} {V : Type*} [Fintype V] (d : V → V → Fin (k + 1)) : Prop :=
  IsUltrametricOn Finset.univ d

instance instDecidableIsUltrametricOn {k : ℕ} {V : Type*} (S : Finset V)
    (d : V → V → Fin (k + 1)) : Decidable (IsUltrametricOn S d) := by
  unfold IsUltrametricOn
  exact inferInstance

lemma isUltrametricOn_mono {k : ℕ} {V : Type*} {S T : Finset V} (hST : S ⊆ T)
    {d : V → V → Fin (k + 1)} (hd : IsUltrametricOn T d) : IsUltrametricOn S d :=
  ⟨fun u hu v hv ↦ hd.1 u (hST hu) v (hST hv),
   fun u hu ↦ hd.2.1 u (hST hu),
   fun u hu w hw v hv ↦ hd.2.2 u (hST hu) w (hST hw) v (hST hv)⟩

lemma isUltrametricOn_meetDepth {k : ℕ} {V : Type*} {B : Fin k → ℕ}
    (S : Finset V) (α : V → RuelleLeaf k B) :
    IsUltrametricOn S (fun u v ↦ meetDepth (α u) (α v)) :=
  ⟨fun u _ v _ ↦ meetDepth_symm (α u) (α v),
   fun u _ ↦ meetDepth_self (α u),
   fun u _ w _ v _ ↦ min_meetDepth_le (α u) (α w) (α v)⟩

/-- Depth-`0` equivalence class of `u` inside `S`: elements sharing depth `≥ 1` with `u`. -/
def level0Class {k : ℕ} {V : Type*} (S : Finset V)
    (d : V → V → Fin (k + 2)) (u : V) : Finset V :=
  S.filter fun v ↦ 1 ≤ (d u v : ℕ)

lemma level0Class_def {k : ℕ} {V : Type*} (S : Finset V)
    (d : V → V → Fin (k + 2)) (u : V) :
    level0Class S d u = S.filter fun v ↦ 1 ≤ (d u v : ℕ) := rfl

/-- Partition of `S` into depth-`0` equivalence classes under `d`. -/
def level0Blocks {k : ℕ} {V : Type*} [DecidableEq V] (S : Finset V)
    (d : V → V → Fin (k + 2)) : Finset (Finset V) :=
  S.image (level0Class S d)

lemma level0Blocks_def {k : ℕ} {V : Type*} [DecidableEq V] (S : Finset V)
    (d : V → V → Fin (k + 2)) :
    level0Blocks S d = S.image (level0Class S d) := rfl

/-- Decrement all entries of a `Fin (k + 2)`-valued depth matrix by `1` for child subtrees. -/
def depthDrop {k : ℕ} {V : Type*} (d : V → V → Fin (k + 2)) (u v : V) : Fin (k + 1) :=
  ⟨(d u v : ℕ) - 1, by have := (d u v).isLt; omega⟩

@[simp]
lemma depthDrop_val {k : ℕ} {V : Type*} (d : V → V → Fin (k + 2)) (u v : V) :
    (depthDrop d u v : ℕ) = (d u v : ℕ) - 1 := rfl

lemma mem_level0Class_self {k : ℕ} {V : Type*} {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {u : V} (hu : u ∈ S) :
    u ∈ level0Class S d u := by
  simp [level0Class, hu, hd.2.1 u hu]

lemma level0Class_subset {k : ℕ} {V : Type*} (S : Finset V)
    (d : V → V → Fin (k + 2)) (u : V) : level0Class S d u ⊆ S :=
  Finset.filter_subset _ _

lemma level0Class_eq_iff {k : ℕ} {V : Type*} {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {u v : V}
    (hu : u ∈ S) (hv : v ∈ S) :
    level0Class S d u = level0Class S d v ↔ 1 ≤ (d u v : ℕ) := by
  constructor
  · intro heq
    have hmem : v ∈ level0Class S d u := heq ▸ mem_level0Class_self hd hv
    exact (Finset.mem_filter.mp hmem).2
  · intro huv
    ext w
    simp only [level0Class, Finset.mem_filter]
    refine and_congr_right fun hw ↦ ⟨fun huw ↦ ?_, fun hvw ↦ ?_⟩
    · have hvu : 1 ≤ (d v u : ℕ) := by rw [hd.1 v hv u hu]; exact huv
      have hmin : 1 ≤ (min (d v u) (d u w) : ℕ) := by
        rw [min_def]; split_ifs <;> assumption
      exact hmin.trans (hd.2.2 v hv u hu w hw)
    · have hmin : 1 ≤ (min (d u v) (d v w) : ℕ) := by
        rw [min_def]; split_ifs <;> assumption
      exact hmin.trans (hd.2.2 u hu v hv w hw)

lemma mem_level0Blocks_nonempty {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {T : Finset V}
    (hT : T ∈ level0Blocks S d) : T.Nonempty := by
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT
  exact ⟨u, mem_level0Class_self hd hu⟩

lemma mem_level0Blocks_subset {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} {T : Finset V} (hT : T ∈ level0Blocks S d) : T ⊆ S := by
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hT
  exact level0Class_subset S d u

lemma level0Blocks_pairwiseDisjoint {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) :
    (level0Blocks S d : Set (Finset V)).PairwiseDisjoint id := by
  intro T₁ hT₁ T₂ hT₂ hne
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT₁
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT₂
  have hwu := Finset.mem_filter.mp hw₁
  have hwv := Finset.mem_filter.mp hw₂
  have heq₁ : level0Class S d u = level0Class S d w :=
    (level0Class_eq_iff hd hu hwu.1).mpr hwu.2
  have heq₂ : level0Class S d v = level0Class S d w :=
    (level0Class_eq_iff hd hv hwv.1).mpr hwv.2
  exact hne (heq₁.trans heq₂.symm)

lemma biUnion_level0Blocks {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) :
    (level0Blocks S d).biUnion id = S := by
  ext w
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨T, hT, hw⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hT
    exact (Finset.mem_filter.mp hw).1
  · intro hw
    exact ⟨level0Class S d w, Finset.mem_image_of_mem _ hw, mem_level0Class_self hd hw⟩

lemma sum_card_level0Blocks {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) :
    ∑ T ∈ level0Blocks S d, T.card = S.card := by
  change ∑ T ∈ level0Blocks S d, (id T).card = S.card
  rw [← Finset.card_biUnion (level0Blocks_pairwiseDisjoint hd), biUnion_level0Blocks hd]

lemma level0Blocks_nonempty {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    (hS : S.Nonempty) (d : V → V → Fin (k + 2)) : (level0Blocks S d).Nonempty :=
  hS.image _

lemma level0Blocks_card_le {k : ℕ} {V : Type*} [DecidableEq V] (S : Finset V)
    (d : V → V → Fin (k + 2)) : (level0Blocks S d).card ≤ S.card :=
  Finset.card_image_le

lemma isUltrametricOn_depthDrop {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {T : Finset V}
    (hT : T ∈ level0Blocks S d) : IsUltrametricOn T (depthDrop d) := by
  have hTS := mem_level0Blocks_subset hT
  refine ⟨fun u hu v hv ↦ ?_, fun u hu ↦ ?_, fun u hu w hw v hv ↦ ?_⟩
  · exact Fin.ext (by simp [depthDrop, hd.1 u (hTS hu) v (hTS hv)])
  · exact Fin.ext (by simp [depthDrop, hd.2.1 u (hTS hu)])
  · change min ((d u w : ℕ) - 1) ((d w v : ℕ) - 1) ≤ (d u v : ℕ) - 1
    have hmin := hd.2.2 u (hTS hu) w (hTS hw) v (hTS hv)
    change min (d u w : ℕ) (d w v : ℕ) ≤ (d u v : ℕ) at hmin
    omega

lemma d_eq_succ_depthDrop_of_mem_block {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {T : Finset V}
    (hT : T ∈ level0Blocks S d) {u v : V} (hu : u ∈ T) (hv : v ∈ T) :
    d u v = (depthDrop d u v).succ := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT
  have hau := Finset.mem_filter.mp hu
  have hav := Finset.mem_filter.mp hv
  have heq : level0Class S d u = level0Class S d v :=
    ((level0Class_eq_iff hd ha hau.1).mpr hau.2).symm.trans
      ((level0Class_eq_iff hd ha hav.1).mpr hav.2)
  have huv : 1 ≤ (d u v : ℕ) := (level0Class_eq_iff hd hau.1 hav.1).mp heq
  apply Fin.ext
  simp only [Fin.val_succ, depthDrop_val]
  omega

lemma d_eq_zero_of_ne_block {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn S d) {T₁ T₂ : Finset V}
    (hT₁ : T₁ ∈ level0Blocks S d) (hT₂ : T₂ ∈ level0Blocks S d) (hne : T₁ ≠ T₂)
    {u v : V} (hu : u ∈ T₁) (hv : v ∈ T₂) : d u v = 0 := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hT₁
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hT₂
  have hau := Finset.mem_filter.mp hu
  have hbv := Finset.mem_filter.mp hv
  have hu_eq : level0Class S d a = level0Class S d u :=
    (level0Class_eq_iff hd ha hau.1).mpr hau.2
  have hv_eq : level0Class S d b = level0Class S d v :=
    (level0Class_eq_iff hd hb hbv.1).mpr hbv.2
  have hne' : level0Class S d u ≠ level0Class S d v :=
    fun h ↦ hne (hu_eq.trans (h.trans hv_eq.symm))
  have hlt : ¬ 1 ≤ (d u v : ℕ) := fun h ↦ hne' ((level0Class_eq_iff hd hau.1 hbv.1).mpr h)
  exact Fin.ext (by simp only [Fin.val_zero]; omega)

end UltrametricPartition

/-! ### Recursive CRP weights, insertion ratio, and continuity -/

section CRPDefinition

/-- Number of top-level blocks in `S` under depth matrix `d`: `S.card` at `k = 0`, and
`(level0Blocks S d).card` at `k + 1`. -/
def topBlockCount {V : Type*} [DecidableEq V] :
    (k : ℕ) → Finset V → (V → V → Fin (k + 1)) → ℕ
  | 0, S, _ => S.card
  | _ + 1, S, d => (level0Blocks S d).card

lemma topBlockCount_zero {V : Type*} [DecidableEq V] (S : Finset V) (d : V → V → Fin 1) :
    topBlockCount 0 S d = S.card := rfl

lemma topBlockCount_succ {V : Type*} [DecidableEq V] (k : ℕ) (S : Finset V)
    (d : V → V → Fin (k + 2)) : topBlockCount (k + 1) S d = (level0Blocks S d).card := rfl

lemma topBlockCount_pos {V : Type*} [DecidableEq V] {k : ℕ} {S : Finset V} (hS : S.Nonempty)
    (d : V → V → Fin (k + 1)) : 1 ≤ topBlockCount k S d := by
  cases k with
  | zero => exact hS.card_pos
  | succ k' => exact (level0Blocks_nonempty hS d).card_pos

lemma topBlockCount_le_card {V : Type*} [DecidableEq V] {k : ℕ} (S : Finset V)
    (d : V → V → Fin (k + 1)) : topBlockCount k S d ≤ S.card := by
  cases k with
  | zero => exact le_rfl
  | succ k' => exact level0Blocks_card_le S d

/-- Unnormalized recursive Chinese Restaurant Process weight `crpRaw k m S d`. -/
noncomputable def crpRaw {V : Type*} [DecidableEq V] :
    (k : ℕ) → (Fin k → ℝ) → Finset V → (V → V → Fin (k + 1)) → ℝ
  | 0, _, S, _ => ((S.card - 1).factorial : ℝ)
  | k + 1, m, S, d =>
    let blocks := level0Blocks S d
    let K₀ := blocks.card
    let γ := topWeight k (fun r ↦ m r.succ)
    ((K₀ - 1).factorial : ℝ) * (m 0) ^ (K₀ - 1) *
      ∏ T ∈ blocks,
        (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
          (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
          crpRaw k (fun r ↦ m r.succ) T (depthDrop d)

/-- Normalized Chinese Restaurant Process probability `crpProb k m S d` on finite set `S`. -/
noncomputable def crpProb {V : Type*} [DecidableEq V] (k : ℕ) (m : Fin k → ℝ) (S : Finset V)
    (d : V → V → Fin (k + 1)) : ℝ :=
  if IsUltrametricOn S d then crpRaw k m S d / ((S.card - 1).factorial : ℝ) else 0

lemma crpProb_def {V : Type*} [DecidableEq V] (k : ℕ) (m : Fin k → ℝ) (S : Finset V)
    (d : V → V → Fin (k + 1)) :
    crpProb k m S d =
      if IsUltrametricOn S d then crpRaw k m S d / ((S.card - 1).factorial : ℝ) else 0 := rfl

@[simp]
lemma crpProb_zero {V : Type*} [DecidableEq V] (m : Fin 0 → ℝ) {S : Finset V}
    {d : V → V → Fin 1} (hd : IsUltrametricOn S d) :
    crpProb 0 m S d = 1 := by
  simp [crpProb, crpRaw, hd, Nat.factorial_ne_zero]

lemma crpProb_of_not_ultrametric {V : Type*} [DecidableEq V] {k : ℕ} (m : Fin k → ℝ)
    {S : Finset V} {d : V → V → Fin (k + 1)} (hd : ¬ IsUltrametricOn S d) :
    crpProb k m S d = 0 := by
  simp [crpProb, hd]

lemma level0Class_singleton {k : ℕ} {V : Type*} {v : V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn {v} d) :
    level0Class {v} d v = {v} := by
  ext w
  simp only [level0Class, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun hw ↦ hw.1, fun hw ↦ ⟨hw, ?_⟩⟩
  rw [hw]
  have hdiag := hd.2.1 v (Finset.mem_singleton_self v)
  rw [hdiag, Fin.val_last]
  omega

lemma level0Blocks_singleton {k : ℕ} {V : Type*} [DecidableEq V] {v : V}
    {d : V → V → Fin (k + 2)} (hd : IsUltrametricOn {v} d) :
    level0Blocks {v} d = {{v}} := by
  simp [level0Blocks, level0Class_singleton hd]

lemma topBlockCount_singleton {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} {v : V} {d : V → V → Fin (k + 1)},
      IsUltrametricOn {v} d → topBlockCount k {v} d = 1
  | 0, _, _, _ => by simp [topBlockCount]
  | _ + 1, _, _, hd => by simp [topBlockCount, level0Blocks_singleton hd]

@[simp]
lemma crpRaw_singleton {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (m : Fin k → ℝ) {v : V} {d : V → V → Fin (k + 1)},
      IsUltrametricOn {v} d → crpRaw k m {v} d = 1
  | 0, _, _, _, _ => by simp [crpRaw]
  | k + 1, m, v, d, hd => by
    have hblocks := level0Blocks_singleton hd
    have hsub : IsUltrametricOn {v} (depthDrop d) :=
      isUltrametricOn_depthDrop hd (hblocks ▸ Finset.mem_singleton_self _)
    have htop := topBlockCount_singleton hsub
    have ih := crpRaw_singleton (fun r ↦ m r.succ) hsub
    simp [crpRaw, hblocks, htop, ih]

@[simp]
lemma crpProb_singleton {V : Type*} [DecidableEq V] {k : ℕ} (m : Fin k → ℝ) {v : V}
    {d : V → V → Fin (k + 1)} (hd : IsUltrametricOn {v} d) :
    crpProb k m {v} d = 1 := by
  simp [crpProb, hd, crpRaw_singleton m hd]

lemma crpRaw_nonneg {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} {m : Fin k → ℝ}, (∀ r, 0 ≤ m r ∧ m r ≤ 1) → Monotone m →
      ∀ (S : Finset V) (d : V → V → Fin (k + 1)), 0 ≤ crpRaw k m S d
  | 0, _, _, _, S, _ => by simp [crpRaw]
  | k + 1, m, hm, hm_mono, S, d => by
    dsimp only [crpRaw]
    have hK0 : (0 : ℝ) ≤ ((level0Blocks S d).card - 1).factorial := Nat.cast_nonneg _
    have hm0 : 0 ≤ (m 0) ^ ((level0Blocks S d).card - 1) := pow_nonneg (hm 0).1 _
    refine mul_nonneg (mul_nonneg hK0 hm0) (Finset.prod_nonneg fun T _ ↦ ?_)
    have hm'_nn : ∀ r : Fin k, 0 ≤ m r.succ ∧ m r.succ ≤ 1 := fun r ↦ hm r.succ
    have hm'_mono : Monotone (fun r : Fin k ↦ m r.succ) :=
      fun _ _ h ↦ hm_mono (Fin.succ_le_succ_iff.mpr h)
    have hsub := crpRaw_nonneg hm'_nn hm'_mono T (depthDrop d)
    have hfac : (0 : ℝ) ≤ ((topBlockCount k T (depthDrop d) - 1).factorial : ℝ) :=
      Nat.cast_nonneg _
    have hratio : m 0 / topWeight k (fun r ↦ m r.succ) ≤ 1 := by
      cases k with
      | zero => simpa [topWeight_zero] using (hm 0).2
      | succ k' =>
        have h1 : m 0 ≤ m (Fin.succ 0) := hm_mono (Fin.zero_le _)
        by_cases hm1 : m (Fin.succ 0) = 0
        · rw [topWeight_succ, hm1, div_zero]; exact zero_le_one
        · have hm1p : 0 < m (Fin.succ 0) := lt_of_le_of_ne (hm _).1 (Ne.symm hm1)
          exact (div_le_one hm1p).mpr h1
    have hbf : 0 ≤ crpBlockFactor (m 0 / topWeight k (fun r ↦ m r.succ))
        (topBlockCount k T (depthDrop d)) := by
      refine Finset.prod_nonneg fun a ha ↦ ?_
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Ico.mp ha).1
      linarith
    exact mul_nonneg (div_nonneg hbf hfac) hsub

lemma crpProb_nonneg {V : Type*} [DecidableEq V] {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) (S : Finset V)
    (d : V → V → Fin (k + 1)) : 0 ≤ crpProb k m S d := by
  dsimp only [crpProb]
  split_ifs
  · exact div_nonneg (crpRaw_nonneg hm hm_mono S d) (Nat.cast_nonneg _)
  · exact le_rfl

lemma continuousOn_crpRaw {V : Type*} [DecidableEq V] :
    ∀ {k : ℕ} (S : Finset V) (d : V → V → Fin (k + 1)),
      ContinuousOn (fun m : Fin k → ℝ ↦ crpRaw k m S d)
        {m : Fin k → ℝ | ∀ r : Fin k, 0 < m r}
  | 0, _, _ => continuousOn_const
  | k + 1, S, d => by
    dsimp only [crpRaw]
    have hc1 : ContinuousOn (fun m : Fin (k + 1) → ℝ ↦
        (((level0Blocks S d).card - 1).factorial : ℝ) * (m 0) ^ ((level0Blocks S d).card - 1))
        {m : Fin (k + 1) → ℝ | ∀ r, 0 < m r} :=
      continuousOn_const.mul ((continuous_apply (0 : Fin (k + 1))).continuousOn.pow _)
    have hc2 : ContinuousOn (fun m : Fin (k + 1) → ℝ ↦ ∏ T ∈ level0Blocks S d,
        (crpBlockFactor (m 0 / topWeight k (fun r ↦ m r.succ))
          (topBlockCount k T (depthDrop d)) /
            (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
          crpRaw k (fun r ↦ m r.succ) T (depthDrop d))
        {m : Fin (k + 1) → ℝ | ∀ r, 0 < m r} := by
      refine continuousOn_finsetProd _ fun T _ ↦ ContinuousOn.mul ?_ ?_
      · refine ContinuousOn.div ?_ continuousOn_const
          (fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        simp_rw [crpBlockFactor_def]
        refine continuousOn_finsetProd _ fun a _ ↦ ContinuousOn.sub continuousOn_const ?_
        have htop_cont : ContinuousOn (fun m : Fin (k + 1) → ℝ ↦
            topWeight k (fun r ↦ m r.succ)) {m : Fin (k + 1) → ℝ | ∀ r, 0 < m r} := by
          cases k with
          | zero => simpa [topWeight_zero] using continuousOn_const
          | succ k' =>
            simp only [topWeight_succ]
            exact (continuous_apply (Fin.succ 0)).continuousOn
        refine ContinuousOn.div (continuous_apply 0).continuousOn htop_cont fun m hm ↦ ?_
        cases k with
        | zero => simp [topWeight_zero]
        | succ k' =>
          rw [topWeight_succ]
          exact (hm (Fin.succ 0)).ne'
      · have ih := continuousOn_crpRaw (V := V) (k := k) T (depthDrop d)
        have hsucc : Continuous (fun m : Fin (k + 1) → ℝ ↦ fun r : Fin k ↦ m r.succ) :=
          continuous_pi fun r ↦ continuous_apply r.succ
        exact ih.comp hsucc.continuousOn fun m hm r ↦ hm r.succ
    exact hc1.mul hc2

lemma continuousOn_crpProb {V : Type*} [DecidableEq V] {k : ℕ} (S : Finset V)
    (d : V → V → Fin (k + 1)) :
    ContinuousOn (fun m : Fin k → ℝ ↦ crpProb k m S d)
      {m : Fin k → ℝ | ∀ r : Fin k, 0 < m r} := by
  dsimp only [crpProb]
  split_ifs
  · exact (continuousOn_crpRaw S d).div_const _
  · exact continuousOn_const

end CRPDefinition

/-! ### One-step CRP insertion identity for Ghirlanda–Guerra induction -/

section CRPInsertion

private lemma level0Class_insert_mem {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {v₀ : V} {d : V → V → Fin (k + 2)}
    (hd' : IsUltrametricOn (insert v₀ S) d) :
    level0Class (insert v₀ S) d v₀ = insert v₀ (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) := by
  ext w
  simp only [level0Class, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hwS, hvw⟩
    · exact Or.inl rfl
    · right
      refine ⟨hwS, ?_⟩
      rwa [hd'.1 w (Finset.mem_insert_of_mem hwS) v₀ (Finset.mem_insert_self v₀ S)]
  · rintro (hweq | ⟨hwS, hwv⟩)
    · rw [hweq]
      refine ⟨Or.inl rfl, ?_⟩
      have hdiag := hd'.2.1 v₀ (Finset.mem_insert_self v₀ S)
      rw [hdiag, Fin.val_last]
      omega
    · refine ⟨Or.inr hwS, ?_⟩
      rwa [hd'.1 v₀ (Finset.mem_insert_self v₀ S) w (Finset.mem_insert_of_mem hwS)]

private lemma level0Class_insert_of_not_mem {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {v₀ u : V} {d : V → V → Fin (k + 2)} (h0 : ¬ 1 ≤ (d u v₀ : ℕ)) :
    level0Class (insert v₀ S) d u = level0Class S d u := by
  ext w
  simp only [level0Class, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hwS, huw⟩
    · exact absurd huw h0
    · exact ⟨hwS, huw⟩
  · rintro ⟨hwS, huw⟩
    exact ⟨Or.inr hwS, huw⟩

private lemma level0Class_insert_of_mem {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {v₀ u : V} (hu : u ∈ S) {d : V → V → Fin (k + 2)}
    (hd' : IsUltrametricOn (insert v₀ S) d) (h1 : 1 ≤ (d u v₀ : ℕ)) :
    level0Class (insert v₀ S) d u =
      insert v₀ (S.filter fun w ↦ 1 ≤ (d w v₀ : ℕ)) := by
  have hu_ins : u ∈ insert v₀ S := Finset.mem_insert_of_mem hu
  have hv_ins : v₀ ∈ insert v₀ S := Finset.mem_insert_self v₀ S
  rw [← level0Class_insert_mem hd']
  exact (level0Class_eq_iff hd' hu_ins hv_ins).mpr h1

private lemma filter_eq_level0Class_of_mem {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {v₀ u₀ : V} (hu₀ : u₀ ∈ S) {d : V → V → Fin (k + 2)}
    (hd' : IsUltrametricOn (insert v₀ S) d) (h1 : 1 ≤ (d u₀ v₀ : ℕ)) :
    (S.filter fun w ↦ 1 ≤ (d w v₀ : ℕ)) = level0Class S d u₀ := by
  have hu₀_ins : u₀ ∈ insert v₀ S := Finset.mem_insert_of_mem hu₀
  have hv_ins : v₀ ∈ insert v₀ S := Finset.mem_insert_self v₀ S
  have hd : IsUltrametricOn S d := isUltrametricOn_mono (Finset.subset_insert _ _) hd'
  ext w
  simp only [level0Class, Finset.mem_filter]
  refine and_congr_right fun hw ↦ ⟨fun hwv ↦ ?_, fun huw ↦ ?_⟩
  · have hw_ins : w ∈ insert v₀ S := Finset.mem_insert_of_mem hw
    have hvu : 1 ≤ (d v₀ u₀ : ℕ) := by rwa [hd'.1 v₀ hv_ins u₀ hu₀_ins]
    have hmin : 1 ≤ (min (d u₀ v₀) (d v₀ w) : ℕ) := by
      have hwv' : 1 ≤ (d v₀ w : ℕ) := by rwa [hd'.1 v₀ hv_ins w hw_ins]
      rw [min_def]; split_ifs <;> assumption
    exact hmin.trans (hd'.2.2 u₀ hu₀_ins v₀ hv_ins w hw_ins)
  · have hw_ins : w ∈ insert v₀ S := Finset.mem_insert_of_mem hw
    have hwu : 1 ≤ (d w u₀ : ℕ) := by rwa [hd.1 w hw u₀ hu₀]
    have hmin : 1 ≤ (min (d w u₀) (d u₀ v₀) : ℕ) := by
      rw [min_def]; split_ifs <;> assumption
    exact hmin.trans (hd'.2.2 w hw_ins u₀ hu₀_ins v₀ hv_ins)

private lemma level0Blocks_insert_empty {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {v₀ : V} (hv₀ : v₀ ∉ S) {d : V → V → Fin (k + 2)}
    (hd' : IsUltrametricOn (insert v₀ S) d)
    (hempty : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)) = ∅) :
    level0Blocks (insert v₀ S) d = insert {v₀} (level0Blocks S d) ∧
      {v₀} ∉ level0Blocks S d := by
  have hnot (u : V) (hu : u ∈ S) : ¬ 1 ≤ (d u v₀ : ℕ) := by
    intro h
    have hmem : u ∈ S.filter fun w ↦ 1 ≤ (d w v₀ : ℕ) := Finset.mem_filter.mpr ⟨hu, h⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty u hmem
  have heq : level0Blocks (insert v₀ S) d = insert {v₀} (level0Blocks S d) := by
    ext T
    simp only [level0Blocks, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨u, rfl | hu, rfl⟩
      · left; rw [level0Class_insert_mem hd', hempty]; rfl
      · right; exact ⟨u, hu, (level0Class_insert_of_not_mem (hnot u hu)).symm⟩
    · rintro (rfl | ⟨u, hu, rfl⟩)
      · exact ⟨v₀, Or.inl rfl, by rw [level0Class_insert_mem hd', hempty]; rfl⟩
      · exact ⟨u, Or.inr hu, level0Class_insert_of_not_mem (hnot u hu)⟩
  have hnotin : {v₀} ∉ level0Blocks S d := by
    intro hmem
    have hsub := mem_level0Blocks_subset hmem
    exact hv₀ (hsub (Finset.mem_singleton_self v₀))
  exact ⟨heq, hnotin⟩

private lemma level0Blocks_insert_nonempty {k : ℕ} {V : Type*} [DecidableEq V] {S : Finset V}
    {v₀ : V} (hv₀ : v₀ ∉ S) {d : V → V → Fin (k + 2)}
    (hd' : IsUltrametricOn (insert v₀ S) d)
    (hne : (S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)).Nonempty) :
    let T₀ := S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)
    T₀ ∈ level0Blocks S d ∧
      level0Blocks (insert v₀ S) d = insert (insert v₀ T₀) ((level0Blocks S d).erase T₀) ∧
      insert v₀ T₀ ∉ (level0Blocks S d).erase T₀ := by
  set T₀ := S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀_mem := Finset.mem_filter.mp hu₀
  have hT₀_eq : T₀ = level0Class S d u₀ :=
    filter_eq_level0Class_of_mem hu₀_mem.1 hd' hu₀_mem.2
  have hT₀_in : T₀ ∈ level0Blocks S d := by
    rw [hT₀_eq]; exact Finset.mem_image_of_mem _ hu₀_mem.1
  have hnotin : insert v₀ T₀ ∉ (level0Blocks S d).erase T₀ := by
    intro hmem
    have hsub := mem_level0Blocks_subset (Finset.mem_of_mem_erase hmem)
    exact hv₀ (hsub (Finset.mem_insert_self v₀ T₀))
  have hd : IsUltrametricOn S d := isUltrametricOn_mono (Finset.subset_insert _ _) hd'
  have heq : level0Blocks (insert v₀ S) d =
      insert (insert v₀ T₀) ((level0Blocks S d).erase T₀) := by
    ext T
    simp only [Finset.mem_insert, Finset.mem_erase]
    constructor
    · intro hT
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hT
      rcases Finset.mem_insert.mp hw with hweq | hwS
      · left; rw [hweq]; exact level0Class_insert_mem hd'
      · by_cases hwT : 1 ≤ (d w v₀ : ℕ)
        · left; exact level0Class_insert_of_mem hwS hd' hwT
        · right
          refine ⟨?_, ?_⟩
          · intro heq_T
            have hw_in : w ∈ level0Class (insert v₀ S) d w :=
              mem_level0Class_self hd' (Finset.mem_insert_of_mem hwS)
            rw [heq_T] at hw_in
            exact hwT (Finset.mem_filter.mp hw_in).2
          · rw [level0Class_insert_of_not_mem hwT]
            exact Finset.mem_image_of_mem _ hwS
    · rintro (rfl | ⟨hne_T, hT⟩)
      · exact Finset.mem_image.mpr ⟨v₀, Finset.mem_insert_self _ _, level0Class_insert_mem hd'⟩
      · obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hT
        have hwT : ¬ 1 ≤ (d w v₀ : ℕ) := by
          intro h
          have hw_in : w ∈ T₀ := Finset.mem_filter.mpr ⟨hwS, h⟩
          rw [hT₀_eq] at hw_in
          have hwu : 1 ≤ (d w u₀ : ℕ) := by
            rw [hd.1 w hwS u₀ hu₀_mem.1]
            exact (Finset.mem_filter.mp hw_in).2
          exact hne_T (((level0Class_eq_iff hd hwS hu₀_mem.1).mpr hwu).trans hT₀_eq.symm)
        exact Finset.mem_image.mpr ⟨w, Finset.mem_insert_of_mem hwS,
          level0Class_insert_of_not_mem hwT⟩
  exact ⟨hT₀_in, heq, hnotin⟩

/-- Coefficient multiplying `crpRaw k m S d` when inserting `v₀ ∉ S` with depth matrix `d`. -/
def crpInsertCoeff {V : Type*} [DecidableEq V] :
    (k : ℕ) → (Fin k → ℝ) → Finset V → V → (V → V → Fin (k + 1)) → ℝ
  | 0, _, S, _, _ => (S.card : ℝ)
  | k + 1, m, S, v₀, d =>
    let T₀ := S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)
    if T₀ = ∅ then ((level0Blocks S d).card : ℝ) * m 0
    else if ∀ u ∈ T₀, depthDrop d u v₀ = 0 then
      (topBlockCount k T₀ (depthDrop d) : ℝ) * topWeight k (fun r ↦ m r.succ) - m 0
    else crpInsertCoeff k (fun r ↦ m r.succ) T₀ v₀ (depthDrop d)

lemma crpInsertCoeff_zero {V : Type*} [DecidableEq V] (m : Fin 0 → ℝ) (S : Finset V) (v₀ : V)
    (d : V → V → Fin 1) : crpInsertCoeff 0 m S v₀ d = (S.card : ℝ) := rfl

private lemma crpRaw_insert_aux {V : Type*} [DecidableEq V] :
    ∀ (k : ℕ) (m : Fin k → ℝ),
      (∀ r, 0 ≤ m r) → Monotone m →
      ∀ (S : Finset V) (v₀ : V), v₀ ∉ S → S.Nonempty →
      ∀ (d : V → V → Fin (k + 1)), IsUltrametricOn (insert v₀ S) d →
      crpRaw k m (insert v₀ S) d = crpInsertCoeff k m S v₀ d * crpRaw k m S d
  | 0, m, _, _, S, v₀, hv₀, hS, d, _ => by
    have hcard : (insert v₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hv₀
    have hpos : 1 ≤ S.card := hS.card_pos
    simp only [crpRaw, crpInsertCoeff, hcard, Nat.add_sub_cancel]
    rw [show S.card = (S.card - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
      show (S.card - 1 + 1 : ℕ) = S.card by omega]
  | k + 1, m, hm_nn, hm_mono, S, v₀, hv₀, hS, d, hd' => by
    let T₀ := S.filter fun u ↦ 1 ≤ (d u v₀ : ℕ)
    let m' : Fin k → ℝ := fun r ↦ m r.succ
    let γ : ℝ := topWeight k m'
    have hm'_nn : ∀ r : Fin k, 0 ≤ m' r := fun r ↦ hm_nn r.succ
    have hm'_mono : Monotone m' := fun _ _ h ↦ hm_mono (Fin.succ_le_succ_iff.mpr h)
    by_cases hT₀ : T₀ = ∅
    · obtain ⟨hbl_eq, hnotin⟩ := level0Blocks_insert_empty hv₀ hd' hT₀
      have hK₀ : 1 ≤ (level0Blocks S d).card := (level0Blocks_nonempty hS d).card_pos
      have hcard_bl : (level0Blocks (insert v₀ S) d).card = (level0Blocks S d).card + 1 := by
        rw [hbl_eq, Finset.card_insert_of_notMem hnotin]
      have hv₀_sing : IsUltrametricOn {v₀} (depthDrop d) := by
        have hmem : {v₀} ∈ level0Blocks (insert v₀ S) d := by
          rw [hbl_eq]; exact Finset.mem_insert_self _ _
        exact isUltrametricOn_depthDrop hd' hmem
      have htop_v₀ : topBlockCount k {v₀} (depthDrop d) = 1 :=
        topBlockCount_singleton hv₀_sing
      have hraw_v₀ : crpRaw k m' {v₀} (depthDrop d) = 1 :=
        crpRaw_singleton m' hv₀_sing
      dsimp only [crpRaw, crpInsertCoeff]
      change _ = (if T₀ = ∅ then _ else _) * _
      simp only [hT₀, ↓reduceIte, hcard_bl, Nat.add_sub_cancel]
      rw [show (level0Blocks S d).card = ((level0Blocks S d).card - 1) + 1 by omega,
        Nat.factorial_succ, Nat.cast_mul,
        show ((level0Blocks S d).card - 1 + 1 : ℕ) = (level0Blocks S d).card by omega,
        show (m 0) ^ (level0Blocks S d).card = (m 0) ^ (((level0Blocks S d).card - 1) + 1) by
          congr 1; omega,
        pow_succ', hbl_eq, Finset.prod_insert hnotin, htop_v₀, hraw_v₀]
      simp only [crpBlockFactor_one, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one, one_mul]
      ring
    · have hne : T₀.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT₀
      obtain ⟨hT₀_in, hbl_eq, hnotin⟩ := level0Blocks_insert_nonempty hv₀ hd' hne
      have hcard_bl : (level0Blocks (insert v₀ S) d).card = (level0Blocks S d).card := by
        rw [hbl_eq, Finset.card_insert_of_notMem hnotin, Finset.card_erase_of_mem hT₀_in]
        have hpos := (level0Blocks_nonempty hS d).card_pos
        omega
      have hprod_ins :
          (∏ T ∈ level0Blocks (insert v₀ S) d,
            (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
              (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
              crpRaw k m' T (depthDrop d)) =
          ((crpBlockFactor (m 0 / γ) (topBlockCount k (insert v₀ T₀) (depthDrop d)) /
              (((topBlockCount k (insert v₀ T₀) (depthDrop d) - 1).factorial : ℝ))) *
              crpRaw k m' (insert v₀ T₀) (depthDrop d)) *
            ∏ T ∈ (level0Blocks S d).erase T₀,
              (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
                crpRaw k m' T (depthDrop d) := by
        rw [hbl_eq, Finset.prod_insert hnotin]
      have hprod_orig :
          (∏ T ∈ level0Blocks S d,
            (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
              (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
              crpRaw k m' T (depthDrop d)) =
          ((crpBlockFactor (m 0 / γ) (topBlockCount k T₀ (depthDrop d)) /
              (((topBlockCount k T₀ (depthDrop d) - 1).factorial : ℝ))) *
              crpRaw k m' T₀ (depthDrop d)) *
            ∏ T ∈ (level0Blocks S d).erase T₀,
              (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
                crpRaw k m' T (depthDrop d) :=
        (Finset.mul_prod_erase (level0Blocks S d) _ hT₀_in).symm
      have hv₀_not_T₀ : v₀ ∉ T₀ := fun h ↦ hv₀ (Finset.mem_filter.mp h).1
      have hT₀_ins_ultra : IsUltrametricOn (insert v₀ T₀) (depthDrop d) := by
        have hmem : insert v₀ T₀ ∈ level0Blocks (insert v₀ S) d := by
          rw [hbl_eq]; exact Finset.mem_insert_self _ _
        exact isUltrametricOn_depthDrop hd' hmem
      have hih := crpRaw_insert_aux k m' hm'_nn hm'_mono T₀ v₀ hv₀_not_T₀ hne (depthDrop d)
        hT₀_ins_ultra
      have hM_pos : 1 ≤ topBlockCount k T₀ (depthDrop d) := topBlockCount_pos hne (depthDrop d)
      by_cases hall : ∀ u ∈ T₀, depthDrop d u v₀ = 0
      · have hM_succ : topBlockCount k (insert v₀ T₀) (depthDrop d) =
            topBlockCount k T₀ (depthDrop d) + 1 := by
          cases k with
          | zero =>
            simp only [topBlockCount, Finset.card_insert_of_notMem hv₀_not_T₀]
          | succ k' =>
            have hempty' : (T₀.filter fun u ↦ 1 ≤ (depthDrop d u v₀ : ℕ)) = ∅ := by
              ext u
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hu h1
              have hz := hall u hu
              rw [hz, Fin.val_zero] at h1
              omega
            obtain ⟨hbl', hnotin'⟩ :=
              level0Blocks_insert_empty hv₀_not_T₀ hT₀_ins_ultra hempty'
            simp only [topBlockCount, hbl', Finset.card_insert_of_notMem hnotin']
        have hcoeff_sub : crpInsertCoeff k m' T₀ v₀ (depthDrop d) =
            (topBlockCount k T₀ (depthDrop d) : ℝ) * γ := by
          cases k with
          | zero => simp [crpInsertCoeff, γ, topBlockCount]
          | succ k' =>
            have hempty' : (T₀.filter fun u ↦ 1 ≤ (depthDrop d u v₀ : ℕ)) = ∅ := by
              ext u
              simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hu h1
              have hz := hall u hu
              rw [hz, Fin.val_zero] at h1
              omega
            dsimp only [crpInsertCoeff]
            simp only [hempty', ↓reduceIte]
            rfl
        have hblock_ratio :
            (crpBlockFactor (m 0 / γ) (topBlockCount k (insert v₀ T₀) (depthDrop d)) /
                (((topBlockCount k (insert v₀ T₀) (depthDrop d) - 1).factorial : ℝ))) *
                crpRaw k m' (insert v₀ T₀) (depthDrop d) =
              ((topBlockCount k T₀ (depthDrop d) : ℝ) * γ - m 0) *
                ((crpBlockFactor (m 0 / γ) (topBlockCount k T₀ (depthDrop d)) /
                  (((topBlockCount k T₀ (depthDrop d) - 1).factorial : ℝ))) *
                  crpRaw k m' T₀ (depthDrop d)) := by
          rw [hM_succ, hih, hcoeff_sub, crpBlockFactor_succ hM_pos, Nat.add_sub_cancel,
            show topBlockCount k T₀ (depthDrop d) =
              (topBlockCount k T₀ (depthDrop d) - 1) + 1 by omega,
            Nat.factorial_succ, Nat.cast_mul,
            show (topBlockCount k T₀ (depthDrop d) - 1 + 1 : ℕ) =
              topBlockCount k T₀ (depthDrop d) by omega]
          have hM_ne : (topBlockCount k T₀ (depthDrop d) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (by omega)
          by_cases hγ : γ = 0
          · have hm0_le : m 0 ≤ γ := by
              cases k with
              | zero => simp [γ] at hγ
              | succ k' => exact hm_mono (Fin.zero_le _)
            have hm0_zero : m 0 = 0 := le_antisymm (hγ ▸ hm0_le) (hm_nn 0)
            simp [hγ, hm0_zero]
          · field_simp [hM_ne, hγ]
        have hcoeff_hall : crpInsertCoeff (k + 1) m S v₀ d =
            (topBlockCount k T₀ (depthDrop d) : ℝ) * γ - m 0 := by
          rw [crpInsertCoeff]
          change (if T₀ = ∅ then ((level0Blocks S d).card : ℝ) * m 0
            else if ∀ u ∈ T₀, depthDrop d u v₀ = 0 then
              (topBlockCount k T₀ (depthDrop d) : ℝ) * γ - m 0
            else crpInsertCoeff k m' T₀ v₀ (depthDrop d)) = _
          split_ifs
          rfl
        rw [hcoeff_hall]
        conv_lhs => rw [crpRaw]
        conv_rhs => rw [crpRaw]
        simp only [hcard_bl]
        change (((level0Blocks S d).card - 1).factorial : ℝ) *
            (m 0) ^ ((level0Blocks S d).card - 1) *
            (∏ T ∈ level0Blocks (insert v₀ S) d,
              (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
                crpRaw k m' T (depthDrop d)) =
          ((topBlockCount k T₀ (depthDrop d) : ℝ) * γ - m 0) *
            ((((level0Blocks S d).card - 1).factorial : ℝ) *
              (m 0) ^ ((level0Blocks S d).card - 1) *
              ∏ T ∈ level0Blocks S d,
                (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
                  (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
                  crpRaw k m' T (depthDrop d))
        rw [hprod_ins, hprod_orig, hblock_ratio]
        ring
      · have hne_sub : (T₀.filter fun u ↦ 1 ≤ (depthDrop d u v₀ : ℕ)).Nonempty := by
          push Not at hall
          obtain ⟨u, hu, hne0⟩ := hall
          refine ⟨u, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
          have hv : (depthDrop d u v₀ : ℕ) ≠ 0 := fun h ↦ hne0 (Fin.ext h)
          omega
        have hM_eq : topBlockCount k (insert v₀ T₀) (depthDrop d) =
            topBlockCount k T₀ (depthDrop d) := by
          cases k with
          | zero => exact absurd (fun u _ ↦ Fin.eq_zero _) hall
          | succ k' =>
            obtain ⟨hsub_in, hsub_eq, hsub_notin⟩ :=
              level0Blocks_insert_nonempty hv₀_not_T₀ hT₀_ins_ultra hne_sub
            simp only [topBlockCount]
            rw [hsub_eq, Finset.card_insert_of_notMem hsub_notin, Finset.card_erase_of_mem hsub_in]
            have hpos := (level0Blocks_nonempty hne (depthDrop d)).card_pos
            omega
        have hcoeff_neg : crpInsertCoeff (k + 1) m S v₀ d =
            crpInsertCoeff k m' T₀ v₀ (depthDrop d) := by
          rw [crpInsertCoeff]
          change (if T₀ = ∅ then ((level0Blocks S d).card : ℝ) * m 0
            else if ∀ u ∈ T₀, depthDrop d u v₀ = 0 then
              (topBlockCount k T₀ (depthDrop d) : ℝ) * γ - m 0
            else crpInsertCoeff k m' T₀ v₀ (depthDrop d)) = _
          split_ifs
          rfl
        rw [hcoeff_neg]
        conv_lhs => rw [crpRaw]
        conv_rhs => rw [crpRaw]
        simp only [hcard_bl]
        change (((level0Blocks S d).card - 1).factorial : ℝ) *
            (m 0) ^ ((level0Blocks S d).card - 1) *
            (∏ T ∈ level0Blocks (insert v₀ S) d,
              (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
                (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
                crpRaw k m' T (depthDrop d)) =
          crpInsertCoeff k m' T₀ v₀ (depthDrop d) *
            ((((level0Blocks S d).card - 1).factorial : ℝ) *
              (m 0) ^ ((level0Blocks S d).card - 1) *
              ∏ T ∈ level0Blocks S d,
                (crpBlockFactor (m 0 / γ) (topBlockCount k T (depthDrop d)) /
                  (((topBlockCount k T (depthDrop d) - 1).factorial : ℝ))) *
                  crpRaw k m' T (depthDrop d))
        rw [hprod_ins, hprod_orig, hM_eq, hih]
        ring

/-- Unnormalized one-step CRP insertion identity for ultrametric `d` on `insert v₀ S`. -/
theorem crpRaw_insert {V : Type*} [DecidableEq V] {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) {S : Finset V} {v₀ : V}
    (hv₀ : v₀ ∉ S) (hS : S.Nonempty) {d : V → V → Fin (k + 1)}
    (hd' : IsUltrametricOn (insert v₀ S) d) :
    crpRaw k m (insert v₀ S) d = crpInsertCoeff k m S v₀ d * crpRaw k m S d :=
  crpRaw_insert_aux k m (fun r ↦ (hm r).1) hm_mono S v₀ hv₀ hS d hd'

/-- Normalized one-step CRP insertion probability ratio matching Ghirlanda–Guerra. -/
theorem crpProb_insert {V : Type*} [DecidableEq V] {k : ℕ} {m : Fin k → ℝ}
    (hm : ∀ r, 0 ≤ m r ∧ m r ≤ 1) (hm_mono : Monotone m) {S : Finset V} {v₀ : V}
    (hv₀ : v₀ ∉ S) (hS : S.Nonempty) {d : V → V → Fin (k + 1)}
    (hd' : IsUltrametricOn (insert v₀ S) d) :
    crpProb k m (insert v₀ S) d =
      (crpInsertCoeff k m S v₀ d / (S.card : ℝ)) * crpProb k m S d := by
  have hd : IsUltrametricOn S d := isUltrametricOn_mono (Finset.subset_insert _ _) hd'
  have hcard : (insert v₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hv₀
  have hpos : 1 ≤ S.card := hS.card_pos
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_ne : (((S.card - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [crpProb, hd', hd, ↓reduceIte, hcard, Nat.add_sub_cancel]
  rw [crpRaw_insert hm hm_mono hv₀ hS hd',
    show S.card = (S.card - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
    show (S.card - 1 + 1 : ℕ) = S.card by omega]
  field_simp [hS_ne, hfac_ne]

end CRPInsertion

end ProbabilityTheory
