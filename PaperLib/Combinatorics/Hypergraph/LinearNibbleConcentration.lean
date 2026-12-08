module

public import PaperLib.Combinatorics.Hypergraph.LinearNibbleSpace
public import PaperLib.Probability.Concentration.FiniteDoobFreedman
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration Tail Bounds for the Linear Hypergraph Nibble

This module establishes Doob--Freedman and Bernstein concentration inequalities for a single
randomized nibble step on a finite linear `k`-uniform hypergraph `H : UniformHypergraph k V`,
building on the probability space and local support machinery of
`PaperLib.Combinatorics.Hypergraph.LinearNibbleSpace`.

## Main declarations

- `TauCeti.UniformHypergraph.nibbleIncidentAfter_tail_bound`: Freedman concentration for the
  surviving incident degree `#(nibbleIncidentAfter H v f)`.
- `TauCeti.UniformHypergraph.card_nibbleSurvivingVertices_tail_bound`: two-sided concentration for
  `#(nibbleSurvivingVertices H f)` around `(1 - nibbleMStar k D_t ε_t δ) * |V|`.
- `TauCeti.UniformHypergraph.card_thinned_coins_tail_bound`: upper-tail bound for vertex-thinning
  coin failures `f (Sum.inr v) = false`.

## Formalization notes

None.
-/

public section

open Finset Metric.NaorNeiman ProbabilityTheory Combinatorics.LinearNibble
open PaperLib.Combinatorics.Hypergraph PaperLib.Metric.NaorNeiman

namespace TauCeti.UniformHypergraph

/-! ### 1. Concentration Tail Bounds via Doob–Freedman -/

section ConcentrationTailBounds

variable {k : ℕ} {V : Type*} [DecidableEq V]

private lemma sum_fin_equiv_sum_type {α β : Type*} [Fintype α] [Fintype β] {m : ℕ}
    (e : (α ⊕ β) ≃ Fin m) (f : Fin m → ℝ) :
    ∑ i : Fin m, f i = (∑ a : α, f (e (Sum.inl a))) + ∑ b : β, f (e (Sum.inr b)) := by
  rw [← Fintype.sum_equiv e (fun x ↦ f (e x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]

private lemma sum_fin_equiv_inl {α β : Type*} [Fintype α] [Finite β] {m : ℕ}
    (e : (α ⊕ β) ≃ Fin m) (f : Fin m → ℝ) (h : ∀ b : β, f (e (Sum.inr b)) = 0) :
    ∑ i : Fin m, f i = ∑ a : α, f (e (Sum.inl a)) := by
  let : Fintype β := Fintype.ofFinite β
  rw [sum_fin_equiv_sum_type e,
    show (∑ b : β, f (e (Sum.inr b))) = 0 from Finset.sum_eq_zero fun b _ ↦ h b, add_zero]

private lemma sum_ite_mem_const {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) (c : ℝ) :
    ∑ x : α, (if x ∈ S then c else 0) = (#S : ℝ) * c := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]

private lemma sum_union_le_add_of_nonneg {α : Type*} [DecidableEq α] (A B : Finset α)
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ A ∪ B, f x ≤ (∑ x ∈ A, f x) + ∑ x ∈ B, f x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ ↦ hf x
  linarith

private lemma abs_cast_card_sub_le {α : Type*} [DecidableEq α] (A B : Finset α) :
    |(#A : ℝ) - (#B : ℝ)| ≤ (#(A \ B) : ℝ) + (#(B \ A) : ℝ) := by
  have hA : (#A : ℝ) = (#(A ∩ B) : ℝ) + (#(A \ B) : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff A B).symm
  have hB : (#B : ℝ) = (#(B ∩ A) : ℝ) + (#(B \ A) : ℝ) := by
    exact_mod_cast (Finset.card_inter_add_card_sdiff B A).symm
  rw [hA, hB, Finset.inter_comm B A, add_sub_add_left_eq_sub]
  exact (abs_sub _ _).trans_eq
    (by rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)])

private lemma nibble_tail_params {k : ℕ} {D_t ε_t δ L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t)
    (_hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ)
    (hkδ : (k : ℝ) * δ ≤ 1 / 16) :
    100 * (k : ℝ) ^ 2 ≤ D_t ∧ 1 ≤ L ∧ L ≤ Real.sqrt D_t ∧ 0 < D_t ∧ 0 < Real.sqrt D_t ∧
      0 ≤ δ / D_t ∧ δ / D_t ≤ 1 ∧ ε_t ≤ 1 / 48 ∧ (k : ℝ) * δ ≤ 1 / 16 := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL1 : 1 ≤ L := by nlinarith
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith))
  have hL2_le_Dt : L ^ 2 ≤ D_t := (le_mul_of_one_le_left (sq_nonneg L) hpow).trans hDt_lo
  have hDt : 100 * (k : ℝ) ^ 2 ≤ D_t := (by nlinarith : 100 * (k : ℝ) ^ 2 ≤ L ^ 2).trans hL2_le_Dt
  have hDt_pos : 0 < D_t := by nlinarith
  exact ⟨hDt, hL1, Real.le_sqrt_of_sq_le hL2_le_Dt, hDt_pos, Real.sqrt_pos.mpr hDt_pos,
    div_nonneg hδ0.le hDt_pos.le, (div_le_one hDt_pos).mpr (by nlinarith),
    hε1.trans (one_div_le_one_div_of_le (by positivity) (by linarith)), hkδ⟩

private lemma isolatedMatching_update_true_sdiff_false (H : UniformHypergraph k V)
    (ω : ↥H.edges → Bool) (e₀ : ↥H.edges) :
    isolatedMatching H (Function.update ω e₀ true) \
      isolatedMatching H (Function.update ω e₀ false) ⊆ {e₀.1} := by
  intro e he; rcases Finset.mem_sdiff.mp he with ⟨hT, hF⟩
  rcases mem_isolatedMatching_iff.mp hT with ⟨he_edges, htrue, hisol⟩
  rw [Finset.mem_singleton]; by_contra hne
  have hne_sub : (⟨e, he_edges⟩ : ↥H.edges) ≠ e₀ := fun h ↦ hne (congrArg Subtype.val h)
  refine hF (mem_isolatedMatching_iff.mpr ⟨he_edges, ?_, fun f hf hnd ↦ ?_⟩)
  · simpa [Function.update, hne_sub] using htrue
  · exact if hfe : f = e₀ then by subst hfe; simp
      else by simpa [Function.update, hfe] using hisol f hf hnd

private lemma isolatedMatching_update_false_sdiff_true_spec (H : UniformHypergraph k V)
    (ω : ↥H.edges → Bool) (e₀ : ↥H.edges) {e : Finset V}
    (he : e ∈ isolatedMatching H (Function.update ω e₀ false) \
      isolatedMatching H (Function.update ω e₀ true)) :
    ∃ he_edges : e ∈ H.edges,
      (⟨e, he_edges⟩ : ↥H.edges) ∈ edgeConflictFinset H e₀ ∧ ω ⟨e, he_edges⟩ = true := by
  rcases Finset.mem_sdiff.mp he with ⟨hF, hT⟩
  rcases mem_isolatedMatching_iff.mp hF with ⟨he_edges, htrue, hisol⟩
  have hne_sub : (⟨e, he_edges⟩ : ↥H.edges) ≠ e₀ := by intro heq; subst heq; simp at htrue
  have hω_true : ω ⟨e, he_edges⟩ = true := by simpa [Function.update, hne_sub] using htrue
  refine ⟨he_edges, mem_edgeConflictFinset_iff.mpr ⟨hne_sub, ?_⟩, hω_true⟩
  by_contra hdisj
  refine hT (mem_isolatedMatching_iff.mpr ⟨he_edges, hω_true ▸ by simp [Function.update, hne_sub],
    fun f hf hnd ↦ ?_⟩)
  have hfe : f ≠ e₀ := fun heq ↦ hnd (heq ▸ Disjoint.symm hdisj)
  simpa [Function.update, hfe] using hisol f hf hnd

private lemma card_isolatedMatching_update_false_sdiff_true_le (H : UniformHypergraph k V)
    (ω : ↥H.edges → Bool) (e₀ : ↥H.edges) :
    #(isolatedMatching H (Function.update ω e₀ false) \
      isolatedMatching H (Function.update ω e₀ true)) ≤ k := by
  let S := isolatedMatching H (Function.update ω e₀ false) \
    isolatedMatching H (Function.update ω e₀ true)
  let fiber : V → Finset (Finset V) := fun u ↦ S.filter (u ∈ ·)
  have hsub : S ⊆ e₀.1.biUnion fiber := fun e he ↦ by
    obtain ⟨_, hc, _⟩ := isolatedMatching_update_false_sdiff_true_spec H ω e₀ he
    obtain ⟨u, hue₀, hue⟩ := Finset.not_disjoint_iff.mp (mem_edgeConflictFinset_iff.mp hc).2
    exact Finset.mem_biUnion.mpr ⟨u, hue₀, Finset.mem_filter.mpr ⟨he, hue⟩⟩
  have hfib : ∀ u ∈ e₀.1, #(fiber u) ≤ 1 := fun u _ ↦ Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
    by_contra hne
    exact Finset.disjoint_left.mp (isolatedMatching_pairwiseDisjoint H (Function.update ω e₀ false)
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₁).1).1
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h₂).1).1 hne)
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hfib).trans_eq (by simp [H.edge_card e₀.1 e₀.2])))

private lemma card_incEdges_filter_not_disjoint_le (H : UniformHypergraph k V) (hlin : H.IsLinear)
    (v : V) (A : Finset V) : #((H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) A) ≤ #A := by
  let fiber : V → Finset (Finset V) := fun u ↦ (H.incEdges v).filter fun e ↦ u ∈ e.erase v
  have hsub : ((H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) A) ⊆ A.biUnion fiber :=
    fun e he ↦ by
      obtain ⟨he_inc, hnd⟩ := Finset.mem_filter.mp he
      obtain ⟨u, hu_er, hu_A⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨u, hu_A, Finset.mem_filter.mpr ⟨he_inc, hu_er⟩⟩
  have hfib : ∀ u ∈ A, #(fiber u) ≤ 1 := fun u _ ↦ Finset.card_le_one.mpr fun e₁ h₁ e₂ h₂ ↦ by
    rcases Finset.mem_filter.mp h₁ with ⟨h₁_inc, hu₁⟩
    rcases Finset.mem_filter.mp h₂ with ⟨h₂_inc, hu₂⟩
    rcases mem_incEdges_iff.mp h₁_inc with ⟨he₁, hv₁⟩
    rcases mem_incEdges_iff.mp h₂_inc with ⟨he₂, hv₂⟩
    have h2 : 2 ≤ #(e₁ ∩ e₂) :=
      (Finset.card_pair (Finset.mem_erase.mp hu₁).1).symm ▸ Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨Finset.erase_subset v e₁ hu₁, Finset.erase_subset v e₂ hu₂⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
    by_contra hne; have h1 := hlin.card_inter_le_one he₁ he₂ hne; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hfib).trans_eq (by simp)))

private lemma card_biUnion_filter_incEdges_le {ι : Type*}
    (H : UniformHypergraph k V) (hlin : H.IsLinear) (v : V) (S : Finset ι) (g : ι → Finset V)
    (hg : ∀ i ∈ S, #(g i) = k) :
    #(S.biUnion fun i ↦ (H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) (g i)) ≤ #S * k :=
  Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun i hi ↦
    (card_incEdges_filter_not_disjoint_le H hlin v (g i)).trans_eq (hg i hi)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))

private lemma update_comp_inl {α β : Type*} [DecidableEq α] {m : ℕ}
    (e_fin : (α ⊕ β) ≃ Fin m) (ω : Fin m → Bool) (a₀ : α) (b : Bool) :
    (fun a : α ↦ Function.update ω (e_fin (Sum.inl a₀)) b (e_fin (Sum.inl a))) =
      Function.update (fun a : α ↦ ω (e_fin (Sum.inl a))) a₀ b := by
  funext a; by_cases ha : a = a₀
  · subst ha; simp
  · rw [Function.update_of_ne (fun h ↦ ha (Sum.inl.inj (e_fin.injective h))),
      Function.update_of_ne ha]

private lemma nibbleOneNbrVerts_card_real_le (H : UniformHypergraph k V) {D_t : ℝ}
    (hdeg_real : ∀ z : V, (H.degree z : ℝ) ≤ 2 * D_t) (v : V) :
    (#(nibbleOneNbrVerts H v) : ℝ) ≤ 2 * (k : ℝ) * D_t := by
  have hD0 : 0 ≤ 2 * D_t := le_trans (Nat.cast_nonneg _) (hdeg_real v)
  calc (#(nibbleOneNbrVerts H v) : ℝ)
      ≤ (k : ℝ) * (Nat.floor (2 * D_t) : ℝ) := by
        exact_mod_cast card_nibbleOneNbrVerts_le H (fun z ↦ Nat.le_floor (hdeg_real z)) v
    _ ≤ (k : ℝ) * (2 * D_t) := mul_le_mul_of_nonneg_left (Nat.floor_le hD0) (Nat.cast_nonneg _)
    _ = 2 * (k : ℝ) * D_t := by ring

private lemma nibbleDirectEdges_card_real_le (H : UniformHypergraph k V) {D_t : ℝ}
    (hdeg_real : ∀ z : V, (H.degree z : ℝ) ≤ 2 * D_t) (v : V) :
    (#(nibbleDirectEdges H v) : ℝ) ≤ 4 * (k : ℝ) * D_t ^ 2 := by
  have hD0 : 0 ≤ 2 * D_t := le_trans (Nat.cast_nonneg _) (hdeg_real v)
  calc (#(nibbleDirectEdges H v) : ℝ)
      ≤ (k : ℝ) * (Nat.floor (2 * D_t) : ℝ) ^ 2 := by
        exact_mod_cast card_nibbleDirectEdges_le H (fun z ↦ Nat.le_floor (hdeg_real z)) v
    _ ≤ (k : ℝ) * (2 * D_t) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hD0) 2) (Nat.cast_nonneg _)
    _ = 4 * (k : ℝ) * D_t ^ 2 := by ring

private lemma nibbleDirectEdges_card_mul_p_le (H : UniformHypergraph k V) {D_t δ : ℝ}
    (hDt_pos : 0 < D_t) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hdeg_real : ∀ z : V, (H.degree z : ℝ) ≤ 2 * D_t) (v : V) :
    (#(nibbleDirectEdges H v) : ℝ) * (δ / D_t) ≤ (1 / 4 : ℝ) * D_t := by
  calc _ ≤ (4 * (k : ℝ) * D_t ^ 2) * (δ / D_t) :=
        mul_le_mul_of_nonneg_right (nibbleDirectEdges_card_real_le H hdeg_real v)
          (div_nonneg hδ0.le hDt_pos.le)
    _ = 4 * ((k : ℝ) * δ) * D_t := by field_simp
    _ ≤ (1 / 4 : ℝ) * D_t := by nlinarith

private lemma nibbleDirectEdges_sum_tail_le [Finite V] (H : UniformHypergraph k V) (hk3 : 3 ≤ k)
    {D_t δ L : ℝ} (hL : 100 * (k : ℝ) ^ 2 ≤ L)
    (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t) (hδ0 : 0 < δ)
    (hkδ : (k : ℝ) * δ ≤ 1 / 16) (hdeg_real : ∀ z : V, (H.degree z : ℝ) ≤ 2 * D_t)
    (v : V) {m : ℕ} (e_fin : (↥H.edges ⊕ V) ≃ Fin m) {q : Fin m → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hq_inl : ∀ e : ↥H.edges, q (e_fin (Sum.inl e)) = δ / D_t) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool ↦
        D_t ≤ ∑ g_e ∈ nibbleDirectEdges H v, if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0),
        configWeight (fun i ↦ boolProbWeight (q i)) ω) ≤ Real.exp (- L ^ 2) := by
  let _inst : Fintype V := Fintype.ofFinite V
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL0 : 0 < L := by nlinarith
  have hk12 : (1 : ℝ) ≤ (k : ℝ) ^ 12 := one_le_pow₀ (by linarith)
  have hL2_Dt : L ^ 2 ≤ (3 / 16 : ℝ) * D_t := by nlinarith [sq_nonneg L]
  have hDt_pos : 0 < D_t := by nlinarith [sq_pos_of_pos hL0]
  let a_dir : Fin m → ℝ := fun i ↦ match e_fin.symm i with
    | Sum.inl g => if g ∈ nibbleDirectEdges H v then 1 else 0
    | Sum.inr _ => 0
  have ha_dir0 : ∀ i, 0 ≤ a_dir i := fun i ↦ by
    cases h : e_fin.symm i with
    | inl g => simp only [a_dir, h]; split_ifs <;> positivity
    | inr _ => simp [a_dir, h]
  have ha_dir1 : ∀ i, a_dir i ≤ 1 := fun i ↦ by
    cases h : e_fin.symm i with
    | inl g => simp only [a_dir, h]; split_ifs <;> norm_num
    | inr _ => simp [a_dir, h]
  have hS_eq : ∀ ω : Fin m → Bool,
      (∑ g_e ∈ nibbleDirectEdges H v, if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) =
      ∑ i : Fin m, if ω i then a_dir i else 0 := fun ω ↦ by
    rw [sum_fin_equiv_inl e_fin _ (fun z ↦ by simp [a_dir]),
      ← Finset.sum_subset (Finset.subset_univ (nibbleDirectEdges H v)) fun g _ hg ↦ by
        simp only [a_dir, Equiv.symm_apply_apply, hg, ↓reduceIte, ite_self]]
    refine Finset.sum_congr rfl fun g hg ↦ by
      simp only [a_dir, Equiv.symm_apply_apply, hg, ↓reduceIte]
  have hmean : ∑ i : Fin m, q i * a_dir i = (#(nibbleDirectEdges H v) : ℝ) * (δ / D_t) := by
    rw [sum_fin_equiv_inl e_fin _ (fun z ↦ by simp [a_dir])]
    simp_rw [show ∀ g : ↥H.edges, q (e_fin (Sum.inl g)) * a_dir (e_fin (Sum.inl g)) =
      if g ∈ nibbleDirectEdges H v then δ / D_t else 0 from fun g ↦ by
        rw [hq_inl g]; simp only [a_dir, Equiv.symm_apply_apply]; split_ifs <;> ring,
      sum_ite_mem_const]
  have hmean_le : ∑ i : Fin m, q i * a_dir i ≤ (1 / 4 : ℝ) * D_t :=
    hmean.le.trans (nibbleDirectEdges_card_mul_p_le H hDt_pos hδ0 hkδ hdeg_real v)
  have hVsum : ∑ i : Fin m, q i * (a_dir i) ^ 2 ≤ D_t / 4 :=
    (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (by nlinarith [ha_dir0 i, ha_dir1 i] : (a_dir i) ^ 2 ≤ a_dir i) (hq0 i)).trans
      (by linarith)
  let u_sum : ℝ := D_t - ∑ i : Fin m, q i * a_dir i
  have hnn : 0 ≤ ∑ i : Fin m, q i * a_dir i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hq0 i) (ha_dir0 i)
  have hu_lo : (3 / 4 : ℝ) * D_t ≤ u_sum := by dsimp [u_sum]; linarith
  have hu_hi : u_sum ≤ D_t := by dsimp [u_sum]; linarith
  have htail := bernoulliBool_sum_upper_tail hq0 hq1 ha_dir0 (b := 1) ha_dir1
    (V := D_t / 4) (u := u_sum) (by positivity) hVsum (by linarith) (by linarith)
  have hfilt_eq : Finset.univ.filter (fun ω : Fin m → Bool ↦
      D_t ≤ ∑ g_e ∈ nibbleDirectEdges H v, if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) =
      Finset.univ.filter (fun ω : Fin m → Bool ↦
        (∑ i : Fin m, q i * a_dir i) + u_sum ≤ ∑ i : Fin m, if ω i then a_dir i else 0) := by
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hS_eq ω]
    dsimp [u_sum]; constructor <;> intro h <;> linarith
  have hexp_le : - u_sum ^ 2 / (4 * (D_t / 4) + 2 * 1 * u_sum) ≤ - L ^ 2 := by
    have hden_le : 4 * (D_t / 4) + 2 * 1 * u_sum ≤ 3 * D_t := by linarith
    have hu2_lo : (9 / 16 : ℝ) * D_t ^ 2 ≤ u_sum ^ 2 := by nlinarith
    have hdiv : L ^ 2 ≤ u_sum ^ 2 / (4 * (D_t / 4) + 2 * 1 * u_sum) := by
      rw [le_div_iff₀ (by linarith)]
      calc L ^ 2 * (4 * (D_t / 4) + 2 * 1 * u_sum)
          ≤ (3 / 16 * D_t) * (3 * D_t) := mul_le_mul hL2_Dt hden_le (by linarith) (by positivity)
        _ = (9 / 16 : ℝ) * D_t ^ 2 := by ring
        _ ≤ u_sum ^ 2 := hu2_lo
    rw [neg_div]; exact neg_le_neg hdiv
  rw [hfilt_eq]; exact htail.trans (Real.exp_le_exp.mpr hexp_le)

private lemma configWeight_equiv_fin {α : Type*} [Fintype α] {m : ℕ} (e : α ≃ Fin m)
    (w : α → Bool → ℝ) (q : Fin m → ℝ) (hw : ∀ x b, w x b = boolProbWeight (q (e x)) b)
    (ω : Fin m → Bool) :
    configWeight (fun i ↦ boolProbWeight (q i)) ω = configWeight w (ω ∘ e) := by
  simp only [configWeight_apply]
  exact (Fintype.prod_equiv e (fun x ↦ boolProbWeight (q (e x)) (ω (e x)))
    (fun i ↦ boolProbWeight (q i) (ω i)) (fun _ ↦ rfl)).symm.trans
    (Finset.prod_congr rfl fun x _ ↦ (hw x (ω (e x))).symm)

private lemma sum_configWeight_eq_fin {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (e : α ≃ Fin m) (w : α → Bool → ℝ) (q : Fin m → ℝ)
    (hw : ∀ x b, w x b = boolProbWeight (q (e x)) b) (G : (α → Bool) → ℝ) :
    ∑ f : α → Bool, configWeight w f * G f =
      ∑ ω : Fin m → Bool, configWeight (fun i ↦ boolProbWeight (q i)) ω * G (ω ∘ e) :=
  (Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Bool)) _ _ fun ω ↦
    congrArg (· * G (ω ∘ e)) (configWeight_equiv_fin e w q hw ω)).symm

private lemma weightedPiProb_eq_sum_fin {α : Type*} [Fintype α] {m : ℕ}
    (e : α ≃ Fin m) (w : α → Bool → ℝ) (q : Fin m → ℝ)
    (hw : ∀ x b, w x b = boolProbWeight (q (e x)) b)
    (P : (α → Bool) → Prop) [DecidablePred (fun ω : Fin m → Bool ↦ P (ω ∘ e))] :
    weightedPiProb w P =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool ↦ P (ω ∘ e)),
        configWeight (fun i ↦ boolProbWeight (q i)) ω := by
  classical
  rw [weightedPiProb_eq_sum_mul, sum_configWeight_eq_fin e w q hw, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ ↦ by by_cases hω : P (ω ∘ e) <;> simp [hω]

private noncomputable def nibbleFinQ (H : UniformHypergraph k V) (p mStar : ℝ) {m : ℕ}
    (e_fin : (↥H.edges ⊕ V) ≃ Fin m) : Fin m → ℝ := fun i ↦
  match e_fin.symm i with | Sum.inl _ => p | Sum.inr u => thinSurviveProb H p mStar u

private lemma nibbleFinQ_bounds {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    {m : ℕ} (e_fin : (↥H.edges ⊕ V) ≃ Fin m) :
    let p := δ / D_t; let mStar := nibbleMStar k D_t ε_t δ; let q := nibbleFinQ H p mStar e_fin
    (∀ i, 0 ≤ q i) ∧ (∀ i, q i ≤ 1) ∧
      (∀ x b, nibbleWeight H p mStar x b = boolProbWeight (q (e_fin x)) b) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hDt_pos : 0 < D_t := by nlinarith
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun x b ↦ ?_⟩
  · cases h : e_fin.symm i with
    | inl _ => simp only [nibbleFinQ, h]; exact div_nonneg hδ0.le hDt_pos.le
    | inr u =>
      simp only [nibbleFinQ, h]
      exact thinSurviveProb_nonneg hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u
  · cases h : e_fin.symm i with
    | inl _ => simp only [nibbleFinQ, h]; exact (div_le_one hDt_pos).mpr (by nlinarith)
    | inr u =>
      simp only [nibbleFinQ, h]
      exact thinSurviveProb_le_one hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u
  · cases x <;> simp [nibbleFinQ, edgeBernoulliWeight_apply, boolProbWeight_apply]

private noncomputable def nibbleIncA (H : UniformHypergraph k V) (v : V) {m : ℕ}
    (e_fin : (↥H.edges ⊕ V) ≃ Fin m) (i : Fin m) : ℝ :=
  match e_fin.symm i with
  | Sum.inl e₀ => if e₀ ∈ nibbleDirectEdges H v then (k : ℝ) else 0
  | Sum.inr z => if z ∈ nibbleOneNbrVerts H v then 1 else 0

private noncomputable def nibbleIncC (H : UniformHypergraph k V) (v : V) {m : ℕ}
    (e_fin : (↥H.edges ⊕ V) ≃ Fin m) (i g : Fin m) : ℝ :=
  match e_fin.symm i, e_fin.symm g with
  | Sum.inl e₀, Sum.inl g_e =>
      if g_e ∈ nibbleDirectEdges H v ∧ g_e ∈ edgeConflictFinset H e₀ then (k : ℝ) else 0
  | _, _ => 0

section TailFinHelpers

variable [Fintype V]

private lemma nibbleIncidentAfter_sdiff_witness (H : UniformHypergraph k V) (v : V)
    {f₁ f₂ : ↥H.edges ⊕ V → Bool} {e : Finset V}
    (he : e ∈ nibbleIncidentAfter H v f₁ \ nibbleIncidentAfter H v f₂) :
    ∃ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f₁ ∧ u ∉ nibbleSurvivingVertices H f₂ := by
  rcases Finset.mem_sdiff.mp he with ⟨h1, h2⟩
  rw [mem_nibbleIncidentAfter_iff] at h1 h2
  have hnot : ¬ ∀ u ∈ e.erase v, u ∈ nibbleSurvivingVertices H f₂ := fun h ↦ h2 ⟨h1.1, h⟩
  push Not at hnot; rcases hnot with ⟨u, hu, hu2⟩
  exact ⟨u, hu, h1.2 u hu, hu2⟩

private lemma nibbleSurvivingVertices_sdiff_witness (H : UniformHypergraph k V)
    {f₁ f₂ : ↥H.edges ⊕ V → Bool} {u : V} (hco : ∀ y : V, f₁ (Sum.inr y) = f₂ (Sum.inr y))
    (hu1 : u ∈ nibbleSurvivingVertices H f₁) (hu2 : u ∉ nibbleSurvivingVertices H f₂) :
    ∃ g ∈ nibbleMatching H f₂ \ nibbleMatching H f₁, u ∈ g := by
  have hu_in : u ∈ (nibbleMatching H f₂).biUnion id := by
    by_contra hnot
    exact hu2 (mem_nibbleSurvivingVertices_iff.mpr
      ⟨hnot, hco u ▸ (mem_nibbleSurvivingVertices_iff.mp hu1).2⟩)
  rcases Finset.mem_biUnion.mp hu_in with ⟨g, hg2, hug⟩
  exact ⟨g, Finset.mem_sdiff.mpr ⟨hg2, fun hg1 ↦
    (mem_nibbleSurvivingVertices_iff.mp hu1).1 (Finset.mem_biUnion.mpr ⟨g, hg1, hug⟩)⟩, hug⟩

private lemma nibbleSurvivingVertices_update_inr (H : UniformHypergraph k V) {m : ℕ}
    (e_fin : (↥H.edges ⊕ V) ≃ Fin m) {j : Fin m} {z : V} (hsym : e_fin.symm j = Sum.inr z)
    (ω : Fin m → Bool) :
    let fT := (Function.update ω j true) ∘ e_fin
    let fF := (Function.update ω j false) ∘ e_fin
    nibbleSurvivingVertices H fF \ nibbleSurvivingVertices H fT = ∅ ∧
      nibbleSurvivingVertices H fT \ nibbleSurvivingVertices H fF ⊆ {z} := by
  intro fT fF
  have hj : j = e_fin (Sum.inr z) := (Equiv.symm_apply_eq e_fin).mp hsym
  have hm : nibbleMatching H fT = nibbleMatching H fF := by
    change isolatedMatching H (fun e ↦ fT (Sum.inl e)) =
      isolatedMatching H (fun e ↦ fF (Sum.inl e))
    congr 1; funext e₀
    have hne : e_fin (Sum.inl e₀) ≠ j := hj ▸ fun h ↦ by cases e_fin.injective h
    simp only [fT, fF, Function.comp_apply, Function.update_of_ne hne]
  have hc : ∀ y ≠ z, fT (Sum.inr y) = fF (Sum.inr y) := fun y hyz ↦ by
    have hne : e_fin (Sum.inr y) ≠ j := hj ▸ fun h ↦ hyz (Sum.inr.inj (e_fin.injective h))
    simp only [fT, fF, Function.comp_apply, Function.update_of_ne hne]
  refine ⟨Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp hu with ⟨huF, huT⟩
    by_cases huz : u = z
    · have h1 : fF (Sum.inr z) = true := (mem_nibbleSurvivingVertices_iff.mp (huz ▸ huF)).2
      have h2 : fF (Sum.inr z) = false := by simp [fF, hj]
      rw [h2] at h1; cases h1
    · exact huT (mem_nibbleSurvivingVertices_iff.mpr
        ⟨hm ▸ (mem_nibbleSurvivingVertices_iff.mp huF).1,
          hc u huz ▸ (mem_nibbleSurvivingVertices_iff.mp huF).2⟩)
  · rcases Finset.mem_sdiff.mp hu with ⟨huT, huF⟩
    rw [Finset.mem_singleton]; by_contra huz
    exact huF (mem_nibbleSurvivingVertices_iff.mpr
      ⟨hm ▸ (mem_nibbleSurvivingVertices_iff.mp huT).1,
        (hc u huz).symm ▸ (mem_nibbleSurvivingVertices_iff.mp huT).2⟩)

private lemma nibbleSurvivingVertices_update_inl (H : UniformHypergraph k V) {m : ℕ}
    (e_fin : (↥H.edges ⊕ V) ≃ Fin m) {j : Fin m} {e₀ : ↥H.edges}
    (hsym : e_fin.symm j = Sum.inl e₀) (ω : Fin m → Bool) :
    let fT := (Function.update ω j true) ∘ e_fin
    let fF := (Function.update ω j false) ∘ e_fin
    let ω₀ : ↥H.edges → Bool := fun e ↦ ω (e_fin (Sum.inl e))
    let S := isolatedMatching H (Function.update ω₀ e₀ false) \
      isolatedMatching H (Function.update ω₀ e₀ true)
    nibbleSurvivingVertices H fF \ nibbleSurvivingVertices H fT ⊆ e₀.1 ∧
      nibbleSurvivingVertices H fT \ nibbleSurvivingVertices H fF ⊆ S.biUnion id := by
  intro fT fF ω₀ S
  have hj : j = e_fin (Sum.inl e₀) := (Equiv.symm_apply_eq e_fin).mp hsym
  have hT : (fun e : ↥H.edges ↦ fT (Sum.inl e)) = Function.update ω₀ e₀ true := by
    simpa only [fT, Function.comp_apply, hj] using update_comp_inl e_fin ω e₀ true
  have hF : (fun e : ↥H.edges ↦ fF (Sum.inl e)) = Function.update ω₀ e₀ false := by
    simpa only [fF, Function.comp_apply, hj] using update_comp_inl e_fin ω e₀ false
  have hco : ∀ u : V, fT (Sum.inr u) = fF (Sum.inr u) := fun u ↦ by
    have hne : e_fin (Sum.inr u) ≠ j := hj ▸ fun h ↦ by cases e_fin.injective h
    simp only [fT, fF, Function.comp_apply, Function.update_of_ne hne]
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rcases Finset.mem_sdiff.mp hu with ⟨huF, huT⟩
    obtain ⟨g, hg, hug⟩ := nibbleSurvivingVertices_sdiff_witness H (fun y ↦ (hco y).symm) huF huT
    change g ∈ isolatedMatching H (fun e ↦ fT (Sum.inl e)) \
      isolatedMatching H (fun e ↦ fF (Sum.inl e)) at hg
    rw [hT, hF] at hg
    exact (Finset.mem_singleton.mp (isolatedMatching_update_true_sdiff_false H ω₀ e₀ hg)) ▸ hug
  · rcases Finset.mem_sdiff.mp hu with ⟨huT, huF⟩
    obtain ⟨g, hg, hug⟩ := nibbleSurvivingVertices_sdiff_witness H hco huT huF
    change g ∈ isolatedMatching H (fun e ↦ fF (Sum.inl e)) \
      isolatedMatching H (fun e ↦ fT (Sum.inl e)) at hg
    rw [hF, hT] at hg
    exact Finset.mem_biUnion.mpr ⟨g, hg, hug⟩

private lemma nibbleIncidentAfter_update_bounds (H : UniformHypergraph k V)
    (hk1 : 1 ≤ k) (hlin : H.IsLinear) (v : V) {m : ℕ} (e_fin : (↥H.edges ⊕ V) ≃ Fin m)
    (j : Fin m) (ω : Fin m → Bool) :
    let X : (Fin m → Bool) → ℝ := fun η ↦ (#(nibbleIncidentAfter H v (η ∘ e_fin)) : ℝ)
    |X (Function.update ω j true) - X (Function.update ω j false)| ≤ (k : ℝ) * ((k : ℝ) + 1) ∧
      |X (Function.update ω j true) - X (Function.update ω j false)| ≤
        nibbleIncA H v e_fin j +
          ∑ g : Fin m, nibbleIncC H v e_fin j g * (if ω g then 1 else 0) := by
  intro X
  let fT := (Function.update ω j true) ∘ e_fin; let fF := (Function.update ω j false) ∘ e_fin
  let sTF := nibbleIncidentAfter H v fT \ nibbleIncidentAfter H v fF
  let sFT := nibbleIncidentAfter H v fF \ nibbleIncidentAfter H v fT
  have hca : |X (Function.update ω j true) - X (Function.update ω j false)| ≤
      (#sTF : ℝ) + (#sFT : ℝ) :=
    abs_cast_card_sub_le (nibbleIncidentAfter H v fT) (nibbleIncidentAfter H v fF)
  cases hsym : e_fin.symm j with
  | inr z =>
    obtain ⟨hFT_s, hTF_s⟩ := nibbleSurvivingVertices_update_inr H e_fin hsym ω
    have hFT_0 : sFT = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      obtain ⟨u, _, huF, huT⟩ := nibbleIncidentAfter_sdiff_witness H v he
      have : u ∈ (∅ : Finset V) := hFT_s ▸ Finset.mem_sdiff.mpr ⟨huF, huT⟩; simp at this
    have hTF_sub : sTF ⊆ (H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) {z} := fun e he ↦ by
      obtain ⟨u, hu_er, huT, huF⟩ := nibbleIncidentAfter_sdiff_witness H v he
      exact Finset.mem_filter.mpr ⟨(mem_nibbleIncidentAfter_iff.mp (Finset.mem_sdiff.mp he).1).1,
        Finset.not_disjoint_iff.mpr ⟨z, Finset.mem_singleton.mp
          (hTF_s (Finset.mem_sdiff.mpr ⟨huT, huF⟩)) ▸ hu_er, Finset.mem_singleton_self z⟩⟩
    have hTF_le : (#sTF : ℝ) ≤ if z ∈ nibbleOneNbrVerts H v then 1 else 0 := by
      by_cases hz : z ∈ nibbleOneNbrVerts H v
      · simp only [hz, ↓reduceIte]
        exact_mod_cast (Finset.card_le_card hTF_sub).trans
          ((card_incEdges_filter_not_disjoint_le H hlin v {z}).trans (by simp))
      · have h0 : sTF = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          have hm := Finset.mem_filter.mp (hTF_sub he)
          obtain ⟨_, hu_er, hu_s⟩ := Finset.not_disjoint_iff.mp hm.2
          exact hz (mem_nibbleOneNbrVerts_iff.mpr ⟨e, hm.1, Finset.mem_singleton.mp hu_s ▸ hu_er⟩)
        simp [hz, h0]
    have hle : |X (Function.update ω j true) - X (Function.update ω j false)| ≤
        if z ∈ nibbleOneNbrVerts H v then (1 : ℝ) else 0 := by
      rw [hFT_0, Finset.card_empty, Nat.cast_zero, add_zero] at hca; exact hca.trans hTF_le
    have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hb1 : (1 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
    have hc0 : ∑ g : Fin m, nibbleIncC H v e_fin j g * (if ω g then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun g _ ↦ by simp [nibbleIncC, hsym]
    refine ⟨hle.trans (by split_ifs <;> linarith), ?_⟩
    rw [show nibbleIncA H v e_fin j = if z ∈ nibbleOneNbrVerts H v then 1 else 0 by
      simp [nibbleIncA, hsym], hc0, add_zero]
    exact hle
  | inl e₀ =>
    obtain ⟨hFT_s, hTF_s⟩ := nibbleSurvivingVertices_update_inl H e_fin hsym ω
    let ω₀ : ↥H.edges → Bool := fun e ↦ ω (e_fin (Sum.inl e))
    let M_sd := isolatedMatching H (Function.update ω₀ e₀ false) \
      isolatedMatching H (Function.update ω₀ e₀ true)
    let badG := (nibbleDirectEdges H v ∩ edgeConflictFinset H e₀).filter fun g ↦
      ω (e_fin (Sum.inl g)) = true
    have hFT_sub : sFT ⊆ (H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) e₀.1 := fun e he ↦ by
      obtain ⟨u, hu_er, huF, huT⟩ := nibbleIncidentAfter_sdiff_witness H v he
      exact Finset.mem_filter.mpr ⟨(mem_nibbleIncidentAfter_iff.mp (Finset.mem_sdiff.mp he).1).1,
        Finset.not_disjoint_iff.mpr ⟨u, hu_er, hFT_s (Finset.mem_sdiff.mpr ⟨huF, huT⟩)⟩⟩
    have hFT_le : #sFT ≤ k := (Finset.card_le_card hFT_sub).trans
      ((card_incEdges_filter_not_disjoint_le H hlin v e₀.1).trans_eq (H.edge_card e₀.1 e₀.2))
    have hTF_sub1 : sTF ⊆ M_sd.biUnion fun g ↦
        (H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) g := fun e he ↦ by
      obtain ⟨u, hu_er, huT, huF⟩ := nibbleIncidentAfter_sdiff_witness H v he
      rcases Finset.mem_biUnion.mp (hTF_s (Finset.mem_sdiff.mpr ⟨huT, huF⟩)) with ⟨g, hg_sd, hug⟩
      exact Finset.mem_biUnion.mpr ⟨g, hg_sd, Finset.mem_filter.mpr
        ⟨(mem_nibbleIncidentAfter_iff.mp (Finset.mem_sdiff.mp he).1).1,
          Finset.not_disjoint_iff.mpr ⟨u, hu_er, hug⟩⟩⟩
    have hTF_unif : (#sTF : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast ((Finset.card_le_card hTF_sub1).trans (card_biUnion_filter_incEdges_le H hlin v
        M_sd id fun g hg ↦ H.edge_card g (isolatedMatching_subset H _
          (Finset.mem_sdiff.mp hg).1))).trans
        ((Nat.mul_le_mul_right k
          (card_isolatedMatching_update_false_sdiff_true_le H ω₀ e₀)).trans_eq (sq k).symm)
    have hTF_sub2 : sTF ⊆ badG.biUnion fun g ↦
        (H.incEdges v).filter fun e ↦ ¬ Disjoint (e.erase v) g.1 := fun e he ↦ by
      rcases Finset.mem_biUnion.mp (hTF_sub1 he) with ⟨gv, hg_sd, he_f⟩
      obtain ⟨hg_e, hg_c, hg_ω⟩ := isolatedMatching_update_false_sdiff_true_spec H ω₀ e₀ hg_sd
      have hm := Finset.mem_filter.mp he_f
      exact Finset.mem_biUnion.mpr ⟨⟨gv, hg_e⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_inter.mpr ⟨mem_nibbleDirectEdges_iff.mpr ⟨e, hm.1, hm.2⟩, hg_c⟩, hg_ω⟩, he_f⟩
    have hTF_lin : (#sTF : ℝ) ≤ (#badG : ℝ) * (k : ℝ) := by
      exact_mod_cast (Finset.card_le_card hTF_sub2).trans
        (card_biUnion_filter_incEdges_le H hlin v badG Subtype.val fun g _ ↦ H.edge_card g.1 g.2)
    have hFT_lin : (#sFT : ℝ) ≤ if e₀ ∈ nibbleDirectEdges H v then (k : ℝ) else 0 := by
      by_cases hmem : e₀ ∈ nibbleDirectEdges H v
      · simp only [hmem, ↓reduceIte]; exact_mod_cast hFT_le
      · have h0 : sFT = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
          have hm := Finset.mem_filter.mp (hFT_sub he)
          exact hmem (mem_nibbleDirectEdges_iff.mpr ⟨e, hm.1, hm.2⟩)
        simp [hmem, h0]
    have hsum_c : (∑ g : Fin m, nibbleIncC H v e_fin j g * (if ω g then 1 else 0)) =
        (#badG : ℝ) * (k : ℝ) := by
      rw [sum_fin_equiv_inl e_fin _ (fun z ↦ by simp [nibbleIncC, hsym])]
      simp_rw [show ∀ g_e : ↥H.edges, nibbleIncC H v e_fin j (e_fin (Sum.inl g_e)) *
        (if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) = if g_e ∈ badG then (k : ℝ) else 0 from
          fun g_e ↦ by
            dsimp only [nibbleIncC, badG]; rw [hsym, Equiv.symm_apply_apply]
            by_cases h1 : g_e ∈ nibbleDirectEdges H v ∧ g_e ∈ edgeConflictFinset H e₀ <;>
              by_cases h2 : ω (e_fin (Sum.inl g_e)) = true <;> simp [h1, h2], sum_ite_mem_const]
    have hFT_u : (#sFT : ℝ) ≤ (k : ℝ) := by exact_mod_cast hFT_le
    refine ⟨by linarith [show (k : ℝ) ^ 2 + (k : ℝ) = (k : ℝ) * ((k : ℝ) + 1) by ring], ?_⟩
    rw [show nibbleIncA H v e_fin j = if e₀ ∈ nibbleDirectEdges H v then (k : ℝ) else 0 by
      simp [nibbleIncA, hsym], hsum_c]
    linarith

private lemma nibbleIncidentAfter_condVar_le (H : UniformHypergraph k V) (hk3 : 3 ≤ k)
    (hlin : H.IsLinear) {D_t δ : ℝ} (hDt_pos : 0 < D_t) (hδ0 : 0 < δ)
    (hkδ : (k : ℝ) * δ ≤ 1 / 16) (hdeg_real : ∀ z : V, (H.degree z : ℝ) ≤ 2 * D_t)
    (v : V) {m : ℕ} (e_fin : (↥H.edges ⊕ V) ≃ Fin m) {q : Fin m → ℝ}
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (hq_inl : ∀ e : ↥H.edges, q (e_fin (Sum.inl e)) = δ / D_t) (ω : Fin m → Bool)
    (hS : (∑ g_e ∈ nibbleDirectEdges H v,
        if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) ≤ D_t) :
    doobCondVar (fun i ↦ boolProbWeight (q i))
      (fun η ↦ (#(nibbleIncidentAfter H v (η ∘ e_fin)) : ℝ)) ω ≤ 32 * (k : ℝ) ^ 4 * D_t := by
  classical
  let X : (Fin m → Bool) → ℝ := fun η ↦ (#(nibbleIncidentAfter H v (η ∘ e_fin)) : ℝ)
  have ha0 : ∀ j, 0 ≤ nibbleIncA H v e_fin j := fun j ↦ by
    cases h : e_fin.symm j <;> simp only [nibbleIncA, h] <;> split_ifs <;> positivity
  have hc0 : ∀ j g, 0 ≤ nibbleIncC H v e_fin j g := fun j g ↦ by
    cases hj : e_fin.symm j <;> cases hg : e_fin.symm g <;>
      simp only [nibbleIncC, hj, hg] <;> (try split_ifs) <;> positivity
  have hstep := fun j η ↦ nibbleIncidentAfter_update_bounds H (by omega) hlin v e_fin j η
  have hdoob := doobCondVar_bool_linear_add_le hq0 hq1 X (nibbleIncA H v e_fin)
    (nibbleIncC H v e_fin) ha0 hc0 (fun j η ↦ (hstep j η).2) (fun j η ↦ (hstep j η).1) ω
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hp0 : 0 ≤ δ / D_t := div_nonneg hδ0.le hDt_pos.le
  have hkDt : 0 ≤ (k : ℝ) * D_t := by positivity
  have hsum_inr : (∑ z : V, q (e_fin (Sum.inr z)) * nibbleIncA H v e_fin (e_fin (Sum.inr z))) ≤
      2 * (k : ℝ) * D_t := by
    have ht : ∀ z : V, q (e_fin (Sum.inr z)) * nibbleIncA H v e_fin (e_fin (Sum.inr z)) ≤
        if z ∈ nibbleOneNbrVerts H v then (1 : ℝ) else 0 := fun z ↦ by
      dsimp only [nibbleIncA]; rw [Equiv.symm_apply_apply]; dsimp only
      by_cases hmem : z ∈ nibbleOneNbrVerts H v <;> simp [hmem, hq1 _]
    calc _ ≤ ∑ z : V, (if z ∈ nibbleOneNbrVerts H v then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun z _ ↦ ht z
      _ = (#(nibbleOneNbrVerts H v) : ℝ) := by rw [sum_ite_mem_const, mul_one]
      _ ≤ 2 * (k : ℝ) * D_t := nibbleOneNbrVerts_card_real_le H hdeg_real v
  have hsum_inl_a : (∑ e₀ : ↥H.edges,
      q (e_fin (Sum.inl e₀)) * nibbleIncA H v e_fin (e_fin (Sum.inl e₀))) ≤
      (1 / 4 : ℝ) * (k : ℝ) * D_t := by
    simp_rw [show ∀ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) *
      nibbleIncA H v e_fin (e_fin (Sum.inl e₀)) =
      if e₀ ∈ nibbleDirectEdges H v then (δ / D_t) * (k : ℝ) else 0 from fun e₀ ↦ by
        rw [hq_inl e₀]; simp only [nibbleIncA, Equiv.symm_apply_apply]; split_ifs <;> ring,
      sum_ite_mem_const, ← mul_assoc]
    calc _ ≤ ((1 / 4 : ℝ) * D_t) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right (nibbleDirectEdges_card_mul_p_le H hDt_pos hδ0 hkδ hdeg_real v)
            (by positivity)
      _ = (1 / 4 : ℝ) * (k : ℝ) * D_t := by ring
  have hconf_card : ∀ g_e : ↥H.edges, (#(edgeConflictFinset H g_e) : ℝ) ≤ 2 * (k : ℝ) * D_t :=
    fun g_e ↦ by
      rw [card_edgeConflictFinset_eq_of_isLinear hlin g_e, Nat.cast_sum]
      calc _ ≤ ∑ _z ∈ g_e.1, 2 * D_t := Finset.sum_le_sum fun z _ ↦
            (by exact_mod_cast Nat.sub_le (H.degree z) 1 :
              ((H.degree z - 1 : ℕ) : ℝ) ≤ (H.degree z : ℝ)).trans (hdeg_real z)
        _ = 2 * (k : ℝ) * D_t := by
            rw [Finset.sum_const, H.edge_card g_e.1 g_e.2, nsmul_eq_mul]; ring
  have hsum_inl_c : (∑ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) *
      ∑ g : Fin m, nibbleIncC H v e_fin (e_fin (Sum.inl e₀)) g *
        ((if ω g then (1 : ℝ) else 0) + q g)) ≤ (k : ℝ) * D_t := by
    have hinner : ∀ e₀ : ↥H.edges, (∑ g : Fin m, nibbleIncC H v e_fin (e_fin (Sum.inl e₀)) g *
        ((if ω g then (1 : ℝ) else 0) + q g)) = ∑ g_e ∈ nibbleDirectEdges H v,
          (if g_e ∈ edgeConflictFinset H e₀ then (k : ℝ) else 0) *
            ((if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) + δ / D_t) := fun e₀ ↦ by
      rw [sum_fin_equiv_inl e_fin _ (fun z ↦ by simp [nibbleIncC]),
        ← Finset.sum_subset (Finset.subset_univ (nibbleDirectEdges H v)) fun g_e _ hg ↦ by
          dsimp only [nibbleIncC]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          simp [hg]]
      refine Finset.sum_congr rfl fun g_e hg_dir ↦ by
        dsimp only [nibbleIncC]; rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hq_inl g_e]
        by_cases hconf : g_e ∈ edgeConflictFinset H e₀ <;> simp [hg_dir, hconf]
    simp_rw [hq_inl, hinner, Finset.mul_sum]; rw [Finset.sum_comm]
    have hterm_g : ∀ g_e ∈ nibbleDirectEdges H v,
        (∑ e₀ : ↥H.edges, (δ / D_t) * ((if g_e ∈ edgeConflictFinset H e₀ then (k : ℝ) else 0) *
          ((if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) + δ / D_t))) ≤
        (1 / 8 : ℝ) * (k : ℝ) * ((if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) + δ / D_t) :=
      fun g_e _ ↦ by
        have hfac : (∑ e₀ : ↥H.edges, (δ / D_t) * ((if g_e ∈ edgeConflictFinset H e₀ then
            (k : ℝ) else 0) * ((if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) + δ / D_t))) =
            (∑ e₀ : ↥H.edges, if e₀ ∈ edgeConflictFinset H g_e then (δ / D_t) * (k : ℝ) else 0) *
              ((if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) + δ / D_t) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun e₀ _ ↦ ?_
          have hsymm : g_e ∈ edgeConflictFinset H e₀ ↔ e₀ ∈ edgeConflictFinset H g_e := by
            rw [mem_edgeConflictFinset_iff, mem_edgeConflictFinset_iff, ne_comm, disjoint_comm]
          by_cases hc : e₀ ∈ edgeConflictFinset H g_e <;> simp [hsymm, hc]; ring
        have hcoef : (∑ e₀ : ↥H.edges, if e₀ ∈ edgeConflictFinset H g_e then
            (δ / D_t) * (k : ℝ) else 0) ≤ (1 / 8 : ℝ) * (k : ℝ) := by
          rw [sum_ite_mem_const]
          calc _ ≤ (2 * (k : ℝ) * D_t) * ((δ / D_t) * (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (hconf_card g_e) (mul_nonneg hp0 (by positivity))
            _ = 2 * ((k : ℝ) * δ) * (k : ℝ) := by field_simp
            _ ≤ (1 / 8 : ℝ) * (k : ℝ) := by nlinarith
        rw [hfac]; exact mul_le_mul_of_nonneg_right hcoef (by positivity)
    calc _ ≤ ∑ g_e ∈ nibbleDirectEdges H v, (1 / 8 : ℝ) * (k : ℝ) *
            ((if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) + δ / D_t) :=
          Finset.sum_le_sum hterm_g
      _ = (1 / 8 : ℝ) * (k : ℝ) * ((∑ g_e ∈ nibbleDirectEdges H v,
            if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0) +
            (#(nibbleDirectEdges H v) : ℝ) * (δ / D_t)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / 8 : ℝ) * (k : ℝ) * (D_t + (1 / 4 : ℝ) * D_t) := mul_le_mul_of_nonneg_left
          (add_le_add hS (nibbleDirectEdges_card_mul_p_le H hDt_pos hδ0 hkδ hdeg_real v))
          (by positivity)
      _ ≤ (k : ℝ) * D_t := by nlinarith
  have hsum_all : (∑ j : Fin m, q j * (nibbleIncA H v e_fin j +
      ∑ g : Fin m, nibbleIncC H v e_fin j g * ((if ω g then (1 : ℝ) else 0) + q g))) ≤
      4 * (k : ℝ) * D_t := by
    rw [sum_fin_equiv_sum_type e_fin]
    have hs1 : (∑ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) *
        (nibbleIncA H v e_fin (e_fin (Sum.inl e₀)) +
          ∑ g : Fin m, nibbleIncC H v e_fin (e_fin (Sum.inl e₀)) g *
            ((if ω g then (1 : ℝ) else 0) + q g))) =
        (∑ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) * nibbleIncA H v e_fin (e_fin (Sum.inl e₀))) +
          ∑ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) *
            ∑ g : Fin m, nibbleIncC H v e_fin (e_fin (Sum.inl e₀)) g *
              ((if ω g then (1 : ℝ) else 0) + q g) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hs2 : (∑ z : V, q (e_fin (Sum.inr z)) * (nibbleIncA H v e_fin (e_fin (Sum.inr z)) +
        ∑ g : Fin m, nibbleIncC H v e_fin (e_fin (Sum.inr z)) g *
          ((if ω g then (1 : ℝ) else 0) + q g))) =
        ∑ z : V, q (e_fin (Sum.inr z)) * nibbleIncA H v e_fin (e_fin (Sum.inr z)) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Finset.sum_eq_zero fun g _ ↦ by cases h : e_fin.symm g <;> simp [nibbleIncC, h],
          add_zero]
    rw [hs1, hs2]; linarith
  have hk3Dt : 0 ≤ (k : ℝ) ^ 3 * D_t := by positivity
  calc doobCondVar (fun i ↦ boolProbWeight (q i)) X ω
      ≤ (k : ℝ) * ((k : ℝ) + 1) * _ := hdoob
    _ ≤ (2 * (k : ℝ) ^ 2) * (4 * (k : ℝ) * D_t) := mul_le_mul (by nlinarith) hsum_all
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq0 j) (add_nonneg (ha0 j) (Finset.sum_nonneg
          fun g _ ↦ mul_nonneg (hc0 j g) (by split_ifs <;> linarith [hq0 g])))) (by positivity)
    _ = 8 * (k : ℝ) ^ 3 * D_t := by ring
    _ ≤ 32 * (k : ℝ) ^ 4 * D_t := by nlinarith

/-- Freedman tail bound on the number of edges incident to `v` whose remaining vertices all
survive the nibble step. -/
theorem nibbleIncidentAfter_tail_bound {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ L : ℝ} (hL : 100 * (k : ℝ) ^ 2 ≤ L)
    (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (v : V) :
    weightedPiProb (nibbleWeight H (δ / D_t) (nibbleMStar k D_t ε_t δ))
        (fun f ↦ (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t ≤
          |(#(nibbleIncidentAfter H v f) : ℝ) -
            ∑ g : ↥H.edges ⊕ V → Bool,
              configWeight (nibbleWeight H (δ / D_t) (nibbleMStar k D_t ε_t δ)) g *
                (#(nibbleIncidentAfter H v g) : ℝ)|) ≤
      3 * Real.exp (- L ^ 2) := by
  classical
  obtain ⟨hDt, _, hL_sqrt, hDt_pos, hsqrt_pos, _, _, _, -⟩ :=
    nibble_tail_params hk3 hL hDt_lo hε0 hε1 hδ0 hkδ
  let p := δ / D_t; let mStar := nibbleMStar k D_t ε_t δ; let w := nibbleWeight H p mStar
  let m := Fintype.card (↥H.edges ⊕ V); let e_fin := Fintype.equivFin (↥H.edges ⊕ V)
  let q := nibbleFinQ H p mStar e_fin
  obtain ⟨hq0, hq1, hw_eq⟩ := nibbleFinQ_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg e_fin
  let X : (Fin m → Bool) → ℝ := fun ω ↦ (#(nibbleIncidentAfter H v (ω ∘ e_fin)) : ℝ)
  have hmu : (∑ g : ↥H.edges ⊕ V → Bool, configWeight w g * (#(nibbleIncidentAfter H v g) : ℝ)) =
      ∑ η : Fin m → Bool, configWeight (fun i ↦ boolProbWeight (q i)) η * X η :=
    sum_configWeight_eq_fin e_fin w q hw_eq _
  let u := (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t
  let b := (k : ℝ) * ((k : ℝ) + 1); let V_var := (32 : ℝ) * (k : ℝ) ^ 4 * D_t
  have hprob_eq : weightedPiProb w (fun f ↦ u ≤ |(#(nibbleIncidentAfter H v f) : ℝ) -
        ∑ g : ↥H.edges ⊕ V → Bool, configWeight w g * (#(nibbleIncidentAfter H v g) : ℝ)|) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool ↦
          u ≤ |X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (q i)) η * X η|),
        configWeight (fun i ↦ boolProbWeight (q i)) ω := by
    rw [weightedPiProb_eq_sum_fin e_fin w q hw_eq]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]; rw [hmu]
  have hdiff_b : ∀ i ω (x y : Bool), |X (Function.update ω i x) - X (Function.update ω i y)| ≤ b :=
    fun i ω x y ↦ by
      have hb0 : 0 ≤ b := by positivity
      have h1 := (nibbleIncidentAfter_update_bounds H (by omega) hlin v e_fin i ω).1
      cases x <;> cases y <;> try simp only [sub_self, abs_zero, hb0]
      · rw [abs_sub_comm]; exact h1
      · exact h1
  have hpart1 : (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool ↦
      u ≤ |X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (q i)) η * X η| ∧
        doobCondVar (fun i ↦ boolProbWeight (q i)) X ω ≤ V_var),
      configWeight (fun i ↦ boolProbWeight (q i)) ω) ≤ 2 * Real.exp (- L ^ 2) := by
    have htail := prodDist_doob_freedman_abs_tail (isProbWeight_boolProbWeight hq0 hq1) X
      hdiff_b (V := V_var) (u := u) (by positivity) (by positivity) (by positivity)
    have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have hb_le : b ≤ 2 * (k : ℝ) ^ 2 := by dsimp [b]; nlinarith
    have hLDt : L * Real.sqrt D_t ≤ D_t :=
      (mul_le_mul_of_nonneg_right hL_sqrt hsqrt_pos.le).trans_eq (Real.mul_self_sqrt hDt_pos.le)
    have hbu_le : 2 * b * u ≤ 128 * (k : ℝ) ^ 4 * D_t :=
      calc 2 * b * u ≤ 2 * (2 * (k : ℝ) ^ 2) * ((32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hb_le (by norm_num)) (by positivity)
        _ = 128 * (k : ℝ) ^ 4 * (L * Real.sqrt D_t) := by ring
        _ ≤ 128 * (k : ℝ) ^ 4 * D_t := mul_le_mul_of_nonneg_left hLDt (by positivity)
    have hden_le : 4 * V_var + 2 * b * u ≤ 256 * (k : ℝ) ^ 4 * D_t := by dsimp [V_var]; linarith
    have hu2 : u ^ 2 = 1024 * (k : ℝ) ^ 4 * L ^ 2 * D_t := by
      dsimp [u]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hDt_pos.le]; ring
    have hk4L2Dt : 0 ≤ (k : ℝ) ^ 4 * L ^ 2 * D_t := by positivity
    have hdiv : L ^ 2 ≤ u ^ 2 / (4 * V_var + 2 * b * u) := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left hden_le (sq_nonneg L)).trans (by rw [hu2]; nlinarith)
    exact htail.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hdiv)) (by norm_num))
  have hdeg_real : ∀ z : V, (H.degree z : ℝ) ≤ 2 * D_t := fun z ↦ by nlinarith [(hdeg z).2]
  have hpart2 := nibbleDirectEdges_sum_tail_le H hk3 hL hDt_lo hδ0 hkδ hdeg_real v e_fin hq0 hq1
    (fun e ↦ by simp [nibbleFinQ])
  let S_dir : (Fin m → Bool) → ℝ := fun ω ↦
    ∑ g_e ∈ nibbleDirectEdges H v, if ω (e_fin (Sum.inl g_e)) then (1 : ℝ) else 0
  have hcov : (Finset.univ.filter fun ω : Fin m → Bool ↦
      u ≤ |X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (q i)) η * X η|) ⊆
      (Finset.univ.filter fun ω : Fin m → Bool ↦
        u ≤ |X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (q i)) η * X η| ∧
          doobCondVar (fun i ↦ boolProbWeight (q i)) X ω ≤ V_var) ∪
      (Finset.univ.filter fun ω : Fin m → Bool ↦ D_t ≤ S_dir ω) := fun ω hω ↦ by
    have hu := (Finset.mem_filter.mp hω).2
    by_cases hS : S_dir ω ≤ D_t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu,
        nibbleIncidentAfter_condVar_le H hk3 hlin hDt_pos hδ0 hkδ hdeg_real v e_fin
          hq0 hq1 (fun e ↦ by simp [nibbleFinQ]) ω hS⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (lt_of_not_ge hS).le⟩)
  have hcw0 : ∀ ω : Fin m → Bool, 0 ≤ configWeight (fun i ↦ boolProbWeight (q i)) ω :=
    configWeight_nonneg (isProbWeight_boolProbWeight hq0 hq1)
  rw [hprob_eq]
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hcov fun ω _ _ ↦ hcw0 ω).trans
    (sum_union_le_add_of_nonneg _ _ hcw0)).trans ((add_le_add hpart1 hpart2).trans_eq (by ring))

private lemma nibble_Dt_le_card {H : UniformHypergraph k V} (hk3 : 3 ≤ k) (hlin : H.IsLinear)
    {D_t ε_t : ℝ} (hDt0 : 0 ≤ D_t) (hε48 : ε_t ≤ 1 / 48) (hne : Nonempty V)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ)) : D_t ≤ (Fintype.card V : ℝ) := by
  rcases hne with ⟨v₀⟩
  have hdisj : (H.incEdges v₀ : Set (Finset V)).PairwiseDisjoint (·.erase v₀) := by
    intro e₁ he₁ e₂ he₂ hne_e; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases mem_incEdges_iff.mp (Finset.mem_coe.mp he₁) with ⟨he₁_edges, hv₁⟩
    rcases mem_incEdges_iff.mp (Finset.mem_coe.mp he₂) with ⟨he₂_edges, hv₂⟩
    have h2 : 2 ≤ #(e₁ ∩ e₂) :=
      (Finset.card_pair (Finset.mem_erase.mp hu₁).1).symm ▸ Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_inter.mpr ⟨Finset.erase_subset v₀ e₁ hu₁, Finset.erase_subset v₀ e₂ hu₂⟩
        · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
    have h1 := hlin.card_inter_le_one he₁_edges he₂_edges hne_e; omega
  have hnat : H.degree v₀ * (k - 1) ≤ Fintype.card V := by
    calc H.degree v₀ * (k - 1) = ∑ e ∈ H.incEdges v₀, #(e.erase v₀) := by
          rw [Finset.sum_congr rfl fun e he ↦ by
            rcases mem_incEdges_iff.mp he with ⟨he_edges, hv₀⟩
            rw [Finset.card_erase_of_mem hv₀, H.edge_card e he_edges],
            Finset.sum_const, ← degree_def, smul_eq_mul]
      _ = #((H.incEdges v₀).biUnion (·.erase v₀)) := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  have hcast : (H.degree v₀ : ℝ) * ((k : ℝ) - 1) ≤ (Fintype.card V : ℝ) := by
    simpa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k)] using (by exact_mod_cast hnat :
      ((H.degree v₀ * (k - 1) : ℕ) : ℝ) ≤ (Fintype.card V : ℝ))
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hd_lo : (47 / 48 : ℝ) * D_t ≤ (H.degree v₀ : ℝ) := by nlinarith [hdeg v₀]
  have hlo : (47 / 24 : ℝ) * D_t ≤ (H.degree v₀ : ℝ) * ((k : ℝ) - 1) :=
    (by ring : (47 / 24 : ℝ) * D_t = (47 / 48 : ℝ) * D_t * 2).trans_le
      (mul_le_mul hd_lo (by linarith) (by norm_num) (by positivity))
  linarith

/-- Freedman/Bernstein two-sided concentration bound on the number of surviving vertices
`#(nibbleSurvivingVertices H f)` around `(1 - nibbleMStar k D_t ε_t δ) * |V|`. -/
theorem card_nibbleSurvivingVertices_tail_bound {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ L : ℝ} (hL : 100 * (k : ℝ) ^ 2 ≤ L)
    (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (hne : Nonempty V) :
    weightedPiProb (nibbleWeight H (δ / D_t) (nibbleMStar k D_t ε_t δ))
        (fun f ↦ (L / Real.sqrt D_t) * (Fintype.card V : ℝ) ≤
          |(#(nibbleSurvivingVertices H f) : ℝ) -
            (1 - nibbleMStar k D_t ε_t δ) * (Fintype.card V : ℝ)|) ≤
      2 * Real.exp (- L ^ 2 / (12 * (k : ℝ) ^ 3)) := by
  classical
  obtain ⟨hDt, _, hL_sqrt, hDt_pos, hsqrt_pos, hp0, hp1, hε48, -⟩ :=
    nibble_tail_params hk3 hL hDt_lo hε0 hε1 hδ0 hkδ
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  let N : ℝ := (Fintype.card V : ℝ)
  let p := δ / D_t; let mStar := nibbleMStar k D_t ε_t δ; let w := nibbleWeight H p mStar
  let m := Fintype.card (↥H.edges ⊕ V); let e_fin := Fintype.equivFin (↥H.edges ⊕ V)
  let q := nibbleFinQ H p mStar e_fin
  obtain ⟨hq0, hq1, hw_eq⟩ := nibbleFinQ_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg e_fin
  let X : (Fin m → Bool) → ℝ := fun ω ↦ (#(nibbleSurvivingVertices H (ω ∘ e_fin)) : ℝ)
  have hmu : (∑ η : Fin m → Bool, configWeight (fun i ↦ boolProbWeight (q i)) η * X η) =
      (1 - mStar) * N := by
    dsimp only [X]
    rw [← sum_configWeight_eq_fin e_fin w q hw_eq (fun f ↦ (#(nibbleSurvivingVertices H f) : ℝ))]
    have hcard : ∀ f, (#(nibbleSurvivingVertices H f) : ℝ) =
        ∑ v : V, if v ∈ nibbleSurvivingVertices H f then (1 : ℝ) else 0 := fun f ↦ by
      rw [sum_ite_mem_const, mul_one]
    simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
    calc _ = ∑ v : V, weightedPiProb w (fun f ↦ v ∈ nibbleSurvivingVertices H f) :=
            Finset.sum_congr rfl fun v _ ↦ (weightedPiProb_eq_sum_mul w _).symm
      _ = ∑ _v : V, (1 - mStar) := Finset.sum_congr rfl fun v _ ↦ by
            obtain ⟨hm_le, hm_half, _, _⟩ :=
              matchedVertexProb_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg v
            exact weightedPiProb_nibbleSurvivingVertex_eq hp0 hp1
              (thinSurviveProb_nonneg hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg)
              (thinSurviveProb_le_one hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg) v
              (ne_of_lt (lt_of_le_of_lt (hm_le.trans hm_half) (by norm_num)))
      _ = (1 - mStar) * N := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  let b : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  let c : Fin m → ℝ := fun i ↦ match e_fin.symm i with | Sum.inl _ => b | Sum.inr _ => 1
  have hdiff : ∀ j ω, |X (Function.update ω j true) - X (Function.update ω j false)| ≤ c j := by
    intro j ω
    let fT := (Function.update ω j true) ∘ e_fin; let fF := (Function.update ω j false) ∘ e_fin
    have hca : |X (Function.update ω j true) - X (Function.update ω j false)| ≤
        (#(nibbleSurvivingVertices H fT \ nibbleSurvivingVertices H fF) : ℝ) +
          (#(nibbleSurvivingVertices H fF \ nibbleSurvivingVertices H fT) : ℝ) :=
      abs_cast_card_sub_le (nibbleSurvivingVertices H fT) (nibbleSurvivingVertices H fF)
    cases hsym : e_fin.symm j with
    | inr z =>
      obtain ⟨hFT, hTF⟩ := nibbleSurvivingVertices_update_inr H e_fin hsym ω
      have h1 : (#(nibbleSurvivingVertices H fT \ nibbleSurvivingVertices H fF) : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hTF).trans_eq (Finset.card_singleton z)
      rw [hFT, Finset.card_empty, Nat.cast_zero, add_zero] at hca
      have hcj : c j = 1 := by simp [c, hsym]
      linarith
    | inl e₀ =>
      obtain ⟨hFT, hTF⟩ := nibbleSurvivingVertices_update_inl H e_fin hsym ω
      let ω₀ : ↥H.edges → Bool := fun e ↦ ω (e_fin (Sum.inl e))
      have hFT_le : (#(nibbleSurvivingVertices H fF \ nibbleSurvivingVertices H fT) : ℝ) ≤
          (k : ℝ) := by exact_mod_cast (Finset.card_le_card hFT).trans_eq (H.edge_card e₀.1 e₀.2)
      have hTF_le : (#(nibbleSurvivingVertices H fT \ nibbleSurvivingVertices H fF) : ℝ) ≤
          (k : ℝ) ^ 2 := by
        exact_mod_cast (Finset.card_le_card hTF).trans (Finset.card_biUnion_le.trans
          (((Finset.sum_congr rfl fun g hg ↦ H.edge_card g
            (isolatedMatching_subset H _ (Finset.mem_sdiff.mp hg).1)).le.trans
            (by rw [Finset.sum_const, smul_eq_mul])).trans
            ((Nat.mul_le_mul_right k
              (card_isolatedMatching_update_false_sdiff_true_le H ω₀ e₀)).trans_eq (sq k).symm)))
      have hcj : c j = b := by simp [c, hsym]
      linarith [show b = (k : ℝ) ^ 2 + (k : ℝ) by dsimp [b]; ring]
  have hcb : ∀ j, c j ≤ b := fun j ↦ by
    cases h : e_fin.symm j <;> simp [c, h]; dsimp [b]; nlinarith
  let V_var : ℝ := 2 * (k : ℝ) ^ 3 * N
  have hV_sum : ∑ j : Fin m, q j * (c j) ^ 2 ≤ V_var := by
    have hk_edges : (k : ℝ) * (#H.edges : ℝ) ≤ N * ((1 + ε_t) * D_t) :=
      calc _ = ∑ v : V, (H.degree v : ℝ) := by
            exact_mod_cast (sum_degree_eq_mul_card_edges H).symm
        _ ≤ ∑ _v : V, (1 + ε_t) * D_t := Finset.sum_le_sum fun v _ ↦ (hdeg v).2
        _ = N * ((1 + ε_t) * D_t) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hb_le : b ≤ 2 * (k : ℝ) ^ 2 := by dsimp [b]; nlinarith
    have hL' : (∑ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) * (c (e_fin (Sum.inl e₀))) ^ 2) ≤
        (k : ℝ) ^ 3 * N := by
      simp_rw [show ∀ e₀ : ↥H.edges, q (e_fin (Sum.inl e₀)) * (c (e_fin (Sum.inl e₀))) ^ 2 =
        p * b ^ 2 from fun _ ↦ by simp [q, c, nibbleFinQ], Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul]
      have hk3N : 0 ≤ (k : ℝ) ^ 3 * N := by positivity
      have hmul : (k : ℝ) * ((#H.edges : ℝ) * (p * b ^ 2)) ≤ (k : ℝ) * ((k : ℝ) ^ 3 * N) :=
        calc _ = ((k : ℝ) * (#H.edges : ℝ)) * (δ / D_t) * b ^ 2 := by dsimp [p]; ring
          _ ≤ (N * ((1 + ε_t) * D_t)) * (δ / D_t) * b ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk_edges (by positivity))
                  (sq_nonneg b)
          _ = N * (1 + ε_t) * δ * b ^ 2 := by field_simp
          _ ≤ N * 2 * δ * (2 * (k : ℝ) ^ 2) ^ 2 := mul_le_mul
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (by linarith : 1 + ε_t ≤ 2)
                    (Nat.cast_nonneg (Fintype.card V))) hδ0.le)
                (pow_le_pow_left₀ (by positivity) hb_le 2) (sq_nonneg b) (by positivity)
          _ = 8 * ((k : ℝ) * δ) * (k : ℝ) ^ 3 * N := by ring
          _ ≤ _ := by nlinarith
      exact le_of_mul_le_mul_left hmul (by linarith)
    have hR : (∑ z : V, q (e_fin (Sum.inr z)) * (c (e_fin (Sum.inr z))) ^ 2) ≤ (k : ℝ) ^ 3 * N :=
      (Finset.sum_le_sum fun z _ ↦ by
        have hcz : c (e_fin (Sum.inr z)) = 1 := by simp [c]
        rw [hcz, one_pow, mul_one]; exact hq1 _).trans
          ((by simp [N] : (∑ _z : V, (1 : ℝ)) = N).trans_le
            (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))))
    rw [sum_fin_equiv_sum_type e_fin]; linarith
  have hDt_le_N : D_t ≤ N := nibble_Dt_le_card hk3 hlin hDt_pos.le hε48 hne fun v ↦ (hdeg v).1
  let u : ℝ := (L / Real.sqrt D_t) * N
  have htail := prodDist_bernoulli_abs_tail hq0 hq1 X c (V := V_var) (u := u) hdiff hcb
    (by positivity) hV_sum (by positivity) (by positivity)
  have hprob_eq : weightedPiProb w (fun f ↦ u ≤ |(#(nibbleSurvivingVertices H f) : ℝ) -
        (1 - mStar) * N|) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → Bool ↦
          u ≤ |X ω - ∑ η, configWeight (fun i ↦ boolProbWeight (q i)) η * X η|),
        configWeight (fun i ↦ boolProbWeight (q i)) ω := by
    rw [weightedPiProb_eq_sum_fin e_fin w q hw_eq]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, X]; rw [hmu]
  have hexp_le : - u ^ 2 / (4 * V_var + 2 * b * u) ≤ - L ^ 2 / (12 * (k : ℝ) ^ 3) := by
    have hb_le : b ≤ 2 * (k : ℝ) ^ 3 := by dsimp [b]; nlinarith
    have hbu_le : 2 * b * u ≤ 4 * (k : ℝ) ^ 3 * N :=
      calc 2 * b * u ≤ 2 * (2 * (k : ℝ) ^ 3) * (1 * N) := mul_le_mul
            (mul_le_mul_of_nonneg_left hb_le (by norm_num))
            (mul_le_mul_of_nonneg_right ((div_le_one hsqrt_pos).mpr hL_sqrt) (by positivity))
            (by positivity) (by positivity)
        _ = 4 * (k : ℝ) ^ 3 * N := by ring
    have hden_le : 4 * V_var + 2 * b * u ≤ 12 * (k : ℝ) ^ 3 * N := by dsimp [V_var]; linarith
    have hu2_eq : u ^ 2 * D_t = L ^ 2 * N ^ 2 := by
      dsimp [u]; rw [mul_pow, div_pow, Real.sq_sqrt hDt_pos.le]; field_simp
    have hmulN : L ^ 2 * N * D_t ≤ L ^ 2 * N * N :=
      mul_le_mul_of_nonneg_left hDt_le_N (by positivity)
    have hu2_lo : L ^ 2 * N ≤ u ^ 2 := le_of_mul_le_mul_right (by rw [hu2_eq]; nlinarith) hDt_pos
    have hdiv : L ^ 2 / (12 * (k : ℝ) ^ 3) ≤ u ^ 2 / (4 * V_var + 2 * b * u) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left hden_le (sq_nonneg L)).trans (by nlinarith)
    rw [neg_div, neg_div]; exact neg_le_neg hdiv
  rw [hprob_eq]
  exact htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num))

/-- Upper-tail concentration bound on the number of vertices dropped by their vertex-thinning coin
`f (Sum.inr v) = false`. -/
theorem card_thinned_coins_tail_bound {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ L : ℝ} (hL : 100 * (k : ℝ) ^ 2 ≤ L)
    (hDt_lo : (2 : ℝ) ^ 20 * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t) :
    weightedPiProb (nibbleWeight H (δ / D_t) (nibbleMStar k D_t ε_t δ))
        (fun f ↦ 64 * (ε_t + 1 / D_t) * (Fintype.card V : ℝ) + 8 * L ≤
          (#(Finset.univ.filter fun v : V ↦ f (Sum.inr v) = false) : ℝ)) ≤
      Real.exp (- L) := by
  classical
  obtain ⟨hDt, hL1, -, hDt_pos, -, hp0, hp1, -, -⟩ :=
    nibble_tail_params hk3 hL hDt_lo hε0 hε1 hδ0 hkδ
  let p := δ / D_t; let mStar := nibbleMStar k D_t ε_t δ; let w := nibbleWeight H p mStar
  let A : ℝ := (ε_t + 1 / D_t) * (Fintype.card V : ℝ)
  let thresh : ℝ := 64 * (ε_t + 1 / D_t) * (Fintype.card V : ℝ) + 8 * L
  have hthresh : thresh = 64 * A + 8 * L := by dsimp [thresh, A]; ring
  have hA0 : 0 ≤ A := by positivity
  have hw_prob : (∑ ω : ↥H.edges → Bool, configWeight (edgeBernoulliWeight H p) ω * (1 : ℝ)) =
      1 := by
    simpa [weightedPiProb_eq] using weightedPiProb_true (isProbWeight_edgeBernoulliWeight H hp0 hp1)
  have hred : weightedPiProb w
      (fun f ↦ thresh ≤ (#(Finset.univ.filter fun v : V ↦ f (Sum.inr v) = false) : ℝ)) =
      ∑ τ : V → Bool, configWeight (fun v ↦ boolProbWeight (thinSurviveProb H p mStar v)) τ *
        (if thresh ≤ (#(Finset.univ.filter fun v : V ↦ τ v = false) : ℝ) then (1 : ℝ) else 0) := by
    rw [weightedPiProb_eq_sum_mul]
    have hsum := sum_configWeight_nibbleWeight_mul H p mStar (fun _ ↦ 1) (fun τ : V → Bool ↦
      if thresh ≤ (#(Finset.univ.filter fun v : V ↦ τ v = false) : ℝ) then (1 : ℝ) else 0)
    simp only [one_mul] at hsum; rw [hsum, hw_prob, one_mul]
  let n : ℕ := Fintype.card V; let e_V : V ≃ Fin n := Fintype.equivFin V
  let q : Fin n → ℝ := fun i ↦ 1 - thinSurviveProb H p mStar (e_V.symm i)
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦
    sub_nonneg.mpr (thinSurviveProb_le_one hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg _)
  have hq1 : ∀ i, q i ≤ 1 := fun i ↦
    sub_le_self 1 (thinSurviveProb_nonneg hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg _)
  have hq_ub : ∀ i, q i ≤ (1 / 2 : ℝ) * (ε_t + 1 / D_t) := fun i ↦
    (one_sub_thinSurviveProb_le hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg (e_V.symm i)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  let φ : (Fin n → Bool) ≃ (V → Bool) :=
    { toFun := fun ω v ↦ !(ω (e_V v)), invFun := fun τ i ↦ !(τ (e_V.symm i)),
      left_inv := fun _ ↦ funext fun _ ↦ by simp,
      right_inv := fun _ ↦ funext fun _ ↦ by simp }
  have hcw_eq : ∀ ω : Fin n → Bool,
      configWeight (fun v ↦ boolProbWeight (thinSurviveProb H p mStar v)) (φ ω) =
        configWeight (fun i ↦ boolProbWeight (q i)) ω := fun ω ↦ by
    simp only [configWeight_apply]
    refine Fintype.prod_equiv e_V _ _ fun v ↦ ?_
    dsimp only [φ, q]; rw [e_V.symm_apply_apply]
    rcases Bool.eq_false_or_eq_true (ω (e_V v)) with h | h <;> simp [boolProbWeight_apply, h]
  have hcount_eq : ∀ ω : Fin n → Bool,
      (#(Finset.univ.filter fun v : V ↦ (φ ω) v = false) : ℝ) =
        ∑ i : Fin n, if ω i then (1 : ℝ) else 0 := fun ω ↦ by
    rw [Finset.card_filter, Nat.cast_sum, ← Fintype.sum_equiv e_V _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun v _ ↦ by by_cases h : ω (e_V v) = true <;> simp [φ, h]
  let u_sum : ℝ := thresh - ∑ i : Fin n, q i
  have hsum_q_nn : 0 ≤ ∑ i : Fin n, q i := Finset.sum_nonneg fun i _ ↦ hq0 i
  have hsum_q_le : ∑ i : Fin n, q i ≤ A / 2 :=
    (Finset.sum_le_sum fun i _ ↦ hq_ub i).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; dsimp [A, n]; ring)
  have htail := bernoulliBool_sum_upper_tail hq0 hq1 (fun _ ↦ zero_le_one) (b := 1)
    (fun _ ↦ le_rfl) (V := A / 2) (u := u_sum) (by positivity) (by simpa using hsum_q_le)
    (by dsimp [u_sum]; linarith) (by dsimp [u_sum]; linarith)
  have hsum_eq : (∑ τ : V → Bool,
      configWeight (fun v ↦ boolProbWeight (thinSurviveProb H p mStar v)) τ *
        (if thresh ≤ (#(Finset.univ.filter fun v : V ↦ τ v = false) : ℝ) then (1 : ℝ) else 0)) =
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin n → Bool ↦
          (∑ i : Fin n, q i * (1 : ℝ)) + u_sum ≤ ∑ i : Fin n, if ω i then (1 : ℝ) else 0),
        configWeight (fun i ↦ boolProbWeight (q i)) ω := by
    rw [← Fintype.sum_equiv φ _ _ fun ω ↦ by rw [hcw_eq ω, hcount_eq ω]]
    simp_rw [show ∀ ω : Fin n → Bool,
      (thresh ≤ ∑ i : Fin n, if ω i then (1 : ℝ) else 0) ↔
        ((∑ i : Fin n, q i * (1 : ℝ)) + u_sum ≤ ∑ i : Fin n, if ω i then (1 : ℝ) else 0) from
      fun ω ↦ by simp [u_sum, mul_one], Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> simp
  have hexp_le : - u_sum ^ 2 / (4 * (A / 2) + 2 * 1 * u_sum) ≤ - L := by
    have hu_lo : 63 * A + 8 * L ≤ u_sum := by dsimp [u_sum]; linarith
    have hu_hi : u_sum ≤ 64 * A + 8 * L := by dsimp [u_sum]; linarith
    have hden_le : 4 * (A / 2) + 2 * 1 * u_sum ≤ 130 * A + 16 * L := by linarith
    have hdiv : L ≤ u_sum ^ 2 / (4 * (A / 2) + 2 * 1 * u_sum) := by
      rw [le_div_iff₀ (by linarith)]
      exact (mul_le_mul_of_nonneg_left hden_le (by positivity)).trans
        (by nlinarith [sq_nonneg A, sq_nonneg L])
    rw [neg_div]; exact neg_le_neg hdiv
  change weightedPiProb w
      (fun f ↦ thresh ≤ (#(Finset.univ.filter fun v : V ↦ f (Sum.inr v) = false) : ℝ)) ≤
    Real.exp (- L)
  rw [hred, hsum_eq]; exact htail.trans (Real.exp_le_exp.mpr hexp_le)

end TailFinHelpers

end ConcentrationTailBounds

end TauCeti.UniformHypergraph
