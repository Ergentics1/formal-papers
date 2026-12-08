module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.Hypergraph.WastefulColoring.IterativeNibble
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Molloy–Reed List-Edge-Coloring Bound for Linear Uniform Hypergraphs

This module formalizes the analytic Molloy–Reed upper-bound function `molloyReedPsi`, its
monotonicity and conditional matching transfers, base cases and hypothesis-sharpness
counterexamples, the Molloy–Reed theorem (2000, Theorem 1), and downstream interfaces for both
`TauCeti.UniformHypergraph` and `Hypergraph`:

1. **Analytic threshold `molloyReedPsi` and conditional transfers
   (`def:hg-molloy-reed-psi`, `prop:hg-molloy-reed-psi-mono`)**:
   - `molloyReedPsi k c x := x + c * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4`, with definitional
     unfolding `molloyReedPsi_def`, boundary evaluation `molloyReedPsi_one`, `molloyReedPsi_zero`,
     lower bounds `self_le_molloyReedPsi` / `one_le_molloyReedPsi`, strict monotonicity
     `strictMonoOn_molloyReedPsi` on `Set.Ici 1` for `0 ≤ c`, and unconditional transfers
     `listChromaticIndex_le_molloyReedPsi_of_le` and
     `exists_isEdgeMatching_card_ge_of_listChromaticIndex_le`.
2. **Base cases and hypothesis-sharpness counterexamples
   (`prop:hg-molloy-reed-base-and-sharpness`)**:
   - Base cases `molloyReed_bound_of_k_le_one` (`k ≤ 1`) and `molloyReed_bound_of_maxDegree_eq_one`
     (`Δ = 1`).
   - Sharpness of `c > 0`: `molloyReed_sharpness_c_zero_fin_three` on `complete 2 (Fin 3)` and
     `molloyReed_sharpness_c_zero_fano` on `fanoHypergraph`.
   - Sharpness of linearity (`G.IsLinear`): `molloyReed_sharpness_not_isLinear` constructing
     padded multi-triangles of arbitrary uniformity `k ≥ 3` whose list chromatic index `(3 / 2) Δ`
     asymptotically exceeds `molloyReedPsi k c Δ`.
3. **Molloy–Reed theorem and downstream interfaces
   (`thm:hg-molloy-reed`, `cor:hg-molloy-reed-interfaces`)**:
   - `molloyReed_listChromaticIndex_le` (Molloy and Reed 2000, Theorem 1).
   - Universe-polymorphic `molloyReed_listChromaticIndex_le_fintype`, monotone-substituted
     `molloyReed_listChromaticIndex_le_psi`, pigeonhole matching lower bound
     `molloyReed_exists_isEdgeMatching_card_ge`, and set-based bridge
     `Hypergraph.molloyReed_listChromaticIndex_le`.

## Main declarations

- `TauCeti.UniformHypergraph.molloyReedPsi`, `molloyReedPsi_def`, `molloyReedPsi_one`,
  `molloyReedPsi_zero`, `self_le_molloyReedPsi`, `one_le_molloyReedPsi`,
  `strictMonoOn_molloyReedPsi`, `monotoneOn_molloyReedPsi`,
  `listChromaticIndex_le_molloyReedPsi_of_le`,
  `exists_isEdgeMatching_card_ge_of_listChromaticIndex_le`.
- `TauCeti.UniformHypergraph.isLinear_of_le_two`, `molloyReed_bound_of_k_le_one`,
  `molloyReed_bound_of_maxDegree_eq_one`, `molloyReed_sharpness_c_zero_fin_three`,
  `molloyReed_sharpness_c_zero_fano`, `molloyReed_sharpness_not_isLinear`.
- `TauCeti.UniformHypergraph.molloyReed_listChromaticIndex_le`.
- `TauCeti.UniformHypergraph.molloyReed_listChromaticIndex_le_fintype`,
  `TauCeti.UniformHypergraph.molloyReed_listChromaticIndex_le_psi`,
  `TauCeti.UniformHypergraph.molloyReed_exists_isEdgeMatching_card_ge`,
  `Hypergraph.molloyReed_listChromaticIndex_le`.
-/

@[expose] public section

open Finset
open scoped Hypergraph

namespace TauCeti.UniformHypergraph

/-! ### 1. Analytic Threshold Function `molloyReedPsi` and Monotonicity -/

section MolloyReedPsi

/-- The Molloy–Reed upper-bound function
`ψ_{k, c}(x) = x + c * x ^ (1 - 1 / k) * (log x) ^ 4`. -/
noncomputable def molloyReedPsi (k : ℕ) (c x : ℝ) : ℝ :=
  x + c * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4

/-- Definitional unfolding of `TauCeti.UniformHypergraph.molloyReedPsi`. -/
lemma molloyReedPsi_def (k : ℕ) (c x : ℝ) :
    molloyReedPsi k c x = x + c * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 := rfl

/-- At `x = 1`, `molloyReedPsi k c 1 = 1` for every `k : ℕ` and `c : ℝ`. -/
@[simp] theorem molloyReedPsi_one (k : ℕ) (c : ℝ) : molloyReedPsi k c 1 = 1 := by
  simp [molloyReedPsi_def]

/-- At `c = 0`, `molloyReedPsi k 0 x = x` for every `k : ℕ` and `x : ℝ`. -/
@[simp] theorem molloyReedPsi_zero (k : ℕ) (x : ℝ) : molloyReedPsi k 0 x = x := by
  simp [molloyReedPsi_def]

private lemma one_sub_inv_natCast_nonneg (k : ℕ) : (0 : ℝ) ≤ 1 - (k : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hk1
    linarith

/-- When `0 ≤ c` and `0 ≤ x`, `x ≤ molloyReedPsi k c x`. -/
theorem self_le_molloyReedPsi {k : ℕ} {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    x ≤ molloyReedPsi k c x := by
  rw [molloyReedPsi_def]
  have hrpow : 0 ≤ x ^ (1 - (k : ℝ)⁻¹) := Real.rpow_nonneg hx _
  have hlog4 : 0 ≤ (Real.log x) ^ 4 := by
    have hsq : (Real.log x) ^ 4 = ((Real.log x) ^ 2) ^ 2 := by ring
    rw [hsq]
    exact sq_nonneg _
  have hterm : 0 ≤ c * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 :=
    mul_nonneg (mul_nonneg hc hrpow) hlog4
  linarith

/-- When `0 ≤ c` and `1 ≤ x`, `1 ≤ molloyReedPsi k c x`. -/
theorem one_le_molloyReedPsi {k : ℕ} {c x : ℝ} (hc : 0 ≤ c) (hx : 1 ≤ x) :
    1 ≤ molloyReedPsi k c x :=
  hx.trans (self_le_molloyReedPsi hc (zero_le_one.trans hx))

/-- For fixed `k : ℕ` and `c ≥ 0`, `molloyReedPsi k c` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_molloyReedPsi (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    StrictMonoOn (molloyReedPsi k c) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : (1 : ℝ) ≤ x := hx
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxpos : 0 < x := zero_lt_one.trans_le hx1
  have hexp : (0 : ℝ) ≤ 1 - (k : ℝ)⁻¹ := one_sub_inv_natCast_nonneg k
  have hrpow_le : x ^ (1 - (k : ℝ)⁻¹) ≤ y ^ (1 - (k : ℝ)⁻¹) :=
    Real.rpow_le_rpow hx0 hxy.le hexp
  have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlog_le : Real.log x ≤ Real.log y := Real.log_le_log hxpos hxy.le
  have hlog4_le : (Real.log x) ^ 4 ≤ (Real.log y) ^ 4 :=
    pow_le_pow_left₀ hlog_nonneg hlog_le 4
  have hprod : x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 ≤
      y ^ (1 - (k : ℝ)⁻¹) * (Real.log y) ^ 4 :=
    mul_le_mul hrpow_le hlog4_le (pow_nonneg hlog_nonneg 4)
      (Real.rpow_nonneg (zero_le_one.trans hy) _)
  have hmul : c * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 ≤
      c * y ^ (1 - (k : ℝ)⁻¹) * (Real.log y) ^ 4 := by
    rw [mul_assoc c, mul_assoc c]
    exact mul_le_mul_of_nonneg_left hprod hc
  rw [molloyReedPsi_def, molloyReedPsi_def]
  linarith

/-- For fixed `k : ℕ` and `c ≥ 0`, `molloyReedPsi k c` is monotone on `[1, ∞)`. -/
theorem monotoneOn_molloyReedPsi (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    MonotoneOn (molloyReedPsi k c) (Set.Ici 1) :=
  (strictMonoOn_molloyReedPsi k hc).monotoneOn

/-- Monotonicity substitution for `molloyReedPsi`: any upper bound
`(G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c G.maxDegree` with `0 ≤ c` and
`1 ≤ G.maxDegree ≤ T` yields `(G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c T`. -/
theorem listChromaticIndex_le_molloyReedPsi_of_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : UniformHypergraph k V} {c T : ℝ} (hc : 0 ≤ c)
    (hdeg : 1 ≤ G.maxDegree) (hT : (G.maxDegree : ℝ) ≤ T)
    (hbound : (G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c G.maxDegree) :
    (G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c T := by
  have hx1 : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdeg
  have hmono := monotoneOn_molloyReedPsi k hc hx1 (hx1.trans hT) hT
  exact hbound.trans hmono

/-- Conditional matching lower bound from a list-chromatic-index upper bound: when
`G.edges.Nonempty`, `0 < B`, and `(G.listChromaticIndex : ℝ) ≤ B`, `G` admits a matching
`M ⊆ G.edges` with `(#G.edges : ℝ) / B ≤ (#M : ℝ)`. -/
theorem exists_isEdgeMatching_card_ge_of_listChromaticIndex_le {k : ℕ} {V : Type*}
    {G : UniformHypergraph k V} (hne : G.edges.Nonempty) {B : ℝ} (hB_pos : 0 < B)
    (hB : (G.listChromaticIndex : ℝ) ≤ B) :
    ∃ M ⊆ G.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
      (#G.edges : ℝ) / B ≤ (#M : ℝ) := by
  obtain ⟨h1, M, hM, hdisj, hcard⟩ := exists_isEdgeMatching_card_ge_of_listChromaticIndex hne
  have hchi_pos : (0 : ℝ) < (G.listChromaticIndex : ℝ) := by exact_mod_cast h1
  refine ⟨M, hM, hdisj, ?_⟩
  have hdiv : (#G.edges : ℝ) / B ≤ (#G.edges : ℝ) / (G.listChromaticIndex : ℝ) := by
    rw [div_le_div_iff₀ hB_pos hchi_pos]
    exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  exact hdiv.trans hcard

end MolloyReedPsi

/-! ### 2. Base Cases and Hypothesis-Sharpness Counterexamples (Standard Axioms) -/

section BaseAndSharpness

/-- Every `k`-uniform hypergraph with `k ≤ 2` is automatically linear. -/
theorem isLinear_of_le_two {k : ℕ} {V : Type*} (hk : k ≤ 2)
    (G : UniformHypergraph k V) : G.IsLinear := by
  classical
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  by_contra! hgt
  have hc₁ := G.edge_card e₁ he₁
  have hc₂ := G.edge_card e₂ he₂
  have hsub₁ : e₁ ∩ e₂ = e₁ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hsub₂ : e₁ ∩ e₂ = e₂ :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (hsub₁.symm.trans hsub₂)

/-- Base case `k ≤ 1` (standard axioms): every `k`-uniform hypergraph (`k ≤ 1`) with
`1 ≤ G.maxDegree` satisfies `(G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c G.maxDegree` for all
`c ≥ 0`. -/
theorem molloyReed_bound_of_k_le_one {k : ℕ} (hk : k ≤ 1) {c : ℝ} (hc : 0 ≤ c)
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
    (hdeg : 1 ≤ G.maxDegree) :
    (G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c G.maxDegree := by
  have h1 : (G.listChromaticIndex : ℝ) ≤ 1 := by
    exact_mod_cast listChromaticIndex_le_one_of_k_le_one hk
  have hdegR : (1 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hdeg
  exact h1.trans (hdegR.trans (self_le_molloyReedPsi hc (zero_le_one.trans hdegR)))

/-- Base case `G.maxDegree = 1` (standard axioms): every `k`-uniform hypergraph with
`G.maxDegree = 1` satisfies `(G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c G.maxDegree` (`= 1`)
for all `0 ≤ c`. -/
theorem molloyReed_bound_of_maxDegree_eq_one {k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
    (hdeg : G.maxDegree = 1) :
    (G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c G.maxDegree := by
  have h1 : (G.listChromaticIndex : ℝ) ≤ 1 := by
    exact_mod_cast listChromaticIndex_le_one_of_maxDegree_le_one hdeg.le
  rw [hdeg, Nat.cast_one]
  exact h1.trans (one_le_molloyReedPsi hc le_rfl)

/-- Sharpness of `c > 0` on `K_3` (`complete 2 (Fin 3)`): `complete 2 (Fin 3)` is `2`-uniform,
linear, has `maxDegree = 2`, and has `listChromaticIndex = 3`, so
`molloyReedPsi 2 0 2 = 2 < 3 = (complete 2 (Fin 3)).listChromaticIndex`. -/
theorem molloyReed_sharpness_c_zero_fin_three :
    (complete 2 (Fin 3)).IsLinear ∧
      (complete 2 (Fin 3)).maxDegree = 2 ∧
      (complete 2 (Fin 3)).listChromaticIndex = 3 ∧
      molloyReedPsi 2 0 (complete 2 (Fin 3)).maxDegree <
        ((complete 2 (Fin 3)).listChromaticIndex : ℝ) := by
  refine ⟨isLinear_of_le_two (by decide) _, maxDegree_complete_two_fin_three,
    listChromaticIndex_complete_two_fin_three, ?_⟩
  rw [maxDegree_complete_two_fin_three, listChromaticIndex_complete_two_fin_three,
    molloyReedPsi_zero]
  norm_num

/-- Sharpness of `c > 0` for `k = 3` on the Fano plane `fanoHypergraph`: `fanoHypergraph` is
linear with `maxDegree = 3` and `listChromaticIndex = 7`, so
`molloyReedPsi 3 0 3 = 3 < 7 = fanoHypergraph.listChromaticIndex`. -/
theorem molloyReed_sharpness_c_zero_fano :
    fanoHypergraph.IsLinear ∧
      fanoHypergraph.maxDegree = 3 ∧
      fanoHypergraph.listChromaticIndex = 7 ∧
      molloyReedPsi 3 0 fanoHypergraph.maxDegree < (fanoHypergraph.listChromaticIndex : ℝ) := by
  refine ⟨isLinear_fanoHypergraph, maxDegree_fanoHypergraph, listChromaticIndex_fanoHypergraph, ?_⟩
  rw [maxDegree_fanoHypergraph, listChromaticIndex_fanoHypergraph, molloyReedPsi_zero]
  norm_num

private def paddedTriangleEdge (k t : ℕ) (i : Fin 3) (j : Fin t) :
    Finset (Fin 3 ⊕ Fin 3 × Fin t × Fin (k - 2)) :=
  ((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
    (Finset.univ : Finset (Fin (k - 2))).map
      ⟨fun r ↦ Sum.inr (i, j, r),
        fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2⟩

private lemma mem_paddedTriangleEdge_inl {k t : ℕ} {i : Fin 3} {j : Fin t} {x : Fin 3} :
    Sum.inl x ∈ paddedTriangleEdge k t i j ↔ x ≠ i := by
  simp [paddedTriangleEdge]

private lemma mem_paddedTriangleEdge_inr {k t : ℕ} {i i₀ : Fin 3} {j j₀ : Fin t}
    {r₀ : Fin (k - 2)} :
    Sum.inr (i₀, j₀, r₀) ∈ paddedTriangleEdge k t i j ↔ i₀ = i ∧ j₀ = j := by
  simp only [paddedTriangleEdge, Finset.mem_union, Finset.mem_map, Finset.mem_univ,
    true_and, Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    have h := Prod.mk.inj (Sum.inr.inj ha)
    exact ⟨h.1.symm, (Prod.mk.inj h.2).1.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨r₀, rfl⟩

private lemma card_paddedTriangleEdge {k t : ℕ} (hk : 3 ≤ k) (i : Fin 3) (j : Fin t) :
    #(paddedTriangleEdge k t i j) = k := by
  have hdisj : Disjoint
      (((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inl, Sum.inl_injective⟩)
      ((Finset.univ : Finset (Fin (k - 2))).map
        ⟨fun r ↦ Sum.inr (i, j, r),
          fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2⟩) := by
    rw [Finset.disjoint_left]
    simp
  rw [paddedTriangleEdge, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

private lemma paddedTriangleEdge_inj {k t : ℕ} (hk : 3 ≤ k) :
    Function.Injective (fun p : Fin 3 × Fin t ↦ paddedTriangleEdge k t p.1 p.2) := by
  intro p₁ p₂ hEq
  dsimp only at hEq
  let r₀ : Fin (k - 2) := ⟨0, by omega⟩
  have hmem : Sum.inr (p₁.1, p₁.2, r₀) ∈ paddedTriangleEdge k t p₂.1 p₂.2 := by
    rw [← hEq]
    exact mem_paddedTriangleEdge_inr.mpr ⟨rfl, rfl⟩
  obtain ⟨hi, hj⟩ := mem_paddedTriangleEdge_inr.mp hmem
  exact Prod.ext hi hj

private def paddedTriangleHypergraph (k t : ℕ) (hk : 3 ≤ k) :
    UniformHypergraph k (Fin 3 ⊕ Fin 3 × Fin t × Fin (k - 2)) where
  edges := (Finset.univ : Finset (Fin 3 × Fin t)).image fun p ↦ paddedTriangleEdge k t p.1 p.2
  edge_card _ he := by
    rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
    exact card_paddedTriangleEdge hk p.1 p.2

private lemma card_edges_paddedTriangleHypergraph {k t : ℕ} (hk : 3 ≤ k) :
    #(paddedTriangleHypergraph k t hk).edges = 3 * t := by
  change #((Finset.univ : Finset (Fin 3 × Fin t)).image _) = 3 * t
  rw [Finset.card_image_of_injective _ (paddedTriangleEdge_inj hk), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma degree_paddedTriangleHypergraph_inl {k t : ℕ} (hk : 3 ≤ k) (x : Fin 3) :
    (paddedTriangleHypergraph k t hk).degree (Sum.inl x) = 2 * t := by
  have hinc : (paddedTriangleHypergraph k t hk).incEdges (Sum.inl x) =
      (((Finset.univ : Finset (Fin 3)).erase x) ×ˢ (Finset.univ : Finset (Fin t))).image
        (fun p ↦ paddedTriangleEdge k t p.1 p.2) := by
    ext e
    simp only [mem_incEdges_iff, paddedTriangleHypergraph, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_product, Finset.mem_erase]
    constructor
    · rintro ⟨⟨⟨i, j⟩, rfl⟩, hx⟩
      exact ⟨(i, j), ⟨⟨(mem_paddedTriangleEdge_inl.mp hx).symm, trivial⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨i, j⟩, ⟨⟨hix, _⟩, _⟩, rfl⟩
      exact ⟨⟨(i, j), rfl⟩, mem_paddedTriangleEdge_inl.mpr hix.symm⟩
  rw [degree_def, hinc, Finset.card_image_of_injective _ (paddedTriangleEdge_inj hk),
    Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

private lemma degree_paddedTriangleHypergraph_inr {k t : ℕ} (hk : 3 ≤ k) (i₀ : Fin 3)
    (j₀ : Fin t) (r₀ : Fin (k - 2)) :
    (paddedTriangleHypergraph k t hk).degree (Sum.inr (i₀, j₀, r₀)) = 1 := by
  have hinc : (paddedTriangleHypergraph k t hk).incEdges (Sum.inr (i₀, j₀, r₀)) =
      {paddedTriangleEdge k t i₀ j₀} := by
    ext e
    simp only [mem_incEdges_iff, paddedTriangleHypergraph, Finset.mem_image, Finset.mem_univ,
      true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨i, j⟩, rfl⟩, hmem⟩
      obtain ⟨rfl, rfl⟩ := mem_paddedTriangleEdge_inr.mp hmem
      rfl
    · rintro rfl
      exact ⟨⟨(i₀, j₀), rfl⟩, mem_paddedTriangleEdge_inr.mpr ⟨rfl, rfl⟩⟩
  rw [degree_def, hinc, Finset.card_singleton]

private lemma maxDegree_paddedTriangleHypergraph {k t : ℕ} (hk : 3 ≤ k) (ht : 1 ≤ t) :
    (paddedTriangleHypergraph k t hk).maxDegree = 2 * t := by
  refine le_antisymm ((paddedTriangleHypergraph k t hk).maxDegree_le_of_forall_degree_le fun v ↦
    ?_) ?_
  · rcases v with x | ⟨i₀, j₀, r₀⟩
    · rw [degree_paddedTriangleHypergraph_inl]
    · rw [degree_paddedTriangleHypergraph_inr]
      omega
  · simpa only [degree_paddedTriangleHypergraph_inl hk 0] using
      (paddedTriangleHypergraph k t hk).degree_le_maxDegree (Sum.inl 0)

private lemma not_isLinear_paddedTriangleHypergraph {k t : ℕ} (hk : 3 ≤ k) (ht : 2 ≤ t) :
    ¬ (paddedTriangleHypergraph k t hk).IsLinear := by
  intro hlin
  let j₀ : Fin t := ⟨0, by omega⟩
  let j₁ : Fin t := ⟨1, by omega⟩
  have hjne : j₀ ≠ j₁ := by simp [j₀, j₁, Fin.ext_iff]
  let e₀ := paddedTriangleEdge k t 0 j₀
  let e₁ := paddedTriangleEdge k t 0 j₁
  have he₀ : e₀ ∈ (paddedTriangleHypergraph k t hk).edges :=
    Finset.mem_image.mpr ⟨(0, j₀), Finset.mem_univ _, rfl⟩
  have he₁ : e₁ ∈ (paddedTriangleHypergraph k t hk).edges :=
    Finset.mem_image.mpr ⟨(0, j₁), Finset.mem_univ _, rfl⟩
  have hene : e₀ ≠ e₁ :=
    fun h ↦ hjne (congrArg Prod.snd (@paddedTriangleEdge_inj k t hk (0, j₀) (0, j₁) h))
  have hsub : ({Sum.inl 1, Sum.inl 2} :
      Finset (Fin 3 ⊕ Fin 3 × Fin t × Fin (k - 2))) ⊆ e₀ ∩ e₁ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_inter.mpr
        ⟨mem_paddedTriangleEdge_inl.mpr (by decide), mem_paddedTriangleEdge_inl.mpr (by decide)⟩
    · exact Finset.mem_inter.mpr
        ⟨mem_paddedTriangleEdge_inl.mpr (by decide), mem_paddedTriangleEdge_inl.mpr (by decide)⟩
  have h2 : 2 ≤ #(e₀ ∩ e₁) := by
    have hp : ({Sum.inl 1, Sum.inl 2} :
        Finset (Fin 3 ⊕ Fin 3 × Fin t × Fin (k - 2))).card = 2 :=
      Finset.card_pair (by simp)
    exact hp.symm.trans_le (Finset.card_le_card hsub)
  have hle1 := hlin.card_inter_le_one he₀ he₁ hene
  omega

private lemma card_edges_le_chromaticIndex_of_not_disjoint {k : ℕ} {V : Type*}
    {H : UniformHypergraph k V}
    (hnd : ∀ ⦃e₁⦄, e₁ ∈ H.edges → ∀ ⦃e₂⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → ¬ Disjoint e₁ e₂) :
    #H.edges ≤ H.chromaticIndex := by
  classical
  obtain ⟨c, hc_lt, hc⟩ := H.isEdgeColorable_chromaticIndex
  have hinj : Set.InjOn c (H.edges : Set (Finset V)) := fun e₁ he₁ e₂ he₂ hEq ↦
    by_contra fun hne ↦ hc he₁ he₂ hne (hnd he₁ he₂ hne) hEq
  have hsub : H.edges.image c ⊆ Finset.range H.chromaticIndex := fun _ hn ↦
    let ⟨e, he, hEq⟩ := Finset.mem_image.mp hn
    hEq ▸ Finset.mem_range.mpr (hc_lt e he)
  exact (Finset.card_image_of_injOn hinj).symm.trans_le
    ((Finset.card_le_card hsub).trans_eq (Finset.card_range _))

private lemma listChromaticIndex_paddedTriangleHypergraph {k t : ℕ} (hk : 3 ≤ k) :
    (paddedTriangleHypergraph k t hk).listChromaticIndex = 3 * t := by
  refine le_antisymm
    ((paddedTriangleHypergraph k t hk).listChromaticIndex_le_card_edges.trans_eq
      (card_edges_paddedTriangleHypergraph hk)) ?_
  refine (card_edges_paddedTriangleHypergraph hk).symm.trans_le ?_
  refine (card_edges_le_chromaticIndex_of_not_disjoint fun e₁ he₁ e₂ he₂ _ ↦ ?_).trans
    (paddedTriangleHypergraph k t hk).chromaticIndex_le_listChromaticIndex
  rcases Finset.mem_image.mp he₁ with ⟨⟨i₁, j₁⟩, _, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨⟨i₂, j₂⟩, _, rfl⟩
  refine Finset.not_disjoint_iff.mpr ?_
  let A : Finset (Fin 3) := (Finset.univ : Finset (Fin 3)).erase i₁
  let B : Finset (Fin 3) := (Finset.univ : Finset (Fin 3)).erase i₂
  have hsum : #(A ∩ B) + #(A ∪ B) = #A + #B := Finset.card_inter_add_card_union A B
  have hA : #A = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hB : #B = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hU : #(A ∪ B) ≤ 3 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #(A ∩ B))
  rcases Finset.mem_inter.mp hx with ⟨hx₁, hx₂⟩
  exact ⟨Sum.inl x, mem_paddedTriangleEdge_inl.mpr (Finset.mem_erase.mp hx₁).1,
    mem_paddedTriangleEdge_inl.mpr (Finset.mem_erase.mp hx₂).1⟩

/-- Sharpness of linearity (`G.IsLinear`, standard axioms): for every `k ≥ 3` and every `c : ℝ`,
there exist a nonempty finite vertex set `Fin n` and a non-linear `k`-uniform hypergraph `G` on
`Fin n` with `1 ≤ G.maxDegree` such that `molloyReedPsi k c G.maxDegree < G.listChromaticIndex`. -/
theorem molloyReed_sharpness_not_isLinear {k : ℕ} (hk : 3 ≤ k) (c : ℝ) :
    ∃ (n : ℕ) (_ : NeZero n) (G : UniformHypergraph k (Fin n)),
      1 ≤ G.maxDegree ∧ ¬ G.IsLinear ∧
        molloyReedPsi k c G.maxDegree < (G.listChromaticIndex : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hinv_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
  have ho := isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) hinv_pos
  let ε : ℝ := 1 / (4 * (|c| + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (ho.bound hε_pos)
  let t : ℕ := max 2 (Nat.ceil X + 1)
  have ht2 : 2 ≤ t := le_max_left 2 _
  have ht1 : 1 ≤ t := by omega
  let x : ℝ := (2 * t : ℕ)
  have hx1 : 1 ≤ x := by
    dsimp only [x]
    exact_mod_cast (by omega : 1 ≤ 2 * t)
  have hx_pos : 0 < x := zero_lt_one.trans_le hx1
  have hXt : X ≤ (t : ℝ) :=
    (Nat.le_ceil X).trans (by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 2 _))
  have hXx : X ≤ x := hXt.trans (by
    dsimp only [x]
    exact_mod_cast (by omega : t ≤ 2 * t))
  have hbound : ‖(Real.log x) ^ ((4 : ℕ) : ℝ)‖ ≤ ε * ‖x ^ (k : ℝ)⁻¹‖ := hX x hXx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hrpow_nn : 0 ≤ x ^ (k : ℝ)⁻¹ := Real.rpow_nonneg hx_pos.le _
  have hlog4_le : (Real.log x) ^ (4 : ℕ) ≤ ε * x ^ (k : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast]
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog_nn _),
      Real.norm_of_nonneg hrpow_nn] using hbound
  have hrpow1_nn : 0 ≤ x ^ (1 - (k : ℝ)⁻¹) := Real.rpow_nonneg hx_pos.le _
  have hlog4_nn : 0 ≤ (Real.log x) ^ 4 := pow_nonneg hlog_nn 4
  have hterm1 : c * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 ≤
      |c| * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self c) hrpow1_nn) hlog4_nn
  have hterm2 : |c| * x ^ (1 - (k : ℝ)⁻¹) * (Real.log x) ^ 4 ≤
      |c| * x ^ (1 - (k : ℝ)⁻¹) * (ε * x ^ (k : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_left hlog4_le (mul_nonneg (abs_nonneg c) hrpow1_nn)
  have hrpow_add : x ^ (1 - (k : ℝ)⁻¹) * x ^ (k : ℝ)⁻¹ = x := by
    rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
  have hcε : |c| * ε ≤ 1 / 4 := by
    dsimp only [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  have hterm3 : |c| * x ^ (1 - (k : ℝ)⁻¹) * (ε * x ^ (k : ℝ)⁻¹) = (|c| * ε) * x := by
    calc |c| * x ^ (1 - (k : ℝ)⁻¹) * (ε * x ^ (k : ℝ)⁻¹)
        = (|c| * ε) * (x ^ (1 - (k : ℝ)⁻¹) * x ^ (k : ℝ)⁻¹) := by ring
      _ = (|c| * ε) * x := by rw [hrpow_add]
  have hpsi_lt : molloyReedPsi k c x < (3 * t : ℕ) := by
    rw [molloyReedPsi_def]
    have hmul_x : (|c| * ε) * x ≤ (1 / 4 : ℝ) * x :=
      mul_le_mul_of_nonneg_right hcε hx_pos.le
    have hx_cast : x = 2 * (t : ℝ) := by
      dsimp only [x]
      push_cast
      ring
    have h3t_cast : ((3 * t : ℕ) : ℝ) = 3 * (t : ℝ) := by
      push_cast
      ring
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
    linarith [hterm1, hterm2, hterm3, hmul_x]
  let V₀ := Fin 3 ⊕ Fin 3 × Fin t × Fin (k - 2)
  let G₀ := paddedTriangleHypergraph k t hk
  let n := Fintype.card V₀
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let φ : V₀ ≃ Fin n := Fintype.equivFin V₀
  let G := G₀.mapEquiv φ
  have hdeg_eq : G.maxDegree = G₀.maxDegree := (G₀.isoMapEquiv φ).maxDegree_eq.symm
  have hlci_eq : G.listChromaticIndex = G₀.listChromaticIndex := listChromaticIndex_mapEquiv φ G₀
  refine ⟨n, hn, G, ?_, ?_, ?_⟩
  · rw [hdeg_eq, maxDegree_paddedTriangleHypergraph hk ht1]
    omega
  · rw [isLinear_mapEquiv_iff]
    exact not_isLinear_paddedTriangleHypergraph hk ht2
  · rw [hdeg_eq, maxDegree_paddedTriangleHypergraph hk ht1, hlci_eq,
      listChromaticIndex_paddedTriangleHypergraph hk]
    exact hpsi_lt

end BaseAndSharpness

/-! ### 3. Molloy–Reed Theorem (2000, Theorem 1) -/

section MolloyReedTheorem

/-- **Molloy--Reed Theorem (2000, Theorem 1)**: for every `k : ℕ`, there exists a constant `c ≥ 0`
depending only on `k` such that every finite `k`-uniform linear hypergraph `G` with maximum degree
`Δ = G.maxDegree ≥ 1` satisfies `χ'_ℓ(G) ≤ Δ + c * Δ ^ (1 - 1 / k) * (log Δ) ^ 4`. -/
theorem molloyReed_listChromaticIndex_le (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {n : ℕ} [NeZero n] (G : UniformHypergraph k (Fin n)),
        G.IsLinear → 1 ≤ G.maxDegree →
          (G.listChromaticIndex : ℝ) ≤
            (G.maxDegree : ℝ) +
              c * (G.maxDegree : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (G.maxDegree : ℝ)) ^ 4 := by
  refine ⟨molloyReedConst k, molloyReedConst_nonneg k, fun {n} _ G hlin hdeg ↦ ?_⟩
  rcases le_or_gt k 1 with hk1 | hk2
  · exact molloyReed_bound_of_k_le_one hk1 (molloyReedConst_nonneg k) G hdeg
  · rcases eq_or_lt_of_le hdeg with hdeg1 | hdeg2
    · exact molloyReed_bound_of_maxDegree_eq_one (molloyReedConst_nonneg k) G hdeg1.symm
    · exact listChromaticIndex_le_of_two_le hk2 hlin hdeg2

end MolloyReedTheorem

/-! ### 4. Downstream Interfaces -/

section MolloyReedCorollaries

/-- Universe-polymorphic Molloy–Reed bound for any finite nonempty vertex type `V : Type u`. -/
theorem molloyReed_listChromaticIndex_le_fintype.{u} (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V),
        G.IsLinear → 1 ≤ G.maxDegree →
          (G.listChromaticIndex : ℝ) ≤
            (G.maxDegree : ℝ) +
              c * (G.maxDegree : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (G.maxDegree : ℝ)) ^ 4 := by
  obtain ⟨c, hc, hMR⟩ := molloyReed_listChromaticIndex_le k
  refine ⟨c, hc, fun {V} _ _ _ G hlin hdeg ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn : NeZero n := ⟨Fintype.card_ne_zero⟩
  let φ : V ≃ Fin n := Fintype.equivFin V
  let G' : UniformHypergraph k (Fin n) := G.mapEquiv φ
  have hdeg_eq : G'.maxDegree = G.maxDegree := (G.isoMapEquiv φ).maxDegree_eq.symm
  have hlci_eq : G'.listChromaticIndex = G.listChromaticIndex := listChromaticIndex_mapEquiv φ G
  have hbound := hMR G' (hlin.mapEquiv φ) (hdeg_eq ▸ hdeg)
  simpa only [hdeg_eq, hlci_eq] using hbound

/-- Monotone-substituted Molloy–Reed bound: for every `k : ℕ`, there exists `c ≥ 0` such that
every `k`-uniform linear hypergraph `G` on `V : Type u` with `1 ≤ G.maxDegree` and
`(G.maxDegree : ℝ) ≤ T` satisfies `(G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c T`. -/
theorem molloyReed_listChromaticIndex_le_psi.{u} (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
        {T : ℝ}, G.IsLinear → 1 ≤ G.maxDegree → (G.maxDegree : ℝ) ≤ T →
          (G.listChromaticIndex : ℝ) ≤ molloyReedPsi k c T := by
  obtain ⟨c, hc, hMR⟩ := molloyReed_listChromaticIndex_le_fintype.{u} k
  exact ⟨c, hc, fun {V} _ _ _ G {T} hlin hdeg hT ↦
    listChromaticIndex_le_molloyReedPsi_of_le hc hdeg hT (hMR G hlin hdeg)⟩

/-- Molloy–Reed matching lower bound: for every `k : ℕ`, there exists `c ≥ 0` such that every
nonempty-edge `k`-uniform (`1 ≤ k`) linear hypergraph `G` on `V : Type u` with
`(G.maxDegree : ℝ) ≤ T` and `1 ≤ T` contains a matching `M ⊆ G.edges` with
`(#G.edges : ℝ) / molloyReedPsi k c T ≤ (#M : ℝ)`. -/
theorem molloyReed_exists_isEdgeMatching_card_ge.{u} (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {V : Type u} [Fintype V] [Nonempty V] [DecidableEq V] (G : UniformHypergraph k V)
        {T : ℝ}, G.edges.Nonempty → 1 ≤ k → G.IsLinear →
          (G.maxDegree : ℝ) ≤ T → 1 ≤ T →
            ∃ M ⊆ G.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
              (#G.edges : ℝ) / molloyReedPsi k c T ≤ (#M : ℝ) := by
  obtain ⟨c, hc, hpsi⟩ := molloyReed_listChromaticIndex_le_psi.{u} k
  refine ⟨c, hc, fun {V} _ _ _ G {T} hne hk hlin hT hT1 ↦ ?_⟩
  have hdeg : 1 ≤ G.maxDegree := one_le_maxDegree hne hk
  have hpsi_pos : 0 < molloyReedPsi k c T := zero_lt_one.trans_le (one_le_molloyReedPsi hc hT1)
  exact exists_isEdgeMatching_card_ge_of_listChromaticIndex_le hne hpsi_pos
    (hpsi G hlin hdeg hT)

end MolloyReedCorollaries

end TauCeti.UniformHypergraph

namespace Hypergraph

section MolloyReedBridge

/-- **Molloy–Reed Theorem for set-based `Hypergraph V`**: for every `k : ℕ`, there exists `c ≥ 0`
such that every `k`-uniform linear hypergraph `H : Hypergraph V` with finite nonempty vertex set
`V(H)` and `1 ≤ H.maxDegree` satisfies
`(H.listChromaticIndex : ℝ) ≤ H.maxDegree + c * H.maxDegree ^ (1 - k⁻¹) * (log H.maxDegree) ^ 4`.
-/
theorem molloyReed_listChromaticIndex_le.{u} (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ {V : Type u} (H : Hypergraph V),
        V(H).Finite → V(H).Nonempty → H.IsUniform k → H.IsLinear → 1 ≤ H.maxDegree →
          (H.listChromaticIndex : ℝ) ≤
            (H.maxDegree : ℝ) +
              c * (H.maxDegree : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (H.maxDegree : ℝ)) ^ 4 := by
  obtain ⟨c, hc, hMR⟩ := TauCeti.UniformHypergraph.molloyReed_listChromaticIndex_le_fintype.{u} k
  refine ⟨c, hc, fun {V} H hV hV_ne hu hlin hdeg ↦ ?_⟩
  classical
  let s : Finset V := hV.toFinset
  obtain ⟨v₀, hv₀⟩ := hV_ne
  have hs_ne : Nonempty ↥s := ⟨⟨v₀, hV.mem_toFinset.mpr hv₀⟩⟩
  let valEmb : ↥s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let G : TauCeti.UniformHypergraph k ↥s :=
    { edges := Finset.univ.filter fun f : Finset ↥s ↦ ((f.map valEmb : Finset V) : Set V) ∈ E(H)
      edge_card := fun f hf ↦ by
        have heH : ((f.map valEmb : Finset V) : Set V) ∈ E(H) := (Finset.mem_filter.mp hf).2
        have hnc := hu.ncard_eq heH
        rwa [Set.ncard_coe_finset, Finset.card_map] at hnc }
  have hmap_mem : ∀ f : Finset ↥s, f ∈ G.edges ↔ ((f.map valEmb : Finset V) : Set V) ∈ E(H) :=
    fun f ↦ by simp [G]
  have hpull : ∀ {e : Set V}, e ∈ E(H) → ∃ f ∈ G.edges, ((f.map valEmb : Finset V) : Set V) = e :=
    fun {e} he ↦ by
      let f : Finset ↥s := s.attach.filter fun x ↦ (x : V) ∈ e
      have hset : ((f.map valEmb : Finset V) : Set V) = e := by
        ext x
        rw [Finset.coe_map]
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · rw [Set.mem_image] at hx
          rcases hx with ⟨⟨y, hy⟩, hyf, rfl⟩
          exact (Finset.mem_filter.mp (Finset.mem_coe.mp hyf)).2
        · rw [Set.mem_image]
          exact ⟨⟨x, hV.mem_toFinset.mpr (H.mem_vertexSet_of_mem_edgeSet he hx)⟩,
            Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx⟩), rfl⟩
      exact ⟨f, (hmap_mem f).mpr (hset ▸ he), hset⟩
  have hG_lin : G.IsLinear := by
    rw [TauCeti.UniformHypergraph.isLinear_iff]
    intro f₁ hf₁ f₂ hf₂ hne
    have hmap_ne : ((f₁.map valEmb : Finset V) : Set V) ≠ ((f₂.map valEmb : Finset V) : Set V) :=
      fun hEq ↦ hne ((Finset.mapEmbedding valEmb).injective (Finset.coe_injective hEq))
    have hsub : (((f₁ ∩ f₂).map valEmb : Finset V) : Set V) =
        ((f₁.map valEmb : Finset V) : Set V) ∩ ((f₂.map valEmb : Finset V) : Set V) := by
      simp only [Finset.coe_map, valEmb, Function.Embedding.coeFn_mk, Finset.coe_inter,
        Set.image_inter Subtype.val_injective]
    have hss : (((f₁ ∩ f₂).map valEmb : Finset V) : Set V).Subsingleton := by
      rw [hsub]
      exact hlin.inter_subsingleton ((hmap_mem f₁).mp hf₁) ((hmap_mem f₂).mp hf₂) hmap_ne
    have hnc := (Set.ncard_le_one (Finset.finite_toSet _)).mpr hss
    rwa [Set.ncard_coe_finset, Finset.card_map] at hnc
  have hdeg_eq : ∀ v : ↥s, G.degree v = H.degree v.1 := fun v ↦ by
    have himg : H.incEdges v.1 =
        (fun f : Finset ↥s ↦ ((f.map valEmb : Finset V) : Set V)) ''
          ((G.incEdges v : Finset (Finset ↥s)) : Set (Finset ↥s)) := by
      ext e
      simp only [mem_incEdges_iff, Set.mem_image, Finset.mem_coe,
        TauCeti.UniformHypergraph.mem_incEdges_iff, hmap_mem]
      constructor
      · rintro ⟨he, hv⟩
        obtain ⟨f, hfG, rfl⟩ := hpull he
        have hvf : v ∈ f := by
          simpa [valEmb] using hv
        exact ⟨f, ⟨(hmap_mem f).mp hfG, hvf⟩, rfl⟩
      · rintro ⟨f, ⟨hfH, hvf⟩, rfl⟩
        exact ⟨hfH, Finset.mem_coe.mpr (Finset.mem_map_of_mem valEmb hvf)⟩
    have hinj : Function.Injective (fun f : Finset ↥s ↦ ((f.map valEmb : Finset V) : Set V)) :=
      fun f₁ f₂ hEq ↦ (Finset.mapEmbedding valEmb).injective (Finset.coe_injective hEq)
    rw [degree_def, himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
      TauCeti.UniformHypergraph.degree_def]
  have hmax_eq : G.maxDegree = H.maxDegree := by
    have hset : H.degree '' V(H) =
        ((Finset.univ : Finset ↥s).image G.degree : Set ℕ) := by
      ext d
      simp only [Set.mem_image, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Subtype.exists, s, hV.mem_toFinset]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, hdeg_eq ⟨v, hV.mem_toFinset.mpr hv⟩⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, (hdeg_eq ⟨v, hV.mem_toFinset.mpr hv⟩).symm⟩
    refine le_antisymm ?_ ?_
    · refine G.maxDegree_le_of_forall_degree_le fun v ↦ ?_
      rw [hdeg_eq v]
      exact H.degree_le_maxDegree hV (hV.mem_toFinset.mp v.2)
    · rw [maxDegree_def, hset]
      refine csSup_le (Finset.coe_nonempty.mpr (Finset.univ_nonempty.image G.degree)) fun d hd ↦ ?_
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hd) with ⟨v, _, rfl⟩
      exact G.degree_le_maxDegree v
  have hlci_eq : G.listChromaticIndex = H.listChromaticIndex := by
    rw [← TauCeti.UniformHypergraph.toHypergraph_listChromaticIndex]
    have hE_eq : ∀ ℓ : ℕ, G.toHypergraph.IsEdgeListColorable ℓ ↔ H.IsEdgeListColorable ℓ := by
      have hbij : ∃ φ : E(G.toHypergraph) ≃ E(H),
          ∀ e₁ e₂ : E(G.toHypergraph), G.toHypergraph.lineGraph.Adj e₁ e₂ ↔
            H.lineGraph.Adj (φ e₁) (φ e₂) := by
        let toH : E(G.toHypergraph) → E(H) := fun e ↦
          let f := (G.edgesEquivToHypergraph.symm e).1
          ⟨((f.map valEmb : Finset V) : Set V), (hmap_mem f).mp
            (G.edgesEquivToHypergraph.symm e).2⟩
        have htoH_inj : Function.Injective toH := fun e₁ e₂ hEq ↦ by
          have hfEq : (G.edgesEquivToHypergraph.symm e₁).1 =
              (G.edgesEquivToHypergraph.symm e₂).1 :=
            (Finset.mapEmbedding valEmb).injective
              (Finset.coe_injective (congrArg Subtype.val hEq))
          exact G.edgesEquivToHypergraph.symm.injective (Subtype.ext hfEq)
        have htoH_surj : Function.Surjective toH := fun ⟨e, he⟩ ↦ by
          obtain ⟨f, hfG, hfe⟩ := hpull he
          refine ⟨G.edgesEquivToHypergraph ⟨f, hfG⟩, Subtype.ext ?_⟩
          simpa only [toH, Equiv.symm_apply_apply] using hfe
        let φ := Equiv.ofBijective toH ⟨htoH_inj, htoH_surj⟩
        refine ⟨φ, fun e₁ e₂ ↦ ?_⟩
        rw [lineGraph_adj, lineGraph_adj]
        refine and_congr (φ.injective.ne_iff.symm) ?_
        have hcoe : ∀ e : E(G.toHypergraph), ((φ e : Set V)) =
            (((G.edgesEquivToHypergraph.symm e).1.map valEmb : Finset V) : Set V) := fun _ ↦ rfl
        rw [hcoe e₁, hcoe e₂]
        have heq₁ : (e₁ : Set ↥s) = ((G.edgesEquivToHypergraph.symm e₁).1 : Set ↥s) := by
          simp
        have heq₂ : (e₂ : Set ↥s) = ((G.edgesEquivToHypergraph.symm e₂).1 : Set ↥s) := by
          simp
        rw [heq₁, heq₂]
        simp only [Finset.coe_map, valEmb, Function.Embedding.coeFn_mk,
          ← Set.image_inter Subtype.val_injective, Set.image_nonempty]
      obtain ⟨φ, hφ⟩ := hbij
      intro ℓ
      rw [isEdgeListColorable_iff, isEdgeListColorable_iff]
      constructor
      · intro hG L hL
        obtain ⟨c, hcL, hcprop⟩ := hG (fun e ↦ L (φ e)) fun e ↦ hL (φ e)
        refine ⟨fun e ↦ c (φ.symm e), fun e ↦ ?_, fun {e₁ e₂} hadj ↦ ?_⟩
        · simpa only [Equiv.apply_symm_apply] using hcL (φ.symm e)
        · exact hcprop ((hφ (φ.symm e₁) (φ.symm e₂)).mpr (by simpa using hadj))
      · intro hH L hL
        obtain ⟨c, hcL, hcprop⟩ := hH (fun e ↦ L (φ.symm e)) fun e ↦ hL (φ.symm e)
        refine ⟨fun e ↦ c (φ e), fun e ↦ ?_, fun {e₁ e₂} hadj ↦ ?_⟩
        · simpa only [Equiv.symm_apply_apply] using hcL (φ e)
        · exact hcprop ((hφ e₁ e₂).mp hadj)
    simp only [listChromaticIndex_def, hE_eq]
  have hMR_G := hMR G hG_lin (hmax_eq ▸ hdeg)
  rwa [hmax_eq, hlci_eq] at hMR_G

end MolloyReedBridge

end Hypergraph
