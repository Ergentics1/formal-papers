module

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.InformationTheory.Coding.ExpanderCode
public import Mathlib.InformationTheory.Hamming
public import TauCeti.InformationTheory.Coding.Matrix
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Tanner Codes and Sipser–Spielman Spectral Expansion

This module proves the one-sided and two-sided centered undirected Expander Mixing Lemmas
(`SimpleGraph.two_mul_card_edgeFinset_induce_le_of_adjEigenvalues_le` and
`SimpleGraph.two_mul_card_edgeFinset_induce_le_of_isSpectralExpander`), develops binary Tanner
codes (`InformationTheory.TannerCode`) on finite simple graphs, proves the one-sided and two-sided
Sipser–Spielman syndrome-expansion and minimum-distance theorems and the factored
Breuckmann–Eberhardt code-expansion bound, and provides non-vacuity and sharpness witnesses on
`K_8` with the `[7, 4, 3]` binary Hamming local code under standard Lean axioms.

## Main declarations

- **Centered Expander Mixing Lemma**:
  `SimpleGraph.two_mul_card_edgeFinset_induce_le_of_adjEigenvalues_le`,
  `SimpleGraph.two_mul_card_edgeFinset_induce_le_of_isSpectralExpander`,
  `SimpleGraph.IsSpectralExpander.two_mul_card_edgeFinset_induce_le`.
- **Tanner codes and rate bounds**:
  `InformationTheory.TannerCode`, `InformationTheory.TannerCode.portEdge`,
  `InformationTheory.TannerCode.parityCheckMatrix`, `InformationTheory.TannerCode.localRestrict`,
  `InformationTheory.TannerCode.localRestrict_apply`,
  `InformationTheory.TannerCode.mulVec_parityCheckMatrix_apply`,
  `InformationTheory.TannerCode.mem_checkedBy_iff`,
  `InformationTheory.TannerCode.finrank_checkedBy_ge`,
  `InformationTheory.TannerCode.finrank_checkedBy_rate_ge`.
- **Sipser–Spielman and Breuckmann–Eberhardt expansion**:
  `InformationTheory.TannerCode.sipserSpielmanExpansionCoeff`,
  `InformationTheory.TannerCode.sipserSpielmanExpansionCoeff_def`,
  `InformationTheory.TannerCode.sipserSpielmanGammaOne_eq`,
  `InformationTheory.TannerCode.isCodeExpanding_of_adjEigenvalues_le`,
  `InformationTheory.TannerCode.isCodeExpanding_of_adjEigenvalues_le_of_le_hammingMinDist`,
  `InformationTheory.TannerCode.isCodeExpanding_of_isSpectralExpander`,
  `InformationTheory.TannerCode.isCodeExpanding_of_isSpectralExpander_of_le_hammingMinDist`,
  `InformationTheory.TannerCode.isCodeExpanding_breuckmannEberhardt_of_adjEigenvalues_le`,
  `InformationTheory.TannerCode.isCodeExpanding_breuckmannEberhardt`,
  `InformationTheory.TannerCode.hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le`,
  `InformationTheory.TannerCode.hammingNorm_ge_of_mem_checkedBy`.
- **Witnesses on `K_8`**:
  `SimpleGraph.adjEigenvalues_top_fin_eight_zero`,
  `SimpleGraph.adjEigenvalues_top_fin_eight_of_pos`,
  `SimpleGraph.isSpectralExpander_top_fin_eight`,
  `InformationTheory.TannerCode.hamming743Matrix`,
  `InformationTheory.TannerCode.hamming743Matrix_apply`,
  `InformationTheory.TannerCode.three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix`,
  `InformationTheory.TannerCode.finrank_checkedBy_hamming743Matrix`,
  `InformationTheory.TannerCode.hammingMinDist_checkedBy_hamming743Matrix`,
  `InformationTheory.TannerCode.hammingK8`,
  `InformationTheory.TannerCode.finrank_checkedBy_hammingK8_ge`,
  `InformationTheory.TannerCode.real_finrank_checkedBy_hammingK8_ge`,
  `InformationTheory.TannerCode.six_le_hammingNorm_of_mem_checkedBy_hammingK8`,
  `InformationTheory.TannerCode.isCodeExpanding_hammingK8`,
  `InformationTheory.TannerCode.kFourCodeword`,
  `InformationTheory.TannerCode.kFourCodeword_mem_checkedBy`,
  `InformationTheory.TannerCode.kFourCodeword_ne_zero`,
  `InformationTheory.TannerCode.hammingNorm_kFourCodeword`,
  `InformationTheory.TannerCode.hammingNorm_kFourCodeword_eq_mul_card`,
  `InformationTheory.TannerCode.not_isCodeExpanding_hammingK8_of_le`,
  `InformationTheory.TannerCode.not_isCodeExpanding_hammingK8_three_fourteenth`,
  `InformationTheory.TannerCode.isCodeExpanding_hammingK8_iff_lt_three_fourteenth`.
-/

@[expose] public section

open Finset Function
open scoped Matrix

/-! ### 1. Centered Undirected Expander Mixing Lemma -/

namespace SimpleGraph

/-- **One-Sided Centered Undirected Expander Mixing Lemma**: for a `d`-regular finite simple
graph `G` on `V` whose nontrivial real adjacency eigenvalues (`0 < i`) satisfy
`G.adjEigenvalues i ≤ μ`, and any vertex subset `U : Finset V`,
`2 * #E(G[U]) ≤ ((d - μ) / |V|) * |U|^2 + μ * |U|`. -/
theorem two_mul_card_edgeFinset_induce_le_of_adjEigenvalues_le
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {μ : ℝ} (hreg : G.IsRegularOfDegree d)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (U : Finset V) :
    (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset ≤
      ((d : ℝ) - μ) / Fintype.card V * (#U : ℝ) ^ 2 + μ * (#U : ℝ) := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hadj_eq : PaperLib.Digraph.adjMatrix G.toDigraph ℝ = A := by
    classical ext x y; simp [A, SimpleGraph.adjMatrix_apply]
  have h2E : (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset = ∑ x ∈ U, ∑ y ∈ U, A x y := by
    rw [← hadj_eq, ← Digraph.natCast_card_interedges_eq_sum (R := ℝ) G.toDigraph U U,
      card_interedges_self_eq_two_mul_card_edgeFinset_induce]
    push_cast; rfl
  rcases isEmpty_or_nonempty V with hV | hV
  · have hU : U = ∅ := Finset.eq_empty_of_isEmpty U
    subst hU; rw [h2E]; simp
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  let n : ℝ := Fintype.card V
  let u : ℝ := #U
  have hrow_sum : ∀ x : V, ∑ y : V, A x y = (d : ℝ) := fun x ↦ by
    simpa [A, Matrix.mulVec, dotProduct, hreg.degree_eq x] using
      G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := x)
  have hcol_sum : ∀ y : V, ∑ x : V, A x y = (d : ℝ) := fun y ↦ by
    have hsym : ∑ x : V, A x y = ∑ x : V, A y x :=
      Finset.sum_congr rfl fun x _ ↦ by simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
    rw [hsym, hrow_sum y]
  by_cases hdμ : (d : ℝ) ≤ μ
  · have hA_nn : ∀ x y : V, 0 ≤ A x y := fun x y ↦ by
      dsimp only [A]; rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num
    have h2E_le : (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset ≤ u * (d : ℝ) := by
      rw [h2E]
      calc ∑ x ∈ U, ∑ y ∈ U, A x y
          ≤ ∑ x ∈ U, ∑ y : V, A x y := Finset.sum_le_sum fun x _ ↦
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun y _ _ ↦ hA_nn x y
        _ = ∑ _x ∈ U, (d : ℝ) := Finset.sum_congr rfl fun x _ ↦ hrow_sum x
        _ = u * (d : ℝ) := by simp [u]
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    have hu_le : u ≤ n := Nat.cast_le.mpr U.card_le_univ
    have hgap : 0 ≤ (μ - (d : ℝ)) * u * (n - u) / n :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) hu_nn) (by linarith)) hn_pos.le
    have hid : ((d : ℝ) - μ) / n * u ^ 2 + μ * u - u * (d : ℝ) =
        (μ - (d : ℝ)) * u * (n - u) / n := by dsimp only [n]; field_simp [hn0]; ring
    linarith
  push Not at hdμ
  let p : ℝ := u / n
  let f : V → ℝ := fun v ↦ (if v ∈ U then 1 else 0) - p
  have hf_sum : ∑ v : V, f v = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change u - n * (u / n) = 0; rw [mul_div_cancel₀ _ hn0, sub_self]
  have hf_sq : ∑ v : V, f v ^ 2 = u - u ^ 2 / n := by
    have hpt : ∀ v : V, f v ^ 2 = (1 - 2 * p) * (if v ∈ U then (1 : ℝ) else 0) + p ^ 2 := fun v ↦
      by dsimp only [f]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change (1 - 2 * p) * u + n * p ^ 2 = u - u ^ 2 / n
    dsimp only [p]; field_simp [hn0]; ring
  have hbil : (∑ x : V, ∑ y : V, A x y * f x * f y) =
      (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset - (d : ℝ) / n * u ^ 2 := by
    have hpt : ∀ x y : V, A x y * f x * f y =
        A x y * (if x ∈ U then 1 else 0) * (if y ∈ U then 1 else 0) -
          p * (A x y * (if x ∈ U then 1 else 0)) -
          p * (A x y * (if y ∈ U then 1 else 0)) + p ^ 2 * A x y := fun x y ↦ by
      dsimp only [f]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ x : V, ∑ y : V, A x y * (if x ∈ U then 1 else 0) * (if y ∈ U then 1 else 0)) =
        (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset := by
      have hinner : ∀ x : V,
          (∑ y : V, A x y * (if x ∈ U then 1 else 0) * (if y ∈ U then 1 else 0)) =
            if x ∈ U then ∑ y ∈ U, A x y else 0 := fun x ↦ by
        by_cases hx : x ∈ U
        · simp only [hx, ↓reduceIte, mul_one, mul_ite, mul_zero, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter]
        · simp [hx]
      simp_rw [hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, h2E]
    have h2 : (∑ x : V, ∑ y : V, p * (A x y * (if x ∈ U then 1 else 0))) = (d : ℝ) / n * u ^ 2 := by
      have hrow : ∀ x : V, (∑ y : V, p * (A x y * (if x ∈ U then 1 else 0))) =
          p * (d : ℝ) * (if x ∈ U then 1 else 0) := fun x ↦ by
        simp_rw [show ∀ y, p * (A x y * (if x ∈ U then 1 else 0)) =
            p * (if x ∈ U then 1 else 0) * A x y from fun _ ↦ by ring, ← Finset.mul_sum,
          hrow_sum x]; ring
      simp_rw [hrow, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      change p * (d : ℝ) * u = (d : ℝ) / n * u ^ 2; dsimp only [p]; field_simp [hn0]
    have h3 : (∑ x : V, ∑ y : V, p * (A x y * (if y ∈ U then 1 else 0))) = (d : ℝ) / n * u ^ 2 := by
      rw [Finset.sum_comm]
      have hcol : ∀ y : V, (∑ x : V, p * (A x y * (if y ∈ U then 1 else 0))) =
          p * (d : ℝ) * (if y ∈ U then 1 else 0) := fun y ↦ by
        simp_rw [show ∀ x, p * (A x y * (if y ∈ U then 1 else 0)) =
            p * (if y ∈ U then 1 else 0) * A x y from fun _ ↦ by ring, ← Finset.mul_sum,
          hcol_sum y]; ring
      simp_rw [hcol, ← Finset.mul_sum, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      change p * (d : ℝ) * u = (d : ℝ) / n * u ^ 2; dsimp only [p]; field_simp [hn0]
    have h4 : (∑ x : V, ∑ y : V, p ^ 2 * A x y) = (d : ℝ) / n * u ^ 2 := by
      simp_rw [← Finset.mul_sum, hrow_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change p ^ 2 * (n * (d : ℝ)) = (d : ℝ) / n * u ^ 2; dsimp only [p]; field_simp [hn0]
    rw [h1, h2, h3, h4]; ring
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
  let lam : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
  let T := A.toEuclideanLin
  have hT_symm : T.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
  have hb_eig : ∀ i : Fin (Fintype.card V), T (b i) = lam i • b i := fun i ↦ by
    have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e i) = lam i := by
      simp [Matrix.IsHermitian.eigenvalues, e, lam, adjEigenvalues_def]
    apply WithLp.ofLp_injective 2
    simpa [A, T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
      G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let ones : V → ℝ := Function.const V 1
  let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
  have hT_ones : T onesE = (d : ℝ) • onesE := by
    apply WithLp.ofLp_injective 2; ext v
    simp [A, T, Matrix.toLpLin_apply, onesE, ones, hreg.degree_eq v]
  have hones_orth : ∀ i : Fin (Fintype.card V), i ≠ i₀ → inner ℝ (b i) onesE = 0 := fun i hi0 ↦ by
    have hlt : lam i < (d : ℝ) :=
      (heig i (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))).trans_lt hdμ
    have h1 : lam i * inner ℝ (b i) onesE = (d : ℝ) * inner ℝ (b i) onesE := by
      calc lam i * inner ℝ (b i) onesE
          = inner ℝ (lam i • b i) onesE := by rw [inner_smul_left]; simp
        _ = inner ℝ (T (b i)) onesE := by rw [hb_eig i]
        _ = inner ℝ (b i) (T onesE) := hT_symm (b i) onesE
        _ = inner ℝ (b i) ((d : ℝ) • onesE) := by rw [hT_ones]
        _ = (d : ℝ) * inner ℝ (b i) onesE := by rw [inner_smul_right]
    exact (mul_eq_zero.mp (by linarith : (lam i - (d : ℝ)) * inner ℝ (b i) onesE = 0)).resolve_left
      (sub_ne_zero.mpr hlt.ne)
  have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
    conv_lhs => rw [← b.sum_repr' onesE]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
      (fun h ↦ absurd (Finset.mem_univ i₀) h)]
  have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := fun h0 ↦ by
    have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
    obtain ⟨v₀⟩ := hV
    have := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
    simp [onesE, ones] at this
  let fE : EuclideanSpace ℝ V := WithLp.toLp 2 f
  have hbf0 : inner ℝ (b i₀) fE = 0 := by
    have h0 : inner ℝ onesE fE = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
        ones, Function.const_apply, mul_one, fE] using hf_sum
    have h1 : inner ℝ onesE fE = inner ℝ (b i₀) onesE * inner ℝ (b i₀) fE := by
      conv_lhs => rw [hones_repr, inner_smul_left]
      simp
    rw [h1] at h0
    exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
  have hinn_bil : inner ℝ fE (T fE) = ∑ x : V, ∑ y : V, A x y * f x * f y := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, T,
      Matrix.toLpLin_apply, Matrix.mulVec, fE]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hinn_spec : inner ℝ fE (T fE) =
      ∑ i : Fin (Fintype.card V), lam i * (inner ℝ (b i) fE) ^ 2 := by
    rw [← b.sum_inner_mul_inner fE (T fE)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbi : inner ℝ (b i) (T fE) = lam i * inner ℝ (b i) fE := by
      rw [← hT_symm (b i) fE, hb_eig i, inner_smul_left]; simp
    rw [real_inner_comm (b i) fE, hbi]; ring
  have hnorm_f : ∑ v : V, f v ^ 2 = ∑ i : Fin (Fintype.card V), (inner ℝ (b i) fE) ^ 2 := by
    have h1 : ‖fE‖ ^ 2 = ∑ v : V, f v ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [fE, sq]
    rw [← h1, ← b.sum_sq_norm_inner_right fE]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [sq_abs]
  have hspec_le : inner ℝ fE (T fE) ≤ μ * ∑ v : V, f v ^ 2 := by
    rw [hinn_spec, hnorm_f, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi0 : i = i₀
    · subst hi0; simp [hbf0]
    · exact mul_le_mul_of_nonneg_right
        (heig i (Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0))) (sq_nonneg _)
  rw [hinn_bil, hbil, hf_sq] at hspec_le
  linarith [show ((d : ℝ) - μ) / n * u ^ 2 + μ * u =
    μ * (u - u ^ 2 / n) + (d : ℝ) / n * u ^ 2 by ring]

/-- **Centered Undirected Expander Mixing Lemma**: for a `(d, μ)`-spectral expander `G` on `V`
and any vertex subset `U : Finset V`,
`2 * #E(G[U]) ≤ ((d - μ) / |V|) * |U|^2 + μ * |U|`. -/
theorem two_mul_card_edgeFinset_induce_le_of_isSpectralExpander
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (U : Finset V) :
    (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset ≤
      ((d : ℝ) - μ) / Fintype.card V * (#U : ℝ) ^ 2 + μ * (#U : ℝ) := by
  classical
  exact two_mul_card_edgeFinset_induce_le_of_adjEigenvalues_le hG.isRegularOfDegree
    (fun i hi ↦ (le_abs_self _).trans (hG.abs_adjEigenvalues_le hi)) U

/-- Dot-notation alias for `SimpleGraph.two_mul_card_edgeFinset_induce_le_of_isSpectralExpander`. -/
alias IsSpectralExpander.two_mul_card_edgeFinset_induce_le :=
  two_mul_card_edgeFinset_induce_le_of_isSpectralExpander

end SimpleGraph

/-! ### 2. Tanner Codes and Rate Lower Bounds -/

namespace InformationTheory

/-- A Tanner code on a finite simple graph `G` of vertex degree `s` with local parity-check
matrix `localMatrix : Matrix (Fin mL) (Fin s) (ZMod 2)` and vertex port bijections
`port v : Fin s ≃ G.neighborFinset v`. -/
@[ext]
structure TannerCode {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s mL : ℕ) where
  /-- Bijection identifying the `s` local check coordinates at `v` with `G.neighborFinset v`. -/
  port : ∀ v : V, Fin s ≃ G.neighborFinset v
  /-- Local binary parity-check matrix of size `mL × s`. -/
  localMatrix : Matrix (Fin mL) (Fin s) (ZMod 2)

namespace TannerCode

section Basic

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s mL : ℕ}

/-- The graph edge incident to `v` at local port `j : Fin s`. -/
def portEdge (T : TannerCode G s mL) (v : V) (j : Fin s) : G.edgeSet :=
  ⟨s(v, (T.port v j).1), G.mem_edgeSet.mpr ((G.mem_neighborFinset v _).mp (T.port v j).2)⟩

private lemma portEdge_injective (T : TannerCode G s mL) (v : V) :
    Function.Injective (T.portEdge v) := by
  intro j₁ j₂ hj
  rcases Sym2.eq_iff.mp (congrArg Subtype.val hj) with ⟨_, h12⟩ | ⟨hv2, _⟩
  · exact (T.port v).injective (Subtype.ext h12)
  · have hmem : (T.port v j₂).1 ∈ G.neighborFinset v := (T.port v j₂).2
    rw [← hv2] at hmem
    exact absurd hmem (G.notMem_neighborFinset_self v)

private lemma mem_range_portEdge_iff (T : TannerCode G s mL) (v : V) (e : G.edgeSet) :
    (∃ j : Fin s, T.portEdge v j = e) ↔ v ∈ e.1 := by
  constructor
  · rintro ⟨j, rfl⟩; exact Sym2.mem_mk_left v _
  · intro hv
    have hsym : s(v, Sym2.Mem.other hv) = e.1 := Sym2.other_spec hv
    have hw : Sym2.Mem.other hv ∈ G.neighborFinset v :=
      (G.mem_neighborFinset v _).mpr (G.mem_edgeSet.mp (hsym.symm ▸ e.2))
    refine ⟨(T.port v).symm ⟨_, hw⟩, Subtype.ext ?_⟩
    simp only [portEdge, Equiv.apply_symm_apply]; exact hsym

/-- The global binary parity-check matrix of `T : TannerCode G s mL`, indexed by
`(V × Fin mL) × G.edgeSet`. -/
noncomputable def parityCheckMatrix (T : TannerCode G s mL) :
    Matrix (V × Fin mL) G.edgeSet (ZMod 2) := by
  classical
  exact Matrix.of fun (v, i) e ↦
    if h : ∃ j : Fin s, T.portEdge v j = e then T.localMatrix i h.choose else 0

/-- Restriction of a global edge word `x : G.edgeSet → ZMod 2` to the `s` incident edges of `v`
ordered by `T.port v`. -/
def localRestrict (T : TannerCode G s mL) (x : G.edgeSet → ZMod 2) (v : V) : Fin s → ZMod 2 :=
  fun j ↦ x (T.portEdge v j)

/-- Evaluation of `TannerCode.localRestrict` at port index `j`. -/
@[simp]
theorem localRestrict_apply (T : TannerCode G s mL) (x : G.edgeSet → ZMod 2) (v : V) (j : Fin s) :
    T.localRestrict x v j = x (T.portEdge v j) :=
  rfl

/-- Evaluating the global syndrome `T.parityCheckMatrix *ᵥ x` at `(v, i)` equals evaluating the
local syndrome `T.localMatrix *ᵥ T.localRestrict x v` at `i`. -/
@[simp]
theorem mulVec_parityCheckMatrix_apply (T : TannerCode G s mL) [Fintype G.edgeSet]
    (x : G.edgeSet → ZMod 2) (v : V) (i : Fin mL) :
    (T.parityCheckMatrix *ᵥ x) (v, i) = (T.localMatrix *ᵥ T.localRestrict x v) i := by
  classical
  have hcongr : (∑ e : G.edgeSet, T.parityCheckMatrix (v, i) e * x e) =
      ∑ e : G.edgeSet,
        if h : ∃ j : Fin s, T.portEdge v j = e then T.localMatrix i h.choose * x e else 0 :=
    Finset.sum_congr rfl fun e _ ↦ by
      simp only [parityCheckMatrix, Matrix.of_apply]; split_ifs <;> simp
  rw [Matrix.mulVec, dotProduct, hcongr]
  have himage : (Finset.univ.image (T.portEdge v)).sum
      (fun e : G.edgeSet ↦
        if h : ∃ j : Fin s, T.portEdge v j = e then T.localMatrix i h.choose * x e else 0) =
      ∑ e : G.edgeSet,
        if h : ∃ j : Fin s, T.portEdge v j = e then T.localMatrix i h.choose * x e else 0 := by
    refine Finset.sum_subset (Finset.subset_univ _) fun e _ he ↦ ?_
    have hnot : ¬ ∃ j : Fin s, T.portEdge v j = e := by
      rintro ⟨j, rfl⟩
      exact he (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    simp [hnot]
  rw [← himage, Finset.sum_image (fun j₁ _ j₂ _ h ↦ T.portEdge_injective v h),
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hex : ∃ j' : Fin s, T.portEdge v j' = T.portEdge v j := ⟨j, rfl⟩
  simp [hex, T.portEdge_injective v hex.choose_spec, localRestrict]

/-- A global edge word `x` belongs to `T.parityCheckMatrix.checkedBy` iff every local restriction
`T.localRestrict x v` belongs to `T.localMatrix.checkedBy`. -/
@[grind =]
theorem mem_checkedBy_iff (T : TannerCode G s mL) [Fintype G.edgeSet] {x : G.edgeSet → ZMod 2} :
    x ∈ T.parityCheckMatrix.checkedBy ↔ ∀ v : V, T.localRestrict x v ∈ T.localMatrix.checkedBy := by
  simp only [Matrix.mem_checkedBy_iff, funext_iff, Prod.forall, mulVec_parityCheckMatrix_apply,
    Pi.zero_apply]

/-- Dimension lower bound for a Tanner code:
`|E(G)| - |V| * mL ≤ dim(T.parityCheckMatrix.checkedBy)`. -/
theorem finrank_checkedBy_ge (T : TannerCode G s mL) [Fintype G.edgeSet] :
    Fintype.card G.edgeSet - Fintype.card V * mL ≤
      Module.finrank (ZMod 2) T.parityCheckMatrix.checkedBy := by
  rw [Matrix.finrank_checkedBy]
  have hrank : T.parityCheckMatrix.rank ≤ Fintype.card V * mL :=
    T.parityCheckMatrix.rank_le_card_height.trans_eq (by simp)
  omega

private lemma handshaking_real [Fintype G.edgeSet] (hreg : G.IsRegularOfDegree s) :
    (Fintype.card V : ℝ) * (s : ℝ) = 2 * (Fintype.card G.edgeSet : ℝ) := by
  have hdeg := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = Fintype.card V * s := by simp [hreg.degree_eq]
  rw [hsum, @SimpleGraph.edgeFinset_card _ G G.fintypeEdgeSet] at hdeg
  have hcard : @Fintype.card G.edgeSet G.fintypeEdgeSet = Fintype.card G.edgeSet :=
    @Fintype.card_congr _ _ G.fintypeEdgeSet ‹_› (Equiv.refl _)
  rw [hcard] at hdeg
  exact_mod_cast hdeg

/-- Rate lower bound for a Tanner code on an `s`-regular graph with `mL + kL = s`:
`|E(G)| * (2 * kL / s - 1) ≤ dim(T.parityCheckMatrix.checkedBy)`. -/
theorem finrank_checkedBy_rate_ge (T : TannerCode G s mL) [Fintype G.edgeSet]
    (hreg : G.IsRegularOfDegree s) (hs : 0 < s) {kL : ℕ} (hk : mL + kL = s) :
    (Fintype.card G.edgeSet : ℝ) * (2 * (kL : ℝ) / s - 1) ≤
      (Module.finrank (ZMod 2) T.parityCheckMatrix.checkedBy : ℝ) := by
  have hhand := handshaking_real hreg
  have hdim_real : (Fintype.card G.edgeSet : ℝ) - (Fintype.card V : ℝ) * (mL : ℝ) ≤
      (Module.finrank (ZMod 2) T.parityCheckMatrix.checkedBy : ℝ) := by
    by_cases hle : Fintype.card V * mL ≤ Fintype.card G.edgeSet
    · have hcast : ((Fintype.card G.edgeSet - Fintype.card V * mL : ℕ) : ℝ) =
          (Fintype.card G.edgeSet : ℝ) - (Fintype.card V : ℝ) * (mL : ℝ) := by
        rw [Nat.cast_sub hle, Nat.cast_mul]
      rw [← hcast]; exact Nat.cast_le.mpr T.finrank_checkedBy_ge
    · have hlt : (Fintype.card G.edgeSet : ℝ) < (Fintype.card V : ℝ) * (mL : ℝ) := by
        exact_mod_cast not_le.mp hle
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (ZMod 2) T.parityCheckMatrix.checkedBy)]
  have hs_ne : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
  have hk_r : (mL : ℝ) + (kL : ℝ) = (s : ℝ) := by exact_mod_cast hk
  have hid : (Fintype.card G.edgeSet : ℝ) * (2 * (kL : ℝ) / s - 1) =
      (Fintype.card G.edgeSet : ℝ) - (Fintype.card V : ℝ) * (mL : ℝ) := by
    have hnV : (Fintype.card V : ℝ) = 2 * (Fintype.card G.edgeSet : ℝ) / (s : ℝ) := by
      field_simp [hs_ne]; linarith
    rw [show (mL : ℝ) = (s : ℝ) - (kL : ℝ) by linarith, hnV]; field_simp [hs_ne]; ring
  rw [hid]; exact hdim_real

end Basic

/-! ### 3. Sipser–Spielman and Breuckmann–Eberhardt Expansion Theorems -/

/-- The Sipser–Spielman syndrome expansion coefficient for a `(s, μ)`-spectral expander with
local minimum distance `dL` at relative weight threshold `δ`. -/
noncomputable def sipserSpielmanExpansionCoeff (s : ℕ) (μ : ℝ) (dL : ℕ) (δ : ℝ) : ℝ :=
  ((dL : ℝ) * (4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ)) - 2) /
    ((dL : ℝ) - 1)

/-- Definitional equality for `TannerCode.sipserSpielmanExpansionCoeff`. -/
theorem sipserSpielmanExpansionCoeff_def (s : ℕ) (μ : ℝ) (dL : ℕ) (δ : ℝ) :
    sipserSpielmanExpansionCoeff s μ dL δ =
      ((dL : ℝ) * (4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ)) - 2) /
        ((dL : ℝ) - 1) :=
  rfl

/-- Rationalized identity for the first expansion factor `γ₁`:
`4 / (√(μ² + 4 s (s - μ) δ) + μ) = (√(μ² + 4 s (s - μ) δ) - μ) / (s (s - μ) δ)`. -/
theorem sipserSpielmanGammaOne_eq {s : ℕ} {μ δ : ℝ}
    (h : 0 < (s : ℝ) * ((s : ℝ) - μ) * δ) :
    4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ) =
      (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) - μ) /
        ((s : ℝ) * ((s : ℝ) - μ) * δ) := by
  let A : ℝ := (s : ℝ) * ((s : ℝ) - μ) * δ
  have hrad_eq : μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ = μ ^ 2 + 4 * A := by
    dsimp only [A]; ring
  rw [hrad_eq]
  have hsqrt_gt : |μ| < Real.sqrt (μ ^ 2 + 4 * A) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith [h])
  have hden_pos : 0 < Real.sqrt (μ ^ 2 + 4 * A) + μ := by linarith [neg_le_abs μ]
  rw [div_eq_div_iff hden_pos.ne' h.ne']
  have hsq : Real.sqrt (μ ^ 2 + 4 * A) ^ 2 = μ ^ 2 + 4 * A := Real.sq_sqrt (by positivity)
  nlinarith

private lemma sqrt_disc_add_pos {s : ℕ} {μ δ : ℝ} (h : 0 < (s : ℝ) * ((s : ℝ) - μ) * δ) :
    0 < Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ := by
  have hlt : |μ| < Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg μ) (by linarith)
  linarith [neg_le_abs μ]

private lemma sipserSpielmanExpansionCoeff_pos {s dL : ℕ} {μ δ : ℝ}
    (hdL2 : 2 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL) (hδ_pos : 0 < δ)
    (hδ_lt : δ < (dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    0 < sipserSpielmanExpansionCoeff s μ dL δ := by
  have hdL_ge2 : (2 : ℝ) ≤ dL := by exact_mod_cast hdL2
  have hs_ge : (dL : ℝ) ≤ s := by exact_mod_cast hdLs
  have hs_sub_pos : (0 : ℝ) < (s : ℝ) - μ := by linarith
  have hs_pos : (0 : ℝ) < s := by linarith
  let R : ℝ := Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ
  have hR_pos : 0 < R := sqrt_disc_add_pos (by positivity)
  have hR_lt : R < 2 * (dL : ℝ) := by
    have h1 : (s : ℝ) * ((s : ℝ) - μ) * δ < (dL : ℝ) * ((dL : ℝ) - μ) :=
      (lt_div_iff₀' (mul_pos hs_pos hs_sub_pos)).mp hδ_lt
    have hsq_lt : μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ < (2 * (dL : ℝ) - μ) ^ 2 := by
      linarith [show (2 * (dL : ℝ) - μ) ^ 2 = μ ^ 2 + 4 * (dL : ℝ) * ((dL : ℝ) - μ) by ring]
    have := (Real.sqrt_lt' (by linarith : 0 < 2 * (dL : ℝ) - μ)).mpr hsq_lt
    dsimp only [R]; linarith
  have hnum_pos : 0 < (dL : ℝ) * (4 / R) - 2 := by
    rw [sub_pos, mul_div_assoc', lt_div_iff₀ hR_pos]; linarith
  exact div_pos hnum_pos (by linarith)

section SipserSpielman

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {s mL : ℕ}

private lemma sum_hammingNorm_localRestrict (T : TannerCode G s mL) [Fintype G.edgeSet]
    (x : G.edgeSet → ZMod 2) :
    ∑ v : V, hammingNorm (T.localRestrict x v) = 2 * hammingNorm x := by
  classical
  have h1 : ∑ v : V, hammingNorm (T.localRestrict x v) =
      ∑ v : V, ∑ j : Fin s, (x (T.portEdge v j)).val :=
    Finset.sum_congr rfl fun v _ ↦ (TauCeti.sum_val_eq_hammingNorm _).symm
  have h2 : ∀ v : V, (∑ j : Fin s, (x (T.portEdge v j)).val) =
      ∑ e : G.edgeSet, if v ∈ e.1 then (x e).val else 0 := fun v ↦ by
    have him : (Finset.univ.image (T.portEdge v)).sum (fun e : G.edgeSet ↦ (x e).val) =
        ∑ e : G.edgeSet, if v ∈ e.1 then (x e).val else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr (by ext e; simp [T.mem_range_portEdge_iff]) fun _ _ ↦ rfl
    rw [← him, Finset.sum_image (fun j₁ _ j₂ _ h ↦ T.portEdge_injective v h)]
  simp_rw [h1, h2]; rw [Finset.sum_comm]
  have h3 : ∀ e : G.edgeSet, (∑ v : V, if v ∈ e.1 then (x e).val else 0) =
      2 * (x e).val := fun e ↦ by
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ e.1) = e.1.toFinset := by ext v; simp
    have hcard : #(e.1.toFinset) = 2 :=
      Sym2.card_toFinset_of_not_isDiag e.1 (G.not_isDiag_of_mem_edgeSet e.2)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const, hcard,
      smul_eq_mul]
  simp_rw [h3, ← Finset.mul_sum, TauCeti.sum_val_eq_hammingNorm]

private lemma hammingNorm_mulVec_parityCheckMatrix (T : TannerCode G s mL) [Fintype G.edgeSet]
    (x : G.edgeSet → ZMod 2) :
    hammingNorm (T.parityCheckMatrix *ᵥ x) =
      ∑ v : V, hammingNorm (T.localMatrix *ᵥ T.localRestrict x v) := by
  rw [← TauCeti.sum_val_eq_hammingNorm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← TauCeti.sum_val_eq_hammingNorm]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [T.mulVec_parityCheckMatrix_apply]

private lemma hammingNorm_le_card_edgeFinset_induce (T : TannerCode G s mL) [Fintype G.edgeSet]
    (x : G.edgeSet → ZMod 2) :
    hammingNorm x ≤ #(G.induce
      ((Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0) : Set V)).edgeFinset := by
  classical
  let U : Finset V := Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0
  rw [← SimpleGraph.card_filter_edgeFinset_toFinset_subset U, hammingNorm]
  refine Finset.card_le_card_of_injOn Subtype.val (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h)
  simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  refine ⟨e.2, fun v hv ↦ ?_⟩
  obtain ⟨j, hj⟩ := (T.mem_range_portEdge_iff v e).mpr (Sym2.mem_toFinset.mp hv)
  refine Finset.mem_filter.mpr
    ⟨Finset.mem_univ v, fun hloc ↦ (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2 ?_⟩
  have hj0 : T.localRestrict x v j = 0 := congrFun hloc j
  rwa [localRestrict, hj] at hj0

private lemma tanner_double_count_bounds [DecidableEq V] (T : TannerCode G s mL)
    [Fintype G.edgeSet] {μ : ℝ} (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ) {dL : ℕ}
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (x : G.edgeSet → ZMod 2)
    [DecidablePred fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy] :
    let U : Finset V := Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0
    let Usat : Finset V := U.filter fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy
    let Uviol : Finset V := U.filter fun v : V ↦ T.localRestrict x v ∉ T.localMatrix.checkedBy
    #U = #Usat + #Uviol ∧ dL * #Usat + #Uviol ≤ 2 * hammingNorm x ∧
      #Uviol ≤ hammingNorm (T.parityCheckMatrix *ᵥ x) ∧
      (2 : ℝ) * (hammingNorm x : ℝ) ≤
        ((s : ℝ) - μ) / Fintype.card V * (#U : ℝ) ^ 2 + μ * (#U : ℝ) := by
  intro U Usat Uviol
  have hU_part : #U = #Usat + #Uviol :=
    (Finset.card_filter_add_card_filter_not (s := U)
      (fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy)).symm
  have hdeg_sum : 2 * hammingNorm x = ∑ v ∈ U, hammingNorm (T.localRestrict x v) := by
    rw [← T.sum_hammingNorm_localRestrict x, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ T.localRestrict x v ≠ 0)]
    have hzero : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬ T.localRestrict x v ≠ 0),
        hammingNorm (T.localRestrict x v) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by simp [not_not.mp (Finset.mem_filter.mp hv).2]
    rw [hzero, add_zero]
  have hsat_bd : dL * #Usat ≤ ∑ v ∈ Usat, hammingNorm (T.localRestrict x v) := by
    calc dL * #Usat = ∑ _v ∈ Usat, dL := by simp [mul_comm]
      _ ≤ ∑ v ∈ Usat, hammingNorm (T.localRestrict x v) := Finset.sum_le_sum fun v hv ↦
        hlocal _ (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hviol_bd : #Uviol ≤ ∑ v ∈ Uviol, hammingNorm (T.localRestrict x v) := by
    calc #Uviol = ∑ _v ∈ Uviol, 1 := by simp
      _ ≤ ∑ v ∈ Uviol, hammingNorm (T.localRestrict x v) := Finset.sum_le_sum fun v hv ↦
        hammingNorm_pos_iff.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
  have hlow : dL * #Usat + #Uviol ≤ 2 * hammingNorm x := by
    rw [hdeg_sum, ← Finset.sum_filter_add_sum_filter_not U
      (fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy)]
    exact Nat.add_le_add hsat_bd hviol_bd
  have hviol_syn : #Uviol ≤ hammingNorm (T.parityCheckMatrix *ᵥ x) := by
    rw [T.hammingNorm_mulVec_parityCheckMatrix x]
    calc #Uviol = ∑ _v ∈ Uviol, 1 := by simp
      _ ≤ ∑ v ∈ Uviol, hammingNorm (T.localMatrix *ᵥ T.localRestrict x v) :=
        Finset.sum_le_sum fun v hv ↦
          hammingNorm_pos_iff.mpr (Matrix.mem_checkedBy_iff.not.mp (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v : V, hammingNorm (T.localMatrix *ᵥ T.localRestrict x v) :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hind : (2 : ℝ) * (hammingNorm x : ℝ) ≤
      ((s : ℝ) - μ) / Fintype.card V * (#U : ℝ) ^ 2 + μ * (#U : ℝ) :=
    (by exact_mod_cast Nat.mul_le_mul_left 2 (T.hammingNorm_le_card_edgeFinset_induce x) :
        (2 : ℝ) * (hammingNorm x : ℝ) ≤ (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset).trans
      (SimpleGraph.two_mul_card_edgeFinset_induce_le_of_adjEigenvalues_le hreg heig U)
  exact ⟨hU_part, hlow, hviol_syn, hind⟩

private lemma gammaOne_mul_le_card_active [DecidableEq V] [Fintype G.edgeSet]
    (T : TannerCode G s mL) {μ δ : ℝ} (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hs : 0 < s) (hμ : μ < s) (hδ : 0 < δ)
    {x : G.edgeSet → ZMod 2} (hx : (hammingNorm x : ℝ) ≤ δ * (Fintype.card G.edgeSet : ℝ)) :
    4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ) * (hammingNorm x : ℝ) ≤
      (#(Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0) : ℝ) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [Nat.cast_nonneg]
  obtain ⟨e₀, _⟩ := Function.ne_iff.mp hx0
  have : Nonempty G.edgeSet := ⟨e₀⟩
  have : Nonempty V := by
    obtain ⟨e', _⟩ := e₀; induction e' using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hnV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hs_sub_pos : (0 : ℝ) < (s : ℝ) - μ := by linarith
  have hhand := handshaking_real hreg
  have hnE_pos : (0 : ℝ) < Fintype.card G.edgeSet := Nat.cast_pos.mpr Fintype.card_pos
  let U : Finset V := Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0
  let k : ℝ := hammingNorm x; let u : ℝ := #U; let nE : ℝ := Fintype.card G.edgeSet
  let C : ℝ := (s : ℝ) * ((s : ℝ) - μ) / (2 * nE)
  let S : ℝ := Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ); let R : ℝ := S + μ
  have hnE_ne : nE ≠ 0 := hnE_pos.ne'
  have hrad_pos : 0 < μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ := by positivity
  have hR_pos : 0 < R := sqrt_disc_add_pos (by positivity)
  have hk_pos : 0 < k := Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr hx0)
  have hC_pos : 0 < C := by positivity
  have hcoeff_eq : ((s : ℝ) - μ) / Fintype.card V = C := by
    dsimp only [C]; field_simp [hnV_pos.ne', hnE_ne]; linarith [hhand]
  have hquad_u : 2 * k ≤ C * u ^ 2 + μ * u := by
    have hle_real : (2 : ℝ) * (hammingNorm x : ℝ) ≤ (2 : ℝ) * #(G.induce (U : Set V)).edgeFinset :=
      by exact_mod_cast Nat.mul_le_mul_left 2 (T.hammingNorm_le_card_edgeFinset_induce x)
    simpa [k, u, hcoeff_eq] using hle_real.trans
      (SimpleGraph.two_mul_card_edgeFinset_induce_le_of_adjEigenvalues_le hreg heig U)
  have hR_sq : R ^ 2 = 2 * μ * R + 8 * nE * C * δ := by
    have hS_sq : S ^ 2 = μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ := Real.sq_sqrt hrad_pos.le
    have h4s : 4 * (s : ℝ) * ((s : ℝ) - μ) * δ = 8 * nE * C * δ := by
      dsimp only [C]; field_simp [hnE_ne]; ring
    calc R ^ 2 = S ^ 2 + 2 * μ * S + μ ^ 2 := by dsimp only [R]; ring
      _ = (μ ^ 2 + 8 * nE * C * δ) + 2 * μ * S + μ ^ 2 := by rw [hS_sq, h4s]
      _ = 2 * μ * (S + μ) + 8 * nE * C * δ := by ring
  let t : ℝ := 4 / R * k
  have ht_pos : 0 < t := mul_pos (div_pos (by norm_num) hR_pos) hk_pos
  have hquad_t : C * t ^ 2 + μ * t ≤ 2 * k := by
    have hmid : 4 * k * C + μ * R ≤ R ^ 2 / 2 := by
      have : 4 * k * C ≤ 4 * δ * nE * C := by nlinarith [hx]
      linarith
    rw [show C * t ^ 2 + μ * t = (4 * k / R ^ 2) * (4 * k * C + μ * R) by
      dsimp only [t]; field_simp [hR_pos.ne']]
    calc (4 * k / R ^ 2) * (4 * k * C + μ * R)
        ≤ (4 * k / R ^ 2) * (R ^ 2 / 2) := mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = 2 * k := by field_simp [hR_pos.ne']; norm_num
  have hdiff : 0 ≤ (u - t) * (C * (u + t) + μ) := by
    calc 0 ≤ (C * u ^ 2 + μ * u) - (C * t ^ 2 + μ * t) := sub_nonneg.mpr (hquad_t.trans hquad_u)
      _ = (u - t) * (C * (u + t) + μ) := by ring
  have hCu_pos : 0 < C * u + μ := by
    by_contra hle; push Not at hle
    have hu_nn : 0 ≤ u := Nat.cast_nonneg _
    have hnonpos : u * (C * u + μ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hu_nn hle
    linarith [show C * u ^ 2 + μ * u = u * (C * u + μ) by ring]
  have hpos_lin : 0 < C * (u + t) + μ := by nlinarith [mul_pos hC_pos ht_pos]
  by_contra hlt; push Not at hlt
  have : (u - t) * (C * (u + t) + μ) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hpos_lin
  linarith

/-- **One-Sided Sipser–Spielman Expander Code Theorem**: if `G` is an `s`-regular finite simple
graph with nontrivial real adjacency eigenvalues bounded above by `μ` (`G.adjEigenvalues i ≤ μ`
for `0 < i`) and `T : TannerCode G s mL` has local code of minimum distance at least `dL ≥ 2`
with `μ < dL ≤ s`, then for any `0 < δ < dL * (dL - μ) / (s * (s - μ))`,
`T.parityCheckMatrix` is `(δ, sipserSpielmanExpansionCoeff s μ dL δ)`-code-expanding. -/
theorem isCodeExpanding_of_adjEigenvalues_le [DecidableEq V] [Fintype G.edgeSet] {dL : ℕ}
    (T : TannerCode G s mL) {μ δ : ℝ} (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL2 : 2 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < (dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ (sipserSpielmanExpansionCoeff s μ dL δ) := by
  classical
  refine ⟨hδ_pos, sipserSpielmanExpansionCoeff_pos hdL2 hdLs hμ hδ_pos hδ_lt, fun x hx ↦ ?_⟩
  have hdL_ge2 : (2 : ℝ) ≤ dL := by exact_mod_cast hdL2
  have hs_ge : (dL : ℝ) ≤ s := by exact_mod_cast hdLs
  have hact := T.gammaOne_mul_le_card_active hreg heig (by omega) (by linarith) hδ_pos hx
  obtain ⟨hU_part, hlow, hviol_syn, _⟩ := tanner_double_count_bounds T hreg heig hlocal x
  let U : Finset V := Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0
  let k : ℝ := hammingNorm x; let u : ℝ := #U
  let a : ℝ := #(U.filter fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy)
  let b : ℝ := #(U.filter fun v : V ↦ T.localRestrict x v ∉ T.localMatrix.checkedBy)
  have hu_eq : u = a + b := by dsimp only [u, a, b, U]; exact_mod_cast hU_part
  have hlow_r : (dL : ℝ) * a + b ≤ 2 * k := by dsimp only [a, b, k, U]; exact_mod_cast hlow
  have hviol_r : b ≤ (hammingNorm (T.parityCheckMatrix *ᵥ x) : ℝ) := by
    dsimp only [b, U]; exact_mod_cast hviol_syn
  let R : ℝ := Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ
  have hstep1 : (dL : ℝ) * (4 / R) * k ≤ 2 * k + ((dL : ℝ) - 1) * b := by
    have := mul_le_mul_of_nonneg_left hact (by linarith : (0 : ℝ) ≤ dL); nlinarith
  have hstep2 : sipserSpielmanExpansionCoeff s μ dL δ * k ≤ b := by
    change (((dL : ℝ) * (4 / R) - 2) / ((dL : ℝ) - 1)) * k ≤ b
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0 : ℝ) < (dL : ℝ) - 1)]; linarith
  exact hstep2.trans hviol_r

/-- Minimum-distance convenience version of `TannerCode.isCodeExpanding_of_adjEigenvalues_le`,
accepting `dL ≤ Set.hammingMinDist (T.localMatrix.checkedBy : Set (Fin s → ZMod 2))`. -/
theorem isCodeExpanding_of_adjEigenvalues_le_of_le_hammingMinDist [DecidableEq V]
    [Fintype G.edgeSet] {dL : ℕ} (T : TannerCode G s mL) {μ δ : ℝ}
    (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL : dL ≤ Set.hammingMinDist (T.localMatrix.checkedBy : Set (Fin s → ZMod 2)))
    (hdL2 : 2 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL) (hδ_pos : 0 < δ)
    (hδ_lt : δ < (dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ (sipserSpielmanExpansionCoeff s μ dL δ) :=
  T.isCodeExpanding_of_adjEigenvalues_le hreg heig hdL2 hdLs hμ
    (fun _ hy hy0 ↦ hdL.trans (Set.hammingMinDist_le_hammingNorm
      T.localMatrix.checkedBy.zero_mem hy hy0)) hδ_pos hδ_lt

/-- **Sipser–Spielman Expander Code Theorem**: if `G` is a connected `s`-regular `(s, μ)`-spectral
expander and `T : TannerCode G s mL` has local code of minimum distance at least `dL ≥ 2` with
`μ < dL ≤ s`, then for any `0 < δ < dL * (dL - μ) / (s * (s - μ))`, `T.parityCheckMatrix` is
`(δ, sipserSpielmanExpansionCoeff s μ dL δ)`-code-expanding. -/
theorem isCodeExpanding_of_isSpectralExpander [Fintype G.edgeSet] {dL : ℕ}
    (T : TannerCode G s mL) {μ δ : ℝ} (hG : G.IsSpectralExpander s μ)
    (hdL2 : 2 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < (dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ (sipserSpielmanExpansionCoeff s μ dL δ) := by
  classical
  exact T.isCodeExpanding_of_adjEigenvalues_le hG.isRegularOfDegree
    (fun i hi ↦ (le_abs_self _).trans (hG.abs_adjEigenvalues_le hi))
    hdL2 hdLs hμ hlocal hδ_pos hδ_lt

/-- Minimum-distance convenience version of `TannerCode.isCodeExpanding_of_isSpectralExpander`,
accepting `dL ≤ Set.hammingMinDist (T.localMatrix.checkedBy : Set (Fin s → ZMod 2))`. -/
theorem isCodeExpanding_of_isSpectralExpander_of_le_hammingMinDist [Fintype G.edgeSet] {dL : ℕ}
    (T : TannerCode G s mL) {μ δ : ℝ} (hG : G.IsSpectralExpander s μ)
    (hdL : dL ≤ Set.hammingMinDist (T.localMatrix.checkedBy : Set (Fin s → ZMod 2)))
    (hdL2 : 2 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL) (hδ_pos : 0 < δ)
    (hδ_lt : δ < (dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ (sipserSpielmanExpansionCoeff s μ dL δ) :=
  T.isCodeExpanding_of_isSpectralExpander hG hdL2 hdLs hμ
    (fun _ hy hy0 ↦ hdL.trans (Set.hammingMinDist_le_hammingNorm
      T.localMatrix.checkedBy.zero_mem hy hy0)) hδ_pos hδ_lt

/-- **One-Sided Factored Breuckmann–Eberhardt Code Expansion Bound**: on an `s`-regular finite
simple graph `G` with `G.adjEigenvalues i ≤ μ` (`0 < i`) and local minimum distance at least `dL`
(`1 ≤ dL ≤ s`, `μ < dL`), for any `0 < δ < (dL - μ) / (s * (s - μ))`, `T.parityCheckMatrix` is
`(δ, γ₁ * γ₂)`-code-expanding with `γ₁ = 4 / (√(μ² + 4 s (s - μ) δ) + μ)` and
`γ₂ = (dL - μ - δ s (s - μ)) / dL`. -/
theorem isCodeExpanding_breuckmannEberhardt_of_adjEigenvalues_le [DecidableEq V]
    [Fintype G.edgeSet] {dL : ℕ} (T : TannerCode G s mL) {μ δ : ℝ}
    (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL1 : 1 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ
      ((4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ)) *
        (((dL : ℝ) - μ - δ * (s : ℝ) * ((s : ℝ) - μ)) / (dL : ℝ))) := by
  classical
  have hdL_ge1 : (1 : ℝ) ≤ dL := by exact_mod_cast hdL1
  have hdL_pos : (0 : ℝ) < dL := by linarith
  have hs_ge : (dL : ℝ) ≤ s := by exact_mod_cast hdLs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs_sub_pos : (0 : ℝ) < (s : ℝ) - μ := by linarith
  let γ₁ : ℝ := 4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ)
  let γ₂ : ℝ := ((dL : ℝ) - μ - δ * (s : ℝ) * ((s : ℝ) - μ)) / (dL : ℝ)
  have hγ₁_pos : 0 < γ₁ := div_pos (by norm_num) (sqrt_disc_add_pos (by positivity))
  have hγ₂_pos : 0 < γ₂ := by
    have := (lt_div_iff₀ (mul_pos hs_pos hs_sub_pos)).mp hδ_lt
    exact div_pos (by linarith) hdL_pos
  refine ⟨hδ_pos, mul_pos hγ₁_pos hγ₂_pos, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0; simp
  obtain ⟨⟨e', _⟩, _⟩ := Function.ne_iff.mp hx0
  have : Nonempty V := by induction e' using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hnV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hhand := handshaking_real hreg
  have hact := T.gammaOne_mul_le_card_active hreg heig (by omega) (by linarith) hδ_pos hx
  obtain ⟨hU_part, hlow, hviol_syn, hind⟩ := tanner_double_count_bounds T hreg heig hlocal x
  let U : Finset V := Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0
  let k : ℝ := hammingNorm x; let u : ℝ := #U
  let a : ℝ := #(U.filter fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy)
  let b : ℝ := #(U.filter fun v : V ↦ T.localRestrict x v ∉ T.localMatrix.checkedBy)
  have hu_eq : u = a + b := by dsimp only [u, a, b, U]; exact_mod_cast hU_part
  have hlow_r : (dL : ℝ) * a + b ≤ 2 * k := by dsimp only [a, b, k, U]; exact_mod_cast hlow
  have hviol_r : b ≤ (hammingNorm (T.parityCheckMatrix *ᵥ x) : ℝ) := by
    dsimp only [b, U]; exact_mod_cast hviol_syn
  have ha_nn : 0 ≤ a := Nat.cast_nonneg _; have hu_nn : 0 ≤ u := Nat.cast_nonneg _
  have hu_le : u ≤ δ * (s : ℝ) * (Fintype.card V : ℝ) := by nlinarith [hx, hhand]
  have hlin : ((s : ℝ) - μ) / Fintype.card V * u ≤ δ * (s : ℝ) * ((s : ℝ) - μ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnV_pos]; nlinarith
  have hda : (dL : ℝ) * a ≤ (δ * (s : ℝ) * ((s : ℝ) - μ) + μ) * u := by
    have hmul := mul_le_mul_of_nonneg_right (show ((s : ℝ) - μ) / Fintype.card V * u + μ ≤
      δ * (s : ℝ) * ((s : ℝ) - μ) + μ by linarith) hu_nn
    have hb_nn : 0 ≤ b := Nat.cast_nonneg _
    nlinarith [hind]
  have hγ₂u : γ₂ * u ≤ b := by
    dsimp only [γ₂]; rw [div_mul_eq_mul_div, div_le_iff₀ hdL_pos]; nlinarith
  calc γ₁ * γ₂ * k = γ₂ * (γ₁ * k) := by ring
    _ ≤ γ₂ * u := mul_le_mul_of_nonneg_left hact hγ₂_pos.le
    _ ≤ b := hγ₂u
    _ ≤ (hammingNorm (T.parityCheckMatrix *ᵥ x) : ℝ) := hviol_r

/-- **Factored Breuckmann–Eberhardt Code Expansion Bound**: on an `s`-regular `(s, μ)`-spectral
expander `G` with local minimum distance at least `dL` (`1 ≤ dL`, `dL ≤ s`, `μ < dL`), for any
`0 < δ < (dL - μ) / (s * (s - μ))`, `T.parityCheckMatrix` is `(δ, γ₁ * γ₂)`-code-expanding with
`γ₁ = 4 / (√(μ² + 4 s (s - μ) δ) + μ)` and `γ₂ = (dL - μ - δ s (s - μ)) / dL`. -/
theorem isCodeExpanding_breuckmannEberhardt [Fintype G.edgeSet] {dL : ℕ}
    (T : TannerCode G s mL) {μ δ : ℝ} (hG : G.IsSpectralExpander s μ)
    (hdL1 : 1 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    (hδ_pos : 0 < δ)
    (hδ_lt : δ < ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) :
    T.parityCheckMatrix.IsCodeExpanding δ
      ((4 / (Real.sqrt (μ ^ 2 + 4 * (s : ℝ) * ((s : ℝ) - μ) * δ) + μ)) *
        (((dL : ℝ) - μ - δ * (s : ℝ) * ((s : ℝ) - μ)) / (dL : ℝ))) := by
  classical
  exact T.isCodeExpanding_breuckmannEberhardt_of_adjEigenvalues_le hG.isRegularOfDegree
    (fun i hi ↦ (le_abs_self _).trans (hG.abs_adjEigenvalues_le hi))
    hdL1 hdLs hμ hlocal hδ_pos hδ_lt

/-- **One-Sided Sipser–Spielman Minimum Distance Bound**: every nonzero codeword `x` of a Tanner
code `T` on an `s`-regular finite simple graph `G` with `G.adjEigenvalues i ≤ μ` (`0 < i`) and
local minimum distance at least `dL` (`1 ≤ dL`, `μ < dL ≤ s`) has Hamming weight at least
`(dL * (dL - μ) / (s * (s - μ))) * |E(G)|`. -/
theorem hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le [DecidableEq V] [Fintype G.edgeSet]
    {dL : ℕ} (T : TannerCode G s mL) {μ : ℝ} (hreg : G.IsRegularOfDegree s)
    (heig : ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → G.adjEigenvalues i ≤ μ)
    (hdL1 : 1 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    {x : G.edgeSet → ZMod 2} (hx : x ∈ T.parityCheckMatrix.checkedBy) (hx0 : x ≠ 0) :
    ((dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) * (Fintype.card G.edgeSet : ℝ) ≤
      (hammingNorm x : ℝ) := by
  classical
  obtain ⟨⟨e', _⟩, _⟩ := Function.ne_iff.mp hx0
  have : Nonempty V := by induction e' using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hnV_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hdL_pos : (0 : ℝ) < dL := Nat.cast_pos.mpr hdL1
  have hs_ge : (dL : ℝ) ≤ s := by exact_mod_cast hdLs
  have hs_pos : (0 : ℝ) < s := by linarith
  have hs_sub_pos : (0 : ℝ) < (s : ℝ) - μ := by linarith
  have hhand := handshaking_real hreg
  obtain ⟨_, hlow, _, hind⟩ := tanner_double_count_bounds T hreg heig hlocal x
  let U : Finset V := Finset.univ.filter fun v : V ↦ T.localRestrict x v ≠ 0
  let Usat : Finset V := U.filter fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy
  let Uviol : Finset V := U.filter fun v : V ↦ T.localRestrict x v ∉ T.localMatrix.checkedBy
  have hb0 : #Uviol = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    fun v hv ↦ (Finset.mem_filter.mp hv).2 ((T.mem_checkedBy_iff.mp hx) v))
  have hlow_U : dL * #U ≤ 2 * hammingNorm x := by
    have hU_eq : #U = #Usat := by
      have := (Finset.card_filter_add_card_filter_not (s := U)
        (fun v : V ↦ T.localRestrict x v ∈ T.localMatrix.checkedBy)).symm
      dsimp only [U, Usat, Uviol] at hb0 ⊢; omega
    rw [hU_eq]; dsimp only [U, Usat, Uviol] at hb0 hlow ⊢; omega
  let k : ℝ := hammingNorm x; let u : ℝ := #U
  have hk_pos : 0 < k := Nat.cast_pos.mpr (hammingNorm_pos_iff.mpr hx0)
  have hlow_r : (dL : ℝ) * u ≤ 2 * k := by dsimp only [u, k]; exact_mod_cast hlow_U
  have hu_pos : 0 < u := by
    by_contra hle; have hu0 : u = 0 := le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    have h0 : (2 : ℝ) * k ≤ ((s : ℝ) - μ) / Fintype.card V * u ^ 2 + μ * u := hind
    rw [hu0] at h0; norm_num at h0; linarith
  have hu_ge : (Fintype.card V : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) - μ) ≤ u := by
    have h1 : (dL : ℝ) * u ≤ (((s : ℝ) - μ) / Fintype.card V * u + μ) * u := by
      linarith [show ((s : ℝ) - μ) / Fintype.card V * u ^ 2 + μ * u =
        (((s : ℝ) - μ) / Fintype.card V * u + μ) * u by ring,
        (hlow_r.trans hind)]
    have h2 : (dL : ℝ) - μ ≤ ((s : ℝ) - μ) / Fintype.card V * u := by
      have := le_of_mul_le_mul_right h1 hu_pos; linarith
    rw [div_le_iff₀ hs_sub_pos]
    rw [div_mul_eq_mul_div] at h2
    have h3 := (le_div_iff₀ hnV_pos).mp h2
    linarith
  have hcard_eq : (dL : ℝ) * ((Fintype.card V : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) - μ)) =
      2 * (((dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) *
        (Fintype.card G.edgeSet : ℝ)) := by
    field_simp [hs_pos.ne', hs_sub_pos.ne']; linarith [hhand]
  have hmul := mul_le_mul_of_nonneg_left hu_ge hdL_pos.le
  linarith

/-- **Sipser–Spielman Minimum Distance Bound**: every nonzero codeword `x` of a Tanner code `T`
on an `s`-regular `(s, μ)`-spectral expander with local minimum distance at least `dL` (`1 ≤ dL`,
`μ < dL ≤ s`) has Hamming weight at least `(dL * (dL - μ) / (s * (s - μ))) * |E(G)|`. -/
theorem hammingNorm_ge_of_mem_checkedBy [Fintype G.edgeSet] {dL : ℕ}
    (T : TannerCode G s mL) {μ : ℝ} (hG : G.IsSpectralExpander s μ)
    (hdL1 : 1 ≤ dL) (hdLs : dL ≤ s) (hμ : μ < dL)
    (hlocal : ∀ y ∈ T.localMatrix.checkedBy, y ≠ 0 → dL ≤ hammingNorm y)
    {x : G.edgeSet → ZMod 2} (hx : x ∈ T.parityCheckMatrix.checkedBy) (hx0 : x ≠ 0) :
    ((dL : ℝ) * ((dL : ℝ) - μ) / ((s : ℝ) * ((s : ℝ) - μ))) * (Fintype.card G.edgeSet : ℝ) ≤
      (hammingNorm x : ℝ) := by
  classical
  exact T.hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le hG.isRegularOfDegree
    (fun i hi ↦ (le_abs_self _).trans (hG.abs_adjEigenvalues_le hi))
    hdL1 hdLs hμ hlocal hx hx0

end SipserSpielman

end TannerCode

end InformationTheory

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `K_8` -/

namespace SimpleGraph

/-- The top real adjacency eigenvalue of `K_8` on `Fin 8` equals `7`. -/
theorem adjEigenvalues_top_fin_eight_zero :
    (⊤ : SimpleGraph (Fin 8)).adjEigenvalues 0 = 7 := by
  have hrad := (⊤ : SimpleGraph (Fin 8)).adjSpectralRadius_eq_adjEigenvalues_zero
  rw [adjSpectralRadius_top] at hrad
  have hcard : (Fintype.card (Fin 8) : ℝ) - 1 = 7 := by norm_num
  rw [hcard] at hrad
  exact hrad.symm

/-- Every nontrivial real adjacency eigenvalue (`0 < i`) of `K_8` on `Fin 8` equals `-1`. -/
theorem adjEigenvalues_top_fin_eight_of_pos {i : Fin (Fintype.card (Fin 8))} (hi : 0 < (i : ℕ)) :
    (⊤ : SimpleGraph (Fin 8)).adjEigenvalues i = -1 := by
  let G : SimpleGraph (Fin 8) := ⊤
  let hH := G.isHermitian_adjMatrix_real
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 8)))
  have heig_mem : ∀ j : Fin (Fintype.card (Fin 8)),
      G.adjEigenvalues j = 7 ∨ G.adjEigenvalues j = -1 := fun j ↦ by
    by_cases hneg1 : G.adjEigenvalues j = -1
    · exact Or.inr hneg1
    · left
      let lam : ℝ := G.adjEigenvalues j
      let b : Fin 8 → ℝ := hH.eigenvectorBasis (e j)
      have hlam_eq : hH.eigenvalues (e j) = lam := by
        dsimp only [lam]; rw [adjEigenvalues_def, Matrix.IsHermitian.eigenvalues,
          Equiv.symm_apply_apply]
      have hmul : G.adjMatrix ℝ *ᵥ b = lam • b := by
        simpa [b, hlam_eq] using hH.mulVec_eigenvectorBasis (e j)
      let S : ℝ := ∑ w : Fin 8, b w
      have hpt : ∀ u : Fin 8, (lam + 1) * b u = S := fun u ↦ by
        have hu := congrFun hmul u
        rw [Matrix.mulVec, dotProduct] at hu
        have hrow : (∑ w : Fin 8, (G.adjMatrix ℝ) u w * b w) = S - b u := by
          have hsplit : (∑ w : Fin 8, (G.adjMatrix ℝ) u w * b w) + b u = ∑ w : Fin 8, b w := by
            rw [← Finset.sum_erase_add Finset.univ (fun w ↦ (G.adjMatrix ℝ) u w * b w)
              (Finset.mem_univ u), ← Finset.sum_erase_add Finset.univ b (Finset.mem_univ u)]
            simp only [G, adjMatrix_apply, top_adj, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul,
              add_zero]
            congr 1
            exact Finset.sum_congr rfl fun w hw ↦ by
              simp [(Finset.mem_erase.mp hw).1.symm]
          linarith
        have hlam_u : lam * b u = S - b u := by
          simpa [Pi.smul_apply, smul_eq_mul] using hu.symm.trans hrow
        linarith
      have hlam1 : lam + 1 ≠ 0 := fun h ↦ hneg1 (by linarith)
      let c : ℝ := S / (lam + 1)
      have hb_const : ∀ u : Fin 8, b u = c := fun u ↦ by
        dsimp only [c]; rw [eq_div_iff hlam1]; linarith [hpt u]
      have hc_ne : c ≠ 0 := fun hc0 ↦ by
        have hb0 : hH.eigenvectorBasis (e j) = 0 := by ext u; exact (hb_const u).trans hc0
        have hnorm : ‖hH.eigenvectorBasis (e j)‖ = 1 := hH.eigenvectorBasis.orthonormal.1 (e j)
        rw [hb0, norm_zero] at hnorm; norm_num at hnorm
      have hS : S = 8 * c := by
        calc S = ∑ _u : Fin 8, c := Finset.sum_congr rfl fun u _ ↦ hb_const u
          _ = 8 * c := by simp
      have h0 := hpt 0; rw [hb_const 0, hS] at h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (lam - 7) * c = 0)).resolve_right hc_ne)
  rcases heig_mem i with h7 | hneg1
  · exfalso
    have h0 : G.adjEigenvalues 0 = 7 := adjEigenvalues_top_fin_eight_zero
    have hsum := G.sum_adjEigenvalues_eq_zero
    have hne0 : i ≠ 0 := fun h ↦ by simp [h] at hi
    have hge : ∀ j : Fin (Fintype.card (Fin 8)), -1 ≤ G.adjEigenvalues j := fun j ↦ by
      rcases heig_mem j with h | h <;> linarith
    have hsplit : ∑ j : Fin (Fintype.card (Fin 8)), G.adjEigenvalues j =
        G.adjEigenvalues 0 + G.adjEigenvalues i +
          ∑ j ∈ (Finset.univ.erase 0).erase i, G.adjEigenvalues j := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
        ← Finset.add_sum_erase (Finset.univ.erase 0) _
          (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ i⟩), add_assoc]
    have hrest : (-6 : ℝ) ≤ ∑ j ∈ (Finset.univ.erase 0).erase i,
        G.adjEigenvalues j := by
      have hcard : #((Finset.univ.erase 0).erase i) = 6 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ i⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Fintype.card_fin]
      calc (-6 : ℝ) = ∑ _j ∈ (Finset.univ.erase 0).erase i, (-1 : ℝ) := by
            rw [Finset.sum_const, hcard]; norm_num
        _ ≤ _ := Finset.sum_le_sum fun j _ ↦ hge j
    linarith
  · exact hneg1

/-- The complete graph `K_8` on `Fin 8` is a `(7, 1)`-spectral expander. -/
theorem isSpectralExpander_top_fin_eight :
    (⊤ : SimpleGraph (Fin 8)).IsSpectralExpander 7 1 := by
  rw [isSpectralExpander_iff]
  refine ⟨by norm_num, IsRegularOfDegree.top, connected_top, fun i hi ↦ ?_⟩
  rw [adjEigenvalues_top_fin_eight_of_pos hi]
  norm_num

end SimpleGraph

namespace InformationTheory

namespace TannerCode

/-- Parity-check matrix of the `[7, 4, 3]` binary Hamming code, whose columns are the `7`
nonzero vectors of `Fin 3 → ZMod 2`. -/
def hamming743Matrix : Matrix (Fin 3) (Fin 7) (ZMod 2) :=
  Matrix.of fun i j ↦ if Nat.testBit (j.1 + 1) i.1 then 1 else 0

/-- Entry evaluation of `TannerCode.hamming743Matrix`. -/
@[simp]
theorem hamming743Matrix_apply (i : Fin 3) (j : Fin 7) :
    hamming743Matrix i j = if Nat.testBit (j.1 + 1) i.1 then 1 else 0 :=
  rfl

private lemma hamming743Matrix_col_inj {j₁ j₂ : Fin 7}
    (h : ∀ i : Fin 3, hamming743Matrix i j₁ = hamming743Matrix i j₂) : j₁ = j₂ := by
  fin_cases j₁ <;> fin_cases j₂ <;>
    (first | rfl | exact absurd (h 0) (by decide) | exact absurd (h 1) (by decide) |
      exact absurd (h 2) (by decide))

private lemma hamming743Matrix_col_ne_zero (j : Fin 7) : ∃ i : Fin 3, hamming743Matrix i j ≠ 0 := by
  fin_cases j <;> (first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩)

private lemma zmod2_eq_one_of_ne_zero {b : ZMod 2} (h : b ≠ 0) : b = 1 := by
  fin_cases b; · exact absurd rfl h
  · rfl

/-- Every nonzero codeword of the `[7, 4, 3]` Hamming code has weight at least `3`. -/
theorem three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix
    {y : Fin 7 → ZMod 2} (hy : y ∈ hamming743Matrix.checkedBy) (hy0 : y ≠ 0) :
    3 ≤ hammingNorm y := by
  by_contra hlt; push Not at hlt
  have hpos : 0 < hammingNorm y := hammingNorm_pos_iff.mpr hy0
  have hsyn : hamming743Matrix *ᵥ y = 0 := Matrix.mem_checkedBy_iff.mp hy
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hw1 | hw2
  · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp (by omega : hammingNorm y = 1)
    have hj₀_mem : j₀ ∈ Finset.univ.filter (fun k : Fin 7 ↦ y k ≠ 0) := by
      rw [hj₀]; exact Finset.mem_singleton_self j₀
    have hyj₀ : y j₀ = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hj₀_mem).2
    obtain ⟨i, hi⟩ := hamming743Matrix_col_ne_zero j₀
    have hsi : (hamming743Matrix *ᵥ y) i = 0 := congrFun hsyn i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀] at hsi
    · rw [hyj₀, mul_one] at hsi; exact hi hsi
    · intro j _ hj
      have hyj : y j = 0 := by
        by_contra hne
        have : j ∈ ({j₀} : Finset (Fin 7)) := by
          rw [← hj₀]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        exact hj (Finset.mem_singleton.mp this)
      simp [hyj]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  · obtain ⟨j₁, j₂, hj12, hsupp⟩ := Finset.card_eq_two.mp hw2
    have hyj : ∀ j ∈ ({j₁, j₂} : Finset (Fin 7)), y j = 1 := fun j hj ↦ by
      have : j ∈ Finset.univ.filter (fun k : Fin 7 ↦ y k ≠ 0) := by rw [hsupp]; exact hj
      exact zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp this).2
    have hcol : ∀ i : Fin 3, hamming743Matrix i j₁ = hamming743Matrix i j₂ := fun i ↦ by
      have hsi : (hamming743Matrix *ᵥ y) i = 0 := congrFun hsyn i
      rw [Matrix.mulVec, dotProduct] at hsi
      have hsum : (∑ j : Fin 7, hamming743Matrix i j * y j) =
          hamming743Matrix i j₁ + hamming743Matrix i j₂ := by
        have hsub : (Finset.univ.filter fun k : Fin 7 ↦ y k ≠ 0).sum
            (fun j ↦ hamming743Matrix i j * y j) =
            ∑ j : Fin 7, hamming743Matrix i j * y j := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : y j = 0 <;> simp [hj]
        rw [← hsub, hsupp, Finset.sum_pair hj12,
          hyj j₁ (Finset.mem_insert_self j₁ _),
          hyj j₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂)), mul_one, mul_one]
      rw [hsum] at hsi
      generalize hamming743Matrix i j₁ = a, hamming743Matrix i j₂ = b at hsi ⊢
      fin_cases a <;> fin_cases b <;> (first | rfl | exact absurd hsi (by decide))
    exact hj12 (hamming743Matrix_col_inj hcol)

/-- Dimension of the `[7, 4, 3]` binary Hamming code. -/
theorem finrank_checkedBy_hamming743Matrix :
    Module.finrank (ZMod 2) hamming743Matrix.checkedBy = 4 := by
  rw [Matrix.finrank_checkedBy, Fintype.card_fin]
  have hrank : hamming743Matrix.rank = 3 := by
    refine le_antisymm ?_ ?_
    · exact hamming743Matrix.rank_le_card_height.trans_eq (Fintype.card_fin 3)
    · rw [hamming743Matrix.rank_eq_finrank_span_cols]
      let f : Fin 3 → Fin 7 := ![0, 1, 3]
      have hcol : ∀ i m : Fin 3, hamming743Matrix i (f m) = if i = m then 1 else 0 := by
        intro i m; fin_cases i <;> fin_cases m <;> decide
      have hlin : LinearIndependent (ZMod 2) (fun k : Fin 3 ↦ hamming743Matrix.col (f k)) := by
        rw [Fintype.linearIndependent_iff]; intro g hg k
        have hk := congrFun hg k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hcol,
          Pi.zero_apply] at hk
        simpa using hk
      calc 3 = Fintype.card (Fin 3) := (Fintype.card_fin 3).symm
        _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
              (Set.range (fun k : Fin 3 ↦ hamming743Matrix.col (f k)))) :=
            (finrank_span_eq_card hlin).symm
        _ ≤ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range hamming743Matrix.col)) :=
            Submodule.finrank_mono
              (Submodule.span_mono (Set.range_comp_subset_range f hamming743Matrix.col))
  omega

/-- Minimum Hamming distance of the `[7, 4, 3]` binary Hamming code. -/
theorem hammingMinDist_checkedBy_hamming743Matrix :
    Set.hammingMinDist (hamming743Matrix.checkedBy : Set (Fin 7 → ZMod 2)) = 3 := by
  let y₀ : Fin 7 → ZMod 2 := ![1, 1, 1, 0, 0, 0, 0]
  have hy₀_mem : y₀ ∈ hamming743Matrix.checkedBy := by
    rw [Matrix.mem_checkedBy_iff]; ext i; fin_cases i <;> decide
  have hy₀_ne : y₀ ≠ 0 := by decide
  refine le_antisymm ?_ ?_
  · have hle := Set.hammingMinDist_le_hammingNorm
      hamming743Matrix.checkedBy.zero_mem hy₀_mem hy₀_ne
    rwa [show hammingNorm y₀ = 3 by decide] at hle
  · have hne : hamming743Matrix.checkedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hy₀_ne (AddSubgroup.mem_bot.mp
        (hbot ▸ (hy₀_mem : y₀ ∈ hamming743Matrix.checkedBy.toAddSubgroup)))
    exact (Set.le_hammingMinDist_iff_hammingNorm
      (E := hamming743Matrix.checkedBy.toAddSubgroup) hne).mpr fun _ hy hy0 ↦
        three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix hy hy0

/-- Explicit Tanner code on `K_8` (`s = 7`) using the `[7, 4, 3]` binary Hamming local
parity-check matrix and canonical `Fin.succAbove` port bijections. -/
def hammingK8 : TannerCode (⊤ : SimpleGraph (Fin 8)) 7 3 where
  port v :=
    { toFun := fun j ↦ ⟨v.succAbove j,
        ((⊤ : SimpleGraph (Fin 8)).mem_neighborFinset v _).mpr (Fin.succAbove_ne v j).symm⟩
      invFun := fun w ↦
        if h : w.1 < v then ⟨w.1.1, by have : w.1.1 < v.1 := h; have := v.2; omega⟩
        else ⟨w.1.1 - 1, by
          have hne : w.1 ≠ v :=
            (((⊤ : SimpleGraph (Fin 8)).mem_neighborFinset v w.1).mp w.2).symm
          have hge : v.1 < w.1.1 := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hne).symm
          have := w.1.2; omega⟩
      left_inv := fun j ↦ by
        ext; dsimp only
        by_cases h : j.castSucc < v
        · simp [Fin.succAbove_of_castSucc_lt v j h, h]
        · have h' : ¬ j.succ < v := by
            rw [Fin.lt_def, Fin.val_castSucc] at h
            rw [Fin.lt_def, Fin.val_succ]
            omega
          simp [Fin.succAbove_of_le_castSucc v j (not_lt.mp h), h']
      right_inv := fun ⟨w, hw⟩ ↦ by
        have hne : w ≠ v := (((⊤ : SimpleGraph (Fin 8)).mem_neighborFinset v w).mp hw).symm
        ext; dsimp only
        by_cases h : w < v
        · simp only [h, ↓reduceDIte]
          have hlt : Fin.castSucc ⟨w.1, by have : w.1 < v.1 := h; have := v.2; omega⟩ < v := h
          rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          rfl
        · simp only [h, ↓reduceDIte]
          have hge : v.1 < w.1 := lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hne).symm
          have hle : v ≤ Fin.castSucc ⟨w.1 - 1, by have := w.2; omega⟩ := by
            rw [Fin.le_def, Fin.val_castSucc]; change v.1 ≤ w.1 - 1; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle, Fin.val_succ]
          change w.1 - 1 + 1 = w.1; omega }
  localMatrix := hamming743Matrix

private lemma card_edgeSet_top_fin_eight :
    Fintype.card (⊤ : SimpleGraph (Fin 8)).edgeSet = 28 := by
  rw [← SimpleGraph.edgeFinset_card, SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]
  decide

/-- Dimension lower bound (`≥ 4`) for `hammingK8` on `K_8`. -/
theorem finrank_checkedBy_hammingK8_ge :
    4 ≤ Module.finrank (ZMod 2) hammingK8.parityCheckMatrix.checkedBy := by
  have h := hammingK8.finrank_checkedBy_ge
  rw [card_edgeSet_top_fin_eight, Fintype.card_fin] at h; omega

/-- Rate lower bound (`4 ≤ dim`) in `ℝ` for `hammingK8` via `finrank_checkedBy_rate_ge`. -/
theorem real_finrank_checkedBy_hammingK8_ge :
    (4 : ℝ) ≤ (Module.finrank (ZMod 2) hammingK8.parityCheckMatrix.checkedBy : ℝ) := by
  have h := hammingK8.finrank_checkedBy_rate_ge
    (SimpleGraph.IsRegularOfDegree.top : (⊤ : SimpleGraph (Fin 8)).IsRegularOfDegree 7)
    (by decide : 0 < 7) (kL := 4) (by decide : 3 + 4 = 7)
  rw [card_edgeSet_top_fin_eight] at h
  linarith [show ((28 : ℕ) : ℝ) * (2 * ((4 : ℕ) : ℝ) / ((7 : ℕ) : ℝ) - 1) = 4 by norm_num]

/-- Sharp minimum-weight bound (`6 ≤ hammingNorm x`) for nonzero codewords of `hammingK8` on `K_8`,
obtained directly from `hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le` at the signed
second-largest eigenvalue `μ = -1`. -/
theorem six_le_hammingNorm_of_mem_checkedBy_hammingK8
    {x : (⊤ : SimpleGraph (Fin 8)).edgeSet → ZMod 2}
    (hx : x ∈ hammingK8.parityCheckMatrix.checkedBy) (hx0 : x ≠ 0) :
    6 ≤ hammingNorm x := by
  have hreal := hammingK8.hammingNorm_ge_of_mem_checkedBy_of_adjEigenvalues_le (μ := -1) (dL := 3)
    SimpleGraph.IsRegularOfDegree.top
    (fun i hi ↦ (SimpleGraph.adjEigenvalues_top_fin_eight_of_pos hi).le)
    (by decide) (by decide) (by norm_num)
    (fun _ hy hy0 ↦ three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix hy hy0) hx hx0
  rw [card_edgeSet_top_fin_eight] at hreal
  norm_num at hreal
  exact hreal

/-- Sipser–Spielman code expansion for `hammingK8` on `K_8` at `δ = 1 / 14`. -/
theorem isCodeExpanding_hammingK8 :
    hammingK8.parityCheckMatrix.IsCodeExpanding (1 / 14)
      (sipserSpielmanExpansionCoeff 7 1 3 (1 / 14)) := by
  refine hammingK8.isCodeExpanding_of_isSpectralExpander_of_le_hammingMinDist
    SimpleGraph.isSpectralExpander_top_fin_eight ?_ (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num)
  change 3 ≤ Set.hammingMinDist (hamming743Matrix.checkedBy : Set (Fin 7 → ZMod 2))
  rw [hammingMinDist_checkedBy_hamming743Matrix]

/-- Explicit `K_4` codeword in `hammingK8` supported on the `6` edges of the complete subgraph
on `{0, 1, 2, 3} ⊆ Fin 8`. -/
noncomputable def kFourCodeword : (⊤ : SimpleGraph (Fin 8)).edgeSet → ZMod 2 := by
  classical
  exact fun e ↦ if ∀ v ∈ e.1, (v : ℕ) < 4 then 1 else 0

private lemma kFourCodeword_apply_mk {u w : Fin 8}
    (h : s(u, w) ∈ (⊤ : SimpleGraph (Fin 8)).edgeSet) :
    kFourCodeword ⟨s(u, w), h⟩ = if (u : ℕ) < 4 ∧ (w : ℕ) < 4 then 1 else 0 := by
  classical
  simp only [kFourCodeword, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

private lemma localRestrict_kFourCodeword (v : Fin 8) :
    hammingK8.localRestrict kFourCodeword v =
      if (v : ℕ) < 4 then fun j : Fin 7 ↦ if (j : ℕ) < 3 then 1 else 0 else 0 := by
  ext j
  rw [localRestrict, portEdge, kFourCodeword_apply_mk]
  dsimp only [hammingK8, Equiv.coe_fn_mk]
  by_cases hv : (v : ℕ) < 4
  · simp only [hv, true_and, ↓reduceIte]
    have hiff : (v.succAbove j : ℕ) < 4 ↔ (j : ℕ) < 3 := by
      by_cases h : j.castSucc < v
      · rw [Fin.succAbove_of_castSucc_lt v j h, Fin.val_castSucc]
        rw [Fin.lt_def, Fin.val_castSucc] at h
        omega
      · rw [Fin.succAbove_of_le_castSucc v j (not_lt.mp h), Fin.val_succ]
        omega
    simp [hiff]
  · simp only [hv, false_and, ↓reduceIte, Pi.zero_apply]

/-- The `K_4` edge indicator `kFourCodeword` is a valid codeword of `hammingK8`. -/
theorem kFourCodeword_mem_checkedBy : kFourCodeword ∈ hammingK8.parityCheckMatrix.checkedBy := by
  rw [hammingK8.mem_checkedBy_iff]; intro v
  rw [localRestrict_kFourCodeword, Matrix.mem_checkedBy_iff]
  by_cases hv : (v : ℕ) < 4
  · simp only [hv, ↓reduceIte]; dsimp [hammingK8]; ext i; fin_cases i <;> decide
  · simp [hv]

/-- `kFourCodeword` is nonzero (its support contains `s(0, 1)`). -/
theorem kFourCodeword_ne_zero : kFourCodeword ≠ 0 := fun h0 ↦ by
  let e : (⊤ : SimpleGraph (Fin 8)).edgeSet :=
    ⟨s(0, 1), (⊤ : SimpleGraph (Fin 8)).mem_edgeSet.mpr (by decide)⟩
  have he1 : kFourCodeword e = 1 := by rw [kFourCodeword_apply_mk]; decide
  have he0 : kFourCodeword e = 0 := congrFun h0 e
  rw [he1] at he0; exact absurd he0 (by decide)

/-- The `K_4` codeword has Hamming weight `6` (the `6` edges of `K_4`). -/
theorem hammingNorm_kFourCodeword : hammingNorm kFourCodeword = 6 := by
  have hsum := (hammingK8.sum_hammingNorm_localRestrict kFourCodeword).symm
  have hrhs : (∑ v : Fin 8, hammingNorm (hammingK8.localRestrict kFourCodeword v)) = 12 := by
    have hpt : ∀ v : Fin 8, hammingNorm (hammingK8.localRestrict kFourCodeword v) =
        if (v : ℕ) < 4 then 3 else 0 := fun v ↦ by
      rw [localRestrict_kFourCodeword]
      by_cases hv : (v : ℕ) < 4
      · simp only [hv, ↓reduceIte]; decide
      · simp [hv]
    simp_rw [hpt]; decide
  omega

/-- The `K_4` codeword has relative weight `6 / 28 = 3 / 14`. -/
theorem hammingNorm_kFourCodeword_eq_mul_card :
    (hammingNorm kFourCodeword : ℝ) =
      (3 / 14 : ℝ) * (Fintype.card (⊤ : SimpleGraph (Fin 8)).edgeSet : ℝ) := by
  rw [hammingNorm_kFourCodeword, card_edgeSet_top_fin_eight]; norm_num

/-- Sharpness of the upper bound `δ < 3 / 14`: no `δ ≥ 3 / 14` can be a code-expansion threshold
for `hammingK8`, because `kFourCodeword` has weight `6 = (3 / 14) * 28`. -/
theorem not_isCodeExpanding_hammingK8_of_le {δ γ : ℝ} (hδ : 3 / 14 ≤ δ) :
    ¬ hammingK8.parityCheckMatrix.IsCodeExpanding δ γ := fun hexp ↦ by
  have hgt := hexp.hammingNorm_gt_of_mem_checkedBy kFourCodeword_mem_checkedBy kFourCodeword_ne_zero
  rw [hammingNorm_kFourCodeword_eq_mul_card, card_edgeSet_top_fin_eight] at hgt
  nlinarith

/-- At `δ = 3 / 14`, `hammingK8` fails `(3 / 14, γ)`-code-expansion for every `γ : ℝ`. -/
theorem not_isCodeExpanding_hammingK8_three_fourteenth (γ : ℝ) :
    ¬ hammingK8.parityCheckMatrix.IsCodeExpanding (3 / 14) γ :=
  not_isCodeExpanding_hammingK8_of_le le_rfl

/-- Exact code-expansion threshold characterization for `hammingK8` on `K_8`:
`hammingK8` is `(δ, γ)`-code-expanding for some `γ > 0` if and only if
`0 < δ` and `δ < 3 / 14`. -/
theorem isCodeExpanding_hammingK8_iff_lt_three_fourteenth {δ : ℝ} :
    (∃ γ : ℝ, hammingK8.parityCheckMatrix.IsCodeExpanding δ γ) ↔ 0 < δ ∧ δ < 3 / 14 := by
  constructor
  · rintro ⟨γ, hexp⟩
    refine ⟨hexp.pos_delta, ?_⟩
    by_contra hge; push Not at hge
    exact not_isCodeExpanding_hammingK8_of_le hge hexp
  · rintro ⟨hδ_pos, hδ_lt⟩
    refine ⟨1 / 5, hδ_pos, by norm_num, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · rw [card_edgeSet_top_fin_eight] at hx
      have hlt6 : hammingNorm x < 6 := by
        have hlt_real : (hammingNorm x : ℝ) < 6 := by norm_num at hx; nlinarith
        exact_mod_cast hlt_real
      have hsyn_ne : hammingK8.parityCheckMatrix *ᵥ x ≠ 0 := fun hsyn0 ↦ by
        have hx_mem : x ∈ hammingK8.parityCheckMatrix.checkedBy :=
          Matrix.mem_checkedBy_iff.mpr hsyn0
        let U : Finset (Fin 8) := Finset.univ.filter fun v : Fin 8 ↦ hammingK8.localRestrict x v ≠ 0
        have hdeg_sum : 2 * hammingNorm x =
            ∑ v ∈ U, hammingNorm (hammingK8.localRestrict x v) := by
          rw [← hammingK8.sum_hammingNorm_localRestrict x,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun v : Fin 8 ↦ hammingK8.localRestrict x v ≠ 0)]
          have hzero : ∑ v ∈ Finset.univ.filter
              (fun v : Fin 8 ↦ ¬ hammingK8.localRestrict x v ≠ 0),
              hammingNorm (hammingK8.localRestrict x v) = 0 :=
            Finset.sum_eq_zero fun v hv ↦ by simp [not_not.mp (Finset.mem_filter.mp hv).2]
          rw [hzero, add_zero]
        have hU_nonempty : U.Nonempty := by
          by_contra hU_empty; rw [Finset.not_nonempty_iff_eq_empty] at hU_empty
          rw [hU_empty, Finset.sum_empty] at hdeg_sum
          exact hx0 (hammingNorm_eq_zero.mp (by omega))
        have hU_ge4 : 4 ≤ #U := by
          obtain ⟨v₀, hv₀⟩ := hU_nonempty
          have hwt3 : 3 ≤ hammingNorm (hammingK8.localRestrict x v₀) :=
            three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix
              ((hammingK8.mem_checkedBy_iff.mp hx_mem) v₀) (Finset.mem_filter.mp hv₀).2
          let f : Fin 7 → Fin 8 := fun j ↦ (hammingK8.port v₀ j).1
          have hf_inj : Function.Injective f := fun _ _ h ↦
            (hammingK8.port v₀).injective (Subtype.ext h)
          have hsub : (Finset.univ.filter fun j : Fin 7 ↦
              hammingK8.localRestrict x v₀ j ≠ 0).image f ⊆ U.erase v₀ := by
            intro w hw
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
            have hw_ne_v₀ : f j ≠ v₀ :=
              (((⊤ : SimpleGraph (Fin 8)).mem_neighborFinset v₀ (f j)).mp
                (hammingK8.port v₀ j).2).symm
            refine Finset.mem_erase.mpr ⟨hw_ne_v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            obtain ⟨j', hj'⟩ := (hammingK8.mem_range_portEdge_iff (f j)
              (hammingK8.portEdge v₀ j)).mpr (Sym2.mem_mk_right v₀ (f j))
            intro hloc0
            have h0 : hammingK8.localRestrict x (f j) j' = 0 := congrFun hloc0 j'
            rw [localRestrict, hj'] at h0; exact (Finset.mem_filter.mp hj).2 h0
          have hcard_er : 3 ≤ #(U.erase v₀) :=
            hwt3.trans ((Finset.card_image_of_injective _ hf_inj).symm.trans_le
              (Finset.card_le_card hsub))
          rw [Finset.card_erase_of_mem hv₀] at hcard_er; omega
        have hsum_ge : 3 * #U ≤ ∑ v ∈ U, hammingNorm (hammingK8.localRestrict x v) := by
          calc 3 * #U = ∑ _v ∈ U, 3 := by simp [mul_comm]
            _ ≤ ∑ v ∈ U, hammingNorm (hammingK8.localRestrict x v) := Finset.sum_le_sum fun v hv ↦
              three_le_hammingNorm_of_mem_checkedBy_hamming743Matrix
                ((hammingK8.mem_checkedBy_iff.mp hx_mem) v) (Finset.mem_filter.mp hv).2
        omega
      have hsyn_pos : (1 : ℝ) ≤ hammingNorm (hammingK8.parityCheckMatrix *ᵥ x) := by
        exact_mod_cast hammingNorm_pos_iff.mpr hsyn_ne
      have hx_le5 : (hammingNorm x : ℝ) ≤ 5 := by exact_mod_cast Nat.lt_succ_iff.mp hlt6
      linarith

end TannerCode

end InformationTheory
