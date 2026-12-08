/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.DirectedRouting
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Directed Stochastic Contraction in Stationary-Weighted Euclidean Norms

Stationary-weighted Hilbert-space contraction rates for irreducible row-stochastic and
column-stochastic matrices with positive diagonal entries over arbitrary finite index types and
real inner product spaces, building on `PaperLib.LinearAlgebra.Matrix.DirectedRouting`.

## Main definitions

* `Matrix.directedContractionCoeffRowSharp`, `Matrix.directedContractionCoeffRow`:
  sharp and explicit contraction coefficients for row-stochastic consensus updates in the
  `φ`-weighted Hilbert norm.
* `Matrix.directedContractionCoeffColSharp`, `Matrix.directedContractionCoeffCol`:
  sharp and explicit contraction coefficients for column-stochastic consensus updates in the
  `π`-weighted Hilbert norm.

## Main results

* `Matrix.directedContractionCoeffRowSharp_le`, `Matrix.directedContractionCoeffColSharp_le`:
  comparison between the sharp and standard contraction coefficients.
* `Matrix.sum_weighted_norm_sub_sq_mulVec_le_sharp`, `Matrix.sum_weighted_norm_sub_sq_mulVec_le`,
  `Matrix.directedContractionCoeffRowSharp_mem_Ico`, `Matrix.directedContractionCoeffRow_mem_Ico`:
  explicit contraction bounds with rate in `[0, 1)` for row-stochastic updates.
* `Matrix.sum_weighted_norm_sub_sq_colStochastic_le_sharp`,
  `Matrix.sum_weighted_norm_sub_sq_colStochastic_le`,
  `Matrix.directedContractionCoeffColSharp_mem_Ico`, `Matrix.directedContractionCoeffCol_mem_Ico`:
  explicit contraction bounds with rate in `[0, 1)` for column-stochastic updates.

## References

* P. Diaconis and D. Stroock, *Geometric Bounds for Eigenvalues of Markov Chains*,
  Ann. Appl. Probab. **1** (1991), no. 1, 36–61, `doi:10.1214/aoap/1177005980`.
* E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed., Springer Series in Statistics,
  Springer, New York, 1981, `doi:10.1007/0-387-32792-4`.

## Tags

stochastic matrix, Markov chain, directed graph, contraction, Poincaré inequality, consensus
-/

public section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Matrix

section ContractionCoeff

variable {ι : Type*} [Fintype ι]

/-- Row-stochastic directed contraction coefficient `1 - min(φ) (a^+_min)^2 / (max(φ)^2 D K)`. -/
@[expose] noncomputable def directedContractionCoeffRow [Nonempty ι] (A : Matrix ι ι ℝ)
    (φ : ι → ℝ) (D K : ℕ) : ℝ :=
  1 - minVecEntry φ * (leastPosEntry A) ^ 2 / ((maxVecEntry φ) ^ 2 * D * K)

/-- Sharp row-stochastic contraction coefficient `1 - 2 min(φ) (a^+_min)^2 / (max(φ)^2 D K)`. -/
@[expose] noncomputable def directedContractionCoeffRowSharp [Nonempty ι] (A : Matrix ι ι ℝ)
    (φ : ι → ℝ) (D K : ℕ) : ℝ :=
  1 - 2 * (minVecEntry φ * (leastPosEntry A) ^ 2) / ((maxVecEntry φ) ^ 2 * D * K)

/-- Column-stochastic contraction coefficient `1 - min(π)^2 (b^+_min)^2 / (max(π)^3 D K)`. -/
@[expose] noncomputable def directedContractionCoeffCol [Nonempty ι] (B : Matrix ι ι ℝ)
    (π : ι → ℝ) (D K : ℕ) : ℝ :=
  1 - (minVecEntry π) ^ 2 * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 3 * D * K)

/-- Sharp column-stochastic contraction coefficient
`1 - 2 min(π) (b^+_min)^2 / (max(π)^2 D K)`. -/
@[expose] noncomputable def directedContractionCoeffColSharp [Nonempty ι] (B : Matrix ι ι ℝ)
    (π : ι → ℝ) (D K : ℕ) : ℝ :=
  1 - 2 * (minVecEntry π * (leastPosEntry B) ^ 2) / ((maxVecEntry π) ^ 2 * D * K)

/-- The row-stochastic directed contraction coefficient of the zero matrix is `1`. -/
@[simp] lemma directedContractionCoeffRow_zero [Nonempty ι] (φ : ι → ℝ) (D K : ℕ) :
    directedContractionCoeffRow (0 : Matrix ι ι ℝ) φ D K = 1 := by
  simp [directedContractionCoeffRow]

/-- The sharp row-stochastic directed contraction coefficient of the zero matrix is `1`. -/
@[simp] lemma directedContractionCoeffRowSharp_zero [Nonempty ι] (φ : ι → ℝ) (D K : ℕ) :
    directedContractionCoeffRowSharp (0 : Matrix ι ι ℝ) φ D K = 1 := by
  simp [directedContractionCoeffRowSharp]

/-- The column-stochastic directed contraction coefficient of the zero matrix is `1`. -/
@[simp] lemma directedContractionCoeffCol_zero [Nonempty ι] (π : ι → ℝ) (D K : ℕ) :
    directedContractionCoeffCol (0 : Matrix ι ι ℝ) π D K = 1 := by
  simp [directedContractionCoeffCol]

/-- The sharp column-stochastic directed contraction coefficient of the zero matrix is `1`. -/
@[simp] lemma directedContractionCoeffColSharp_zero [Nonempty ι] (π : ι → ℝ) (D K : ℕ) :
    directedContractionCoeffColSharp (0 : Matrix ι ι ℝ) π D K = 1 := by
  simp [directedContractionCoeffColSharp]

/-- For a nonnegative weight vector `φ`, the sharp row-stochastic contraction coefficient is at
most the standard row-stochastic contraction coefficient. -/
lemma directedContractionCoeffRowSharp_le [Nonempty ι] (A : Matrix ι ι ℝ) (φ : ι → ℝ)
    (hφ : ∀ i, 0 ≤ φ i) (D K : ℕ) :
    directedContractionCoeffRowSharp A φ D K ≤ directedContractionCoeffRow A φ D K := by
  have hmin : 0 ≤ minVecEntry φ := le_minVecEntry_iff.mpr hφ
  have hfrac : 0 ≤ minVecEntry φ * (leastPosEntry A) ^ 2 / ((maxVecEntry φ) ^ 2 * D * K) :=
    div_nonneg (mul_nonneg hmin (sq_nonneg _))
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  unfold directedContractionCoeffRowSharp directedContractionCoeffRow
  linarith [show 2 * (minVecEntry φ * (leastPosEntry A) ^ 2) / ((maxVecEntry φ) ^ 2 * D * K) =
    2 * (minVecEntry φ * (leastPosEntry A) ^ 2 / ((maxVecEntry φ) ^ 2 * D * K)) by ring]

/-- For a strictly positive weight vector `π`, the sharp column-stochastic contraction coefficient
is at most the standard column-stochastic contraction coefficient. -/
lemma directedContractionCoeffColSharp_le [Nonempty ι] (B : Matrix ι ι ℝ) (π : ι → ℝ)
    (hπ : ∀ i, 0 < π i) (D K : ℕ) :
    directedContractionCoeffColSharp B π D K ≤ directedContractionCoeffCol B π D K := by
  have hmin_pos : 0 < minVecEntry π := minVecEntry_pos_of_pos hπ
  have hmax_pos : 0 < maxVecEntry π := maxVecEntry_pos_of_pos hπ
  have hden_nn : 0 ≤ (maxVecEntry π) ^ 2 * (D : ℝ) * K :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have hnn : 0 ≤ minVecEntry π * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 2 * D * K) :=
    div_nonneg (mul_nonneg hmin_pos.le (sq_nonneg _)) hden_nn
  have hcmp : (minVecEntry π) ^ 2 * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 3 * D * K) ≤
      minVecEntry π * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 2 * D * K) := by
    calc (minVecEntry π) ^ 2 * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 3 * D * K)
        = (minVecEntry π / maxVecEntry π) *
            (minVecEntry π * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 2 * D * K)) := by
            field_simp [hmax_pos.ne']
      _ ≤ 1 * (minVecEntry π * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 2 * D * K)) :=
          mul_le_mul_of_nonneg_right ((div_le_one hmax_pos).mpr (minVecEntry_le_maxVecEntry π)) hnn
      _ = minVecEntry π * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 2 * D * K) := one_mul _
  unfold directedContractionCoeffColSharp directedContractionCoeffCol
  linarith [show 2 * (minVecEntry π * (leastPosEntry B) ^ 2) / ((maxVecEntry π) ^ 2 * D * K) =
    2 * (minVecEntry π * (leastPosEntry B) ^ 2 / ((maxVecEntry π) ^ 2 * D * K)) by ring]

end ContractionCoeff

section Contraction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma weighted_variance_identity [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) {φ : ι → ℝ} (hφA : φ ᵥ* A = φ) (z : ι → E) :
    ∑ i, φ i * ‖z i‖ ^ 2 - ∑ i, φ i * ‖∑ j, A i j • z j‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i, φ i * ∑ j, ∑ l, A i j * A i l * ‖z j - z l‖ ^ 2 := by
  have hexp : ∀ i : ι, ∑ j, ∑ l, A i j * A i l * ‖z j - z l‖ ^ 2 =
      2 * ∑ j, A i j * ‖z j‖ ^ 2 - 2 * ‖∑ j, A i j • z j‖ ^ 2 := fun i ↦ by
    have hrow := sum_row_of_mem_rowStochastic hA i
    have h1 : ∀ j l, A i j * A i l * ‖z j - z l‖ ^ 2 =
        A i j * A i l * ‖z j‖ ^ 2 + A i j * A i l * ‖z l‖ ^ 2 -
          2 * ⟪A i j • z j, A i l • z l⟫ := fun j l ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : ∑ j, ∑ l, A i j * A i l * ‖z j‖ ^ 2 = ∑ j, A i j * ‖z j‖ ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show (∑ l, A i j * A i l * ‖z j‖ ^ 2) = (A i j * ‖z j‖ ^ 2) * ∑ l, A i l by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring, hrow, mul_one]
    have hb : ∑ j, ∑ l, A i j * A i l * ‖z l‖ ^ 2 = ∑ l, A i l * ‖z l‖ ^ 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [show (∑ j, A i j * A i l * ‖z l‖ ^ 2) = (A i l * ‖z l‖ ^ 2) * ∑ j, A i j by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring, hrow, mul_one]
    have hc : ∑ j, ∑ l, 2 * ⟪A i j • z j, A i l • z l⟫ = 2 * ‖∑ j, A i j • z j‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
    rw [ha, hb, hc]; ring
  simp_rw [hexp, mul_sub, Finset.sum_sub_distrib]
  have hstat : ∑ i, φ i * (2 * ∑ j, A i j * ‖z j‖ ^ 2) = 2 * ∑ j, φ j * ‖z j‖ ^ 2 := by
    calc ∑ i, φ i * (2 * ∑ j, A i j * ‖z j‖ ^ 2)
        = 2 * ∑ i, ∑ j, (φ i * A i j) * ‖z j‖ ^ 2 := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 2 * ∑ j, (∑ i, φ i * A i j) * ‖z j‖ ^ 2 := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = 2 * ∑ j, φ j * ‖z j‖ ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have h := congrFun hφA j; simp only [vecMul, dotProduct] at h; rw [h]
  have hself : ∑ i, φ i * (2 * ‖∑ j, A i j • z j‖ ^ 2) =
      2 * ∑ i, φ i * ‖∑ j, A i j • z j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hstat, hself]; ring

private lemma weighted_sum_norm_sub_sq_eq_half_pairs {φ : ι → ℝ} (hφ_sum : ∑ i, φ i = 1)
    (x : ι → E) :
    ∑ u, φ u * ‖x u - ∑ w, φ w • x w‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * φ v * ‖x u - x v‖ ^ 2 := by
  let xbar := ∑ w, φ w • x w
  have hexp : ∀ u v, φ u * φ v * ‖x u - x v‖ ^ 2 =
      φ u * φ v * ‖x u - xbar‖ ^ 2 + φ u * φ v * ‖x v - xbar‖ ^ 2 -
        2 * ⟪φ u • (x u - xbar), φ v • (x v - xbar)⟫ := fun u v ↦ by
    rw [show x u - x v = (x u - xbar) - (x v - xbar) by abel, norm_sub_sq_real,
      real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∑ u, ∑ v, φ u * φ v * ‖x u - xbar‖ ^ 2 = ∑ u, φ u * ‖x u - xbar‖ ^ 2 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [show (∑ v, φ u * φ v * ‖x u - xbar‖ ^ 2) = (φ u * ‖x u - xbar‖ ^ 2) * ∑ v, φ v by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring, hφ_sum, mul_one]
  have h2 : ∑ u, ∑ v, φ u * φ v * ‖x v - xbar‖ ^ 2 = ∑ v, φ v * ‖x v - xbar‖ ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [show (∑ u, φ u * φ v * ‖x v - xbar‖ ^ 2) = (φ v * ‖x v - xbar‖ ^ 2) * ∑ u, φ u by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring, hφ_sum, mul_one]
  have hzero : ∑ u, φ u • (x u - xbar) = 0 := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hφ_sum, one_smul, sub_self,
      xbar]
  have h3 : ∑ u, ∑ v, 2 * ⟪φ u • (x u - xbar), φ v • (x v - xbar)⟫ = 0 := by
    simp_rw [← Finset.mul_sum, ← inner_sum, ← sum_inner, hzero, inner_zero_left, mul_zero]
  rw [h1, h2, h3]; ring

private lemma weighted_sum_norm_sub_sq_pos {φ : ι → ℝ} (hφ_pos : ∀ i, 0 < φ i)
    (hφ_sum : ∑ i, φ i = 1) {x : ι → E} (u₀ u₁ : ι) (hne : x u₀ ≠ x u₁) :
    0 < ∑ i, φ i * ‖x i - ∑ w, φ w • x w‖ ^ 2 := by
  rw [weighted_sum_norm_sub_sq_eq_half_pairs hφ_sum x]
  have hterm : 0 < φ u₀ * φ u₁ * ‖x u₀ - x u₁‖ ^ 2 :=
    mul_pos (mul_pos (hφ_pos u₀) (hφ_pos u₁))
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2)
  have hsingle := Finset.single_le_sum (f := fun v ↦ φ u₀ * φ v * ‖x u₀ - x v‖ ^ 2)
    (fun v _ ↦ mul_nonneg (mul_nonneg (hφ_pos u₀).le (hφ_pos v).le) (sq_nonneg _))
    (Finset.mem_univ u₁)
  have houter := Finset.single_le_sum
    (f := fun u ↦ ∑ v, φ u * φ v * ‖x u - x v‖ ^ 2)
    (fun u _ ↦ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (mul_nonneg (hφ_pos u).le (hφ_pos v).le) (sq_nonneg _))
    (Finset.mem_univ u₀)
  linarith [hterm.trans_le (hsingle.trans houter)]

section ContractionMain

variable [DecidableEq ι]

private lemma sum_weighted_norm_sub_sq_le_of_step [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) {φ : ι → ℝ} (hφ_nn : ∀ i, 0 ≤ φ i) (hφ_sum : ∑ i, φ i = 1)
    (hφA : φ ᵥ* A = φ) (R : DirectedRouting A) {c : ℝ} (hc_nn : 0 ≤ c)
    (hstep : ∀ i j, i ≠ j → 0 < A i j → c ≤ φ i * A i i * A i j) (z : ι → E)
    (hz_mean : ∑ i, φ i • z i = 0) :
    ∑ i, φ i * ‖∑ j, A i j • z j‖ ^ 2 ≤
      (1 - 2 * c / ((maxVecEntry φ) ^ 2 * R.maxLength * maxEdgeUtility R)) *
        ∑ i, φ i * ‖z i‖ ^ 2 := by
  let arcs : Finset (ι × ι) := Finset.univ.filter fun e : ι × ι ↦ e.1 ≠ e.2 ∧ 0 < A e.1 e.2
  -- Step 1: Lower-bound the Dirichlet variance drop via off-diagonal positive arcs
  have hdiff : c * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 ≤
      ∑ i, φ i * ‖z i‖ ^ 2 - ∑ i, φ i * ‖∑ j, A i j • z j‖ ^ 2 := by
    rw [weighted_variance_identity hA hφA z]
    have hsplit : ∀ i : ι, 2 * ∑ j with i ≠ j ∧ 0 < A i j, A i i * A i j * ‖z j - z i‖ ^ 2 ≤
        ∑ j, ∑ l, A i j * A i l * ‖z j - z l‖ ^ 2 := fun i ↦ by
      let T : Finset ι := Finset.univ.filter fun j ↦ i ≠ j ∧ 0 < A i j
      let S₁ : Finset (ι × ι) := T.image fun j ↦ (i, j)
      let S₂ : Finset (ι × ι) := T.image fun j ↦ (j, i)
      have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun jl h1 h2 ↦ by
        rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨k, hk, heq⟩
        exact (Finset.mem_filter.mp hk).2.1 (Prod.mk.inj heq).1.symm
      have hs1 : ∑ jl ∈ S₁, A i jl.1 * A i jl.2 * ‖z jl.1 - z jl.2‖ ^ 2 =
          ∑ j ∈ T, A i i * A i j * ‖z j - z i‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).2)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [norm_sub_rev]
      have hs2 : ∑ jl ∈ S₂, A i jl.1 * A i jl.2 * ‖z jl.1 - z jl.2‖ ^ 2 =
          ∑ j ∈ T, A i i * A i j * ‖z j - z i‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ (Prod.mk.inj h).1)]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (S₁ ∪ S₂))
        (f := fun jl : ι × ι ↦ A i jl.1 * A i jl.2 * ‖z jl.1 - z jl.2‖ ^ 2) fun jl _ _ ↦
          mul_nonneg (mul_nonneg (nonneg_of_mem_rowStochastic hA) (nonneg_of_mem_rowStochastic hA))
            (sq_nonneg _)
      rw [Finset.sum_union hdisj, hs1, hs2, Fintype.sum_prod_type] at hsub
      linarith
    have hlow1 : 2 * ∑ e ∈ arcs, φ e.1 * A e.1 e.1 * A e.1 e.2 * ‖z e.2 - z e.1‖ ^ 2 ≤
        ∑ i, φ i * ∑ j, ∑ l, A i j * A i l * ‖z j - z l‖ ^ 2 := by
      have heq : 2 * ∑ e ∈ arcs, φ e.1 * A e.1 e.1 * A e.1 e.2 * ‖z e.2 - z e.1‖ ^ 2 =
          ∑ i, φ i * (2 * ∑ j with i ≠ j ∧ 0 < A i j, A i i * A i j * ‖z j - z i‖ ^ 2) := by
        rw [Finset.mul_sum]
        dsimp only [arcs]
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          split_ifs <;> ring
      rw [heq]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsplit i) (hφ_nn i)
    have hlow2 : 2 * (c * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2) ≤
        2 * ∑ e ∈ arcs, φ e.1 * A e.1 e.1 * A e.1 e.2 * ‖z e.2 - z e.1‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he ↦ ?_) zero_le_two
      obtain ⟨hne, hpos⟩ := (Finset.mem_filter.mp he).2
      exact mul_le_mul_of_nonneg_right (hstep e.1 e.2 hne hpos) (sq_nonneg _)
    linarith [hlow2.trans hlow1]
  -- Step 2: Upper-bound the weighted variance via the directed routing Poincaré inequality
  have hvar : ∑ i, φ i * ‖z i‖ ^ 2 ≤
      (1 / 2 : ℝ) * (maxVecEntry φ) ^ 2 * R.maxLength * maxEdgeUtility R *
        ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 := by
    have hvar0 := weighted_sum_norm_sub_sq_eq_half_pairs hφ_sum z
    simp_rw [show ∀ i, z i - ∑ w, φ w • z w = z i from fun i ↦ by rw [hz_mean, sub_zero]] at hvar0
    rw [hvar0]
    have hpair : ∑ u, ∑ v, φ u * φ v * ‖z u - z v‖ ^ 2 ≤
        (maxVecEntry φ) ^ 2 * R.maxLength *
          ∑ p : ι × ι, ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2 := by
      rw [← Fintype.sum_prod_type', Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hφ_le : φ p.1 * φ p.2 ≤ (maxVecEntry φ) ^ 2 := by
        rw [sq]
        exact mul_le_mul (le_maxVecEntry φ p.1) (le_maxVecEntry φ p.2) (hφ_nn p.2)
          ((hφ_nn p.1).trans (le_maxVecEntry φ p.1))
      have hpath := norm_sub_sq_le_length_mul_sum_walkEdgePairs (R.path_isPath p.1 p.2) z
      have hwalk_le : ‖z p.2 - z p.1‖ ^ 2 ≤
          (R.maxLength : ℝ) * ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset,
            ‖z e.2 - z e.1‖ ^ 2 :=
        hpath.trans (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (R.length_le_maxLength p.1 p.2))
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      calc φ p.1 * φ p.2 * ‖z p.1 - z p.2‖ ^ 2
          ≤ (maxVecEntry φ) ^ 2 * ‖z p.2 - z p.1‖ ^ 2 := by
            rw [norm_sub_rev (z p.1) (z p.2)]
            exact mul_le_mul_of_nonneg_right hφ_le (sq_nonneg _)
        _ ≤ (maxVecEntry φ) ^ 2 * ((R.maxLength : ℝ) *
              ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hwalk_le (sq_nonneg _)
        _ = (maxVecEntry φ) ^ 2 * R.maxLength *
              ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2 := by ring
    have hswap : ∑ p : ι × ι, ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2 =
        ∑ e ∈ arcs, (edgeUtility R e.1 e.2 : ℝ) * ‖z e.2 - z e.1‖ ^ 2 := by
      have hsub : ∀ p : ι × ι, (walkEdgePairs (R.path p.1 p.2)).toFinset ⊆ arcs := fun p e he ↦ by
        have hne := mem_walkEdgePairs_ne_and_adj (R.path_isPath p.1 p.2) (List.mem_toFinset.mp he)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.1, hne.2⟩
      have hterm : ∀ p : ι × ι,
          ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2 =
            ∑ e ∈ arcs, if (e.1, e.2) ∈ walkEdgePairs (R.path p.1 p.2) then
              ‖z e.2 - z e.1‖ ^ 2 else 0 := fun p ↦ by
        calc ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2
            = ∑ e ∈ arcs ∩ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2 := by
                rw [Finset.inter_eq_right.mpr (hsub p)]
          _ = ∑ e ∈ arcs, if e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset then
                ‖z e.2 - z e.1‖ ^ 2 else 0 := (Finset.sum_ite_mem _ _ _).symm
          _ = ∑ e ∈ arcs, if (e.1, e.2) ∈ walkEdgePairs (R.path p.1 p.2) then
                ‖z e.2 - z e.1‖ ^ 2 else 0 :=
                Finset.sum_congr rfl fun e _ ↦ by simp only [List.mem_toFinset]
      calc ∑ p : ι × ι, ∑ e ∈ (walkEdgePairs (R.path p.1 p.2)).toFinset, ‖z e.2 - z e.1‖ ^ 2
          = ∑ p : ι × ι, ∑ e ∈ arcs, if (e.1, e.2) ∈ walkEdgePairs (R.path p.1 p.2) then
              ‖z e.2 - z e.1‖ ^ 2 else 0 := Finset.sum_congr rfl fun p _ ↦ hterm p
        _ = ∑ e ∈ arcs, ∑ p : ι × ι, if (e.1, e.2) ∈ walkEdgePairs (R.path p.1 p.2) then
              ‖z e.2 - z e.1‖ ^ 2 else 0 := Finset.sum_comm
        _ = ∑ e ∈ arcs, (edgeUtility R e.1 e.2 : ℝ) * ‖z e.2 - z e.1‖ ^ 2 :=
              Finset.sum_congr rfl fun e _ ↦ by
                rw [edgeUtility_def, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hutil : ∑ e ∈ arcs, (edgeUtility R e.1 e.2 : ℝ) * ‖z e.2 - z e.1‖ ^ 2 ≤
        (maxEdgeUtility R : ℝ) * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (edgeUtility_le_maxEdgeUtility R e.1 e.2)) (sq_nonneg _)
    calc (1 / 2 : ℝ) * ∑ u, ∑ v, φ u * φ v * ‖z u - z v‖ ^ 2
        ≤ (1 / 2 : ℝ) * ((maxVecEntry φ) ^ 2 * R.maxLength *
            ((maxEdgeUtility R : ℝ) * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hpair.trans (mul_le_mul_of_nonneg_left
            (hswap.symm ▸ hutil) (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))) (by norm_num)
      _ = (1 / 2 : ℝ) * (maxVecEntry φ) ^ 2 * R.maxLength * maxEdgeUtility R *
            ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 := by ring
  -- Step 3: Combine the variance-drop lower bound and Poincaré upper bound
  by_cases hzero : (maxVecEntry φ) ^ 2 * (R.maxLength : ℝ) * maxEdgeUtility R = 0
  · have hvar0 : ∑ i, φ i * ‖z i‖ ^ 2 ≤ 0 := by
      refine hvar.trans_eq ?_
      rw [mul_assoc (1 / 2 : ℝ), mul_assoc (1 / 2 : ℝ), hzero, mul_zero, zero_mul]
    have hvar_eq : ∑ i, φ i * ‖z i‖ ^ 2 = 0 :=
      le_antisymm hvar0 (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφ_nn i) (sq_nonneg _))
    have haz_nn : 0 ≤ ∑ i, φ i * ‖∑ j, A i j • z j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφ_nn i) (sq_nonneg _)
    have harcs : 0 ≤ c * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 :=
      mul_nonneg hc_nn (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hvar_eq, le_antisymm (by linarith) haz_nn, mul_zero]
  · have hden_pos : 0 < (maxVecEntry φ) ^ 2 * (R.maxLength : ℝ) * maxEdgeUtility R :=
      lt_of_le_of_ne (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) (Ne.symm hzero)
    set d : ℝ := (maxVecEntry φ) ^ 2 * (R.maxLength : ℝ) * maxEdgeUtility R
    have hvar_d : ∑ i, φ i * ‖z i‖ ^ 2 ≤ (1 / 2 : ℝ) * d * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 := by
      simpa only [d, mul_assoc] using hvar
    have hscale : 2 * c / d * ∑ i, φ i * ‖z i‖ ^ 2 ≤ c * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 := by
      calc 2 * c / d * ∑ i, φ i * ‖z i‖ ^ 2
          ≤ 2 * c / d * ((1 / 2 : ℝ) * d * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hvar_d
                (div_nonneg (mul_nonneg zero_le_two hc_nn) hden_pos.le)
        _ = (2 * (1 / 2 : ℝ)) * (d / d) * (c * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2) := by ring
        _ = c * ∑ e ∈ arcs, ‖z e.2 - z e.1‖ ^ 2 := by rw [div_self hden_pos.ne']; ring
    linarith

/-- **Row-stochastic directed contraction**: for an irreducible row-stochastic matrix `A` with
positive diagonal entries and left stationary probability vector `φ`, and any routing `R`, the
`φ`-weighted distance to `xbar := ∑ i, φ i • x i` contracts by
`directedContractionCoeffRowSharp A φ R.maxLength (maxEdgeUtility R)`. -/
theorem sum_weighted_norm_sub_sq_mulVec_le_sharp [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hdiag : ∀ i, 0 < A i i) {φ : ι → ℝ}
    (hφ_nn : ∀ i, 0 ≤ φ i) (hφ_sum : ∑ i, φ i = 1) (hφA : φ ᵥ* A = φ)
    (R : DirectedRouting A) (x : ι → E) :
    let xbar : E := ∑ i, φ i • x i
    ∑ i, φ i * ‖(∑ j, A i j • x j) - xbar‖ ^ 2 ≤
      directedContractionCoeffRowSharp A φ R.maxLength (maxEdgeUtility R) *
        ∑ i, φ i * ‖x i - xbar‖ ^ 2 := by
  intro xbar
  let z : ι → E := fun i ↦ x i - xbar
  have hz_mean : ∑ i, φ i • z i = 0 := by
    simp only [z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hφ_sum, one_smul, sub_self,
      xbar]
  have hAz : ∀ i, (∑ j, A i j • x j) - xbar = ∑ j, A i j • z j := fun i ↦ by
    simp only [z, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_row_of_mem_rowStochastic hA i, one_smul]
  simp_rw [hAz]
  have hmin_nn : 0 ≤ minVecEntry φ := le_minVecEntry_iff.mpr hφ_nn
  refine sum_weighted_norm_sub_sq_le_of_step hA hφ_nn hφ_sum hφA R
    (mul_nonneg hmin_nn (sq_nonneg _)) (fun i j _ hij ↦ ?_) z hz_mean
  have ha_nn : 0 ≤ leastPosEntry A := leastPosEntry_nonneg A
  calc minVecEntry φ * (leastPosEntry A) ^ 2
      = minVecEntry φ * leastPosEntry A * leastPosEntry A := by ring
    _ ≤ φ i * A i i * A i j :=
        mul_le_mul (mul_le_mul (minVecEntry_le φ i) (leastPosEntry_le (hdiag i)) ha_nn (hφ_nn i))
          (leastPosEntry_le hij) ha_nn (mul_nonneg (hφ_nn i) (hdiag i).le)

/-- **Row-stochastic directed contraction**: same as
`sum_weighted_norm_sub_sq_mulVec_le_sharp` with the standard coefficient
`directedContractionCoeffRow`. -/
theorem sum_weighted_norm_sub_sq_mulVec_le [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hdiag : ∀ i, 0 < A i i) {φ : ι → ℝ}
    (hφ_nn : ∀ i, 0 ≤ φ i) (hφ_sum : ∑ i, φ i = 1) (hφA : φ ᵥ* A = φ)
    (R : DirectedRouting A) (x : ι → E) :
    let xbar : E := ∑ i, φ i • x i
    ∑ i, φ i * ‖(∑ j, A i j • x j) - xbar‖ ^ 2 ≤
      directedContractionCoeffRow A φ R.maxLength (maxEdgeUtility R) *
        ∑ i, φ i * ‖x i - xbar‖ ^ 2 := by
  intro xbar
  have hsharp := sum_weighted_norm_sub_sq_mulVec_le_sharp hA hdiag hφ_nn hφ_sum hφA R x
  have hle := directedContractionCoeffRowSharp_le A φ hφ_nn R.maxLength (maxEdgeUtility R)
  exact hsharp.trans (mul_le_mul_of_nonneg_right hle
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφ_nn i) (sq_nonneg _)))

/-- For an irreducible row-stochastic matrix with positive diagonal entries and strictly positive
left stationary probability vector `φ`, `directedContractionCoeffRowSharp` lies in `[0, 1)`. -/
lemma directedContractionCoeffRowSharp_mem_Ico [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) (hdiag : ∀ i, 0 < A i i)
    {φ : ι → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_sum : ∑ i, φ i = 1) (hφA : φ ᵥ* A = φ)
    (R : DirectedRouting A) :
    directedContractionCoeffRowSharp A φ R.maxLength (maxEdgeUtility R) ∈ Set.Ico 0 1 := by
  obtain ⟨u₀, u₁, hu⟩ := exists_pair_ne ι
  let x : ι → ℝ := Pi.single u₀ (1 : ℝ)
  have hwitness := sum_weighted_norm_sub_sq_mulVec_le_sharp hA hdiag (fun i ↦ (hφ_pos i).le)
    hφ_sum hφA R x
  dsimp only at hwitness
  set xbar : ℝ := ∑ i, φ i • x i
  have hpos_var : 0 < ∑ i, φ i * ‖x i - xbar‖ ^ 2 :=
    weighted_sum_norm_sub_sq_pos hφ_pos hφ_sum u₀ u₁ (by simp [x, hu.symm])
  have hlhs_nn : 0 ≤ ∑ i, φ i * ‖(∑ j, A i j • x j) - xbar‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hφ_pos i).le (sq_nonneg _)
  have hsharp_nn : 0 ≤ directedContractionCoeffRowSharp A φ R.maxLength (maxEdgeUtility R) := by
    by_contra! hlt
    linarith [mul_neg_of_neg_of_pos hlt hpos_var]
  have hnum_pos : 0 < 2 * (minVecEntry φ * (leastPosEntry A) ^ 2) :=
    mul_pos zero_lt_two (mul_pos (minVecEntry_pos_of_pos hφ_pos)
      (pow_pos (leastPosEntry_pos_of_isIrreducible hirr) 2))
  have hden_pos : 0 < (maxVecEntry φ) ^ 2 * (R.maxLength : ℝ) * maxEdgeUtility R :=
    mul_pos (mul_pos (pow_pos (maxVecEntry_pos_of_pos hφ_pos) 2)
      (Nat.cast_pos.mpr R.one_le_maxLength)) (Nat.cast_pos.mpr R.one_le_maxEdgeUtility)
  refine ⟨hsharp_nn, ?_⟩
  unfold directedContractionCoeffRowSharp
  linarith [div_pos hnum_pos hden_pos]

/-- For an irreducible row-stochastic matrix with positive diagonal entries and strictly positive
left stationary probability vector `φ`, `directedContractionCoeffRow` lies in `[0, 1)`. -/
lemma directedContractionCoeffRow_mem_Ico [Nontrivial ι] {A : Matrix ι ι ℝ}
    (hA : A ∈ rowStochastic ℝ ι) (hirr : A.IsIrreducible) (hdiag : ∀ i, 0 < A i i)
    {φ : ι → ℝ} (hφ_pos : ∀ i, 0 < φ i) (hφ_sum : ∑ i, φ i = 1) (hφA : φ ᵥ* A = φ)
    (R : DirectedRouting A) :
    directedContractionCoeffRow A φ R.maxLength (maxEdgeUtility R) ∈ Set.Ico 0 1 := by
  have hsharp := directedContractionCoeffRowSharp_mem_Ico hA hirr hdiag hφ_pos hφ_sum hφA R
  have hnum_pos : 0 < minVecEntry φ * (leastPosEntry A) ^ 2 :=
    mul_pos (minVecEntry_pos_of_pos hφ_pos) (pow_pos (leastPosEntry_pos_of_isIrreducible hirr) 2)
  have hden_pos : 0 < (maxVecEntry φ) ^ 2 * (R.maxLength : ℝ) * maxEdgeUtility R :=
    mul_pos (mul_pos (pow_pos (maxVecEntry_pos_of_pos hφ_pos) 2)
      (Nat.cast_pos.mpr R.one_le_maxLength)) (Nat.cast_pos.mpr R.one_le_maxEdgeUtility)
  refine ⟨hsharp.1.trans (directedContractionCoeffRowSharp_le A φ (fun i ↦ (hφ_pos i).le) _ _),
    ?_⟩
  unfold directedContractionCoeffRow
  linarith [div_pos hnum_pos hden_pos]

private def mapArrowWalk {V : Type*} {Q₁ Q₂ : V → V → Type*} (f : ∀ {a b}, Q₁ a b → Q₂ a b)
    {s t : V} (p : TauCeti.ArrowWalk Q₁ s t) : TauCeti.ArrowWalk Q₂ s t :=
  @Quiver.Path.rec V ⟨Q₁⟩ s (fun u _ ↦ TauCeti.ArrowWalk Q₂ s u)
    (.nil s) (fun _ e ih ↦ ih.cons (f e)) t p

private lemma mapArrowWalk_vertices {V : Type*} {Q₁ Q₂ : V → V → Type*}
    (f : ∀ {a b}, Q₁ a b → Q₂ a b) {s t : V} (p : TauCeti.ArrowWalk Q₁ s t) :
    (mapArrowWalk f p).vertices = p.vertices := by
  refine @Quiver.Path.rec V ⟨Q₁⟩ s
    (fun u (q : TauCeti.ArrowWalk Q₁ s u) ↦ (mapArrowWalk f q).vertices = q.vertices)
    rfl (fun _ _ ih ↦ ?_) t p
  simpa [mapArrowWalk] using ih

private lemma mapArrowWalk_length {V : Type*} {Q₁ Q₂ : V → V → Type*}
    (f : ∀ {a b}, Q₁ a b → Q₂ a b) {s t : V} (p : TauCeti.ArrowWalk Q₁ s t) :
    (mapArrowWalk f p).length = p.length := by
  refine @Quiver.Path.rec V ⟨Q₁⟩ s
    (fun u (q : TauCeti.ArrowWalk Q₁ s u) ↦ (mapArrowWalk f q).length = q.length)
    rfl (fun _ _ ih ↦ ?_) t p
  simpa [mapArrowWalk, TauCeti.ArrowWalk.length] using ih

private lemma walkEdgePairs_mapArrowWalk {V : Type*} {D₁ D₂ : Digraph V}
    (f : ∀ {a b}, D₁.AdjHom a b → D₂.AdjHom a b) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) :
    walkEdgePairs (mapArrowWalk f p) = walkEdgePairs p := by
  refine @Quiver.Path.rec V ⟨D₁.AdjHom⟩ s
    (fun u (q : TauCeti.ArrowWalk D₁.AdjHom s u) ↦
      walkEdgePairs (mapArrowWalk f q) = walkEdgePairs q)
    (by simp [mapArrowWalk]) (fun _ _ ih ↦ ?_) t p
  simpa [mapArrowWalk, walkEdgePairs_cons] using ih

/-- **Column-stochastic directed contraction (sharp)**: for an irreducible column-stochastic matrix
`B` with positive diagonal entries and right stationary probability vector `π`, and any routing `R`,
the `π`-weighted norm of `π_i⁻¹ (∑ j, B i j • y j) - ∑ j, y j` contracts by
`directedContractionCoeffColSharp B π R.maxLength (maxEdgeUtility R)`. -/
theorem sum_weighted_norm_sub_sq_colStochastic_le_sharp [Nontrivial ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) (hdiag : ∀ i, 0 < B i i) {π : ι → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπB : B *ᵥ π = π)
    (R : DirectedRouting B) (y : ι → E) :
    let ysum : E := ∑ j, y j
    ∑ i, π i * ‖(π i)⁻¹ • (∑ j, B i j • y j) - ysum‖ ^ 2 ≤
      directedContractionCoeffColSharp B π R.maxLength (maxEdgeUtility R) *
        ∑ i, π i * ‖(π i)⁻¹ • y i - ysum‖ ^ 2 := by
  intro ysum
  -- Step 1: Form the row-stochastic similarity matrix P_{ij} = B_{ij} π_j / π_i with stationary π
  let P : Matrix ι ι ℝ := fun i j ↦ B i j * π j / π i
  have hP_row : P ∈ rowStochastic ℝ ι := by
    rw [mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ div_nonneg (mul_nonneg (nonneg_of_mem_colStochastic hB) (hπ_pos j).le)
      (hπ_pos i).le, fun i ↦ ?_⟩
    calc ∑ j, B i j * π j / π i = (π i)⁻¹ * ∑ j, B i j * π j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (π i)⁻¹ * π i := by
          have h := congrFun hπB i; simpa [mulVec, dotProduct] using congrArg ((π i)⁻¹ * ·) h
      _ = 1 := inv_mul_cancel₀ (hπ_pos i).ne'
  have hπP : π ᵥ* P = π := by
    ext j
    simp only [vecMul, dotProduct, P]
    calc ∑ i, π i * (B i j * π j / π i) = π j * ∑ i, B i j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [(hπ_pos i).ne']
      _ = π j := by rw [sum_col_of_mem_colStochastic hB j, mul_one]
  -- Step 2: Transport the directed routing R from B to P preserving maxLength and maxEdgeUtility
  let f : ∀ {a b}, B.supportDigraph.AdjHom a b → P.supportDigraph.AdjHom a b :=
    fun {a b} e ↦ ⟨div_pos (mul_pos e.down (hπ_pos b)) (hπ_pos a)⟩
  let hRP : DirectedRouting P :=
    { path := fun u v ↦ mapArrowWalk f (R.path u v)
      path_isPath := fun u v ↦ by
        rw [TauCeti.ArrowWalk.isPath_def, mapArrowWalk_vertices]
        exact (TauCeti.ArrowWalk.isPath_def (R.path u v)).mp (R.path_isPath u v) }
  have hlen : hRP.maxLength = R.maxLength := by
    simp only [DirectedRouting.maxLength_def, hRP, mapArrowWalk_length]
  have hutil : maxEdgeUtility hRP = maxEdgeUtility R := by
    simp only [maxEdgeUtility_def, edgeUtility_def, hRP, walkEdgePairs_mapArrowWalk]
  -- Step 3: Apply the row-stochastic contraction step to z_i = π_i⁻¹ y_i - ysum
  let z : ι → E := fun i ↦ (π i)⁻¹ • y i - ysum
  have hz_mean : ∑ i, π i • z i = 0 := by
    simp only [z, smul_sub, Finset.sum_sub_distrib, smul_smul]
    have hs1 : ∑ i, (π i * (π i)⁻¹) • y i = ysum :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_inv_cancel₀ (hπ_pos i).ne', one_smul]
    rw [hs1, ← Finset.sum_smul, hπ_sum, one_smul, sub_self]
  have hPz : ∀ i, ∑ j, P i j • z j = (π i)⁻¹ • (∑ j, B i j • y j) - ysum := fun i ↦ by
    simp only [z, P, smul_sub, Finset.sum_sub_distrib]
    have hs1 : ∑ j, (B i j * π j / π i) • ((π j)⁻¹ • y j) = (π i)⁻¹ • ∑ j, B i j • y j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp [(hπ_pos i).ne', (hπ_pos j).ne']
    have hs2 : ∑ j, (B i j * π j / π i) • ysum = ysum := by
      rw [← Finset.sum_smul, sum_row_of_mem_rowStochastic hP_row i, one_smul]
    rw [hs1, hs2]
  have hres := sum_weighted_norm_sub_sq_le_of_step hP_row (fun i ↦ (hπ_pos i).le) hπ_sum hπP hRP
    (mul_nonneg (minVecEntry_pos_of_pos hπ_pos).le (sq_nonneg _)) (fun i j _ hij ↦ by
      have hijB : 0 < B i j := by
        by_contra! hle
        exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hle (hπ_pos j).le) (hπ_pos i).le) hij
      have hcancel : π i * P i i * P i j = π j * B i i * B i j := by
        simp only [P]; field_simp [(hπ_pos i).ne']
      rw [hcancel]
      have ha_nn : 0 ≤ leastPosEntry B := leastPosEntry_nonneg B
      calc minVecEntry π * (leastPosEntry B) ^ 2
          = minVecEntry π * leastPosEntry B * leastPosEntry B := by ring
        _ ≤ π j * B i i * B i j :=
            mul_le_mul (mul_le_mul (minVecEntry_le π j) (leastPosEntry_le (hdiag i)) ha_nn
              (hπ_pos j).le) (leastPosEntry_le hijB) ha_nn (mul_nonneg (hπ_pos j).le (hdiag i).le))
    z hz_mean
  simp_rw [hPz, hlen, hutil] at hres
  simpa only [z, directedContractionCoeffColSharp] using hres

/-- **Column-stochastic directed contraction**: same as
`sum_weighted_norm_sub_sq_colStochastic_le_sharp` with the standard coefficient
`directedContractionCoeffCol`. -/
theorem sum_weighted_norm_sub_sq_colStochastic_le [Nontrivial ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) (hdiag : ∀ i, 0 < B i i) {π : ι → ℝ}
    (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπB : B *ᵥ π = π)
    (R : DirectedRouting B) (y : ι → E) :
    let ysum : E := ∑ j, y j
    ∑ i, π i * ‖(π i)⁻¹ • (∑ j, B i j • y j) - ysum‖ ^ 2 ≤
      directedContractionCoeffCol B π R.maxLength (maxEdgeUtility R) *
        ∑ i, π i * ‖(π i)⁻¹ • y i - ysum‖ ^ 2 := by
  intro ysum
  have hsharp := sum_weighted_norm_sub_sq_colStochastic_le_sharp hB hdiag hπ_pos hπ_sum hπB R y
  have hle := directedContractionCoeffColSharp_le B π hπ_pos R.maxLength (maxEdgeUtility R)
  exact hsharp.trans (mul_le_mul_of_nonneg_right hle
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_pos i).le (sq_nonneg _)))

/-- For an irreducible column-stochastic matrix with positive diagonal entries and strictly
positive right stationary probability vector `π`, `directedContractionCoeffColSharp` lies in
`[0, 1)`. -/
lemma directedContractionCoeffColSharp_mem_Ico [Nontrivial ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) (hirr : B.IsIrreducible) (hdiag : ∀ i, 0 < B i i)
    {π : ι → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπB : B *ᵥ π = π)
    (R : DirectedRouting B) :
    directedContractionCoeffColSharp B π R.maxLength (maxEdgeUtility R) ∈ Set.Ico 0 1 := by
  obtain ⟨u₀, u₁, hu⟩ := exists_pair_ne ι
  let e₀ : ι → ℝ := Pi.single u₀ 1
  let y : ι → ℝ := fun i ↦ π i * e₀ i
  have hwitness := sum_weighted_norm_sub_sq_colStochastic_le_sharp hB hdiag hπ_pos hπ_sum hπB R y
  dsimp only at hwitness
  set ysum : ℝ := ∑ j, y j
  have hpos_var : 0 < ∑ i, π i * ‖(π i)⁻¹ • y i - ysum‖ ^ 2 := by
    have hmean : ysum = ∑ j, π j • ((π j)⁻¹ • y j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [smul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀ (hπ_pos j).ne']
    rw [hmean]
    exact weighted_sum_norm_sub_sq_pos hπ_pos hπ_sum u₀ u₁
      (by simp [y, e₀, hu.symm, (hπ_pos u₀).ne'])
  have hlhs_nn : 0 ≤ ∑ i, π i * ‖(π i)⁻¹ • (∑ j, B i j • y j) - ysum‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hπ_pos i).le (sq_nonneg _)
  have hsharp_nn : 0 ≤ directedContractionCoeffColSharp B π R.maxLength (maxEdgeUtility R) := by
    by_contra! hlt
    linarith [mul_neg_of_neg_of_pos hlt hpos_var]
  have hnum_pos : 0 < 2 * (minVecEntry π * (leastPosEntry B) ^ 2) :=
    mul_pos zero_lt_two (mul_pos (minVecEntry_pos_of_pos hπ_pos)
      (pow_pos (leastPosEntry_pos_of_isIrreducible hirr) 2))
  have hden_pos : 0 < (maxVecEntry π) ^ 2 * (R.maxLength : ℝ) * maxEdgeUtility R :=
    mul_pos (mul_pos (pow_pos (maxVecEntry_pos_of_pos hπ_pos) 2)
      (Nat.cast_pos.mpr R.one_le_maxLength)) (Nat.cast_pos.mpr R.one_le_maxEdgeUtility)
  refine ⟨hsharp_nn, ?_⟩
  unfold directedContractionCoeffColSharp
  linarith [div_pos hnum_pos hden_pos]

/-- For an irreducible column-stochastic matrix with positive diagonal entries and strictly
positive right stationary probability vector `π`, `directedContractionCoeffCol` lies in
`[0, 1)`. -/
lemma directedContractionCoeffCol_mem_Ico [Nontrivial ι] {B : Matrix ι ι ℝ}
    (hB : B ∈ colStochastic ℝ ι) (hirr : B.IsIrreducible) (hdiag : ∀ i, 0 < B i i)
    {π : ι → ℝ} (hπ_pos : ∀ i, 0 < π i) (hπ_sum : ∑ i, π i = 1) (hπB : B *ᵥ π = π)
    (R : DirectedRouting B) :
    directedContractionCoeffCol B π R.maxLength (maxEdgeUtility R) ∈ Set.Ico 0 1 := by
  have hsharp := directedContractionCoeffColSharp_mem_Ico hB hirr hdiag hπ_pos hπ_sum hπB R
  have hnum_pos : 0 < (minVecEntry π) ^ 2 * (leastPosEntry B) ^ 2 :=
    mul_pos (pow_pos (minVecEntry_pos_of_pos hπ_pos) 2)
      (pow_pos (leastPosEntry_pos_of_isIrreducible hirr) 2)
  have hden_pos : 0 < (maxVecEntry π) ^ 3 * (R.maxLength : ℝ) * maxEdgeUtility R :=
    mul_pos (mul_pos (pow_pos (maxVecEntry_pos_of_pos hπ_pos) 3)
      (Nat.cast_pos.mpr R.one_le_maxLength)) (Nat.cast_pos.mpr R.one_le_maxEdgeUtility)
  refine ⟨hsharp.1.trans (directedContractionCoeffColSharp_le B π hπ_pos _ _), ?_⟩
  unfold directedContractionCoeffCol
  linarith [div_pos hnum_pos hden_pos]

end ContractionMain

end Contraction

section Witnesses

/-- Concrete asymmetric irreducible row-stochastic `Fin 2` matrix `[[2/3, 1/3], [1/2, 1/2]]`. -/
@[expose] noncomputable def finTwoAsymmRowStochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(2 / 3 : ℝ), 1 / 3], ![1 / 2, 1 / 2]]

/-- Concrete asymmetric irreducible column-stochastic `Fin 2` matrix `[[2/3, 1/2], [1/3, 1/2]]`. -/
@[expose] noncomputable def finTwoAsymmColStochastic : Matrix (Fin 2) (Fin 2) ℝ :=
  finTwoAsymmRowStochasticᵀ

/-- `finTwoAsymmColStochastic` is the transpose of `finTwoAsymmRowStochastic`. -/
@[simp] lemma finTwoAsymmColStochastic_eq_transpose :
    finTwoAsymmColStochastic = finTwoAsymmRowStochasticᵀ := rfl

/-- Nontrivial asymmetric `Fin 2` contraction and stationary-lower-bound witness. -/
theorem finTwoDirectedContraction_witness :
    let φ : Fin 2 → ℝ := ![(3 / 5 : ℝ), 2 / 5]
    finTwoAsymmRowStochastic ∈ rowStochastic ℝ (Fin 2) ∧
      finTwoAsymmRowStochastic.IsIrreducible ∧
      finTwoAsymmColStochastic ∈ colStochastic ℝ (Fin 2) ∧
      finTwoAsymmColStochastic.IsIrreducible ∧
      (φ ᵥ* finTwoAsymmRowStochastic = φ) ∧
      (finTwoAsymmColStochastic *ᵥ φ = φ) ∧
      ((leastPosEntry finTwoAsymmRowStochastic) ^ 2 / 2 ≤ minVecEntry φ) ∧
      (∀ (R : DirectedRouting finTwoAsymmRowStochastic),
        directedContractionCoeffRow finTwoAsymmRowStochastic φ R.maxLength (maxEdgeUtility R) ∈
          Set.Ico 0 1) ∧
      (∀ (R : DirectedRouting finTwoAsymmColStochastic),
        directedContractionCoeffCol finTwoAsymmColStochastic φ R.maxLength (maxEdgeUtility R) ∈
          Set.Ico 0 1) := by
  intro φ
  have hnn : ∀ i j : Fin 2, 0 ≤ finTwoAsymmRowStochastic i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoAsymmRowStochastic]
  have hsto : finTwoAsymmRowStochastic ∈ rowStochastic ℝ (Fin 2) :=
    mem_rowStochastic_iff_sum.mpr ⟨hnn, fun i ↦ by
      fin_cases i <;> norm_num [finTwoAsymmRowStochastic, Fin.sum_univ_two]⟩
  have hpos : ∀ i j : Fin 2, 0 < finTwoAsymmRowStochastic i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [finTwoAsymmRowStochastic]
  have hirr : finTwoAsymmRowStochastic.IsIrreducible :=
    (isIrreducible_iff_forall_hasAccess hnn).mpr fun i j ↦ ⟨1, le_rfl, by simpa using hpos i j⟩
  have hcol : finTwoAsymmColStochastic ∈ colStochastic ℝ (Fin 2) :=
    transpose_mem_colStochastic_iff_mem_rowStochastic.mpr hsto
  have hirrB : finTwoAsymmColStochastic.IsIrreducible := hirr.transpose
  have hφ_pos : ∀ i : Fin 2, 0 < φ i := fun i ↦ by fin_cases i <;> norm_num [φ]
  have hφ_sum : ∑ i : Fin 2, φ i = 1 := by norm_num [φ, Fin.sum_univ_two]
  have hφA : φ ᵥ* finTwoAsymmRowStochastic = φ := by
    ext j; fin_cases j <;>
      norm_num [finTwoAsymmRowStochastic, φ, vecMul, dotProduct, Fin.sum_univ_two]
  have hφB : finTwoAsymmColStochastic *ᵥ φ = φ := by
    simpa [finTwoAsymmColStochastic, mulVec_transpose] using hφA
  have hlb : (leastPosEntry finTwoAsymmRowStochastic) ^ 2 / 2 ≤ minVecEntry φ := by
    refine le_minVecEntry_iff.mpr fun i ↦ ?_
    have h := stationaryVec_min_ge_pow_card hsto hirr (fun j ↦ (hφ_pos j).le) hφ_sum hφA i
    simpa using h
  exact ⟨hsto, hirr, hcol, hirrB, hφA, hφB, hlb,
    fun R ↦ directedContractionCoeffRow_mem_Ico hsto hirr (fun i ↦ hpos i i) hφ_pos hφ_sum hφA R,
    fun R ↦ directedContractionCoeffCol_mem_Ico hcol hirrB (fun i ↦ hpos i i) hφ_pos hφ_sum hφB R⟩

/-- Sharpness witness: the positive-diagonal assumption is necessary for consensus contraction.
On `Fin 2`, `A = ![![0, 1], ![1, 0]]` is irreducible and row-stochastic with `φ = ![1/2, 1/2]`,
yet `‖A *ᵥ x - x̄‖_φ^2 = ‖x - x̄‖_φ^2 > 0` for `x = ![1, -1]`. -/
theorem finTwoZeroDiagNotContracting_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
    let φ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    let x : Fin 2 → ℝ := ![1, -1]
    A ∈ rowStochastic ℝ (Fin 2) ∧ A.IsIrreducible ∧ (φ ᵥ* A = φ) ∧
      0 < ∑ i, φ i * ‖x i - ∑ j, φ j • x j‖ ^ 2 ∧
      ∑ i, φ i * ‖(∑ j, A i j • x j) - ∑ j, φ j • x j‖ ^ 2 =
        ∑ i, φ i * ‖x i - ∑ j, φ j • x j‖ ^ 2 := by
  intro A φ x
  have hnn : ∀ i j : Fin 2, 0 ≤ A i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hsto : A ∈ rowStochastic ℝ (Fin 2) := mem_rowStochastic_iff_sum.mpr ⟨hnn, fun i ↦ by
    fin_cases i <;> norm_num [A, Fin.sum_univ_two]⟩
  have hirr : A.IsIrreducible := by
    rw [isIrreducible_iff_isStronglyConnected_supportDigraph hnn]
    intro i j
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by norm_num [A])
    · exact .single (by norm_num [A])
    · exact .refl
  have hφA : φ ᵥ* A = φ := by
    ext j; fin_cases j <;> norm_num [A, φ, vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨hsto, hirr, hφA, ?_, ?_⟩
  · norm_num [φ, x, Fin.sum_univ_two]
  · norm_num [A, φ, x, Fin.sum_univ_two]

end Witnesses

end Matrix
