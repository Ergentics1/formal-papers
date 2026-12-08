module

public import PaperLib.Analysis.Matrix.Interlacing

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Affine Shifts, Ascending Weyl Inequalities, and Spectral Power Convergence

For finite Hermitian matrices over `[RCLike 𝕜]`, this module extends the ascending eigenvalue
enumeration `Matrix.IsHermitian.eigenvaluesInc` in three directions:

1. **Affine shifts and scalar multiples**: Hermiticity closure and exact ascending eigenvalue
   formulas for `0`, `1`, `(c : 𝕜) • 1`, `(c : 𝕜) • A`, `(c₁ : 𝕜) • 1 + (c₂ : 𝕜) • A`, and
   `(c₁ : 𝕜) • 1 - (c₂ : 𝕜) • A` (accounting for order preservation when `0 ≤ c₂` versus index
   reversal `Fin.rev` when `c₂ ≤ 0`), together with cast-free specializations over `ℝ`.
2. **Ascending Weyl additive inequalities and finite-sum extremal bounds**: upper and lower Weyl
   perturbation inequalities for `A + B` in ascending order, two-matrix extremal corollaries, and
   subadditivity of the largest ascending eigenvalue / superadditivity of the smallest ascending
   eigenvalue across arbitrary `Finset` and `Fintype` sums of Hermitian matrices.
3. **Spectral power convergence under a simple dominant eigenvalue `1`**: for a real symmetric
   matrix `C` on a nonempty finite index type with unit eigenvector `u` (`C *ᵥ u = u`,
   `u ⬝ᵥ u = 1`), largest eigenvalue `1`, and strict spectral gap `|λₖ(C)| < 1` for all
   `k ≠ card ι - 1`, the matrix powers `C ^ t` converge as `t → ∞` to the rank-one projection
   `Matrix.vecMulVec u u` (and to `(1 / card ι) • J` when `C *ᵥ 1 = 1`), together with `Fin 2`
   strict-inequality, positive-convergence, and spectral-gap sharpness witnesses.

## Main declarations

- `IsHermitian.real_smul`, `IsHermitian.real_smul_one`,
  `IsHermitian.real_smul_one_sub_real_smul`, `IsHermitian.real_smul_one_add_real_smul`,
  `IsHermitian.smul_real`, `IsHermitian.smul_one_real`,
  `IsHermitian.smul_one_sub_smul_real`, `IsHermitian.smul_one_add_smul_real`: Hermiticity closure
  under real scalar multiples and real affine combinations with the identity matrix.
- `IsHermitian.eigenvaluesInc_smul_one_add_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_add_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_of_neg`,
  `IsHermitian.eigenvaluesInc_real_smul_of_nonneg`,
  `IsHermitian.eigenvaluesInc_real_smul_of_nonpos`,
  `IsHermitian.eigenvaluesInc_real_smul_one`, `IsHermitian.eigenvaluesInc_zero`,
  `IsHermitian.eigenvaluesInc_one`: ascending eigenvalue formulas over `[RCLike 𝕜]`, with real
  specializations `IsHermitian.eigenvaluesInc_smul_one_real`,
  `IsHermitian.eigenvaluesInc_smul_real_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_real_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_add_real_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_real_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_real_of_nonpos`, and
  `IsHermitian.eigenvaluesInc_smul_one_sub_real_of_neg`.
- `IsHermitian.eigenvaluesInc_add_le`, `IsHermitian.le_eigenvaluesInc_add`,
  `IsHermitian.eigenvaluesInc_last_add_le`, `IsHermitian.add_eigenvaluesInc_zero_le`,
  `isHermitian_sum`, `IsHermitian.eigenvaluesInc_last_sum_le`,
  `IsHermitian.sum_eigenvaluesInc_zero_le`, `IsHermitian.eigenvaluesInc_last_sum_attach_le`,
  `IsHermitian.sum_attach_eigenvaluesInc_zero_le`,
  `IsHermitian.eigenvaluesInc_last_fintype_sum_le`,
  `IsHermitian.fintype_sum_eigenvaluesInc_zero_le`: ascending Weyl additive inequalities and
  finite-sum extremal eigenvalue bounds.
- `IsHermitian.tendsto_pow_vecMulVec_of_simple_eigenvalue_one`,
  `IsHermitian.tendsto_pow_const_of_mulVec_one`: spectral power convergence to rank-one outer
  products and uniform averaging matrices.
- `exists_strict_eigenvaluesInc_add_lt_fin_two`, `exists_tendsto_pow_const_fin_two`,
  `exists_not_tendsto_pow_swap_fin_two`: concrete `Fin 2` non-vacuity and sharpness witnesses.

## Source correspondence

- `\label{sec:an-matrix-ascending-weyl}`: module overview.
- `\label{prop:an-matrix-asc-weyl-hermitian-affine}`: `IsHermitian.real_smul`,
  `IsHermitian.real_smul_one`, `IsHermitian.real_smul_one_sub_real_smul`,
  `IsHermitian.real_smul_one_add_real_smul`, `IsHermitian.smul_real`,
  `IsHermitian.smul_one_real`, `IsHermitian.smul_one_sub_smul_real`,
  `IsHermitian.smul_one_add_smul_real`, `isHermitian_sum`.
- `\label{prop:an-matrix-asc-weyl-affine-eigs}`:
  `IsHermitian.eigenvaluesInc_smul_one_add_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_add_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_of_neg`,
  `IsHermitian.eigenvaluesInc_real_smul_of_nonneg`,
  `IsHermitian.eigenvaluesInc_real_smul_of_nonpos`,
  `IsHermitian.eigenvaluesInc_real_smul_one`, `IsHermitian.eigenvaluesInc_zero`,
  `IsHermitian.eigenvaluesInc_one`, `IsHermitian.eigenvaluesInc_smul_one_real`,
  `IsHermitian.eigenvaluesInc_smul_real_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_real_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_add_real_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_real_of_nonneg`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_real_of_nonpos`,
  `IsHermitian.eigenvaluesInc_smul_one_sub_real_of_neg`.
- `\label{thm:an-matrix-asc-weyl-additive}`: `IsHermitian.eigenvaluesInc_add_le`,
  `IsHermitian.le_eigenvaluesInc_add`, `IsHermitian.eigenvaluesInc_last_add_le`,
  `IsHermitian.add_eigenvaluesInc_zero_le`.
- `\label{cor:an-matrix-asc-weyl-finsum}`: `IsHermitian.eigenvaluesInc_last_sum_le`,
  `IsHermitian.sum_eigenvaluesInc_zero_le`, `IsHermitian.eigenvaluesInc_last_sum_attach_le`,
  `IsHermitian.sum_attach_eigenvaluesInc_zero_le`,
  `IsHermitian.eigenvaluesInc_last_fintype_sum_le`,
  `IsHermitian.fintype_sum_eigenvaluesInc_zero_le`.
- `\label{thm:an-matrix-asc-weyl-pow-outer}`:
  `IsHermitian.tendsto_pow_vecMulVec_of_simple_eigenvalue_one`.
- `\label{cor:an-matrix-asc-weyl-pow-const}`: `IsHermitian.tendsto_pow_const_of_mulVec_one`.
- `\label{prop:an-matrix-asc-weyl-witnesses}`: `exists_strict_eigenvaluesInc_add_lt_fin_two`,
  `exists_tendsto_pow_const_fin_two`, `exists_not_tendsto_pow_swap_fin_two`.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Affine Shifts and Scalar Multiples of Ascending Hermitian Eigenvalues -/

section HermitianAffineClosure

/-- Scaling a Hermitian matrix over `[RCLike 𝕜]` by a real scalar preserves Hermiticity. -/
theorem IsHermitian.real_smul {𝕜 ι : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c : ℝ) : ((c : 𝕜) • A).IsHermitian :=
  hA.smul (by simp [IsSelfAdjoint])

/-- Any real scalar multiple of the identity matrix over `[RCLike 𝕜]` is Hermitian. -/
theorem IsHermitian.real_smul_one {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] (c : ℝ) :
    ((c : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian :=
  isHermitian_one.real_smul c

/-- An affine difference `(c₁ : 𝕜) • 1 - (c₂ : 𝕜) • A` of the identity and a Hermitian matrix
with real coefficients is Hermitian. -/
theorem IsHermitian.real_smul_one_sub_real_smul {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (c₁ c₂ : ℝ) :
    ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) - (c₂ : 𝕜) • A).IsHermitian :=
  (IsHermitian.real_smul_one c₁).sub (hA.real_smul c₂)

/-- An affine sum `(c₁ : 𝕜) • 1 + (c₂ : 𝕜) • A` of the identity and a Hermitian matrix with real
coefficients is Hermitian. -/
theorem IsHermitian.real_smul_one_add_real_smul {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) (c₁ c₂ : ℝ) :
    ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + (c₂ : 𝕜) • A).IsHermitian :=
  (IsHermitian.real_smul_one c₁).add (hA.real_smul c₂)

/-- Scaling a Hermitian matrix over `[RCLike 𝕜]` by a real scalar preserves Hermiticity. -/
theorem IsHermitian.smul_real {ι 𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian)
    (c : ℝ) : (c • A).IsHermitian := by
  rw [IsHermitian, RCLike.real_smul_eq_coe_smul (K := 𝕜), conjTranspose_smul, RCLike.star_def,
    RCLike.conj_ofReal, hA.eq]

/-- Any real scalar multiple of the real identity matrix is Hermitian. -/
theorem IsHermitian.smul_one_real {ι : Type*} [DecidableEq ι] (c : ℝ) :
    (c • (1 : Matrix ι ι ℝ)).IsHermitian :=
  isHermitian_one.smul_real c

/-- An affine difference `c₁ • 1 - c₂ • A` of the real identity and a real symmetric matrix is
Hermitian. -/
theorem IsHermitian.smul_one_sub_smul_real {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c₁ c₂ : ℝ) :
    (c₁ • (1 : Matrix ι ι ℝ) - c₂ • A).IsHermitian :=
  (IsHermitian.smul_one_real c₁).sub (hA.smul_real c₂)

/-- An affine sum `c₁ • 1 + c₂ • A` of the real identity and a real symmetric matrix is
Hermitian. -/
theorem IsHermitian.smul_one_add_smul_real {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (c₁ c₂ : ℝ) :
    (c₁ • (1 : Matrix ι ι ℝ) + c₂ • A).IsHermitian :=
  (IsHermitian.smul_one_real c₁).add (hA.smul_real c₂)

end HermitianAffineClosure

section AffineEigenvaluesInc

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For `0 ≤ c₂`, the ascending eigenvalues of `(c₁ : 𝕜) • 1 + (c₂ : 𝕜) • A` are
`c₁ + c₂ * λₖ(A)` without index reversal. -/
theorem IsHermitian.eigenvaluesInc_smul_one_add_of_nonneg {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hAff : ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + (c₂ : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ + c₂ * hA.eigenvaluesInc k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set w := hT.eigenvectorBasis finrank_euclideanSpace
  set μ : Fin (Fintype.card ι) → ℝ := fun r ↦ c₁ + c₂ * hA.eigenvalues₀ r
  have hw : ∀ r, ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + (c₂ : 𝕜) • A).toEuclideanLin (w r) =
      (μ r : 𝕜) • w r := fun r ↦ by
    have h1 : (1 : Matrix ι ι 𝕜).toEuclideanLin (w r) = w r := by simp [toEuclideanLin]
    have hAr : A.toEuclideanLin (w r) = (hA.eigenvalues₀ r : 𝕜) • w r :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace r
    rw [map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, h1, hAr, smul_smul, ← add_smul]
    simp [μ]
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hAff) finrank_euclideanSpace w
    (fun _ _ hrs ↦ add_le_add_right
      (mul_le_mul_of_nonneg_left (hA.eigenvalues₀_antitone hrs) hc₂) c₁) hw
  simpa only [eigenvaluesInc_def, IsHermitian.eigenvalues₀, μ] using congrFun heq k.rev

/-- For `c₂ ≤ 0`, the ascending eigenvalues of `(c₁ : 𝕜) • 1 + (c₂ : 𝕜) • A` reverse the index:
`λₖ((c₁ : 𝕜) • 1 + (c₂ : 𝕜) • A) = c₁ + c₂ * λ_{rev k}(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_add_of_nonpos {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≤ 0)
    (hAff : ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + (c₂ : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ + c₂ * hA.eigenvaluesInc k.rev := by
  have heq : (c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + (c₂ : 𝕜) • A =
      (c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + ((-c₂ : ℝ) : 𝕜) • (-A) := by
    simp [smul_neg, neg_smul]
  have hAff' := hA.neg.real_smul_one_add_real_smul c₁ (-c₂)
  rw [IsHermitian.eigenvaluesInc_congr heq hAff hAff',
    hA.neg.eigenvaluesInc_smul_one_add_of_nonneg c₁ (neg_nonneg.mpr hc₂) hAff' k,
    hA.eigenvaluesInc_neg]
  ring

/-- For `0 ≤ c₂`, subtracting `(c₂ : 𝕜) • A` from `(c₁ : 𝕜) • 1` reverses the ascending
eigenvalue order: `λₖ((c₁ : 𝕜) • 1 - (c₂ : 𝕜) • A) = c₁ - c₂ * λ_{rev k}(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_sub_of_nonneg {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hAff : ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) - (c₂ : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ - c₂ * hA.eigenvaluesInc k.rev := by
  have heq : (c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) - (c₂ : 𝕜) • A =
      (c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + ((-c₂ : ℝ) : 𝕜) • A := by
    simp [sub_eq_add_neg, neg_smul]
  have hAff' := hA.real_smul_one_add_real_smul c₁ (-c₂)
  rw [IsHermitian.eigenvaluesInc_congr heq hAff hAff',
    hA.eigenvaluesInc_smul_one_add_of_nonpos c₁ (neg_nonpos.mpr hc₂) hAff' k]
  ring

/-- For `c₂ ≤ 0`, subtracting `(c₂ : 𝕜) • A` from `(c₁ : 𝕜) • 1` preserves the ascending
eigenvalue order: `λₖ((c₁ : 𝕜) • 1 - (c₂ : 𝕜) • A) = c₁ - c₂ * λₖ(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_sub_of_nonpos {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≤ 0)
    (hAff : ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) - (c₂ : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ - c₂ * hA.eigenvaluesInc k := by
  have heq : (c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) - (c₂ : 𝕜) • A =
      (c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) + ((-c₂ : ℝ) : 𝕜) • A := by
    simp [sub_eq_add_neg, neg_smul]
  have hAff' := hA.real_smul_one_add_real_smul c₁ (-c₂)
  rw [IsHermitian.eigenvaluesInc_congr heq hAff hAff',
    hA.eigenvaluesInc_smul_one_add_of_nonneg c₁ (neg_nonneg.mpr hc₂) hAff' k]
  ring

/-- For `c₂ < 0`, `λₖ((c₁ : 𝕜) • 1 - (c₂ : 𝕜) • A) = c₁ - c₂ * λₖ(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_sub_of_neg {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ < 0)
    (hAff : ((c₁ : 𝕜) • (1 : Matrix ι ι 𝕜) - (c₂ : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ - c₂ * hA.eigenvaluesInc k :=
  hA.eigenvaluesInc_smul_one_sub_of_nonpos c₁ hc₂.le hAff k

/-- Scaling a Hermitian matrix by a nonnegative real `c` scales its ascending eigenvalues by `c`
without reversing indices. -/
theorem IsHermitian.eigenvaluesInc_real_smul_of_nonneg {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hC : ((c : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hC.eigenvaluesInc k = c * hA.eigenvaluesInc k := by
  have heq : (c : 𝕜) • A = ((0 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) + (c : 𝕜) • A := by simp
  have hAff := hA.real_smul_one_add_real_smul 0 c
  rw [IsHermitian.eigenvaluesInc_congr heq hC hAff,
    hA.eigenvaluesInc_smul_one_add_of_nonneg 0 hc hAff k, zero_add]

/-- Scaling a Hermitian matrix by a nonpositive real `c` scales and reverses its ascending
eigenvalues: `λₖ((c : 𝕜) • A) = c * λ_{rev k}(A)`. -/
theorem IsHermitian.eigenvaluesInc_real_smul_of_nonpos {A : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) {c : ℝ} (hc : c ≤ 0) (hC : ((c : 𝕜) • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hC.eigenvaluesInc k = c * hA.eigenvaluesInc k.rev := by
  have heq : (c : 𝕜) • A = ((0 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) + (c : 𝕜) • A := by simp
  have hAff := hA.real_smul_one_add_real_smul 0 c
  rw [IsHermitian.eigenvaluesInc_congr heq hC hAff,
    hA.eigenvaluesInc_smul_one_add_of_nonpos 0 hc hAff k, zero_add]

/-- Every ascending eigenvalue of `(c : 𝕜) • 1` equals `c`. -/
theorem IsHermitian.eigenvaluesInc_real_smul_one (c : ℝ)
    (hC : ((c : 𝕜) • (1 : Matrix ι ι 𝕜)).IsHermitian) (k : Fin (Fintype.card ι)) :
    hC.eigenvaluesInc k = c := by
  have heq : (c : 𝕜) • (1 : Matrix ι ι 𝕜) =
      (c : 𝕜) • (1 : Matrix ι ι 𝕜) + ((0 : ℝ) : 𝕜) • (0 : Matrix ι ι 𝕜) := by simp
  have hAff := (isHermitian_zero (n := ι) (α := 𝕜)).real_smul_one_add_real_smul c 0
  rw [IsHermitian.eigenvaluesInc_congr heq hC hAff,
    isHermitian_zero.eigenvaluesInc_smul_one_add_of_nonneg c le_rfl hAff k, zero_mul, add_zero]

/-- Every ascending eigenvalue of the zero matrix is `0`. -/
theorem IsHermitian.eigenvaluesInc_zero (h0 : (0 : Matrix ι ι 𝕜).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    h0.eigenvaluesInc k = 0 := by
  have heq : (0 : Matrix ι ι 𝕜) = ((0 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) := by simp
  rw [IsHermitian.eigenvaluesInc_congr heq h0 (IsHermitian.real_smul_one 0),
    IsHermitian.eigenvaluesInc_real_smul_one]

/-- Every ascending eigenvalue of the identity matrix is `1`. -/
theorem IsHermitian.eigenvaluesInc_one (h1 : (1 : Matrix ι ι 𝕜).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    h1.eigenvaluesInc k = 1 := by
  have heq : (1 : Matrix ι ι 𝕜) = ((1 : ℝ) : 𝕜) • (1 : Matrix ι ι 𝕜) := by simp
  rw [IsHermitian.eigenvaluesInc_congr heq h1 (IsHermitian.real_smul_one 1),
    IsHermitian.eigenvaluesInc_real_smul_one]

end AffineEigenvaluesInc

section AffineEigenvaluesIncReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Cast-free `ℝ` specialization: every ascending eigenvalue of `c • (1 : Matrix ι ι ℝ)` is `c`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_real (c : ℝ)
    (hC : (c • (1 : Matrix ι ι ℝ)).IsHermitian) (k : Fin (Fintype.card ι)) :
    hC.eigenvaluesInc k = c := by
  have hC' := IsHermitian.real_smul_one (𝕜 := ℝ) (ι := ι) c
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hC hC', IsHermitian.eigenvaluesInc_real_smul_one]

/-- Cast-free `ℝ` specialization: for `0 ≤ c`, `λₖ(c • A) = c * λₖ(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_real_of_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : 0 ≤ c) (hC : (c • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hC.eigenvaluesInc k = c * hA.eigenvaluesInc k := by
  have hC' := hA.real_smul c
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hC hC',
    hA.eigenvaluesInc_real_smul_of_nonneg hc hC' k]

/-- Cast-free `ℝ` specialization: for `c ≤ 0`, `λₖ(c • A) = c * λ_{rev k}(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_real_of_nonpos {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) {c : ℝ} (hc : c ≤ 0) (hC : (c • A).IsHermitian)
    (k : Fin (Fintype.card ι)) :
    hC.eigenvaluesInc k = c * hA.eigenvaluesInc k.rev := by
  have hC' := hA.real_smul c
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hC hC',
    hA.eigenvaluesInc_real_smul_of_nonpos hc hC' k]

/-- Cast-free `ℝ` specialization: for `0 ≤ c₂`,
`λₖ(c₁ • 1 + c₂ • A) = c₁ + c₂ * λₖ(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_add_real_of_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hAff : (c₁ • (1 : Matrix ι ι ℝ) + c₂ • A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ + c₂ * hA.eigenvaluesInc k := by
  have hAff' := hA.real_smul_one_add_real_smul c₁ c₂
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hAff hAff',
    hA.eigenvaluesInc_smul_one_add_of_nonneg c₁ hc₂ hAff' k]

/-- Cast-free `ℝ` specialization: for `c₂ ≤ 0`,
`λₖ(c₁ • 1 + c₂ • A) = c₁ + c₂ * λ_{rev k}(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_add_real_of_nonpos {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≤ 0)
    (hAff : (c₁ • (1 : Matrix ι ι ℝ) + c₂ • A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ + c₂ * hA.eigenvaluesInc k.rev := by
  have hAff' := hA.real_smul_one_add_real_smul c₁ c₂
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hAff hAff',
    hA.eigenvaluesInc_smul_one_add_of_nonpos c₁ hc₂ hAff' k]

/-- Cast-free `ℝ` specialization: for `0 ≤ c₂`,
`λₖ(c₁ • 1 - c₂ • A) = c₁ - c₂ * λ_{rev k}(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_sub_real_of_nonneg {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : 0 ≤ c₂)
    (hAff : (c₁ • (1 : Matrix ι ι ℝ) - c₂ • A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ - c₂ * hA.eigenvaluesInc k.rev := by
  have hAff' := hA.real_smul_one_sub_real_smul c₁ c₂
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hAff hAff',
    hA.eigenvaluesInc_smul_one_sub_of_nonneg c₁ hc₂ hAff' k]

/-- Cast-free `ℝ` specialization: for `c₂ ≤ 0`,
`λₖ(c₁ • 1 - c₂ • A) = c₁ - c₂ * λₖ(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_sub_real_of_nonpos {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ ≤ 0)
    (hAff : (c₁ • (1 : Matrix ι ι ℝ) - c₂ • A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ - c₂ * hA.eigenvaluesInc k := by
  have hAff' := hA.real_smul_one_sub_real_smul c₁ c₂
  rw [IsHermitian.eigenvaluesInc_congr (by simp) hAff hAff',
    hA.eigenvaluesInc_smul_one_sub_of_nonpos c₁ hc₂ hAff' k]

/-- Cast-free `ℝ` specialization: for `c₂ < 0`,
`λₖ(c₁ • 1 - c₂ • A) = c₁ - c₂ * λₖ(A)`. -/
theorem IsHermitian.eigenvaluesInc_smul_one_sub_real_of_neg {A : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (c₁ : ℝ) {c₂ : ℝ} (hc₂ : c₂ < 0)
    (hAff : (c₁ • (1 : Matrix ι ι ℝ) - c₂ • A).IsHermitian) (k : Fin (Fintype.card ι)) :
    hAff.eigenvaluesInc k = c₁ - c₂ * hA.eigenvaluesInc k :=
  hA.eigenvaluesInc_smul_one_sub_real_of_nonpos c₁ hc₂.le hAff k

end AffineEigenvaluesIncReal

/-! ### 2. Ascending Weyl Additive Inequalities and Finite-Sum Extremal Bounds -/

section HermitianSumClosure

/-- Any finite sum of Hermitian matrices is Hermitian. -/
theorem isHermitian_sum {α R ι : Type*} [AddCommMonoid R] [StarAddMonoid R]
    (s : Finset α) (M : α → Matrix ι ι R) (hM : ∀ a ∈ s, (M a).IsHermitian) :
    (∑ a ∈ s, M a).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHermitian_zero]
  | insert b t hb ih =>
    rw [Finset.sum_insert hb]
    exact (hM b (Finset.mem_insert_self b t)).add
      (ih fun a ha ↦ hM a (Finset.mem_insert_of_mem ha))

end HermitianSumClosure

section AscendingWeyl

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Upper ascending Weyl inequality**: for Hermitian `A, B : Matrix ι ι 𝕜` and
`i.val + j < Fintype.card ι`,
`λᵢ(A + B) ≤ λ_{i + j}(A) + λ_{|ι| - 1 - j}(B)`. -/
theorem IsHermitian.eigenvaluesInc_add_le {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian)
    (i : Fin (Fintype.card ι)) {j : ℕ} (hij : i.val + j < Fintype.card ι) :
    hAB.eigenvaluesInc i ≤
      hA.eigenvaluesInc ⟨i.val + j, hij⟩ +
        hB.eigenvaluesInc ⟨Fintype.card ι - 1 - j, by omega⟩ := by
  rw [IsHermitian.eigenvaluesInc_congr rfl hAB (hA.add hB), IsHermitian.eigenvaluesInc_def,
    IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
  exact hA.eigenvalues₀_add_le hB (by simp only [Fin.val_rev]; omega)

/-- **Lower ascending Weyl inequality**: for Hermitian `A, B : Matrix ι ι 𝕜` and `j ≤ i`,
`λ_{i - j}(A) + λⱼ(B) ≤ λᵢ(A + B)`. -/
theorem IsHermitian.le_eigenvaluesInc_add {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian)
    (i j : Fin (Fintype.card ι)) (hji : j ≤ i) :
    hA.eigenvaluesInc ⟨i.val - j.val, by have := i.2; omega⟩ + hB.eigenvaluesInc j ≤
      hAB.eigenvaluesInc i := by
  rw [IsHermitian.eigenvaluesInc_congr rfl hAB (hA.add hB), IsHermitian.eigenvaluesInc_def,
    IsHermitian.eigenvaluesInc_def, IsHermitian.eigenvaluesInc_def]
  exact hA.le_eigenvalues₀_add hB (by
    simp only [Fin.val_rev]
    have hi := i.2
    have hj := j.2
    have hji' : j.val ≤ i.val := hji
    omega)

/-- Subadditivity of the largest ascending eigenvalue of two Hermitian matrices. -/
theorem IsHermitian.eigenvaluesInc_last_add_le {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian)
    (hn : 0 < Fintype.card ι) :
    hAB.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      hA.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ +
        hB.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  simpa only [Nat.add_zero, Nat.sub_zero] using
    hA.eigenvaluesInc_add_le hB hAB ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩
      (j := 0) (by omega)

/-- Superadditivity of the smallest ascending eigenvalue of two Hermitian matrices. -/
theorem IsHermitian.add_eigenvaluesInc_zero_le {A B : Matrix ι ι 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian)
    (hn : 0 < Fintype.card ι) :
    hA.eigenvaluesInc ⟨0, hn⟩ + hB.eigenvaluesInc ⟨0, hn⟩ ≤
      hAB.eigenvaluesInc ⟨0, hn⟩ := by
  simpa only [Nat.sub_self] using hA.le_eigenvaluesInc_add hB hAB ⟨0, hn⟩ ⟨0, hn⟩ le_rfl

/-- **Finite-sum subadditivity of the largest ascending eigenvalue**: on a nonempty finite index
type `ι`, the largest ascending eigenvalue of `∑ a ∈ s, M a` is at most the sum of the largest
ascending eigenvalues of the summands. -/
theorem IsHermitian.eigenvaluesInc_last_sum_le {α : Type*} (s : Finset α)
    (M : α → Matrix ι ι 𝕜) (hM : ∀ a, (M a).IsHermitian)
    (hS : (∑ a ∈ s, M a).IsHermitian) (hn : 0 < Fintype.card ι) :
    hS.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      ∑ a ∈ s, (hM a).eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [IsHermitian.eigenvaluesInc_congr Finset.sum_empty hS isHermitian_zero,
      IsHermitian.eigenvaluesInc_zero, Finset.sum_empty]
  | insert b t hb ih =>
    have hSub : (∑ a ∈ t, M a).IsHermitian := isHermitian_sum t M fun a _ ↦ hM a
    rw [IsHermitian.eigenvaluesInc_congr (Finset.sum_insert hb) hS ((hM b).add hSub),
      Finset.sum_insert hb]
    have h1 := (hM b).eigenvaluesInc_last_add_le hSub ((hM b).add hSub) hn
    have h2 := ih hSub
    linarith

/-- **Finite-sum superadditivity of the smallest ascending eigenvalue**: on a nonempty finite
index type `ι`, the smallest ascending eigenvalue of `∑ a ∈ s, M a` is at least the sum of the
smallest ascending eigenvalues of the summands. -/
theorem IsHermitian.sum_eigenvaluesInc_zero_le {α : Type*} (s : Finset α)
    (M : α → Matrix ι ι 𝕜) (hM : ∀ a, (M a).IsHermitian)
    (hS : (∑ a ∈ s, M a).IsHermitian) (hn : 0 < Fintype.card ι) :
    ∑ a ∈ s, (hM a).eigenvaluesInc ⟨0, hn⟩ ≤ hS.eigenvaluesInc ⟨0, hn⟩ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [IsHermitian.eigenvaluesInc_congr Finset.sum_empty hS isHermitian_zero,
      IsHermitian.eigenvaluesInc_zero, Finset.sum_empty]
  | insert b t hb ih =>
    have hSub : (∑ a ∈ t, M a).IsHermitian := isHermitian_sum t M fun a _ ↦ hM a
    rw [IsHermitian.eigenvaluesInc_congr (Finset.sum_insert hb) hS ((hM b).add hSub),
      Finset.sum_insert hb]
    have h1 := (hM b).add_eigenvaluesInc_zero_le hSub ((hM b).add hSub) hn
    have h2 := ih hSub
    linarith

/-- Finite-sum subadditivity of the largest ascending eigenvalue with Hermiticity assumed only for
summands `a ∈ s` (indexed over `s.attach`). -/
theorem IsHermitian.eigenvaluesInc_last_sum_attach_le {α : Type*} (s : Finset α)
    (M : α → Matrix ι ι 𝕜) (hM : ∀ a ∈ s, (M a).IsHermitian)
    (hS : (∑ a ∈ s, M a).IsHermitian) (hn : 0 < Fintype.card ι) :
    hS.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      ∑ x ∈ s.attach, (hM x.1 x.2).eigenvaluesInc
        ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  have hS' : (∑ x ∈ s.attach, M x.1).IsHermitian := by rwa [Finset.sum_attach s M]
  rw [IsHermitian.eigenvaluesInc_congr (Finset.sum_attach s M).symm hS hS']
  exact IsHermitian.eigenvaluesInc_last_sum_le s.attach (fun x ↦ M x.1) (fun x ↦ hM x.1 x.2) hS' hn

/-- Finite-sum superadditivity of the smallest ascending eigenvalue with Hermiticity assumed only
for summands `a ∈ s` (indexed over `s.attach`). -/
theorem IsHermitian.sum_attach_eigenvaluesInc_zero_le {α : Type*} (s : Finset α)
    (M : α → Matrix ι ι 𝕜) (hM : ∀ a ∈ s, (M a).IsHermitian)
    (hS : (∑ a ∈ s, M a).IsHermitian) (hn : 0 < Fintype.card ι) :
    ∑ x ∈ s.attach, (hM x.1 x.2).eigenvaluesInc ⟨0, hn⟩ ≤ hS.eigenvaluesInc ⟨0, hn⟩ := by
  have hS' : (∑ x ∈ s.attach, M x.1).IsHermitian := by rwa [Finset.sum_attach s M]
  rw [IsHermitian.eigenvaluesInc_congr (Finset.sum_attach s M).symm hS hS']
  exact IsHermitian.sum_eigenvaluesInc_zero_le s.attach (fun x ↦ M x.1) (fun x ↦ hM x.1 x.2) hS' hn

/-- Subadditivity of the largest ascending eigenvalue across a `[Fintype α]` sum `∑ a : α, M a`. -/
theorem IsHermitian.eigenvaluesInc_last_fintype_sum_le {α : Type*} [Fintype α]
    (M : α → Matrix ι ι 𝕜) (hM : ∀ a, (M a).IsHermitian)
    (hS : (∑ a : α, M a).IsHermitian) (hn : 0 < Fintype.card ι) :
    hS.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ ≤
      ∑ a : α, (hM a).eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ :=
  IsHermitian.eigenvaluesInc_last_sum_le Finset.univ M hM hS hn

/-- Superadditivity of the smallest ascending eigenvalue across a `[Fintype α]` sum
`∑ a : α, M a`. -/
theorem IsHermitian.fintype_sum_eigenvaluesInc_zero_le {α : Type*} [Fintype α]
    (M : α → Matrix ι ι 𝕜) (hM : ∀ a, (M a).IsHermitian)
    (hS : (∑ a : α, M a).IsHermitian) (hn : 0 < Fintype.card ι) :
    ∑ a : α, (hM a).eigenvaluesInc ⟨0, hn⟩ ≤ hS.eigenvaluesInc ⟨0, hn⟩ :=
  IsHermitian.sum_eigenvaluesInc_zero_le Finset.univ M hM hS hn

end AscendingWeyl

/-! ### 3. Spectral Power Convergence of Symmetric Matrices with a Simple Dominant Eigenvalue `1` -/

section SpectralPowerConvergence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Spectral power convergence to a rank-one outer product**: if a real symmetric matrix `C` on
a nonempty finite index type `ι` admits a unit eigenvector `u` with eigenvalue `1`, its largest
ascending eigenvalue is `1`, and every strictly preceding ascending eigenvalue has absolute value
strictly less than `1`, then `C ^ t` converges as `t → ∞` to `Matrix.vecMulVec u u`. -/
theorem IsHermitian.tendsto_pow_vecMulVec_of_simple_eigenvalue_one
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hn : 0 < Fintype.card ι)
    {u : ι → ℝ} (hu_norm : u ⬝ᵥ u = 1) (hu_eig : C *ᵥ u = u)
    (hmax : hC.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hgap : ∀ k : Fin (Fintype.card ι),
      k ≠ ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ → |hC.eigenvaluesInc k| < 1) :
    Filter.Tendsto (fun t : ℕ ↦ C ^ t) Filter.atTop (nhds (Matrix.vecMulVec u u)) := by
  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card ι))
  let i₀ : Fin (Fintype.card ι) := ⟨0, hn⟩
  have hi₀_rev : i₀.rev = ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ :=
    Fin.ext (by simp [i₀])
  let r₀ : ι := e i₀
  have heig_r₀ : hC.eigenvalues r₀ = 1 := by
    rw [show r₀ = e i₀ from rfl, hC.eigenvalues_apply_equivOfCardEq,
      ← hC.eigenvaluesInc_rev_eq_eigenvalues₀, hi₀_rev, hmax]
  have heig_lt : ∀ r : ι, r ≠ r₀ → |hC.eigenvalues r| < 1 := fun r hr ↦ by
    have heq_r : hC.eigenvalues r = hC.eigenvaluesInc (e.symm r).rev := by
      conv_lhs => rw [← e.apply_symm_apply r]
      rw [hC.eigenvalues_apply_equivOfCardEq, hC.eigenvaluesInc_rev_eq_eigenvalues₀]
    rw [heq_r]
    refine hgap (e.symm r).rev fun hrev ↦ hr ?_
    have hsymm : e.symm r = i₀ := Fin.ext <| by
      have hval := congrArg Fin.val hrev
      simp only [Fin.val_rev, i₀] at hval ⊢
      have := (e.symm r).isLt
      omega
    simpa only [r₀, e.apply_symm_apply] using congrArg e hsymm
  let P : Matrix ι ι ℝ := (hC.eigenvectorUnitary : Matrix ι ι ℝ)
  have hPPt : P * Pᵀ = 1 := by
    simpa only [P, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hpow : ∀ t : ℕ, C ^ t = P * diagonal (fun r ↦ (hC.eigenvalues r) ^ t) * Pᵀ := fun t ↦ by
    conv_lhs => rw [hC.spectral_theorem, ← map_pow]
    simp only [Unitary.conjStarAlgAut_apply, P, diagonal_pow, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial]
    rfl
  let c : ι → ℝ := Pᵀ *ᵥ u
  have hPc : P *ᵥ c = u := by
    rw [show c = Pᵀ *ᵥ u from rfl, mulVec_mulVec, hPPt, one_mulVec]
  have hc_zero : ∀ r : ι, r ≠ r₀ → c r = 0 := fun r hr ↦ by
    have hcr : c r = ⇑(hC.eigenvectorBasis r) ⬝ᵥ u := by
      simp only [c, mulVec, transpose_apply, P, hC.eigenvectorUnitary_apply]
    have hself : c r = hC.eigenvalues r * c r := by
      calc c r = ⇑(hC.eigenvectorBasis r) ⬝ᵥ (C *ᵥ u) := by rw [hcr, hu_eig]
        _ = (Cᵀ *ᵥ ⇑(hC.eigenvectorBasis r)) ⬝ᵥ u := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
        _ = (C *ᵥ ⇑(hC.eigenvectorBasis r)) ⬝ᵥ u := by rw [hC.isSymm.eq]
        _ = (hC.eigenvalues r • ⇑(hC.eigenvectorBasis r)) ⬝ᵥ u := by
            rw [hC.mulVec_eigenvectorBasis]
        _ = hC.eigenvalues r * c r := by rw [smul_dotProduct, smul_eq_mul, hcr]
    have hlt : hC.eigenvalues r < 1 := lt_of_abs_lt (heig_lt r hr)
    have hsub : (1 - hC.eigenvalues r) * c r = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hlt.ne')
  have hu_coord : ∀ i : ι, u i = c r₀ * P i r₀ := fun i ↦ by
    rw [← hPc, mulVec, dotProduct, Finset.sum_eq_single r₀]
    · ring
    · intro r _ hr; rw [hc_zero r hr, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  have hcr₀_sq : c r₀ * c r₀ = 1 := by
    have hcc : c ⬝ᵥ c = 1 := by
      calc c ⬝ᵥ c = (Pᵀ *ᵥ u) ⬝ᵥ c := rfl
        _ = (u ᵥ* P) ⬝ᵥ c := by rw [mulVec_transpose]
        _ = u ⬝ᵥ (P *ᵥ c) := (dotProduct_mulVec u P c).symm
        _ = u ⬝ᵥ u := by rw [hPc]
        _ = 1 := hu_norm
    rw [dotProduct, Finset.sum_eq_single r₀] at hcc
    · exact hcc
    · intro r _ hr; rw [hc_zero r hr, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  let Φ : (ι → ℝ) → Matrix ι ι ℝ := fun d ↦ P * diagonal d * Pᵀ
  have hproj : Matrix.vecMulVec u u = Φ (Pi.single r₀ (1 : ℝ)) := by
    refine Matrix.ext fun i j ↦ ?_
    dsimp only [Φ]
    rw [Matrix.vecMulVec_apply, hu_coord i, hu_coord j, Matrix.mul_apply]
    simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [Finset.sum_eq_single r₀]
    · simp only [Pi.single_eq_same, mul_one]
      calc (c r₀ * P i r₀) * (c r₀ * P j r₀)
          = (c r₀ * c r₀) * (P i r₀ * P j r₀) := by ring
        _ = P i r₀ * P j r₀ := by rw [hcr₀_sq, one_mul]
    · intro r _ hr; simp [Pi.single_eq_of_ne hr]
    · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
  have hΦ_cont : Continuous Φ :=
    (continuous_const.mul continuous_id.matrix_diagonal).mul continuous_const
  have heig_tend : Filter.Tendsto (fun t : ℕ ↦ fun r : ι ↦ (hC.eigenvalues r) ^ t)
      Filter.atTop (nhds (Pi.single r₀ (1 : ℝ))) := by
    rw [tendsto_pi_nhds]
    intro r
    by_cases hr : r = r₀
    · subst hr
      simp only [heig_r₀, one_pow, Pi.single_eq_same]
      exact tendsto_const_nhds
    · simp only [Pi.single_eq_of_ne hr]
      exact tendsto_pow_atTop_nhds_zero_of_abs_lt_one (heig_lt r hr)
  rw [hproj]
  simp_rw [hpow]
  exact (hΦ_cont.tendsto (Pi.single r₀ (1 : ℝ))).comp heig_tend

/-- **Spectral power convergence to the uniform averaging matrix**: if a real symmetric matrix `C`
on a nonempty finite index type `ι` satisfies `C *ᵥ 1 = 1`, has largest ascending eigenvalue `1`,
and satisfies `|λₖ(C)| < 1` for every `k ≠ card ι - 1`, then `C ^ t` converges as `t → ∞` to
`(1 / card ι) • J`, where `J` is the all-ones matrix. -/
theorem IsHermitian.tendsto_pow_const_of_mulVec_one
    {C : Matrix ι ι ℝ} (hC : C.IsHermitian) (hn : 0 < Fintype.card ι)
    (h1 : C *ᵥ 1 = 1)
    (hmax : hC.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ = 1)
    (hgap : ∀ k : Fin (Fintype.card ι),
      k ≠ ⟨Fintype.card ι - 1, Nat.sub_lt hn zero_lt_one⟩ → |hC.eigenvaluesInc k| < 1) :
    Filter.Tendsto (fun t : ℕ ↦ C ^ t) Filter.atTop
      (nhds ((1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ : ι ↦ (1 : ℝ))) := by
  let nR : ℝ := Fintype.card ι
  have hnR : 0 < nR := Nat.cast_pos.mpr hn
  let u : ι → ℝ := (1 / Real.sqrt nR) • (1 : ι → ℝ)
  have hu_norm : u ⬝ᵥ u = 1 := by
    simp only [u, dotProduct, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card ι : ℝ) = nR from rfl, div_mul_div_comm, one_mul,
      Real.mul_self_sqrt hnR.le, mul_one_div_cancel hnR.ne']
  have hu_eig : C *ᵥ u = u := by simp only [u, mulVec_smul, h1]
  have hvec : Matrix.vecMulVec u u =
      (1 / (Fintype.card ι : ℝ)) • Matrix.of fun _ _ : ι ↦ (1 : ℝ) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [u, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Matrix.smul_apply, Matrix.of_apply]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt hnR.le]
  rw [← hvec]
  exact hC.tendsto_pow_vecMulVec_of_simple_eigenvalue_one hn hu_norm hu_eig hmax hgap

end SpectralPowerConvergence

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma mono_fin_two {a b : ℝ} (hab : a ≤ b) : Monotone (![a, b] : Fin 2 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all

private def swapFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]

private lemma isHermitian_swapFinTwo : swapFinTwo.IsHermitian := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [swapFinTwo]

private lemma eigenvaluesInc_swapFinTwo :
    isHermitian_swapFinTwo.eigenvaluesInc 0 = -1 ∧
      isHermitian_swapFinTwo.eigenvaluesInc 1 = 1 := by
  let s : ℝ := (Real.sqrt 2)⁻¹
  have hs_sq : s * s = 1 / 2 := by
    simp only [s, ← mul_inv]
    rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![-1, 1] : Fin 2 → ℝ)
  have hD : D.IsHermitian := isHermitian_diagonal _
  let U : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-s, s], ![s, s]]
  have hU : Uᴴ * U = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (dsimp [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Function.swap]
       rw [Fin.sum_univ_two]; dsimp; linarith [hs_sq])
  have hU_conj : Uᴴ * D * U = swapFinTwo := by
    rw [conjTranspose_eq_transpose_of_trivial]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      (dsimp [U, D, swapFinTwo, Matrix.transpose_apply, Function.swap]; linarith [hs_sq])
  have heig_eq : isHermitian_swapFinTwo.eigenvaluesInc = hD.eigenvaluesInc := by
    rw [IsHermitian.eigenvaluesInc_congr hU_conj.symm isHermitian_swapFinTwo
      (isHermitian_conjTranspose_mul_mul U hD)]
    ext k
    exact hD.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU k
  rw [heig_eq]
  constructor
  · rw [hD.eigenvaluesInc_diagonal (𝕜 := ℝ) (mono_fin_two (by norm_num)) 0]; rfl
  · rw [hD.eigenvaluesInc_diagonal (𝕜 := ℝ) (mono_fin_two (by norm_num)) 1]; rfl

/-- **Strict-inequality witness for ascending Weyl bounds on `Fin 2`**: for
`A = diag(0, 2)` and `B = -diag(-2, 0)`, `A + B = 2 • 1` satisfies strict inequality in both
the upper largest-eigenvalue subadditivity bound (`λ₁(A + B) = 2 < 4 = λ₁(A) + λ₁(B)`) and
the lower smallest-eigenvalue superadditivity bound (`λ₀(A) + λ₀(B) = 0 < 2 = λ₀(A + B)`). -/
theorem exists_strict_eigenvaluesInc_add_lt_fin_two :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (hAB : (A + B).IsHermitian),
      hA.eigenvaluesInc 0 + hB.eigenvaluesInc 0 < hAB.eigenvaluesInc 0 ∧
      hAB.eigenvaluesInc 1 < hA.eigenvaluesInc 1 + hB.eigenvaluesInc 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![0, 2] : Fin 2 → ℝ)
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal (![-2, 0] : Fin 2 → ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ := -B₀
  have hA : A.IsHermitian := isHermitian_diagonal _
  have hB₀ : B₀.IsHermitian := isHermitian_diagonal _
  have hB : B.IsHermitian := hB₀.neg
  have hAB_eq : A + B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [A, B, B₀]
  have hAB : (A + B).IsHermitian := hA.add hB
  have hA0 : hA.eigenvaluesInc 0 = 0 := by
    rw [hA.eigenvaluesInc_diagonal (𝕜 := ℝ) (mono_fin_two (by norm_num)) 0]; rfl
  have hA1 : hA.eigenvaluesInc 1 = 2 := by
    rw [hA.eigenvaluesInc_diagonal (𝕜 := ℝ) (mono_fin_two (by norm_num)) 1]; rfl
  have hB0 : hB.eigenvaluesInc 0 = 0 := by
    rw [show hB = hB₀.neg from rfl, hB₀.eigenvaluesInc_neg]
    have hrev : (0 : Fin (Fintype.card (Fin 2))).rev = 1 := by decide
    rw [hrev, hB₀.eigenvaluesInc_diagonal (𝕜 := ℝ) (mono_fin_two (by norm_num)) 1]
    change -(0 : ℝ) = 0; norm_num
  have hB1 : hB.eigenvaluesInc 1 = 2 := by
    rw [show hB = hB₀.neg from rfl, hB₀.eigenvaluesInc_neg]
    have hrev : (1 : Fin (Fintype.card (Fin 2))).rev = 0 := by decide
    rw [hrev, hB₀.eigenvaluesInc_diagonal (𝕜 := ℝ) (mono_fin_two (by norm_num)) 0]
    change -(-2 : ℝ) = 2; norm_num
  have hAB0 : hAB.eigenvaluesInc 0 = 2 := by
    rw [IsHermitian.eigenvaluesInc_congr hAB_eq hAB (IsHermitian.smul_one_real 2),
      IsHermitian.eigenvaluesInc_smul_one_real]
  have hAB1 : hAB.eigenvaluesInc 1 = 2 := by
    rw [IsHermitian.eigenvaluesInc_congr hAB_eq hAB (IsHermitian.smul_one_real 2),
      IsHermitian.eigenvaluesInc_smul_one_real]
  refine ⟨A, B, hA, hB, hAB, ?_, ?_⟩ <;> linarith

/-- **Non-idempotent positive convergence witness on `Fin 2`**: the symmetric Markov matrix
`C = (2 / 3) • 1 + (1 / 3) • swap` (`![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]]`) satisfies `C ^ 2 ≠ C`,
`C *ᵥ 1 = 1`, `λ₀(C) = 1 / 3`, and `λ₁(C) = 1`, and its powers `C ^ t` converge to
`(1 / 2) • J`. -/
theorem exists_tendsto_pow_const_fin_two :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (hC : C.IsHermitian),
      C ^ 2 ≠ C ∧
      C *ᵥ 1 = 1 ∧
      hC.eigenvaluesInc 0 = 1 / 3 ∧
      hC.eigenvaluesInc 1 = 1 ∧
      Filter.Tendsto (fun t : ℕ ↦ C ^ t) Filter.atTop
        (nhds ((1 / (Fintype.card (Fin 2) : ℝ)) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 3 : ℝ) • swapFinTwo
  have hC : C.IsHermitian := isHermitian_swapFinTwo.smul_one_add_smul_real (2 / 3) (1 / 3)
  have hC_ne : C ^ 2 ≠ C := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [C, sq, swapFinTwo, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.mul_apply, Fin.sum_univ_two] at h00
  have hS_one : swapFinTwo *ᵥ 1 = 1 := by
    ext i; fin_cases i <;> simp [swapFinTwo, mulVec, dotProduct, Fin.sum_univ_two]
  have hC_one : C *ᵥ 1 = 1 := by
    rw [show C = (2 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (1 / 3 : ℝ) • swapFinTwo from rfl,
      add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, hS_one, ← add_smul]
    norm_num
  obtain ⟨hS0, hS1⟩ := eigenvaluesInc_swapFinTwo
  have hC0 : hC.eigenvaluesInc 0 = 1 / 3 := by
    rw [isHermitian_swapFinTwo.eigenvaluesInc_smul_one_add_real_of_nonneg (2 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) hC 0, hS0]
    norm_num
  have hC1 : hC.eigenvaluesInc 1 = 1 := by
    rw [isHermitian_swapFinTwo.eigenvaluesInc_smul_one_add_real_of_nonneg (2 / 3)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) hC 1, hS1]
    norm_num
  have hC1' : hC.eigenvaluesInc
      ⟨Fintype.card (Fin 2) - 1, Nat.sub_lt (by simp) zero_lt_one⟩ = 1 := by
    rw [show (⟨Fintype.card (Fin 2) - 1, Nat.sub_lt (by simp) zero_lt_one⟩ :
      Fin (Fintype.card (Fin 2))) = 1 from by decide]
    exact hC1
  have htend : Filter.Tendsto (fun t : ℕ ↦ C ^ t) Filter.atTop
      (nhds ((1 / (Fintype.card (Fin 2) : ℝ)) • Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))) := by
    refine hC.tendsto_pow_const_of_mulVec_one (by simp) hC_one hC1' fun k hk ↦ ?_
    rcases k with ⟨_ | _ | k, hklt⟩
    · change |hC.eigenvaluesInc 0| < 1; rw [hC0]; norm_num
    · exfalso; exact hk (Fin.ext (by simp))
    · simp at hklt
  exact ⟨C, hC, hC_ne, hC_one, hC0, hC1, htend⟩

/-- **Spectral-gap sharpness counterexample on `Fin 2`**: the symmetric swap matrix
`![![0, 1], ![1, 0]]` satisfies `S *ᵥ 1 = 1` and `λ₁(S) = 1`, but `λ₀(S) = -1` violates the
strict spectral-gap condition `|λ₀(S)| < 1`, and `S ^ t` fails to converge to any matrix as
`t → ∞`. -/
theorem exists_not_tendsto_pow_swap_fin_two :
    ∃ (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.IsHermitian),
      S *ᵥ 1 = 1 ∧
      hS.eigenvaluesInc 0 = -1 ∧
      hS.eigenvaluesInc 1 = 1 ∧
      ¬ ∃ L : Matrix (Fin 2) (Fin 2) ℝ, Filter.Tendsto (fun t : ℕ ↦ S ^ t) Filter.atTop (nhds L) :=
by
  have hS_one : swapFinTwo *ᵥ 1 = 1 := by
    ext i; fin_cases i <;> simp [swapFinTwo, mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨hS0, hS1⟩ := eigenvaluesInc_swapFinTwo
  have hS_sq : swapFinTwo ^ 2 = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [sq, swapFinTwo]
  have hpow_even : ∀ m : ℕ, swapFinTwo ^ (2 * m) = 1 := fun m ↦ by
    rw [pow_mul, hS_sq, one_pow]
  have hpow_odd : ∀ m : ℕ, swapFinTwo ^ (2 * m + 1) = swapFinTwo := fun m ↦ by
    rw [pow_add, hpow_even m, one_mul, pow_one]
  refine ⟨swapFinTwo, isHermitian_swapFinTwo, hS_one, hS0, hS1, ?_⟩
  rintro ⟨L, hL⟩
  have h_entry_cont : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  have hL00 : Filter.Tendsto (fun t : ℕ ↦ (swapFinTwo ^ t) 0 0) Filter.atTop (nhds (L 0 0)) :=
    (h_entry_cont.tendsto L).comp hL
  have heven_tend : Filter.Tendsto (fun m : ℕ ↦ (swapFinTwo ^ (2 * m)) 0 0)
      Filter.atTop (nhds (L 0 0)) :=
    hL00.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  have hodd_tend : Filter.Tendsto (fun m : ℕ ↦ (swapFinTwo ^ (2 * m + 1)) 0 0)
      Filter.atTop (nhds (L 0 0)) :=
    hL00.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun m hm ↦ by omega⟩)
  simp_rw [hpow_even] at heven_tend
  simp_rw [hpow_odd] at hodd_tend
  have h1 : L 0 0 = 1 := tendsto_nhds_unique heven_tend tendsto_const_nhds
  have h0 : L 0 0 = 0 := tendsto_nhds_unique hodd_tend tendsto_const_nhds
  linarith

end Witnesses

end Matrix
