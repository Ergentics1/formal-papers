module

public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Normal
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Frobenius Matrix Least Squares, Diagonal Weighting, and Unitary Procrustes

Scalar scaling and Gram normal-equation identities for the Moore–Penrose pseudoinverse, Frobenius
matrix least squares (left- and right-multiplication forms, diagonal nonnegative weighting, and
minimum-norm uniqueness), and unitary and $G$-unitary Procrustes optimal approximation over
`𝕜 ∈ {ℝ, ℂ}` (`[RCLike 𝕜]`):

1. **Scalar pseudoinverse and Gram normal-equation scaling**: homogeneity `(c • A).pinv = c⁻¹ •
   A.pinv` over star-ordered fields (`R`) and real scalars (`c : ℝ`) over `[RCLike 𝕜]`, together
   with `B * A.pinv = (B * Aᴴ) * (A * Aᴴ).pinv` and scalar-invariant Birkhoff-style Gram
   identities `B * A.pinv = (c • (B * Aᴴ)) * (c • (A * Aᴴ)).pinv` and
   `A.pinv * B = (c • (Aᴴ * A)).pinv * (c • (Aᴴ * B))`.
2. **Frobenius matrix least squares and diagonal weighting (`Matrix.Norms.Frobenius`)**:
   left-multiplication `Matrix.IsFrobeniusLeastSquares` and right-multiplication
   `Matrix.IsRightFrobeniusLeastSquares`, Pythagorean residual splitting, normal-equation and
   range-projection equivalences, minimum Frobenius norm uniqueness at `A.pinv * B` and
   `B * A.pinv`, diagonal nonnegative row and column weighting `Wsqrt = diagonal (√dᵢ)`, and
   diagonally weighted Frobenius least-squares optimality.
3. **Unitary and $G$-unitary Procrustes theorems**: Frobenius trace expansion
   `‖M - U‖ ^ 2 = ‖M‖ ^ 2 + |ι| - 2 * RCLike.re (Uᴴ * M).trace` for `U ∈ unitaryGroup ι 𝕜`,
   the trace-maximization and Frobenius Procrustes optimality of `U₁ * U₂ᴴ` from an SVD
   `M = U₁ * diagonal σ * U₂ᴴ`, unconditional attainment via
   `Matrix.exists_unitary_mul_diagonal_mul_unitary`, the $G$-unitary predicate
   `Matrix.IsGramUnitary` (`Kᴴ * G * K = G`), equivalence with `B * K * B⁻¹ ∈ unitaryGroup ι 𝕜`
   when `G = Bᴴ * B` with `IsUnit B`, complex $G$-orthonormal spectral diagonalization with
   unit-circle eigenvalues (`Metric.sphere (0 : ℂ) 1`), and $G$-unitary Procrustes optimality.
4. **Concrete `Fin 2` witnesses**: positive and negative `Fin 2` witnesses for
   `Matrix.IsFrobeniusLeastSquares`, `Matrix.IsRightFrobeniusLeastSquares`, `Matrix.IsGramUnitary`
   (including strict separation from `unitaryGroup`), and Unitary Procrustes attainment.

## Main declarations

- **Scalar pseudoinverse & Gram scaling**: `Matrix.pinv_smul_of_ne_zero`,
  `Matrix.pinv_real_smul_of_ne_zero`, `Matrix.conjTranspose_mul_pinv_self_mul_conjTranspose`,
  `Matrix.mul_pinv_eq_mul_conjTranspose_pinv`, `Matrix.pinv_mul_eq_conjTranspose_pinv_mul`,
  `Matrix.mul_pinv_eq_smul_mul_conjTranspose_pinv`,
  `Matrix.pinv_mul_eq_smul_conjTranspose_pinv_mul`.
- **Frobenius least squares & diagonal weighting**: `Matrix.IsFrobeniusLeastSquares`,
  `Matrix.isFrobeniusLeastSquares_def`, `Matrix.isFrobeniusLeastSquares_iff`,
  `Matrix.frobenius_norm_mul_sub_sq_eq_pinv_compl`,
  `Matrix.isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul`,
  `Matrix.isFrobeniusLeastSquares_iff_normal_eq`,
  `Matrix.isFrobeniusLeastSquares_iff_conjTranspose_mul_eq`,
  `Matrix.isFrobeniusLeastSquares_iff_forall_col`, `Matrix.isFrobeniusLeastSquares_tfae`,
  `Matrix.isFrobeniusLeastSquares_pinv_mul`, `Matrix.frobenius_norm_sq_eq_norm_pinv_mul_sq_add`,
  `Matrix.norm_pinv_mul_le`, `Matrix.norm_eq_norm_pinv_mul_iff_eq`,
  `Matrix.existsUnique_isFrobeniusLeastSquares_norm_eq`,
  `Matrix.IsRightFrobeniusLeastSquares`, `Matrix.isRightFrobeniusLeastSquares_def`,
  `Matrix.isRightFrobeniusLeastSquares_iff`, `Matrix.frobenius_norm_sub_mul_sq_eq_pinv`,
  `Matrix.isRightFrobeniusLeastSquares_iff_normal_eq`,
  `Matrix.isRightFrobeniusLeastSquares_mul_pinv`, `Matrix.norm_mul_pinv_le`,
  `Matrix.existsUnique_isRightFrobeniusLeastSquares_norm_eq`, `Matrix.diagonal_sqrt_mul_self`,
  `Matrix.frobenius_norm_diagonal_sqrt_mul_sq`, `Matrix.frobenius_norm_mul_diagonal_sqrt_sq`,
  `Matrix.isFrobeniusLeastSquares_diagonal_sqrt_mul`,
  `Matrix.diagonal_weighted_frobenius_norm_sq_le`,
  `Matrix.existsUnique_diagonal_weighted_frobenius_norm_eq`,
  `Matrix.isRightFrobeniusLeastSquares_mul_diagonal_sqrt`,
  `Matrix.right_diagonal_weighted_frobenius_norm_sq_le`,
  `Matrix.existsUnique_right_diagonal_weighted_frobenius_norm_eq`.
- **Unitary & $G$-unitary Procrustes**: `Matrix.frobenius_norm_sub_unitary_sq`,
  `Matrix.re_trace_unitary_conjTranspose_mul_le_of_svd`,
  `Matrix.frobenius_norm_sub_svd_unitary_le`, `Matrix.isLeast_frobenius_norm_sub_svd_unitary`,
  `Matrix.exists_unitaryGroup_isLeast_frobenius_norm_sub`, `Matrix.IsGramUnitary`,
  `Matrix.isGramUnitary_def`, `Matrix.isGramUnitary_iff`,
  `Matrix.posDef_conjTranspose_mul_self_of_isUnit`, `Matrix.isGramUnitary_iff_mul_unitaryGroup`,
  `Matrix.IsGramUnitary.exists_diagonal_sphere_of_conjTranspose_mul_self`,
  `Matrix.isGramUnitary_conj_unitary`, `Matrix.frobenius_norm_conj_sub_svd_le_of_isGramUnitary`,
  `Matrix.isLeast_frobenius_norm_conj_sub_svd_of_isGramUnitary`,
  `Matrix.exists_isGramUnitary_isLeast_frobenius_norm_conj_sub`.
- **Concrete `Fin 2` witnesses**: `Matrix.exists_isFrobeniusLeastSquares_fin_two`,
  `Matrix.exists_not_isFrobeniusLeastSquares_fin_two`,
  `Matrix.exists_isRightFrobeniusLeastSquares_fin_two`,
  `Matrix.exists_not_isRightFrobeniusLeastSquares_fin_two`,
  `Matrix.exists_isGramUnitary_fin_two`, `Matrix.exists_not_isGramUnitary_fin_two`,
  `Matrix.exists_unitary_procrustes_fin_two`.
-/

@[expose] public section

open scoped ComplexOrder Matrix

namespace Matrix

/-! ### 1. Scalar pseudoinverse and Gram normal-equation scaling -/

section ScalarPinvAndGram

variable {R m n p : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- Over a star-ordered field `R`, the Moore–Penrose pseudoinverse satisfies
`(c • A).pinv = c⁻¹ • A.pinv` for every nonzero scalar `c ≠ 0`. -/
theorem pinv_smul_of_ne_zero {c : R} (hc : c ≠ 0) (A : Matrix m n R) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  refine pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  have hL : (c • A) * (c⁻¹ • A.pinv) = A * A.pinv := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have hR : (c⁻¹ • A.pinv) * (c • A) = A.pinv * A := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL, Matrix.mul_smul, mul_pinv_mul_self]
  · rw [hR, Matrix.mul_smul, pinv_mul_self_mul_pinv]
  · rw [hL]; exact isHermitian_mul_pinv A
  · rw [hR]; exact isHermitian_pinv_mul A

/-- Dual Gram formula for the Moore–Penrose pseudoinverse over a star-ordered field `R`:
`Aᴴ * (A * Aᴴ).pinv = A.pinv`. -/
theorem conjTranspose_mul_pinv_self_mul_conjTranspose (A : Matrix m n R) :
    Aᴴ * (A * Aᴴ).pinv = A.pinv := by
  have h := congrArg Matrix.conjTranspose (pinv_conjTranspose_mul_self_mul_conjTranspose Aᴴ)
  rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose,
    ← pinv_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, pinv_conjTranspose,
    conjTranspose_conjTranspose] at h
  exact h

/-- Left-multiplication Gram formula: `B * A.pinv = (B * Aᴴ) * (A * Aᴴ).pinv`. -/
theorem mul_pinv_eq_mul_conjTranspose_pinv (A : Matrix m n R) (B : Matrix p n R) :
    B * A.pinv = (B * Aᴴ) * (A * Aᴴ).pinv := by
  rw [Matrix.mul_assoc, conjTranspose_mul_pinv_self_mul_conjTranspose]

/-- Right-multiplication Gram formula: `A.pinv * B = (Aᴴ * A).pinv * (Aᴴ * B)`. -/
theorem pinv_mul_eq_conjTranspose_pinv_mul (A : Matrix m n R) (B : Matrix m p R) :
    A.pinv * B = (Aᴴ * A).pinv * (Aᴴ * B) := by
  rw [← Matrix.mul_assoc, pinv_conjTranspose_mul_self_mul_conjTranspose]

/-- Birkhoff-style scaled normal-equation identity (right pseudoinverse): for every `c ≠ 0`,
`B * A.pinv = (c • (B * Aᴴ)) * (c • (A * Aᴴ)).pinv`. -/
theorem mul_pinv_eq_smul_mul_conjTranspose_pinv {c : R} (hc : c ≠ 0)
    (A : Matrix m n R) (B : Matrix p n R) :
    B * A.pinv = (c • (B * Aᴴ)) * (c • (A * Aᴴ)).pinv := by
  rw [pinv_smul_of_ne_zero hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc,
    one_smul, ← mul_pinv_eq_mul_conjTranspose_pinv]

/-- Birkhoff-style scaled normal-equation identity (left pseudoinverse): for every `c ≠ 0`,
`A.pinv * B = (c • (Aᴴ * A)).pinv * (c • (Aᴴ * B))`. -/
theorem pinv_mul_eq_smul_conjTranspose_pinv_mul {c : R} (hc : c ≠ 0)
    (A : Matrix m n R) (B : Matrix m p R) :
    A.pinv * B = (c • (Aᴴ * A)).pinv * (c • (Aᴴ * B)) := by
  rw [pinv_smul_of_ne_zero hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc,
    one_smul, ← pinv_mul_eq_conjTranspose_pinv_mul]

end ScalarPinvAndGram

section RealScalarPinv

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- Over `𝕜 ∈ {ℝ, ℂ}`, `(c • A).pinv = c⁻¹ • A.pinv` for every nonzero real scalar `c : ℝ`. -/
theorem pinv_real_smul_of_ne_zero {c : ℝ} (hc : c ≠ 0) (A : Matrix m n 𝕜) :
    (c • A).pinv = c⁻¹ • A.pinv := by
  have hc' : algebraMap ℝ 𝕜 c ≠ 0 := by
    rw [RCLike.algebraMap_eq_ofReal]
    exact RCLike.ofReal_ne_zero.mpr hc
  rw [← algebraMap_smul 𝕜 c A, ← algebraMap_smul 𝕜 c⁻¹ A.pinv, map_inv₀]
  exact pinv_smul_of_ne_zero hc' A

end RealScalarPinv

/-! ### 2. Frobenius matrix least squares and diagonal weighting -/

section FrobeniusLeastSquaresDefs

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

/-- A matrix `X : Matrix n p 𝕜` is a *Frobenius matrix least-squares minimizer* for `(A, B)` if
`‖A * X - B‖ ≤ ‖A * Y - B‖` in the Frobenius norm for every `Y : Matrix n p 𝕜`. -/
def IsFrobeniusLeastSquares (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X : Matrix n p 𝕜) : Prop :=
  ∀ Y : Matrix n p 𝕜, ‖A * X - B‖ ≤ ‖A * Y - B‖

/-- Definitional unfolding of `Matrix.IsFrobeniusLeastSquares`. -/
theorem isFrobeniusLeastSquares_def (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X : Matrix n p 𝕜) :
    A.IsFrobeniusLeastSquares B X ↔ ∀ Y : Matrix n p 𝕜, ‖A * X - B‖ ≤ ‖A * Y - B‖ := Iff.rfl

/-- Simplification characterization of `Matrix.IsFrobeniusLeastSquares`. -/
@[simp, grind =]
theorem isFrobeniusLeastSquares_iff {A : Matrix m n 𝕜} {B : Matrix m p 𝕜} {X : Matrix n p 𝕜} :
    A.IsFrobeniusLeastSquares B X ↔ ∀ Y : Matrix n p 𝕜, ‖A * X - B‖ ≤ ‖A * Y - B‖ := Iff.rfl

/-- Any exact matrix solution `A * X = B` is a Frobenius matrix least-squares minimizer. -/
theorem isFrobeniusLeastSquares_of_mul_eq {A : Matrix m n 𝕜} {B : Matrix m p 𝕜} {X : Matrix n p 𝕜}
    (h : A * X = B) : A.IsFrobeniusLeastSquares B X := fun _ ↦ by
  rw [h, sub_self, norm_zero]
  exact norm_nonneg _

/-- Every matrix `X` is a Frobenius least-squares minimizer when `A = 0`. -/
theorem isFrobeniusLeastSquares_zero_left (B : Matrix m p 𝕜) (X : Matrix n p 𝕜) :
    (0 : Matrix m n 𝕜).IsFrobeniusLeastSquares B X := by simp

/-- The zero matrix `0` is a Frobenius least-squares minimizer for `(A, 0)`. -/
theorem isFrobeniusLeastSquares_zero_zero (A : Matrix m n 𝕜) :
    A.IsFrobeniusLeastSquares (0 : Matrix m p 𝕜) 0 :=
  isFrobeniusLeastSquares_of_mul_eq (Matrix.mul_zero A)

/-- Right-multiplication *Frobenius matrix least-squares minimizer*: `X : Matrix p n 𝕜` minimizes
`‖B - X * A‖` over all `Y : Matrix p n 𝕜` in the Frobenius norm. -/
def IsRightFrobeniusLeastSquares (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) (X : Matrix p n 𝕜) :
    Prop :=
  ∀ Y : Matrix p n 𝕜, ‖B - X * A‖ ≤ ‖B - Y * A‖

/-- Definitional unfolding of `Matrix.IsRightFrobeniusLeastSquares`. -/
theorem isRightFrobeniusLeastSquares_def (A : Matrix n m 𝕜) (B : Matrix p m 𝕜)
    (X : Matrix p n 𝕜) :
    A.IsRightFrobeniusLeastSquares B X ↔ ∀ Y : Matrix p n 𝕜, ‖B - X * A‖ ≤ ‖B - Y * A‖ :=
  Iff.rfl

/-- Simplification characterization of `Matrix.IsRightFrobeniusLeastSquares`. -/
@[simp, grind =]
theorem isRightFrobeniusLeastSquares_iff {A : Matrix n m 𝕜} {B : Matrix p m 𝕜}
    {X : Matrix p n 𝕜} :
    A.IsRightFrobeniusLeastSquares B X ↔ ∀ Y : Matrix p n 𝕜, ‖B - X * A‖ ≤ ‖B - Y * A‖ :=
  Iff.rfl

/-- Conjugate-transpose duality between right- and left-multiplication Frobenius least squares:
`A.IsRightFrobeniusLeastSquares B X ↔ Aᴴ.IsFrobeniusLeastSquares Bᴴ Xᴴ`. -/
theorem isRightFrobeniusLeastSquares_iff_conjTranspose {A : Matrix n m 𝕜} {B : Matrix p m 𝕜}
    {X : Matrix p n 𝕜} :
    A.IsRightFrobeniusLeastSquares B X ↔ Aᴴ.IsFrobeniusLeastSquares Bᴴ Xᴴ := by
  constructor
  · intro h Y
    have hY := h Yᴴ
    rwa [← frobenius_norm_conjTranspose (B - X * A), ← frobenius_norm_conjTranspose (B - Yᴴ * A),
      conjTranspose_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, ← neg_sub (Aᴴ * Xᴴ), norm_neg, ← neg_sub (Aᴴ * Y), norm_neg]
      at hY
  · intro h Y
    have hY := h Yᴴ
    rw [← frobenius_norm_conjTranspose (B - X * A), ← frobenius_norm_conjTranspose (B - Y * A),
      conjTranspose_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      ← neg_sub (Aᴴ * Xᴴ), norm_neg, ← neg_sub (Aᴴ * Yᴴ), norm_neg]
    exact hY

/-- Any exact right-multiplication solution `X * A = B` is a right Frobenius least-squares
minimizer. -/
theorem isRightFrobeniusLeastSquares_of_mul_eq {A : Matrix n m 𝕜} {B : Matrix p m 𝕜}
    {X : Matrix p n 𝕜} (h : X * A = B) : A.IsRightFrobeniusLeastSquares B X := fun _ ↦ by
  rw [h, sub_self, norm_zero]
  exact norm_nonneg _

end FrobeniusLeastSquaresDefs

section FrobeniusLeastSquaresTheory

open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

private lemma frobenius_inner_mul_sub_pinv_compl [DecidableEq m] (A : Matrix m n 𝕜)
    (B : Matrix m p 𝕜) (Z : Matrix n p 𝕜) :
    ⟪A * Z, (1 - A * A.pinv) * B⟫_𝕜 = 0 := by
  have hA : Aᴴ * (1 - A * A.pinv) = 0 := by
    calc Aᴴ * (1 - A * A.pinv)
        = Aᴴ - Aᴴ * (A * A.pinv) := by rw [Matrix.mul_sub, Matrix.mul_one]
      _ = Aᴴ - Aᴴ * (A * A.pinv)ᴴ := by rw [(isHermitian_mul_pinv A).eq]
      _ = Aᴴ - (A * A.pinv * A)ᴴ := by rw [← conjTranspose_mul]
      _ = 0 := by rw [mul_pinv_mul_self, sub_self]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc Zᴴ Aᴴ,
    ← Matrix.mul_assoc Aᴴ (1 - A * A.pinv) B, hA, Matrix.zero_mul, Matrix.mul_zero, trace_zero]

/-- **Pythagorean Frobenius residual splitting**: for all `A`, `B`, `X`,
`‖A * X - B‖ ^ 2 = ‖A * (X - A.pinv * B)‖ ^ 2 + ‖(1 - A * A.pinv) * B‖ ^ 2`. -/
theorem frobenius_norm_mul_sub_sq_eq_pinv_compl [DecidableEq m]
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X : Matrix n p 𝕜) :
    ‖A * X - B‖ ^ 2 = ‖A * (X - A.pinv * B)‖ ^ 2 + ‖(1 - A * A.pinv) * B‖ ^ 2 := by
  have hsplit : A * X - B = A * (X - A.pinv * B) - (1 - A * A.pinv) * B := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    abel
  have horth := frobenius_inner_mul_sub_pinv_compl A B (X - A.pinv * B)
  rw [hsplit, sub_eq_add_neg, norm_add_sq (𝕜 := 𝕜), inner_neg_right, horth, neg_zero, map_zero,
    mul_zero, add_zero, norm_neg]

/-- **Range-projection characterization of `IsFrobeniusLeastSquares`**:
`A.IsFrobeniusLeastSquares B X ↔ A * X = A * A.pinv * B`. -/
theorem isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {X : Matrix n p 𝕜} :
    A.IsFrobeniusLeastSquares B X ↔ A * X = A * A.pinv * B := by
  classical
  refine ⟨fun hX ↦ ?_, fun hX Y ↦ ?_⟩
  · have hle : ‖A * X - B‖ ^ 2 ≤ ‖A * (A.pinv * B) - B‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hX (A.pinv * B)) 2
    rw [frobenius_norm_mul_sub_sq_eq_pinv_compl, frobenius_norm_mul_sub_sq_eq_pinv_compl,
      sub_self, Matrix.mul_zero, norm_zero, zero_pow two_ne_zero, zero_add] at hle
    have hzero : A * (X - A.pinv * B) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    rw [Matrix.mul_sub, sub_eq_zero] at hzero
    rwa [← Matrix.mul_assoc] at hzero
  · refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_mul_sub_sq_eq_pinv_compl, frobenius_norm_mul_sub_sq_eq_pinv_compl,
      Matrix.mul_sub, ← Matrix.mul_assoc A A.pinv B, ← hX, sub_self, norm_zero,
      zero_pow two_ne_zero, zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)

/-- **Normal equations characterization (`Aᴴ * (A * X - B) = 0`)** for
`IsFrobeniusLeastSquares`. -/
theorem isFrobeniusLeastSquares_iff_normal_eq {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {X : Matrix n p 𝕜} :
    A.IsFrobeniusLeastSquares B X ↔ Aᴴ * (A * X - B) = 0 := by
  rw [isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Aᴴ * (A * X - B)
        = Aᴴ * (A * A.pinv * B) - Aᴴ * B := by rw [Matrix.mul_sub, h]
      _ = (Aᴴ * A * A.pinv) * B - Aᴴ * B := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [conjTranspose_mul_self_mul_pinv, sub_self]
  · let D : Matrix m p 𝕜 := A * (X - A.pinv * B)
    have hAD : Aᴴ * D = 0 := by
      calc Aᴴ * D = Aᴴ * (A * X) - Aᴴ * (A * (A.pinv * B)) := by
            simp only [D, Matrix.mul_sub]
        _ = Aᴴ * (A * X) - (Aᴴ * A * A.pinv) * B := by simp only [Matrix.mul_assoc]
        _ = Aᴴ * (A * X - B) := by rw [conjTranspose_mul_self_mul_pinv, Matrix.mul_sub]
        _ = 0 := h
    have hDD : Dᴴ * D = 0 := by
      calc Dᴴ * D
          = (X - A.pinv * B)ᴴ * (Aᴴ * D) := by simp only [D, conjTranspose_mul, Matrix.mul_assoc]
        _ = 0 := by rw [hAD, Matrix.mul_zero]
    have hD : D = 0 := conjTranspose_mul_self_eq_zero.mp hDD
    rw [show D = A * X - A * A.pinv * B by simp only [D, Matrix.mul_sub, Matrix.mul_assoc]] at hD
    exact sub_eq_zero.mp hD

/-- **Normal equations characterization (`Aᴴ * A * X = Aᴴ * B`)** for
`IsFrobeniusLeastSquares`. -/
theorem isFrobeniusLeastSquares_iff_conjTranspose_mul_eq {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {X : Matrix n p 𝕜} :
    A.IsFrobeniusLeastSquares B X ↔ Aᴴ * A * X = Aᴴ * B := by
  rw [isFrobeniusLeastSquares_iff_normal_eq, Matrix.mul_sub, Matrix.mul_assoc, sub_eq_zero]

/-- **Columnwise vector equivalence**: `X` is a Frobenius matrix least-squares minimizer for
`(A, B)` if and only if each column `X.col j` is a Euclidean vector least-squares minimizer for
`(A, B.col j)`. -/
theorem isFrobeniusLeastSquares_iff_forall_col [DecidableEq n] {A : Matrix m n 𝕜}
    {B : Matrix m p 𝕜} {X : Matrix n p 𝕜} :
    A.IsFrobeniusLeastSquares B X ↔
      ∀ j : p, A.IsLeastSquaresSol (WithLp.toLp 2 (B.col j)) (WithLp.toLp 2 (X.col j)) := by
  rw [isFrobeniusLeastSquares_iff_conjTranspose_mul_eq]
  simp_rw [isLeastSquaresSol_iff_normal_mulVec]
  constructor
  · intro h j
    ext i
    simpa [← col_mul_eq_mulVec_col] using congrFun (congrFun h i) j
  · intro h
    ext i j
    simpa [← col_mul_eq_mulVec_col] using congrFun (h j) i

/-- **Four-way equivalence (`List.TFAE`) for `Matrix.IsFrobeniusLeastSquares`**: minimization,
`Aᴴ * (A * X - B) = 0`, `Aᴴ * A * X = Aᴴ * B`, and `A * X = A * A.pinv * B`. -/
theorem isFrobeniusLeastSquares_tfae (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (X : Matrix n p 𝕜) :
    List.TFAE
      [A.IsFrobeniusLeastSquares B X,
        Aᴴ * (A * X - B) = 0,
        Aᴴ * A * X = Aᴴ * B,
        A * X = A * A.pinv * B] := by
  tfae_have 1 ↔ 2 := isFrobeniusLeastSquares_iff_normal_eq
  tfae_have 1 ↔ 3 := isFrobeniusLeastSquares_iff_conjTranspose_mul_eq
  tfae_have 1 ↔ 4 := isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul
  tfae_finish

/-- `A.pinv * B` is always a Frobenius matrix least-squares minimizer for `(A, B)`. -/
theorem isFrobeniusLeastSquares_pinv_mul (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    A.IsFrobeniusLeastSquares B (A.pinv * B) :=
  isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul.mpr (Matrix.mul_assoc _ _ _).symm

/-- **Pythagorean minimum-norm splitting** for Frobenius least squares: for any minimizer `X` of
`(A, B)`, `‖X‖ ^ 2 = ‖A.pinv * B‖ ^ 2 + ‖X - A.pinv * B‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_norm_pinv_mul_sq_add {A : Matrix m n 𝕜} {B : Matrix m p 𝕜}
    {X : Matrix n p 𝕜} (hX : A.IsFrobeniusLeastSquares B X) :
    ‖X‖ ^ 2 = ‖A.pinv * B‖ ^ 2 + ‖X - A.pinv * B‖ ^ 2 := by
  have hAX : A * (X - A.pinv * B) = 0 := by
    rw [Matrix.mul_sub, isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul.mp hX,
      Matrix.mul_assoc, sub_self]
  have hpinv : A.pinv = Aᴴ * A.pinvᴴ * A.pinv := by
    calc A.pinv = (A.pinv * A) * A.pinv := (pinv_mul_self_mul_pinv A).symm
      _ = (A.pinv * A)ᴴ * A.pinv := by rw [(isHermitian_pinv_mul A).eq]
      _ = Aᴴ * A.pinvᴴ * A.pinv := by rw [conjTranspose_mul]
  have horth : ⟪A.pinv * B, X - A.pinv * B⟫_𝕜 = 0 := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul]
    conv_lhs => enter [1, 1, 1]; rw [hpinv]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [hAX, Matrix.mul_zero, Matrix.mul_zero, Matrix.mul_zero, trace_zero]
  conv_lhs => rw [(add_sub_cancel (A.pinv * B) X).symm]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- `A.pinv * B` has minimum Frobenius norm among all Frobenius least-squares minimizers for
`(A, B)`. -/
theorem norm_pinv_mul_le {A : Matrix m n 𝕜} {B : Matrix m p 𝕜} {X : Matrix n p 𝕜}
    (hX : A.IsFrobeniusLeastSquares B X) :
    ‖A.pinv * B‖ ≤ ‖X‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_norm_pinv_mul_sq_add hX]
    exact le_add_of_nonneg_right (sq_nonneg _)

/-- Among Frobenius least-squares minimizers for `(A, B)`, equality `‖X‖ = ‖A.pinv * B‖` holds if
and only if `X = A.pinv * B`. -/
theorem norm_eq_norm_pinv_mul_iff_eq {A : Matrix m n 𝕜} {B : Matrix m p 𝕜} {X : Matrix n p 𝕜}
    (hX : A.IsFrobeniusLeastSquares B X) :
    ‖X‖ = ‖A.pinv * B‖ ↔ X = A.pinv * B := by
  refine ⟨fun hnorm ↦ ?_, fun h ↦ congrArg norm h⟩
  have hsq := frobenius_norm_sq_eq_norm_pinv_mul_sq_add hX
  rw [hnorm] at hsq
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- **Unique minimum-norm Frobenius least-squares minimizer**: `A.pinv * B` is the unique
matrix minimizing both `‖A * X - B‖` and `‖X‖` in the Frobenius norm. -/
theorem existsUnique_isFrobeniusLeastSquares_norm_eq (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    ∃! X : Matrix n p 𝕜,
      A.IsFrobeniusLeastSquares B X ∧
        ∀ Y : Matrix n p 𝕜, A.IsFrobeniusLeastSquares B Y → ‖X‖ ≤ ‖Y‖ := by
  refine ⟨A.pinv * B,
    ⟨isFrobeniusLeastSquares_pinv_mul A B, fun _ hY ↦ norm_pinv_mul_le hY⟩, ?_⟩
  rintro X ⟨hX, hmin⟩
  exact (norm_eq_norm_pinv_mul_iff_eq hX).mp
    (le_antisymm (hmin _ (isFrobeniusLeastSquares_pinv_mul A B)) (norm_pinv_mul_le hX))

/-- When `A.mulVec` is injective, `A.pinv * B` is the unique Frobenius least-squares minimizer. -/
theorem isFrobeniusLeastSquares_iff_eq_pinv_mul_of_mulVec_injective {A : Matrix m n 𝕜}
    (hA : Function.Injective A.mulVec) {B : Matrix m p 𝕜} {X : Matrix n p 𝕜} :
    A.IsFrobeniusLeastSquares B X ↔ X = A.pinv * B := by
  refine ⟨fun hX ↦ ?_, fun hX ↦ hX ▸ isFrobeniusLeastSquares_pinv_mul A B⟩
  have hmul : A * X = A * (A.pinv * B) := by
    rw [← Matrix.mul_assoc]
    exact isFrobeniusLeastSquares_iff_mul_eq_mul_pinv_mul.mp hX
  ext i j
  have hcol : A *ᵥ X.col j = A *ᵥ (A.pinv * B).col j := by
    rw [← col_mul_eq_mulVec_col, ← col_mul_eq_mulVec_col, hmul]
  exact congrFun (hA hcol) i

/-! #### Right-multiplication Frobenius least squares -/

/-- **Right-multiplication Pythagorean residual splitting**: for all `A`, `B`, `X`,
`‖B - X * A‖ ^ 2 = ‖(X - B * A.pinv) * A‖ ^ 2 + ‖B * (1 - A.pinv * A)‖ ^ 2`. -/
theorem frobenius_norm_sub_mul_sq_eq_pinv [DecidableEq m]
    (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) (X : Matrix p n 𝕜) :
    ‖B - X * A‖ ^ 2 = ‖(X - B * A.pinv) * A‖ ^ 2 + ‖B * (1 - A.pinv * A)‖ ^ 2 := by
  have hL := frobenius_norm_mul_sub_sq_eq_pinv_compl Aᴴ Bᴴ Xᴴ
  have h1 : ‖B - X * A‖ = ‖Aᴴ * Xᴴ - Bᴴ‖ := by
    rw [← frobenius_norm_conjTranspose (B - X * A), conjTranspose_sub, conjTranspose_mul,
      ← neg_sub (Aᴴ * Xᴴ), norm_neg]
  have h2 : ‖(X - B * A.pinv) * A‖ = ‖Aᴴ * (Xᴴ - Aᴴ.pinv * Bᴴ)‖ := by
    rw [← frobenius_norm_conjTranspose ((X - B * A.pinv) * A), conjTranspose_mul,
      conjTranspose_sub, conjTranspose_mul, pinv_conjTranspose]
  have h3 : ‖B * (1 - A.pinv * A)‖ = ‖(1 - Aᴴ * Aᴴ.pinv) * Bᴴ‖ := by
    rw [← frobenius_norm_conjTranspose (B * (1 - A.pinv * A)), conjTranspose_mul,
      conjTranspose_sub, conjTranspose_one, conjTranspose_mul, pinv_conjTranspose]
  rw [h1, h2, h3, hL]

/-- **Normal equations characterization (`(B - X * A) * Aᴴ = 0`)** for
`IsRightFrobeniusLeastSquares`. -/
theorem isRightFrobeniusLeastSquares_iff_normal_eq {A : Matrix n m 𝕜} {B : Matrix p m 𝕜}
    {X : Matrix p n 𝕜} :
    A.IsRightFrobeniusLeastSquares B X ↔ (B - X * A) * Aᴴ = 0 := by
  rw [isRightFrobeniusLeastSquares_iff_conjTranspose, isFrobeniusLeastSquares_iff_normal_eq,
    conjTranspose_conjTranspose]
  constructor
  · intro h
    have h' := congrArg Matrix.conjTranspose h
    simp only [conjTranspose_mul, conjTranspose_sub, conjTranspose_conjTranspose,
      conjTranspose_zero] at h'
    rw [← neg_sub (X * A) B, Matrix.neg_mul, neg_eq_zero]
    exact h'
  · intro h
    have h' := congrArg Matrix.conjTranspose h
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_sub,
      conjTranspose_zero] at h'
    rwa [← neg_sub (Aᴴ * Xᴴ), Matrix.mul_neg, neg_eq_zero] at h'

/-- **Normal equations characterization (`X * A * Aᴴ = B * Aᴴ`)** for
`IsRightFrobeniusLeastSquares`. -/
theorem isRightFrobeniusLeastSquares_iff_mul_conjTranspose_eq {A : Matrix n m 𝕜}
    {B : Matrix p m 𝕜} {X : Matrix p n 𝕜} :
    A.IsRightFrobeniusLeastSquares B X ↔ X * A * Aᴴ = B * Aᴴ := by
  rw [isRightFrobeniusLeastSquares_iff_normal_eq, Matrix.sub_mul, sub_eq_zero, eq_comm]

/-- `B * A.pinv` is a right Frobenius least-squares minimizer for `(A, B)`. -/
theorem isRightFrobeniusLeastSquares_mul_pinv (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) :
    A.IsRightFrobeniusLeastSquares B (B * A.pinv) := by
  rw [isRightFrobeniusLeastSquares_iff_conjTranspose, conjTranspose_mul, ← pinv_conjTranspose]
  exact isFrobeniusLeastSquares_pinv_mul Aᴴ Bᴴ

/-- `B * A.pinv` has minimum Frobenius norm among all right Frobenius least-squares minimizers for
`(A, B)`. -/
theorem norm_mul_pinv_le {A : Matrix n m 𝕜} {B : Matrix p m 𝕜} {X : Matrix p n 𝕜}
    (hX : A.IsRightFrobeniusLeastSquares B X) :
    ‖B * A.pinv‖ ≤ ‖X‖ := by
  have hle := norm_pinv_mul_le (isRightFrobeniusLeastSquares_iff_conjTranspose.mp hX)
  rwa [pinv_conjTranspose, ← conjTranspose_mul, frobenius_norm_conjTranspose,
    frobenius_norm_conjTranspose] at hle

/-- **Unique minimum-norm right Frobenius least-squares minimizer**: `B * A.pinv` is the unique
matrix minimizing both `‖B - X * A‖` and `‖X‖` in the Frobenius norm. -/
theorem existsUnique_isRightFrobeniusLeastSquares_norm_eq (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) :
    ∃! X : Matrix p n 𝕜,
      A.IsRightFrobeniusLeastSquares B X ∧
        ∀ Y : Matrix p n 𝕜, A.IsRightFrobeniusLeastSquares B Y → ‖X‖ ≤ ‖Y‖ := by
  refine ⟨B * A.pinv,
    ⟨isRightFrobeniusLeastSquares_mul_pinv A B, fun _ hY ↦ norm_mul_pinv_le hY⟩, ?_⟩
  rintro X ⟨hX, hmin⟩
  have hX' := isRightFrobeniusLeastSquares_iff_conjTranspose.mp hX
  have hnorm : ‖Xᴴ‖ = ‖Aᴴ.pinv * Bᴴ‖ := by
    rw [frobenius_norm_conjTranspose, pinv_conjTranspose, ← conjTranspose_mul,
      frobenius_norm_conjTranspose]
    exact le_antisymm (hmin _ (isRightFrobeniusLeastSquares_mul_pinv A B)) (norm_mul_pinv_le hX)
  have heq := (norm_eq_norm_pinv_mul_iff_eq hX').mp hnorm
  rw [pinv_conjTranspose, ← conjTranspose_mul] at heq
  have heq' := congrArg Matrix.conjTranspose heq
  simpa only [conjTranspose_conjTranspose] using heq'

end FrobeniusLeastSquaresTheory

section DiagonalWeighting

open scoped Matrix.Norms.Frobenius

variable {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [Fintype p]

private lemma frobenius_norm_sq_eq_sum_norm_sq (M : Matrix m p 𝕜) :
    ‖M‖ ^ 2 = ∑ i : m, ∑ j : p, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [Real.rpow_two]

/-- Squaring the diagonal square-root weight `diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))` recovers
`diagonal (fun i ↦ (d i : 𝕜))` whenever `∀ i, 0 ≤ d i`. -/
theorem diagonal_sqrt_mul_self [DecidableEq m] (d : m → ℝ) (hd : ∀ i, 0 ≤ d i) :
    diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) =
      diagonal (fun i ↦ (d i : 𝕜)) := by
  rw [diagonal_mul_diagonal]
  congr 1 with i
  rw [← RCLike.ofReal_mul, Real.mul_self_sqrt (hd i)]

/-- **Row-weighted Frobenius norm expansion**: for `d : m → ℝ` with `∀ i, 0 ≤ d i`,
`‖diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * M‖ ^ 2 = ∑ i, d i * ∑ j, ‖M i j‖ ^ 2`. -/
theorem frobenius_norm_diagonal_sqrt_mul_sq [DecidableEq m] (d : m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (M : Matrix m p 𝕜) :
    ‖diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜)) * M‖ ^ 2 =
      ∑ i : m, d i * ∑ j : p, ‖M i j‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [diagonal_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hd i)]

/-- **Column-weighted Frobenius norm expansion**: for `d : m → ℝ` with `∀ j, 0 ≤ d j`,
`‖M * diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))‖ ^ 2 = ∑ j, d j * ∑ i, ‖M i j‖ ^ 2`. -/
theorem frobenius_norm_mul_diagonal_sqrt_sq [DecidableEq m] (d : m → ℝ) (hd : ∀ j, 0 ≤ d j)
    (M : Matrix p m 𝕜) :
    ‖M * diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))‖ ^ 2 =
      ∑ j : m, d j * ∑ i : p, ‖M i j‖ ^ 2 := by
  have hconj :
      (diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜)))ᴴ = diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜)) := by
    rw [diagonal_conjTranspose]
    congr 1 with j
    simp
  rw [← frobenius_norm_conjTranspose, conjTranspose_mul, hconj,
    frobenius_norm_diagonal_sqrt_mul_sq d hd Mᴴ]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (d j * ·) ?_
  exact Finset.sum_congr rfl fun i _ ↦ by simp [conjTranspose_apply]

/-- For nonnegative weights `d : m → ℝ` and `Wsqrt = diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))`,
`(Wsqrt * A).pinv * (Wsqrt * B)` is a Frobenius least-squares minimizer of
`(Wsqrt * A, Wsqrt * B)`. -/
theorem isFrobeniusLeastSquares_diagonal_sqrt_mul [DecidableEq m] (d : m → ℝ)
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    let Wsqrt : Matrix m m 𝕜 := diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))
    (Wsqrt * A).IsFrobeniusLeastSquares (Wsqrt * B) ((Wsqrt * A).pinv * (Wsqrt * B)) :=
  isFrobeniusLeastSquares_pinv_mul _ _

/-- **Left diagonally weighted Frobenius least-squares optimality**: for `hd : ∀ i, 0 ≤ d i`,
setting `Wsqrt := diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))`, `X₀ := (Wsqrt * A).pinv * (Wsqrt * B)`
minimizes the weighted Frobenius objective `∑ i, d i * ∑ j, ‖(A * Y - B) i j‖ ^ 2` over all
`Y : Matrix n p 𝕜`. -/
theorem diagonal_weighted_frobenius_norm_sq_le [DecidableEq m] (d : m → ℝ) (hd : ∀ i, 0 ≤ d i)
    (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) (Y : Matrix n p 𝕜) :
    let Wsqrt : Matrix m m 𝕜 := diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))
    let X₀ : Matrix n p 𝕜 := (Wsqrt * A).pinv * (Wsqrt * B)
    ∑ i : m, d i * ∑ j : p, ‖(A * X₀ - B) i j‖ ^ 2 ≤
      ∑ i : m, d i * ∑ j : p, ‖(A * Y - B) i j‖ ^ 2 := by
  intro Wsqrt X₀
  rw [← frobenius_norm_diagonal_sqrt_mul_sq d hd (A * X₀ - B),
    ← frobenius_norm_diagonal_sqrt_mul_sq d hd (A * Y - B)]
  have h1 : Wsqrt * (A * X₀ - B) = (Wsqrt * A) * ((Wsqrt * A).pinv * (Wsqrt * B)) - Wsqrt * B := by
    dsimp only [X₀]
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  have h2 : Wsqrt * (A * Y - B) = (Wsqrt * A) * Y - Wsqrt * B := by
    rw [Matrix.mul_sub, Matrix.mul_assoc]
  rw [h1, h2]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (isFrobeniusLeastSquares_pinv_mul (Wsqrt * A) (Wsqrt * B) Y) 2

/-- **Unique minimum-norm diagonally weighted Frobenius least-squares characterization**: under
`hd : ∀ i, 0 ≤ d i`, `X₀ := (Wsqrt * A).pinv * (Wsqrt * B)` is the unique matrix of minimal
Frobenius norm solving the weighted normal equations
`Aᴴ * diagonal (fun i ↦ (d i : 𝕜)) * (A * X - B) = 0` (equivalently minimizing
`∑ i, d i * ∑ j, ‖(A * X - B) i j‖ ^ 2`). -/
theorem existsUnique_diagonal_weighted_frobenius_norm_eq [DecidableEq m] (d : m → ℝ)
    (hd : ∀ i, 0 ≤ d i) (A : Matrix m n 𝕜) (B : Matrix m p 𝕜) :
    let W : Matrix m m 𝕜 := diagonal (fun i ↦ (d i : 𝕜))
    ∃! X : Matrix n p 𝕜,
      (∀ Y : Matrix n p 𝕜,
        ∑ i : m, d i * ∑ j : p, ‖(A * X - B) i j‖ ^ 2 ≤
          ∑ i : m, d i * ∑ j : p, ‖(A * Y - B) i j‖ ^ 2) ∧
        Aᴴ * W * (A * X - B) = 0 ∧
        ∀ Y : Matrix n p 𝕜, Aᴴ * W * (A * Y - B) = 0 → ‖X‖ ≤ ‖Y‖ := by
  intro W
  let Wsqrt : Matrix m m 𝕜 := diagonal (fun i ↦ (Real.sqrt (d i) : 𝕜))
  have hWsqrt_herm : Wsqrtᴴ = Wsqrt := by
    rw [diagonal_conjTranspose]
    congr 1 with i
    simp
  have hnorm_eq (X : Matrix n p 𝕜) :
      Aᴴ * W * (A * X - B) = (Wsqrt * A)ᴴ * ((Wsqrt * A) * X - Wsqrt * B) := by
    calc Aᴴ * W * (A * X - B)
        = Aᴴ * (Wsqrt * Wsqrt) * (A * X - B) := by rw [diagonal_sqrt_mul_self d hd]
      _ = (Aᴴ * Wsqrtᴴ) * (Wsqrt * (A * X - B)) := by
          rw [hWsqrt_herm]; simp only [Matrix.mul_assoc]
      _ = (Wsqrt * A)ᴴ * ((Wsqrt * A) * X - Wsqrt * B) := by
          rw [conjTranspose_mul, Matrix.mul_sub]; simp only [Matrix.mul_assoc]
  have h0_norm : Aᴴ * W * (A * ((Wsqrt * A).pinv * (Wsqrt * B)) - B) = 0 := by
    rw [hnorm_eq]
    exact isFrobeniusLeastSquares_iff_normal_eq.mp (isFrobeniusLeastSquares_pinv_mul _ _)
  refine ⟨(Wsqrt * A).pinv * (Wsqrt * B),
    ⟨diagonal_weighted_frobenius_norm_sq_le d hd A B, h0_norm, ?_⟩, ?_⟩
  · intro Y hY
    rw [hnorm_eq, ← isFrobeniusLeastSquares_iff_normal_eq] at hY
    exact norm_pinv_mul_le hY
  · rintro X ⟨_, hXn, hXmin⟩
    rw [hnorm_eq, ← isFrobeniusLeastSquares_iff_normal_eq] at hXn
    have hnorm : ‖X‖ = ‖(Wsqrt * A).pinv * (Wsqrt * B)‖ :=
      le_antisymm (hXmin _ h0_norm) (norm_pinv_mul_le hXn)
    exact (norm_eq_norm_pinv_mul_iff_eq hXn).mp hnorm

/-- For nonnegative weights `d : m → ℝ` and `Wsqrt = diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))`,
`(B * Wsqrt) * (A * Wsqrt).pinv` is a right Frobenius least-squares minimizer of
`(A * Wsqrt, B * Wsqrt)`. -/
theorem isRightFrobeniusLeastSquares_mul_diagonal_sqrt [DecidableEq m] (d : m → ℝ)
    (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) :
    let Wsqrt : Matrix m m 𝕜 := diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))
    (A * Wsqrt).IsRightFrobeniusLeastSquares (B * Wsqrt) ((B * Wsqrt) * (A * Wsqrt).pinv) :=
  isRightFrobeniusLeastSquares_mul_pinv _ _

/-- **Right diagonally weighted Frobenius least-squares optimality**: for `hd : ∀ j, 0 ≤ d j`,
setting `Wsqrt := diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))`,
`X₀ := (B * Wsqrt) * (A * Wsqrt).pinv` minimizes `∑ j, d j * ∑ i, ‖(B - Y * A) i j‖ ^ 2` over
all `Y : Matrix p n 𝕜`. -/
theorem right_diagonal_weighted_frobenius_norm_sq_le [DecidableEq m] (d : m → ℝ)
    (hd : ∀ j, 0 ≤ d j) (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) (Y : Matrix p n 𝕜) :
    let Wsqrt : Matrix m m 𝕜 := diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))
    let X₀ : Matrix p n 𝕜 := (B * Wsqrt) * (A * Wsqrt).pinv
    ∑ j : m, d j * ∑ i : p, ‖(B - X₀ * A) i j‖ ^ 2 ≤
      ∑ j : m, d j * ∑ i : p, ‖(B - Y * A) i j‖ ^ 2 := by
  intro Wsqrt X₀
  rw [← frobenius_norm_mul_diagonal_sqrt_sq d hd (B - X₀ * A),
    ← frobenius_norm_mul_diagonal_sqrt_sq d hd (B - Y * A)]
  have h1 : (B - X₀ * A) * Wsqrt = B * Wsqrt - (B * Wsqrt) * (A * Wsqrt).pinv * (A * Wsqrt) := by
    dsimp only [X₀]
    rw [Matrix.sub_mul, Matrix.mul_assoc]
  have h2 : (B - Y * A) * Wsqrt = B * Wsqrt - Y * (A * Wsqrt) := by
    rw [Matrix.sub_mul, Matrix.mul_assoc]
  rw [h1, h2]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (isRightFrobeniusLeastSquares_mul_pinv (A * Wsqrt) (B * Wsqrt) Y) 2

/-- **Unique minimum-norm right diagonally weighted Frobenius least-squares characterization**:
under `hd : ∀ j, 0 ≤ d j`, `(B * Wsqrt) * (A * Wsqrt).pinv` is the unique matrix of minimal
Frobenius norm solving the weighted normal equations
`(B - X * A) * diagonal (fun j ↦ (d j : 𝕜)) * Aᴴ = 0`. -/
theorem existsUnique_right_diagonal_weighted_frobenius_norm_eq [DecidableEq m] (d : m → ℝ)
    (hd : ∀ j, 0 ≤ d j) (A : Matrix n m 𝕜) (B : Matrix p m 𝕜) :
    let W : Matrix m m 𝕜 := diagonal (fun j ↦ (d j : 𝕜))
    ∃! X : Matrix p n 𝕜,
      (∀ Y : Matrix p n 𝕜,
        ∑ j : m, d j * ∑ i : p, ‖(B - X * A) i j‖ ^ 2 ≤
          ∑ j : m, d j * ∑ i : p, ‖(B - Y * A) i j‖ ^ 2) ∧
        (B - X * A) * W * Aᴴ = 0 ∧
        ∀ Y : Matrix p n 𝕜, (B - Y * A) * W * Aᴴ = 0 → ‖X‖ ≤ ‖Y‖ := by
  intro W
  let Wsqrt : Matrix m m 𝕜 := diagonal (fun j ↦ (Real.sqrt (d j) : 𝕜))
  have hWsqrt_herm : Wsqrtᴴ = Wsqrt := by
    rw [diagonal_conjTranspose]
    congr 1 with i
    simp
  have hnorm_eq (X : Matrix p n 𝕜) :
      (B - X * A) * W * Aᴴ = (B * Wsqrt - X * (A * Wsqrt)) * (A * Wsqrt)ᴴ := by
    calc (B - X * A) * W * Aᴴ
        = (B - X * A) * (Wsqrt * Wsqrt) * Aᴴ := by rw [diagonal_sqrt_mul_self d hd]
      _ = ((B - X * A) * Wsqrt) * (Wsqrtᴴ * Aᴴ) := by
          rw [hWsqrt_herm]; simp only [Matrix.mul_assoc]
      _ = (B * Wsqrt - X * (A * Wsqrt)) * (A * Wsqrt)ᴴ := by
          rw [conjTranspose_mul, Matrix.sub_mul, Matrix.mul_assoc]
  have hX0 := isRightFrobeniusLeastSquares_mul_pinv (A * Wsqrt) (B * Wsqrt)
  have h0_norm : (B - ((B * Wsqrt) * (A * Wsqrt).pinv) * A) * W * Aᴴ = 0 := by
    rw [hnorm_eq]
    exact isRightFrobeniusLeastSquares_iff_normal_eq.mp hX0
  have hmin := existsUnique_isRightFrobeniusLeastSquares_norm_eq (A * Wsqrt) (B * Wsqrt)
  refine ⟨(B * Wsqrt) * (A * Wsqrt).pinv,
    ⟨right_diagonal_weighted_frobenius_norm_sq_le d hd A B, h0_norm, ?_⟩, ?_⟩
  · intro Y hY
    rw [hnorm_eq, ← isRightFrobeniusLeastSquares_iff_normal_eq] at hY
    exact norm_mul_pinv_le hY
  · rintro X ⟨_, hXn, hXmin⟩
    rw [hnorm_eq, ← isRightFrobeniusLeastSquares_iff_normal_eq] at hXn
    have hnorm : ‖X‖ = ‖(B * Wsqrt) * (A * Wsqrt).pinv‖ :=
      le_antisymm (hXmin _ h0_norm) (norm_mul_pinv_le hXn)
    exact hmin.unique ⟨hXn, fun _ hY ↦ hnorm.trans_le (norm_mul_pinv_le hY)⟩
      ⟨hX0, fun _ hY ↦ norm_mul_pinv_le hY⟩

end DiagonalWeighting

/-! ### 3. Unitary and $G$-unitary Procrustes theorems -/

section UnitaryProcrustes

open scoped InnerProductSpace Matrix.Norms.Frobenius

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- **Unitary Frobenius trace expansion**: for every `M : Matrix ι ι 𝕜` and
`U ∈ unitaryGroup ι 𝕜`,
`‖M - U‖ ^ 2 = ‖M‖ ^ 2 + (Fintype.card ι : ℝ) - 2 * RCLike.re (Uᴴ * M).trace`. -/
theorem frobenius_norm_sub_unitary_sq (M : Matrix ι ι 𝕜) {U : Matrix ι ι 𝕜}
    (hU : U ∈ unitaryGroup ι 𝕜) :
    ‖M - U‖ ^ 2 = ‖M‖ ^ 2 + (Fintype.card ι : ℝ) - 2 * RCLike.re (Uᴴ * M).trace := by
  have hUU : Uᴴ * U = 1 := by simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hUnorm : ‖U‖ ^ 2 = (Fintype.card ι : ℝ) := by
    rw [norm_sq_eq_re_inner (𝕜 := 𝕜), frobenius_inner_eq_trace_conjTranspose_mul, hUU, trace_one,
      RCLike.natCast_re]
  rw [norm_sub_sq (𝕜 := 𝕜), inner_re_symm, frobenius_inner_eq_trace_conjTranspose_mul, hUnorm]
  ring

/-- **Trace maximization for SVD-factored matrices over the unitary group**: if
`M = U₁ * diagonal (fun i ↦ (σ i : 𝕜)) * U₂ᴴ` with `U₁, U₂ ∈ unitaryGroup ι 𝕜` and `∀ i, 0 ≤ σ i`,
then for every `W ∈ unitaryGroup ι 𝕜`, `RCLike.re (Wᴴ * M).trace ≤ ∑ i, σ i`. -/
theorem re_trace_unitary_conjTranspose_mul_le_of_svd {M : Matrix ι ι 𝕜}
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : M = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ)
    {W : Matrix ι ι 𝕜} (hW : W ∈ unitaryGroup ι 𝕜) :
    RCLike.re (Wᴴ * M).trace ≤ ∑ i : ι, σ i := by
  let Z : Matrix ι ι 𝕜 := (U₂ : Matrix ι ι 𝕜)ᴴ * Wᴴ * (U₁ : Matrix ι ι 𝕜)
  have hZ : Z ∈ unitaryGroup ι 𝕜 :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem U₂.2) (Unitary.star_mem hW)) U₁.2
  have htr : (Wᴴ * M).trace = (Z * diagonal (fun i ↦ (σ i : 𝕜))).trace := by
    rw [hSVD]
    calc (Wᴴ * ((U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ)).trace
        = ((Wᴴ * (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜))) *
            (U₂ : Matrix ι ι 𝕜)ᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = ((U₂ : Matrix ι ι 𝕜)ᴴ *
            (Wᴴ * (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)))).trace :=
          trace_mul_comm _ _
      _ = (Z * diagonal (fun i ↦ (σ i : 𝕜))).trace := by simp only [Z, Matrix.mul_assoc]
  have htr_diag : (Z * diagonal (fun i ↦ (σ i : 𝕜))).trace = ∑ i : ι, Z i i * (σ i : 𝕜) := by
    simp [trace, mul_diagonal]
  rw [htr, htr_diag, map_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [RCLike.re_mul_ofReal]
  have hre : RCLike.re (Z i i) ≤ 1 :=
    (RCLike.re_le_norm _).trans (entry_norm_bound_of_unitary hZ i i)
  exact mul_le_of_le_one_left (hσ i) hre

/-- Exact trace attainment at the Procrustes unitary `U₁ * U₂ᴴ`: when
`M = U₁ * diagonal (fun i ↦ (σ i : 𝕜)) * U₂ᴴ`,
`RCLike.re (((U₁ * U₂ᴴ)ᴴ * M).trace) = ∑ i, σ i`. -/
theorem re_trace_svd_unitary_conjTranspose_mul {M : Matrix ι ι 𝕜}
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ}
    (hSVD : M = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ) :
    RCLike.re (((U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ)ᴴ * M).trace = ∑ i : ι, σ i := by
  have hU₁ : (U₁ : Matrix ι ι 𝕜)ᴴ * (U₁ : Matrix ι ι 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U₁.2
  have hU₂ : (U₂ : Matrix ι ι 𝕜)ᴴ * (U₂ : Matrix ι ι 𝕜) = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U₂.2
  have hprod : ((U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ)ᴴ * M =
      (U₂ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
    rw [hSVD, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (U₂ : Matrix ι ι 𝕜) * (U₁ : Matrix ι ι 𝕜)ᴴ *
          ((U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ)
        = (U₂ : Matrix ι ι 𝕜) * ((U₁ : Matrix ι ι 𝕜)ᴴ * (U₁ : Matrix ι ι 𝕜)) *
            diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = (U₂ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
          rw [hU₁, Matrix.mul_one]
  rw [hprod, trace_mul_cycle, hU₂, Matrix.one_mul, trace_diagonal, map_sum]
  simp only [RCLike.ofReal_re]

/-- **Unitary Procrustes optimality theorem (SVD form)**: if
`M = U₁ * diagonal (fun i ↦ (σ i : 𝕜)) * U₂ᴴ` with `U₁, U₂ ∈ unitaryGroup ι 𝕜` and `∀ i, 0 ≤ σ i`,
then `U₁ * U₂ᴴ ∈ unitaryGroup ι 𝕜` minimizes `‖M - W‖` over all `W ∈ unitaryGroup ι 𝕜`. -/
theorem frobenius_norm_sub_svd_unitary_le {M : Matrix ι ι 𝕜}
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : M = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ)
    {W : Matrix ι ι 𝕜} (hW : W ∈ unitaryGroup ι 𝕜) :
    ‖M - (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ‖ ≤ ‖M - W‖ := by
  have hoptU : (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ ∈ unitaryGroup ι 𝕜 :=
    Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sub_unitary_sq M hoptU, frobenius_norm_sub_unitary_sq M hW,
    re_trace_svd_unitary_conjTranspose_mul hSVD]
  linarith [re_trace_unitary_conjTranspose_mul_le_of_svd hσ hSVD hW]

/-- `IsLeast` formulation of the Unitary Procrustes theorem for an SVD-factored matrix `M`. -/
theorem isLeast_frobenius_norm_sub_svd_unitary {M : Matrix ι ι 𝕜}
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : M = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ) :
    IsLeast ((fun W : Matrix ι ι 𝕜 ↦ ‖M - W‖) '' (unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)))
      ‖M - (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ‖ :=
  ⟨⟨_, Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2), rfl⟩,
    fun _ ⟨_, hW, hEq⟩ ↦ hEq ▸ frobenius_norm_sub_svd_unitary_le hσ hSVD hW⟩

/-- Exact Procrustes Frobenius error for an SVD-factored matrix:
`‖M - U₁ * U₂ᴴ‖ ^ 2 = ∑ i, (σ i - 1) ^ 2`. -/
theorem frobenius_norm_sub_svd_unitary_sq_eq {M : Matrix ι ι 𝕜}
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ}
    (hSVD : M = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ) :
    ‖M - (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ‖ ^ 2 = ∑ i : ι, (σ i - 1) ^ 2 := by
  have hM : ‖M‖ ^ 2 = ∑ i : ι, σ i ^ 2 := by
    have hnorm : ‖M‖ = ‖diagonal (fun i ↦ (σ i : 𝕜))‖ := by
      have hU₂ : ((U₂ : Matrix ι ι 𝕜)ᴴ) = ((star U₂ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) := rfl
      rw [hSVD]
      have h1 : ‖(U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ‖ =
          ‖(U₁ : Matrix ι ι 𝕜) * (diagonal (fun i ↦ (σ i : 𝕜)) *
            ((star U₂ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜))‖ := by
        rw [hU₂, Matrix.mul_assoc]
      rw [h1]
      have hL : ∀ A : Matrix ι ι 𝕜, ‖(U₁ : Matrix ι ι 𝕜) * A‖ = ‖A‖ := fun A ↦
        (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          have hu : (U₁ : Matrix ι ι 𝕜)ᴴ * (U₁ : Matrix ι ι 𝕜) = 1 := by
            simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp U₁.2
          rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
            frobenius_inner_eq_trace_conjTranspose_mul,
            frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (U₁ : Matrix ι ι 𝕜)ᴴ, hu, Matrix.one_mul]
      have hR : ∀ A : Matrix ι ι 𝕜, ‖A * ((star U₂ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)‖ = ‖A‖ :=
        fun A ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
          have hu : ((star U₂ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜) *
              ((star U₂ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)ᴴ = 1 := by
            simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (star U₂).2
          rw [norm_sq_eq_re_inner (𝕜 := 𝕜), norm_sq_eq_re_inner (𝕜 := 𝕜),
            frobenius_inner_eq_trace_conjTranspose_mul,
            frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc,
            trace_mul_comm ((star U₂ : unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)ᴴ,
            Matrix.mul_assoc Aᴴ, Matrix.mul_assoc A, hu, Matrix.mul_one]
      rw [hL, hR]
    rw [hnorm, frobenius_norm_diagonal, EuclideanSpace.norm_sq_eq]
    simp
  have hoptU : (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ ∈ unitaryGroup ι 𝕜 :=
    Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2)
  rw [frobenius_norm_sub_unitary_sq M hoptU, hM, re_trace_svd_unitary_conjTranspose_mul hSVD]
  have hcard : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by simp
  rw [hcard, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Existence of a Frobenius-optimal unitary Procrustes approximant**: every square matrix
`M : Matrix ι ι 𝕜` admits a unitary matrix `U ∈ unitaryGroup ι 𝕜` minimizing `‖M - W‖` over
`unitaryGroup ι 𝕜`. -/
theorem exists_unitaryGroup_isLeast_frobenius_norm_sub (M : Matrix ι ι 𝕜) :
    ∃ U ∈ unitaryGroup ι 𝕜,
      IsLeast ((fun W : Matrix ι ι 𝕜 ↦ ‖M - W‖) '' (unitaryGroup ι 𝕜 : Set (Matrix ι ι 𝕜)))
        ‖M - U‖ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let Mf : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) 𝕜 := M.submatrix e.symm e.symm
  obtain ⟨U₁f, Vf, hMf⟩ := exists_unitary_mul_diagonal_mul_unitary Mf
  let U₂f : unitaryGroup (Fin (Fintype.card ι)) 𝕜 := star Vf
  let U₁ : unitaryGroup ι 𝕜 :=
    ⟨(U₁f : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr U₁f.2⟩
  let U₂ : unitaryGroup ι 𝕜 :=
    ⟨(U₂f : Matrix _ _ 𝕜).submatrix e e, submatrix_equiv_mem_unitary.mpr U₂f.2⟩
  let σ : ι → ℝ := fun i ↦ (toEuclideanLin Mf).singularValues (e i)
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ LinearMap.singularValues_nonneg _ _
  have hSVD : M = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
    have hM_sub : Mf.submatrix e e = M := by ext i j; simp [Mf]
    have hdiag : (diagonal fun j : Fin (Fintype.card ι) ↦
        ((toEuclideanLin Mf).singularValues j : 𝕜)).submatrix e e =
        diagonal (fun i ↦ (σ i : 𝕜)) := by
      ext i j; by_cases hij : i = j <;> simp [σ, hij, e.injective.eq_iff]
    have hV_eq : (U₂ : Matrix ι ι 𝕜)ᴴ = (Vf : Matrix _ _ 𝕜).submatrix e e := by
      ext i j; simp [U₂, U₂f, conjTranspose_apply, Matrix.star_apply]
    rw [← hM_sub, hMf, ← submatrix_mul_equiv _ _ e e e, ← submatrix_mul_equiv _ _ e e e, hdiag,
      hV_eq]
  exact ⟨(U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ,
    Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2),
    isLeast_frobenius_norm_sub_svd_unitary hσ hSVD⟩

end UnitaryProcrustes

section GramUnitaryProcrustes

open scoped Matrix.Norms.Frobenius

variable {𝕜 ι : Type*}

/-- A square matrix `K : Matrix ι ι 𝕜` is *$G$-unitary* (or `G`-orthogonal) with respect to
`G : Matrix ι ι 𝕜` if `Kᴴ * G * K = G`. -/
def IsGramUnitary [Semiring 𝕜] [StarRing 𝕜] [Fintype ι] (G K : Matrix ι ι 𝕜) : Prop :=
  Kᴴ * G * K = G

/-- Definitional unfolding of `Matrix.IsGramUnitary`. -/
theorem isGramUnitary_def [Semiring 𝕜] [StarRing 𝕜] [Fintype ι] (G K : Matrix ι ι 𝕜) :
    IsGramUnitary G K ↔ Kᴴ * G * K = G := Iff.rfl

/-- Simplification characterization of `Matrix.IsGramUnitary`. -/
@[simp, grind =]
theorem isGramUnitary_iff [Semiring 𝕜] [StarRing 𝕜] [Fintype ι] {G K : Matrix ι ι 𝕜} :
    IsGramUnitary G K ↔ Kᴴ * G * K = G := Iff.rfl

/-- The identity matrix is `G`-unitary for every matrix `G`. -/
theorem isGramUnitary_one [Semiring 𝕜] [StarRing 𝕜] [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι 𝕜) : IsGramUnitary G 1 := by
  simp [IsGramUnitary]

/-- The product of two `G`-unitary matrices is `G`-unitary. -/
theorem IsGramUnitary.mul [Semiring 𝕜] [StarRing 𝕜] [Fintype ι] {G K₁ K₂ : Matrix ι ι 𝕜}
    (h₁ : IsGramUnitary G K₁) (h₂ : IsGramUnitary G K₂) : IsGramUnitary G (K₁ * K₂) := by
  calc (K₁ * K₂)ᴴ * G * (K₁ * K₂)
      = K₂ᴴ * (K₁ᴴ * G * K₁) * K₂ := by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = K₂ᴴ * G * K₂ := by rw [h₁]
    _ = G := h₂

/-- For an invertible matrix `B : Matrix ι ι 𝕜`, `Bᴴ * B` is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_self_of_isUnit [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι 𝕜} (hB : IsUnit B) :
    (Bᴴ * B).PosDef :=
  PosDef.conjTranspose_mul_self B (mulVec_injective_of_isUnit hB)

/-- When `G = Bᴴ * B` with `IsUnit B`, `K` is `G`-unitary if and only if `B * K * B⁻¹` lies in
`unitaryGroup ι 𝕜`. -/
theorem isGramUnitary_iff_mul_unitaryGroup [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {G B K : Matrix ι ι 𝕜} (hG : G = Bᴴ * B) (hB : IsUnit B) :
    IsGramUnitary G K ↔ B * K * B⁻¹ ∈ unitaryGroup ι 𝕜 := by
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hBBinv : B * B⁻¹ = 1 := mul_nonsing_inv B hdet
  have hBinvB : B⁻¹ * B = 1 := nonsing_inv_mul B hdet
  have hconj : (B * K * B⁻¹)ᴴ * (B * K * B⁻¹) = (B⁻¹)ᴴ * (Kᴴ * G * K) * B⁻¹ := by
    rw [hG]; simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, hconj, isGramUnitary_iff]
  constructor
  · intro h
    rw [h, hG, ← Matrix.mul_assoc (B⁻¹)ᴴ, ← conjTranspose_mul, hBBinv, conjTranspose_one,
      Matrix.one_mul, hBBinv]
  · intro h
    have hmul := congrArg (fun X ↦ Bᴴ * X * B) h
    have hL : Bᴴ * ((B⁻¹)ᴴ * (Kᴴ * G * K) * B⁻¹) * B = Kᴴ * G * K := by
      calc Bᴴ * ((B⁻¹)ᴴ * (Kᴴ * G * K) * B⁻¹) * B
          = (B⁻¹ * B)ᴴ * (Kᴴ * G * K) * (B⁻¹ * B) := by
            rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
        _ = Kᴴ * G * K := by rw [hBinvB, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    have hR : Bᴴ * (1 : Matrix ι ι 𝕜) * B = G := by rw [Matrix.mul_one, hG]
    rwa [hL, hR] at hmul

/-- Conjugation by `B⁻¹` maps `unitaryGroup ι 𝕜` into `G`-unitary matrices for `G = Bᴴ * B`
with `IsUnit B`. -/
theorem isGramUnitary_conj_unitary [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {G B U : Matrix ι ι 𝕜} (hG : G = Bᴴ * B) (hB : IsUnit B) (hU : U ∈ unitaryGroup ι 𝕜) :
    IsGramUnitary G (B⁻¹ * U * B) := by
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  rw [isGramUnitary_iff_mul_unitaryGroup hG hB]
  have heq : B * (B⁻¹ * U * B) * B⁻¹ = U := by
    calc B * (B⁻¹ * U * B) * B⁻¹
        = (B * B⁻¹) * U * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U := by rw [mul_nonsing_inv B hdet, Matrix.one_mul, Matrix.mul_one]
  rwa [heq]

/-- **Complex $G$-unitary spectral diagonalization**: if `G = Bᴴ * B` with `IsUnit B` and
`IsGramUnitary G K` over `ℂ`, then `K` admits an invertible eigenvector matrix `V` with
`G`-orthonormal columns (`Vᴴ * G * V = 1`) diagonalizing `K` (`V⁻¹ * K * V = diagonal lam` and
`K * V = V * diagonal lam`) with all eigenvalues on the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem IsGramUnitary.exists_diagonal_sphere_of_conjTranspose_mul_self [Fintype ι] [DecidableEq ι]
    {G B K : Matrix ι ι ℂ} (hG : G = Bᴴ * B) (hB : IsUnit B) (hK : IsGramUnitary G K) :
    ∃ (V : Matrix ι ι ℂ) (lam : ι → ℂ),
      IsUnit V ∧ Vᴴ * G * V = 1 ∧ V⁻¹ * K * V = diagonal lam ∧ K * V = V * diagonal lam ∧
        ∀ i : ι, lam i ∈ Metric.sphere (0 : ℂ) 1 := by
  let U : Matrix ι ι ℂ := B * K * B⁻¹
  have hU : U ∈ unitaryGroup ι ℂ := (isGramUnitary_iff_mul_unitaryGroup hG hB).mp hK
  have hU_normal : IsStarNormal U :=
    ⟨(mem_unitaryGroup_iff'.mp hU).trans (mem_unitaryGroup_iff.mp hU).symm⟩
  obtain ⟨Q, hQ, lam, hdiag⟩ := exists_mem_unitaryGroup_star_mul_mul_eq_diagonal U
  have hQ_left : Qᴴ * Q = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hQ
  have hQ_right : Q * Qᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hQ
  have hdetB : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hBinv_unit : IsUnit B⁻¹ := isUnit_nonsing_inv_iff.mpr hB
  have hQ_unit : IsUnit Q := (Unitary.toUnits ⟨Q, hQ⟩).isUnit
  let V : Matrix ι ι ℂ := B⁻¹ * Q
  have hV_unit : IsUnit V := hBinv_unit.mul hQ_unit
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp hV_unit
  have hV_inv : V⁻¹ = Qᴴ * B := by
    refine Matrix.inv_eq_right_inv ?_
    calc V * (Qᴴ * B) = B⁻¹ * (Q * Qᴴ) * B := by simp only [V, Matrix.mul_assoc]
      _ = 1 := by rw [hQ_right, Matrix.mul_one, nonsing_inv_mul B hdetB]
  have hVG : Vᴴ * G * V = 1 := by
    rw [hG]
    calc Vᴴ * (Bᴴ * B) * V
        = Qᴴ * ((B * B⁻¹)ᴴ * (B * B⁻¹)) * Q := by
          simp only [V, conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv B hdetB, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, hQ_left]
  have hVKV : V⁻¹ * K * V = diagonal lam := by
    rw [hV_inv]
    calc (Qᴴ * B) * K * (B⁻¹ * Q) = star Q * U * Q := by
          simp only [U, star_eq_conjTranspose, Matrix.mul_assoc]
      _ = diagonal lam := hdiag
  have hKV : K * V = V * diagonal lam := by
    calc K * V = (V * V⁻¹) * K * V := by rw [mul_nonsing_inv V hV_det, Matrix.one_mul]
      _ = V * (V⁻¹ * K * V) := by simp only [Matrix.mul_assoc]
      _ = V * diagonal lam := by rw [hVKV]
  have hdiag_mem : diagonal lam ∈ unitaryGroup ι ℂ := by
    rw [← hdiag]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hQ) hU) hQ
  have hlam : ∀ i : ι, lam i ∈ Metric.sphere (0 : ℂ) 1 := fun i ↦ by
    have hmem : lam ∈ unitary (ι → ℂ) := diagonal_mem_unitary.mp hdiag_mem
    have hi : lam i ∈ unitary ℂ := by
      simpa only [Unitary.mem_iff, Pi.star_def, Pi.mul_def] using
        ⟨congrFun hmem.1 i, congrFun hmem.2 i⟩
    exact mem_sphere_zero_iff_norm.mpr (CStarRing.norm_of_mem_unitary hi)
  exact ⟨V, lam, hV_unit, hVG, hVKV, hKV, hlam⟩

/-- **$G$-unitary Procrustes optimality theorem (SVD form)**: for `G = Bᴴ * B` with `IsUnit B`, if
`B * Kref * B⁻¹ = U₁ * diagonal (fun i ↦ (σ i : 𝕜)) * U₂ᴴ` with `U₁, U₂ ∈ unitaryGroup ι 𝕜` and
`∀ i, 0 ≤ σ i`, then `K := B⁻¹ * (U₁ * U₂ᴴ) * B` is `G`-unitary and minimizes
`‖B * (Kref - W) * B⁻¹‖` in the Frobenius norm over all `G`-unitary matrices `W`. -/
theorem frobenius_norm_conj_sub_svd_le_of_isGramUnitary [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {G B : Matrix ι ι 𝕜} (hG : G = Bᴴ * B) (hB : IsUnit B) (Kref : Matrix ι ι 𝕜)
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : B * Kref * B⁻¹ = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) *
      (U₂ : Matrix ι ι 𝕜)ᴴ)
    {W : Matrix ι ι 𝕜} (hW : IsGramUnitary G W) :
    let K : Matrix ι ι 𝕜 := B⁻¹ * ((U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ) * B
    IsGramUnitary G K ∧ ‖B * (Kref - K) * B⁻¹‖ ≤ ‖B * (Kref - W) * B⁻¹‖ := by
  intro K
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hK : IsGramUnitary G K :=
    isGramUnitary_conj_unitary hG hB (Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2))
  have hBK : B * K * B⁻¹ = (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
    calc B * (B⁻¹ * ((U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ) * B) * B⁻¹
        = (B * B⁻¹) * ((U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ) * (B * B⁻¹) := by
          simp only [Matrix.mul_assoc]
      _ = (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
          rw [mul_nonsing_inv B hdet, Matrix.one_mul, Matrix.mul_one]
  have hresK : B * (Kref - K) * B⁻¹ =
      B * Kref * B⁻¹ - (U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hBK]
  have hresW : B * (Kref - W) * B⁻¹ = B * Kref * B⁻¹ - B * W * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hresK, hresW]
  exact ⟨hK, frobenius_norm_sub_svd_unitary_le hσ hSVD
    ((isGramUnitary_iff_mul_unitaryGroup hG hB).mp hW)⟩

/-- `IsLeast` formulation of the $G$-unitary Procrustes optimality theorem (SVD form). -/
theorem isLeast_frobenius_norm_conj_sub_svd_of_isGramUnitary [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {G B : Matrix ι ι 𝕜} (hG : G = Bᴴ * B) (hB : IsUnit B) (Kref : Matrix ι ι 𝕜)
    {U₁ U₂ : unitaryGroup ι 𝕜} {σ : ι → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    (hSVD : B * Kref * B⁻¹ = (U₁ : Matrix ι ι 𝕜) * diagonal (fun i ↦ (σ i : 𝕜)) *
      (U₂ : Matrix ι ι 𝕜)ᴴ) :
    let K : Matrix ι ι 𝕜 := B⁻¹ * ((U₁ : Matrix ι ι 𝕜) * (U₂ : Matrix ι ι 𝕜)ᴴ) * B
    IsGramUnitary G K ∧
      IsLeast ((fun W : Matrix ι ι 𝕜 ↦ ‖B * (Kref - W) * B⁻¹‖) '' {W | IsGramUnitary G W})
        ‖B * (Kref - K) * B⁻¹‖ := by
  intro K
  have hK : IsGramUnitary G K :=
    isGramUnitary_conj_unitary hG hB (Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2))
  refine ⟨hK, ⟨⟨K, hK, rfl⟩, ?_⟩⟩
  rintro _ ⟨W, hW, rfl⟩
  exact (frobenius_norm_conj_sub_svd_le_of_isGramUnitary hG hB Kref hσ hSVD hW).2

/-- **Unconditional existence of a $G$-unitary Procrustes minimizer**: for `G = Bᴴ * B` with
`IsUnit B` and any reference matrix `Kref : Matrix ι ι 𝕜`, there exists a `G`-unitary matrix `K`
attaining the minimum of `‖B * (Kref - W) * B⁻¹‖` over `{W | IsGramUnitary G W}`. -/
theorem exists_isGramUnitary_isLeast_frobenius_norm_conj_sub [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {G B : Matrix ι ι 𝕜} (hG : G = Bᴴ * B) (hB : IsUnit B) (Kref : Matrix ι ι 𝕜) :
    ∃ K : Matrix ι ι 𝕜, IsGramUnitary G K ∧
      IsLeast ((fun W : Matrix ι ι 𝕜 ↦ ‖B * (Kref - W) * B⁻¹‖) '' {W | IsGramUnitary G W})
        ‖B * (Kref - K) * B⁻¹‖ := by
  obtain ⟨U, hU, hUleast⟩ := exists_unitaryGroup_isLeast_frobenius_norm_sub (B * Kref * B⁻¹)
  let K : Matrix ι ι 𝕜 := B⁻¹ * U * B
  have hdet : IsUnit B.det := (isUnit_iff_isUnit_det B).mp hB
  have hK : IsGramUnitary G K := isGramUnitary_conj_unitary hG hB hU
  have hBK : B * K * B⁻¹ = U := by
    calc B * (B⁻¹ * U * B) * B⁻¹ = (B * B⁻¹) * U * (B * B⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U := by rw [mul_nonsing_inv B hdet, Matrix.one_mul, Matrix.mul_one]
  refine ⟨K, hK, ⟨K, hK, rfl⟩, ?_⟩
  rintro _ ⟨W, hW, rfl⟩
  dsimp only
  have hLHS : B * (Kref - K) * B⁻¹ = B * Kref * B⁻¹ - U := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hBK]
  have hRHS : B * (Kref - W) * B⁻¹ = B * Kref * B⁻¹ - B * W * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hLHS, hRHS]
  exact hUleast.2 ⟨_, (isGramUnitary_iff_mul_unitaryGroup hG hB).mp hW, rfl⟩

end GramUnitaryProcrustes

/-! ### 4. Concrete `Fin 2` witnesses -/

section FinTwoWitnesses

open scoped Matrix.Norms.Frobenius

/-- Positive `Fin 2` witness for `Matrix.IsFrobeniusLeastSquares`: `A = diag(1, 0)` with
unachievable `B` admits a nonzero minimizer `X = A.pinv * B` with `A * X ≠ B`. -/
theorem exists_isFrobeniusLeastSquares_fin_two :
    ∃ A B X : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ X ≠ 0 ∧ A * X ≠ B ∧ A.IsFrobeniusLeastSquares B X := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else 2 else if j = 0 then 3 else 4
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else 2 else 0
  refine ⟨A, B, X,
    fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0,
    fun h0 ↦ by simpa [X] using congrFun (congrFun h0 0) 0,
    fun heq ↦ by have h10 := congrFun (congrFun heq 1) 0; simp [A, B, X, Matrix.mul_apply] at h10,
    isFrobeniusLeastSquares_iff_normal_eq.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, X, Matrix.mul_apply]⟩

/-- Negative `Fin 2` witness for `Matrix.IsFrobeniusLeastSquares`: `0` is not a Frobenius
least-squares minimizer for `(1, 1)`. -/
theorem exists_not_isFrobeniusLeastSquares_fin_two :
    ∃ A B X : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsFrobeniusLeastSquares B X := by
  refine ⟨1, 1, 0, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun (isFrobeniusLeastSquares_iff_normal_eq.mp h) 0) 0
  simp at h00

/-- Positive `Fin 2` witness for `Matrix.IsRightFrobeniusLeastSquares`: `A = diag(1, 0)` with
unachievable `B` admits a nonzero right minimizer `X` with `X * A ≠ B`. -/
theorem exists_isRightFrobeniusLeastSquares_fin_two :
    ∃ A B X : Matrix (Fin 2) (Fin 2) ℝ,
      A ≠ 0 ∧ X ≠ 0 ∧ X * A ≠ B ∧ A.IsRightFrobeniusLeastSquares B X := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then if j = 0 then 1 else 3 else if j = 0 then 2 else 4
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if j = 0 then if i = 0 then 1 else 2 else 0
  refine ⟨A, B, X,
    fun h0 ↦ by simpa [A] using congrFun (congrFun h0 0) 0,
    fun h0 ↦ by simpa [X] using congrFun (congrFun h0 0) 0,
    fun heq ↦ by have h01 := congrFun (congrFun heq 0) 1; simp [A, B, X, Matrix.mul_apply] at h01,
    isRightFrobeniusLeastSquares_iff_normal_eq.mpr <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, X, Matrix.mul_apply]⟩

/-- Negative `Fin 2` witness for `Matrix.IsRightFrobeniusLeastSquares`: `0` is not a right
Frobenius least-squares minimizer for `(1, 1)`. -/
theorem exists_not_isRightFrobeniusLeastSquares_fin_two :
    ∃ A B X : Matrix (Fin 2) (Fin 2) ℝ, ¬ A.IsRightFrobeniusLeastSquares B X := by
  refine ⟨1, 1, 0, fun h ↦ ?_⟩
  have h00 := congrFun (congrFun (isRightFrobeniusLeastSquares_iff_normal_eq.mp h) 0) 0
  simp at h00

/-- Positive `Fin 2` witness for `Matrix.IsGramUnitary`: with `G = diagonal ![1, 4] ≠ 1`, the
non-Euclidean-unitary matrix `K = !![0, -2; 1 / 2, 0]` satisfies `IsGramUnitary G K` while
`K ∉ unitaryGroup (Fin 2) ℝ`. -/
theorem exists_isGramUnitary_fin_two :
    ∃ G K : Matrix (Fin 2) (Fin 2) ℝ,
      G.PosDef ∧ G ≠ 1 ∧ IsGramUnitary G K ∧ K ∉ unitaryGroup (Fin 2) ℝ := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -2 else if i = 1 ∧ j = 0 then (1 / 2 : ℝ) else 0
  have hG : G.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hGne : G ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    simp [G] at h11
  have hK : IsGramUnitary G K := by
    rw [isGramUnitary_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [G, K, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_trivial, ite_true, ite_false, one_ne_zero, zero_ne_one] <;>
      norm_num
  have hKne : K ∉ unitaryGroup (Fin 2) ℝ := by
    intro hmem
    have h00 := congrFun (congrFun (mem_unitaryGroup_iff'.mp hmem) 0) 0
    simp only [K, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq, Fin.sum_univ_two,
      Fin.isValue, zero_ne_one, and_self, and_false, false_and, ite_true, ite_false] at h00
    norm_num at h00
  exact ⟨G, K, hG, hGne, hK, hKne⟩

/-- Negative `Fin 2` witness for `Matrix.IsGramUnitary`: with `G = diagonal ![1, 4]`, the swap
matrix `K = !![0, 1; 1, 0]` belongs to `unitaryGroup (Fin 2) ℝ` yet fails `IsGramUnitary G K`. -/
theorem exists_not_isGramUnitary_fin_two :
    ∃ G K : Matrix (Fin 2) (Fin 2) ℝ,
      G.PosDef ∧ K ∈ unitaryGroup (Fin 2) ℝ ∧ ¬ IsGramUnitary G K := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 4]
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  have hG : G.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hKu : K ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [K, Matrix.mul_apply]
  have hK : ¬ IsGramUnitary G K := by
    intro h
    have h00 := congrFun (congrFun (isGramUnitary_iff.mp h) 0) 0
    simp [G, K, Matrix.mul_apply] at h00
  exact ⟨G, K, hG, hKu, hK⟩

/-- Concrete `Fin 2` Unitary Procrustes attainment and strict separation witness: for the
non-diagonal, non-symmetric matrix `M = !![0, -3; 2, 0]`, `U = !![0, -1; 1, 0] ∈ unitaryGroup`
attains the global Frobenius minimum `‖M - U‖ = √5` and strictly improves over `1`. -/
theorem exists_unitary_procrustes_fin_two :
    ∃ (M U : Matrix (Fin 2) (Fin 2) ℝ),
      U ∈ unitaryGroup (Fin 2) ℝ ∧
        IsLeast ((fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ ‖M - W‖) ''
          (unitaryGroup (Fin 2) ℝ : Set (Matrix (Fin 2) (Fin 2) ℝ))) ‖M - U‖ ∧
        ‖M - U‖ = Real.sqrt 5 ∧ ‖M - U‖ < ‖M - 1‖ := by
  let U₁m : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
  have hU₁ : U₁m ∈ unitaryGroup (Fin 2) ℝ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U₁m, Matrix.mul_apply]
  let U₁ : unitaryGroup (Fin 2) ℝ := ⟨U₁m, hU₁⟩
  let U₂ : unitaryGroup (Fin 2) ℝ := 1
  let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 3
  have hσ : ∀ i, 0 ≤ σ i := fun i ↦ by fin_cases i <;> simp [σ]
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    (U₁ : Matrix (Fin 2) (Fin 2) ℝ) * diagonal (fun i ↦ σ i) * (U₂ : Matrix (Fin 2) (Fin 2) ℝ)ᴴ
  have hleast := isLeast_frobenius_norm_sub_svd_unitary hσ (M := M) (U₁ := U₁) (U₂ := U₂) rfl
  let U : Matrix (Fin 2) (Fin 2) ℝ :=
    (U₁ : Matrix (Fin 2) (Fin 2) ℝ) * (U₂ : Matrix (Fin 2) (Fin 2) ℝ)ᴴ
  have hU : U ∈ unitaryGroup (Fin 2) ℝ := Submonoid.mul_mem _ U₁.2 (Unitary.star_mem U₂.2)
  have hnorm_U : ‖M - U‖ = Real.sqrt 5 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [frobenius_norm_sub_svd_unitary_sq_eq (M := M) (U₁ := U₁) (U₂ := U₂) (σ := σ) rfl,
      Fin.sum_univ_two, Real.sq_sqrt (by norm_num)]
    have hσ0 : σ 0 = 2 := rfl
    have hσ1 : σ 1 = 3 := by simp [σ]
    rw [hσ0, hσ1]
    norm_num
  have hnorm_1 : ‖M - 1‖ = Real.sqrt 15 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_sum_norm_sq, Fin.sum_univ_two, Fin.sum_univ_two,
      Real.sq_sqrt (by norm_num)]
    simp only [M, U₁, U₂, U₁m, σ, UnitaryGroup.one_val, conjTranspose_one, Matrix.mul_one,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hlt : ‖M - U‖ < ‖M - 1‖ := by
    rw [hnorm_U, hnorm_1]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨M, U, hU, hleast, hnorm_U, hlt⟩

end FinTwoWitnesses

end Matrix
