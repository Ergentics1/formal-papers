module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.GeneralizedSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Van Loan Generalized Singular Value Decomposition

Formalization of the Van Loan Generalized Singular Value Decomposition (GSVD) for pairs of real
matrices `(A, B)` sharing a column dimension (`A : Matrix (Fin m) (Fin n) ℝ`,
`B : Matrix (Fin d) (Fin n) ℝ`) inside `namespace Matrix`.

## Main declarations

* `Matrix.minSingularValue_eq_singularValue`, `Matrix.minSingularValue_transpose_eq_of_card_eq`,
  `Matrix.minSingularValue_eq_inv_spectralNorm_inv`, `Matrix.singularValue_diagonal_of_antitone`,
  `Matrix.minSingularValue_diagonal_of_antitone`, `Matrix.spectralNorm_diagonal_of_antitone`,
  `Matrix.singularValue_mul_le_spectralNorm_mul`, `Matrix.singularValue_mul_le_mul_spectralNorm`,
  `Matrix.minSingularValue_mul_le_singularValue_mul`,
  `Matrix.mul_transpose_minSingularValue_le_singularValue_mul`,
  `Matrix.mul_minSingularValue_le_singularValue_mul`, `Matrix.minSingularValue_mul_spectralNorm_le`,
  `Matrix.spectralNorm_mul_transpose_minSingularValue_le`,
  `Matrix.spectralNorm_mul_minSingularValue_le`: singular-value product and `minSingularValue` APIs.
* `Matrix.VanLoanGSVD`, `Matrix.VanLoanGSVD.Y`, `Matrix.VanLoanGSVD.gammaMat`,
  `Matrix.VanLoanGSVD.sigmaMat`, `Matrix.VanLoanGSVD.IsGSVD`, `Matrix.FullVanLoanGSVD`,
  `Matrix.FullVanLoanGSVD.Y`, `Matrix.FullVanLoanGSVD.gammaRect`,
  `Matrix.FullVanLoanGSVD.sigmaRect`, `Matrix.FullVanLoanGSVD.IsFullGSVD`,
  `Matrix.FullVanLoanGSVD.IsFullGSVD.isUnit_Y`,
  `Matrix.FullVanLoanGSVD.IsFullGSVD.transpose_gammaRect_mul_self`,
  `Matrix.FullVanLoanGSVD.IsFullGSVD.transpose_sigmaRect_mul_self`,
  `Matrix.FullVanLoanGSVD.IsFullGSVD.transpose_mul_self_eq_Y_gamma`,
  `Matrix.FullVanLoanGSVD.IsFullGSVD.transpose_mul_self_eq_Y_sigma`,
  `Matrix.FullVanLoanGSVD.IsFullGSVD.rank_stackRows_eq`,
  `Matrix.FullVanLoanGSVD.toReduced`, `Matrix.FullVanLoanGSVD.IsFullGSVD.toReduced`: reduced and
  full Van Loan GSVD structures, predicates, algebraic properties, and thin reduction.
* `Matrix.exists_fullVanLoanGSVD`, `Matrix.exists_vanLoanGSVD`,
  `Matrix.exists_vanLoanGSVD_of_rank_eq`: unconditional existence from Paige–Saunders GSVD.
* `Matrix.VanLoanGSVD.IsGSVD.transpose_mul_self_eq_Y_gamma`,
  `Matrix.VanLoanGSVD.IsGSVD.transpose_mul_self_eq_Y_sigma`,
  `Matrix.VanLoanGSVD.IsGSVD.rank_stackRows_eq`,
  `Matrix.VanLoanGSVD.IsGSVD.rank_left_eq_iff_forall_gamma_pos`,
  `Matrix.VanLoanGSVD.IsGSVD.rank_right_eq_iff_forall_sigma_pos`,
  `Matrix.VanLoanGSVD.IsGSVD.transpose_mul_self_right_mul_inv_left`,
  `Matrix.VanLoanGSVD.IsGSVD.transpose_mul_self_left_mul_inv_right`,
  `Matrix.VanLoanGSVD.IsGSVD.pinv_right_eq`, `Matrix.VanLoanGSVD.IsGSVD.mul_pinv_right_eq`,
  `Matrix.VanLoanGSVD.IsGSVD.isCompactSVD_mul_pinv_right`,
  `Matrix.VanLoanGSVD.IsGSVD.singularValue_mul_pinv_right`,
  `Matrix.VanLoanGSVD.IsGSVD.Y_eq_V_mul_sigmaMat_inv`: congruence, rank, similarity,
  Moore–Penrose pseudoinverse, and `B = 1` specialization identities.
* `Matrix.leadingCols`, `Matrix.tailCols`, `Matrix.VanLoanGSVD.gammaPrefix`,
  `Matrix.VanLoanGSVD.gammaTail`, `Matrix.VanLoanGSVD.sigmaPrefix`,
  `Matrix.VanLoanGSVD.sigmaTail`, `Matrix.VanLoanGSVD.truncApproxA`,
  `Matrix.VanLoanGSVD.truncApproxB`, `Matrix.VanLoanGSVD.IsGSVD.sub_truncApproxA_eq`,
  `Matrix.VanLoanGSVD.IsGSVD.sub_truncApproxB_eq`,
  `Matrix.VanLoanGSVD.IsGSVD.gamma_mul_minSingularValue_Y_le_singularValue`,
  `Matrix.VanLoanGSVD.IsGSVD.singularValue_le_gamma_mul_spectralNorm_Y`,
  `Matrix.VanLoanGSVD.IsGSVD.singularValue_div_spectralNorm_Y_le_gamma`,
  `Matrix.VanLoanGSVD.IsGSVD.gamma_le_singularValue_mul_spectralNorm_Y_inv`,
  `Matrix.VanLoanGSVD.IsGSVD.gamma_mul_minSingularValue_tailColsY_le_spectralNorm_sub`,
  `Matrix.VanLoanGSVD.IsGSVD.spectralNorm_sub_le_gamma_mul_spectralNorm_tailColsY`,
  `Matrix.VanLoanGSVD.IsGSVD.spectralNorm_sub_le_gamma_mul_spectralNorm_Y`: truncated GSVD
  extraction and spectral error bounds.
* `Matrix.exists_vanLoanGSVD_fin_two`, `Matrix.exists_fullVanLoanGSVD_fin_two`,
  `Matrix.exists_fullVanLoanGSVD_fin_one_two`,
  `Matrix.not_exists_vanLoanGSVD_zero_fin_one`: `Fin 2` and `m < n` non-vacuity and `Fin 1`
  sharpness.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Singular-Value Product Inequalities and `minSingularValue` Bridges -/

section SingularValueProduct

private lemma mul_toEuclideanLin_eq_aux {l m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (A : Matrix l m ℝ) (B : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; exact (congrFun (Matrix.mulVec_mulVec x.ofLp A B) i).symm

private lemma isUnit_transpose_of {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit Mᵀ := by
  simpa only [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] using hM

private lemma isUnit_mul_rank_right {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) {P : Matrix n n ℝ} (hP : IsUnit P) : (M * P).rank = M.rank := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  refine le_antisymm (Matrix.rank_mul_le_left M P) ?_
  calc M.rank = ((M * P) * P⁻¹).rank := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hdet, Matrix.mul_one]
    _ ≤ (M * P).rank := Matrix.rank_mul_le_left (M * P) P⁻¹

private lemma isUnit_diagonal_fin_iff {n : ℕ} (w : Fin n → ℝ) :
    IsUnit (Matrix.diagonal w) ↔ ∀ i, w i ≠ 0 := by
  rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]; simp only [isUnit_iff_ne_zero]

private lemma inv_diagonal_of_ne_zero {n : ℕ} {w : Fin n → ℝ} (hw : ∀ i, w i ≠ 0) :
    (Matrix.diagonal w)⁻¹ = Matrix.diagonal fun i ↦ (w i)⁻¹ :=
  Matrix.inv_eq_right_inv <| by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one; exact mul_inv_cancel₀ (hw _)

private lemma spectralNorm_pos_of_isUnit {n : ℕ} (hn : 0 < n) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) : 0 < spectralNorm M := by
  refine lt_of_le_of_ne (spectralNorm_nonneg M) fun h ↦ ?_
  have h0 : M = 0 := (spectralNorm_eq_zero_iff M).mp h.symm
  have h1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)
  rw [h0, Matrix.zero_mul] at h1
  have h00 := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
  simp at h00

private lemma isOrthonormalCols_submatrix_cols {m n k : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) {f : Fin k → Fin n} (hf : Function.Injective f) :
    (Q.submatrix id f).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext a b
  have hab := congrFun (congrFun (Matrix.isOrthonormalCols_iff.mp hQ) (f a)) (f b)
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, hf.eq_iff] using hab

/-- Bridge equating `Matrix.minSingularValue A` with `A.singularValue (Fintype.card n - 1)`. -/
theorem minSingularValue_eq_singularValue {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : A.minSingularValue = A.singularValue (Fintype.card n - 1) := by
  rw [minSingularValue_def, singularValue_def]

/-- When row and column counts agree, transposing preserves `Matrix.minSingularValue`. -/
theorem minSingularValue_transpose_eq_of_card_eq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) (hmn : Fintype.card m = Fintype.card n) :
    Aᵀ.minSingularValue = A.minSingularValue := by
  rw [minSingularValue_eq_singularValue, minSingularValue_eq_singularValue,
    singularValue_transpose, hmn]

/-- For an invertible square matrix `A` (`[NeZero n]`),
`A.minSingularValue = (spectralNorm A⁻¹)⁻¹`. -/
theorem minSingularValue_eq_inv_spectralNorm_inv {n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    A.minSingularValue = (spectralNorm A⁻¹)⁻¹ := by
  open scoped Matrix.Norms.L2Operator in
  rw [minSingularValue_def, Fintype.card_fin, spectralNorm_eq_l2OpNorm,
    l2_opNorm_inv_eq_inv_singularValues_pred hA, inv_inv]

/-- The `i`-th singular value of a nonnegative antitone diagonal matrix `Matrix.diagonal d` is
`d i`. -/
theorem singularValue_diagonal_of_antitone {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d) (i : Fin n) : (Matrix.diagonal d).singularValue i = d i := by
  rw [singularValue_def, toEuclideanLin_eq_toLin_orthonormal]
  simpa only [Equiv.refl_apply, Real.norm_of_nonneg (hd _)] using
    Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ) d
      (Equiv.refl (Fin n))
      (by simpa only [Equiv.refl_apply, Real.norm_of_nonneg (hd _)] using hanti) i

/-- For `[NeZero n]`, the minimum singular value of a nonnegative antitone diagonal matrix
`Matrix.diagonal d` is its last diagonal entry `d ⟨n - 1, _⟩`. -/
theorem minSingularValue_diagonal_of_antitone {n : ℕ} [NeZero n] {d : Fin n → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hanti : Antitone d) :
    (Matrix.diagonal d).minSingularValue =
      d ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
  rw [minSingularValue_eq_singularValue, Fintype.card_fin]
  exact singularValue_diagonal_of_antitone hd hanti ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩

/-- For `[NeZero n]`, the spectral norm of a nonnegative antitone diagonal matrix
`Matrix.diagonal d` is its leading diagonal entry `d 0`. -/
theorem spectralNorm_diagonal_of_antitone {n : ℕ} [NeZero n] {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (hanti : Antitone d) : spectralNorm (Matrix.diagonal d) = d 0 := by
  rw [← singularValue_zero_eq_spectralNorm]; exact singularValue_diagonal_of_antitone hd hanti 0

/-- Left spectral-norm domination for singular values:
`(A * B).singularValue k ≤ spectralNorm A * B.singularValue k`. -/
theorem singularValue_mul_le_spectralNorm_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (k : ℕ) :
    (A * B).singularValue k ≤ spectralNorm A * B.singularValue k := by
  rw [singularValue_def, singularValue_def,
    show (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin from
      LinearMap.ext (mul_toEuclideanLin_eq_aux A B)]
  exact LinearMap.singularValues_comp_le A.toEuclideanLin B.toEuclideanLin
    (norm_toEuclideanLin_le_spectralNorm A) k

/-- Right spectral-norm domination for singular values:
`(A * B).singularValue k ≤ A.singularValue k * spectralNorm B`. -/
theorem singularValue_mul_le_mul_spectralNorm {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (k : ℕ) :
    (A * B).singularValue k ≤ A.singularValue k * spectralNorm B := by
  classical
  rw [← singularValue_transpose (A * B), transpose_mul, mul_comm (A.singularValue k)]
  simpa only [spectralNorm_transpose, singularValue_transpose] using
    singularValue_mul_le_spectralNorm_mul Bᵀ Aᵀ k

/-- Unconditional left minimum-singular-value product lower bound:
`A.minSingularValue * B.singularValue k ≤ (A * B).singularValue k`. -/
theorem minSingularValue_mul_le_singularValue_mul {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) (k : ℕ) :
    A.minSingularValue * B.singularValue k ≤ (A * B).singularValue k := by
  rcases eq_or_lt_of_le (minSingularValue_nonneg A) with h0 | hpos
  · rw [← h0, zero_mul]; exact singularValue_nonneg (A * B) k
  · have hbound : ∀ x : EuclideanSpace ℝ p,
        ‖B.toEuclideanLin x‖ ≤ A.minSingularValue⁻¹ * ‖(A * B).toEuclideanLin x‖ := fun x ↦ by
      have hmin := minSingularValue_mul_norm_le A (B.toEuclideanLin x)
      rw [← mul_toEuclideanLin_eq_aux A B x] at hmin
      exact (le_inv_mul_iff₀ hpos).mpr hmin
    have hsv := LinearMap.singularValues_le_mul_of_norm_apply_le hbound k
    rw [← singularValue_def, ← singularValue_def] at hsv
    exact (le_inv_mul_iff₀ hpos).mp hsv

/-- Unconditional right transpose minimum-singular-value product lower bound:
`A.singularValue k * Bᵀ.minSingularValue ≤ (A * B).singularValue k`. -/
theorem mul_transpose_minSingularValue_le_singularValue_mul {m n p : Type*} [Fintype m]
    [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (k : ℕ) :
    A.singularValue k * Bᵀ.minSingularValue ≤ (A * B).singularValue k := by
  classical
  rw [← singularValue_transpose (A * B), transpose_mul, mul_comm (A.singularValue k)]
  simpa only [singularValue_transpose] using minSingularValue_mul_le_singularValue_mul Bᵀ Aᵀ k

/-- Right minimum-singular-value product lower bound when `Fintype.card n = Fintype.card p`:
`A.singularValue k * B.minSingularValue ≤ (A * B).singularValue k`. -/
theorem mul_minSingularValue_le_singularValue_mul {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ)
    (hnp : Fintype.card n = Fintype.card p) (k : ℕ) :
    A.singularValue k * B.minSingularValue ≤ (A * B).singularValue k := by
  rw [← minSingularValue_transpose_eq_of_card_eq B hnp]
  exact mul_transpose_minSingularValue_le_singularValue_mul A B k

/-- Unconditional left minimum-singular-value spectral-norm lower bound:
`A.minSingularValue * spectralNorm B ≤ spectralNorm (A * B)`. -/
theorem minSingularValue_mul_spectralNorm_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    A.minSingularValue * spectralNorm B ≤ spectralNorm (A * B) := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm]
  exact minSingularValue_mul_le_singularValue_mul A B 0

/-- Unconditional right transpose minimum-singular-value spectral-norm lower bound:
`spectralNorm A * Bᵀ.minSingularValue ≤ spectralNorm (A * B)`. -/
theorem spectralNorm_mul_transpose_minSingularValue_le {m n p : Type*} [Fintype m] [Fintype n]
    [Fintype p] [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ) :
    spectralNorm A * Bᵀ.minSingularValue ≤ spectralNorm (A * B) := by
  rw [← singularValue_zero_eq_spectralNorm, ← singularValue_zero_eq_spectralNorm]
  exact mul_transpose_minSingularValue_le_singularValue_mul A B 0

/-- Right minimum-singular-value spectral-norm lower bound when `Fintype.card n = Fintype.card p`:
`spectralNorm A * B.minSingularValue ≤ spectralNorm (A * B)`. -/
theorem spectralNorm_mul_minSingularValue_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n ℝ) (B : Matrix n p ℝ)
    (hnp : Fintype.card n = Fintype.card p) :
    spectralNorm A * B.minSingularValue ≤ spectralNorm (A * B) := by
  rw [← minSingularValue_transpose_eq_of_card_eq B hnp]
  exact spectralNorm_mul_transpose_minSingularValue_le A B

end SingularValueProduct

/-! ### 2. Reduced and Full Van Loan GSVD Structures and Reduction -/

section VanLoanStructures

/-- A reduced Van Loan generalized singular value factorization of an `(m × n, d × n)` real
matrix pair, storing left orthonormal-column factors `U`, `V`, invertible mixing matrix `X`, and
generalized singular-value pairs `(γ, σ)`. -/
@[ext]
structure VanLoanGSVD (m d n : ℕ) where
  /-- Left orthonormal-column factor for the first matrix, of size `m × n`. -/
  U : Matrix (Fin m) (Fin n) ℝ
  /-- Left orthonormal-column factor for the second matrix, of size `d × n`. -/
  V : Matrix (Fin d) (Fin n) ℝ
  /-- Common invertible mixing matrix `X`, of size `n × n`. -/
  X : Matrix (Fin n) (Fin n) ℝ
  /-- Nonincreasing numerator generalized singular values in `[0, 1]`. -/
  γ : Fin n → ℝ
  /-- Nondecreasing denominator generalized singular values in `[0, 1]`. -/
  σ : Fin n → ℝ

/-- Dual mixing factor `Y = (X⁻¹)ᵀ` associated with a reduced Van Loan GSVD. -/
noncomputable def VanLoanGSVD.Y {m d n : ℕ} (D : VanLoanGSVD m d n) : Matrix (Fin n) (Fin n) ℝ :=
  (D.X⁻¹)ᵀ

/-- Definitional expansion of `VanLoanGSVD.Y`. -/
theorem VanLoanGSVD.Y_def {m d n : ℕ} (D : VanLoanGSVD m d n) : D.Y = (D.X⁻¹)ᵀ := rfl

@[simp, grind =] theorem VanLoanGSVD.Y_apply {m d n : ℕ} (D : VanLoanGSVD m d n) (i j : Fin n) :
    D.Y i j = D.X⁻¹ j i := rfl

@[simp, grind =] theorem VanLoanGSVD.transpose_Y {m d n : ℕ} (D : VanLoanGSVD m d n) :
    D.Yᵀ = D.X⁻¹ := by rw [VanLoanGSVD.Y_def, Matrix.transpose_transpose]

/-- Diagonal factor `diag(γ)` of a reduced Van Loan GSVD. -/
def VanLoanGSVD.gammaMat {m d n : ℕ} (D : VanLoanGSVD m d n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal D.γ

/-- Definitional expansion of `VanLoanGSVD.gammaMat`. -/
theorem VanLoanGSVD.gammaMat_def {m d n : ℕ} (D : VanLoanGSVD m d n) :
    D.gammaMat = Matrix.diagonal D.γ := rfl

@[simp, grind =] theorem VanLoanGSVD.gammaMat_apply {m d n : ℕ} (D : VanLoanGSVD m d n)
    (i j : Fin n) : D.gammaMat i j = if i = j then D.γ i else 0 := Matrix.diagonal_apply D.γ i j

@[simp, grind =] theorem VanLoanGSVD.transpose_gammaMat {m d n : ℕ} (D : VanLoanGSVD m d n) :
    D.gammaMatᵀ = D.gammaMat := Matrix.diagonal_transpose D.γ

/-- Diagonal factor `diag(σ)` of a reduced Van Loan GSVD. -/
def VanLoanGSVD.sigmaMat {m d n : ℕ} (D : VanLoanGSVD m d n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal D.σ

/-- Definitional expansion of `VanLoanGSVD.sigmaMat`. -/
theorem VanLoanGSVD.sigmaMat_def {m d n : ℕ} (D : VanLoanGSVD m d n) :
    D.sigmaMat = Matrix.diagonal D.σ := rfl

@[simp, grind =] theorem VanLoanGSVD.sigmaMat_apply {m d n : ℕ} (D : VanLoanGSVD m d n)
    (i j : Fin n) : D.sigmaMat i j = if i = j then D.σ i else 0 := Matrix.diagonal_apply D.σ i j

@[simp, grind =] theorem VanLoanGSVD.transpose_sigmaMat {m d n : ℕ} (D : VanLoanGSVD m d n) :
    D.sigmaMatᵀ = D.sigmaMat := Matrix.diagonal_transpose D.σ

/-- Predicate asserting that `D : VanLoanGSVD m d n` is a reduced Van Loan GSVD of `(A, B)`. -/
def VanLoanGSVD.IsGSVD {m d n : ℕ} (D : VanLoanGSVD m d n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  D.U.IsOrthonormalCols ∧ D.V.IsOrthonormalCols ∧ IsUnit D.X ∧
    (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧ (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
    (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧ Antitone D.γ ∧ Monotone D.σ ∧
    A = D.U * D.gammaMat * D.Yᵀ ∧ B = D.V * D.sigmaMat * D.Yᵀ

/-- Definitional expansion of `VanLoanGSVD.IsGSVD`. -/
theorem VanLoanGSVD.isGSVD_def {m d n : ℕ} (D : VanLoanGSVD m d n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    D.IsGSVD A B ↔ D.U.IsOrthonormalCols ∧ D.V.IsOrthonormalCols ∧ IsUnit D.X ∧
      (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧ (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
      (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧ Antitone D.γ ∧ Monotone D.σ ∧
      A = D.U * D.gammaMat * D.Yᵀ ∧ B = D.V * D.sigmaMat * D.Yᵀ := Iff.rfl

/-- Characterization of `VanLoanGSVD.IsGSVD` via orthonormal-column Gram equations. -/
@[grind =]
theorem VanLoanGSVD.isGSVD_iff {m d n : ℕ} (D : VanLoanGSVD m d n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    D.IsGSVD A B ↔ D.Uᵀ * D.U = 1 ∧ D.Vᵀ * D.V = 1 ∧ IsUnit D.X ∧
      (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧ (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
      (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧ Antitone D.γ ∧ Monotone D.σ ∧
      A = D.U * D.gammaMat * D.Yᵀ ∧ B = D.V * D.sigmaMat * D.Yᵀ := by
  simp only [VanLoanGSVD.isGSVD_def, Matrix.isOrthonormalCols_iff]

/-- In a valid Van Loan GSVD, the dual mixing matrix `D.Y = (D.X⁻¹)ᵀ` is invertible. -/
theorem VanLoanGSVD.IsGSVD.isUnit_Y {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    IsUnit D.Y :=
  VanLoanGSVD.Y_def D ▸ isUnit_transpose_of (Matrix.isUnit_nonsing_inv_iff.mpr h.2.2.1)

/-- Dual biorthogonality identity `D.Yᵀ * D.X = 1`. -/
theorem VanLoanGSVD.IsGSVD.transpose_Y_mul_X {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    D.Yᵀ * D.X = 1 := by
  rw [VanLoanGSVD.transpose_Y]
  exact Matrix.nonsing_inv_mul D.X ((Matrix.isUnit_iff_isUnit_det D.X).mp h.2.2.1)

/-- Dual biorthogonality identity `D.Xᵀ * D.Y = 1`. -/
theorem VanLoanGSVD.IsGSVD.transpose_X_mul_Y {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    D.Xᵀ * D.Y = 1 := by
  rw [VanLoanGSVD.Y_def, ← Matrix.transpose_mul,
    Matrix.nonsing_inv_mul D.X ((Matrix.isUnit_iff_isUnit_det D.X).mp h.2.2.1),
    Matrix.transpose_one]

/-- Dual biorthogonality identity `D.X * D.Yᵀ = 1`. -/
theorem VanLoanGSVD.IsGSVD.mul_transpose_Y {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    D.X * D.Yᵀ = 1 := by
  rw [VanLoanGSVD.transpose_Y]
  exact Matrix.mul_nonsing_inv D.X ((Matrix.isUnit_iff_isUnit_det D.X).mp h.2.2.1)

/-- Cleared-denominator monotonicity of generalized singular-value ratios:
`D.γ j * D.σ i ≤ D.γ i * D.σ j` whenever `i ≤ j`. -/
theorem VanLoanGSVD.IsGSVD.gamma_mul_sigma_antitone {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    ⦃i j : Fin n⦄ (hij : i ≤ j) : D.γ j * D.σ i ≤ D.γ i * D.σ j :=
  mul_le_mul (h.2.2.2.2.2.2.1 hij) (h.2.2.2.2.2.2.2.1 hij)
    (h.2.2.2.2.1 i).1 (h.2.2.2.1 i).1

/-- Diagonalization of `A` by `D.U` and `D.X`: `D.Uᵀ * A * D.X = D.gammaMat`. -/
theorem VanLoanGSVD.IsGSVD.transpose_U_mul_mul_X {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    D.Uᵀ * A * D.X = D.gammaMat := by
  rw [h.2.2.2.2.2.2.2.2.1]
  calc D.Uᵀ * (D.U * D.gammaMat * D.Yᵀ) * D.X
      = (D.Uᵀ * D.U) * D.gammaMat * (D.Yᵀ * D.X) := by simp only [Matrix.mul_assoc]
    _ = D.gammaMat := by
        rw [Matrix.isOrthonormalCols_iff.mp h.1, h.transpose_Y_mul_X,
          Matrix.one_mul, Matrix.mul_one]

/-- Diagonalization of `B` by `D.V` and `D.X`: `D.Vᵀ * B * D.X = D.sigmaMat`. -/
theorem VanLoanGSVD.IsGSVD.transpose_V_mul_mul_X {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    D.Vᵀ * B * D.X = D.sigmaMat := by
  rw [h.2.2.2.2.2.2.2.2.2]
  calc D.Vᵀ * (D.V * D.sigmaMat * D.Yᵀ) * D.X
      = (D.Vᵀ * D.V) * D.sigmaMat * (D.Yᵀ * D.X) := by simp only [Matrix.mul_assoc]
    _ = D.sigmaMat := by
        rw [Matrix.isOrthonormalCols_iff.mp h.2.1, h.transpose_Y_mul_X,
          Matrix.one_mul, Matrix.mul_one]

/-- A full Van Loan generalized singular value factorization of an `(m × n, d × n)` real matrix
pair, storing square orthogonal candidates `U`, `V`, invertible mixing matrix `X`, and generalized
singular-value pairs `(γ, σ)`. -/
@[ext]
structure FullVanLoanGSVD (m d n : ℕ) where
  /-- Left square orthogonal factor for the first matrix, of size `m × m`. -/
  U : Matrix (Fin m) (Fin m) ℝ
  /-- Left square orthogonal factor for the second matrix, of size `d × d`. -/
  V : Matrix (Fin d) (Fin d) ℝ
  /-- Common invertible mixing matrix `X`, of size `n × n`. -/
  X : Matrix (Fin n) (Fin n) ℝ
  /-- Nonincreasing numerator generalized singular values in `[0, 1]`. -/
  γ : Fin n → ℝ
  /-- Nondecreasing denominator generalized singular values in `[0, 1]`. -/
  σ : Fin n → ℝ

/-- Dual mixing factor `Y = (X⁻¹)ᵀ` associated with a full Van Loan GSVD. -/
noncomputable def FullVanLoanGSVD.Y {m d n : ℕ} (D : FullVanLoanGSVD m d n) :
    Matrix (Fin n) (Fin n) ℝ := (D.X⁻¹)ᵀ

/-- Definitional expansion of `FullVanLoanGSVD.Y`. -/
theorem FullVanLoanGSVD.Y_def {m d n : ℕ} (D : FullVanLoanGSVD m d n) : D.Y = (D.X⁻¹)ᵀ := rfl

@[simp, grind =] theorem FullVanLoanGSVD.Y_apply {m d n : ℕ} (D : FullVanLoanGSVD m d n)
    (i j : Fin n) : D.Y i j = D.X⁻¹ j i := rfl

@[simp, grind =] theorem FullVanLoanGSVD.transpose_Y {m d n : ℕ} (D : FullVanLoanGSVD m d n) :
    D.Yᵀ = D.X⁻¹ := by rw [FullVanLoanGSVD.Y_def, Matrix.transpose_transpose]

/-- Rectangular `m × n` diagonal matrix carrying `D.γ` on the main diagonal. -/
def FullVanLoanGSVD.gammaRect {m d n : ℕ} (D : FullVanLoanGSVD m d n) :
    Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then D.γ j else 0

/-- Definitional expansion of `FullVanLoanGSVD.gammaRect`. -/
theorem FullVanLoanGSVD.gammaRect_def {m d n : ℕ} (D : FullVanLoanGSVD m d n) :
    D.gammaRect = Matrix.of fun i j ↦ if i.1 = j.1 then D.γ j else 0 := rfl

@[simp, grind =] theorem FullVanLoanGSVD.gammaRect_apply {m d n : ℕ} (D : FullVanLoanGSVD m d n)
    (i : Fin m) (j : Fin n) : D.gammaRect i j = if i.1 = j.1 then D.γ j else 0 := rfl

/-- Rectangular `d × n` diagonal matrix carrying `D.σ` on the main diagonal. -/
def FullVanLoanGSVD.sigmaRect {m d n : ℕ} (D : FullVanLoanGSVD m d n) :
    Matrix (Fin d) (Fin n) ℝ := Matrix.of fun i j ↦ if i.1 = j.1 then D.σ j else 0

/-- Definitional expansion of `FullVanLoanGSVD.sigmaRect`. -/
theorem FullVanLoanGSVD.sigmaRect_def {m d n : ℕ} (D : FullVanLoanGSVD m d n) :
    D.sigmaRect = Matrix.of fun i j ↦ if i.1 = j.1 then D.σ j else 0 := rfl

@[simp, grind =] theorem FullVanLoanGSVD.sigmaRect_apply {m d n : ℕ} (D : FullVanLoanGSVD m d n)
    (i : Fin d) (j : Fin n) : D.sigmaRect i j = if i.1 = j.1 then D.σ j else 0 := rfl

/-- Predicate asserting that `D : FullVanLoanGSVD m d n` is a full Van Loan GSVD of `(A, B)`. -/
def FullVanLoanGSVD.IsFullGSVD {m d n : ℕ} (D : FullVanLoanGSVD m d n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) : Prop :=
  D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧
    IsUnit D.X ∧ (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧ (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
    (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧ Antitone D.γ ∧ Monotone D.σ ∧
    (∀ j : Fin n, m ≤ j.1 → D.γ j = 0) ∧ (∀ j : Fin n, d ≤ j.1 → D.σ j = 0) ∧
    A = D.U * D.gammaRect * D.Yᵀ ∧ B = D.V * D.sigmaRect * D.Yᵀ

/-- Definitional expansion of `FullVanLoanGSVD.IsFullGSVD`. -/
theorem FullVanLoanGSVD.isFullGSVD_def {m d n : ℕ} (D : FullVanLoanGSVD m d n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    D.IsFullGSVD A B ↔ D.U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      D.V ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ IsUnit D.X ∧
      (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧ (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
      (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧ Antitone D.γ ∧ Monotone D.σ ∧
      (∀ j : Fin n, m ≤ j.1 → D.γ j = 0) ∧ (∀ j : Fin n, d ≤ j.1 → D.σ j = 0) ∧
      A = D.U * D.gammaRect * D.Yᵀ ∧ B = D.V * D.sigmaRect * D.Yᵀ := Iff.rfl

/-- Characterization of `FullVanLoanGSVD.IsFullGSVD` via orthogonal Gram equations. -/
@[grind =]
theorem FullVanLoanGSVD.isFullGSVD_iff {m d n : ℕ} (D : FullVanLoanGSVD m d n)
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin d) (Fin n) ℝ) :
    D.IsFullGSVD A B ↔ D.Uᵀ * D.U = 1 ∧ D.Vᵀ * D.V = 1 ∧ IsUnit D.X ∧
      (∀ i, 0 ≤ D.γ i ∧ D.γ i ≤ 1) ∧ (∀ i, 0 ≤ D.σ i ∧ D.σ i ≤ 1) ∧
      (∀ i, D.γ i ^ 2 + D.σ i ^ 2 = 1) ∧ Antitone D.γ ∧ Monotone D.σ ∧
      (∀ j : Fin n, m ≤ j.1 → D.γ j = 0) ∧ (∀ j : Fin n, d ≤ j.1 → D.σ j = 0) ∧
      A = D.U * D.gammaRect * D.Yᵀ ∧ B = D.V * D.sigmaRect * D.Yᵀ := by
  simp only [FullVanLoanGSVD.isFullGSVD_def, Matrix.mem_orthogonalGroup_iff']

private lemma transpose_rect_diag_mul_self {p n : ℕ} (w : Fin n → ℝ)
    (hw : ∀ j : Fin n, p ≤ j.1 → w j = 0) :
    (Matrix.of fun (i : Fin p) (j : Fin n) ↦ if i.1 = j.1 then w j else 0)ᵀ *
        Matrix.of (fun (i : Fin p) (j : Fin n) ↦ if i.1 = j.1 then w j else 0) =
      Matrix.diagonal fun j ↦ w j ^ 2 := by
  ext a b; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
    by_cases hap : a.1 < p
    · rw [Finset.sum_eq_single ⟨a.1, hap⟩]
      · simp [sq]
      · intro i _ hi; simp [show i.1 ≠ a.1 from fun h ↦ hi (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [hw a (Nat.le_of_not_lt hap), zero_pow two_ne_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show i.1 ≠ a.1 by omega]
  · simp only [hab, ↓reduceIte, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hia : i.1 = a.1
      · simp [show i.1 ≠ b.1 from fun h ↦ hab (Fin.ext (hia.symm.trans h))]
      · simp [hia]

private lemma transpose_mul_self_of_orth_rect {p n : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) {R : Matrix (Fin p) (Fin n) ℝ}
    {S Y : Matrix (Fin n) (Fin n) ℝ} (hR : Rᵀ * R = S) :
    (Q * R * Yᵀ)ᵀ * (Q * R * Yᵀ) = Y * S * Yᵀ := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hQ
  calc (Q * R * Yᵀ)ᵀ * (Q * R * Yᵀ)
      = Y * Rᵀ * (Qᵀ * Q) * R * Yᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Y * (Rᵀ * R) * Yᵀ := by rw [hQtQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Y * S * Yᵀ := by rw [hR]

private lemma rank_stackRows_eq_of_gram_diag {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin n) ℝ} {γ σ : Fin n → ℝ}
    (hY : IsUnit Y) (hgs : ∀ i, γ i ^ 2 + σ i ^ 2 = 1)
    (hAA : Aᵀ * A = Y * Matrix.diagonal (fun i ↦ γ i ^ 2) * Yᵀ)
    (hBB : Bᵀ * B = Y * Matrix.diagonal (fun i ↦ σ i ^ 2) * Yᵀ) :
    (stackRows A B).rank = n := by
  have hsum : Matrix.diagonal (fun i ↦ γ i ^ 2) + Matrix.diagonal (fun i ↦ σ i ^ 2) = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.diagonal_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simpa only [↓reduceIte] using hgs i
    · simp [hij]
  have hgram : (stackRows A B)ᵀ * stackRows A B = Y * Yᵀ := by
    rw [transpose_stackRows_mul_stackRows, hAA, hBB]
    calc Y * Matrix.diagonal (fun i ↦ γ i ^ 2) * Yᵀ + Y * Matrix.diagonal (fun i ↦ σ i ^ 2) * Yᵀ
        = Y * (Matrix.diagonal (fun i ↦ γ i ^ 2) + Matrix.diagonal (fun i ↦ σ i ^ 2)) * Yᵀ := by
          simp only [Matrix.mul_add, Matrix.add_mul]
      _ = Y * Yᵀ := by rw [hsum, Matrix.mul_one]
  have hunit_gram : IsUnit ((stackRows A B)ᵀ * stackRows A B) :=
    hgram ▸ hY.mul (isUnit_transpose_of hY)
  have hinj : Function.Injective (stackRows A B).mulVec := fun x y hxy ↦
    (Matrix.mulVec_injective_iff_isUnit.mpr hunit_gram) <| by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa only [Fintype.card_fin] using
    (Matrix.rank_eq_card_iff_mulVec_injective (stackRows A B)).mpr hinj

/-- In a valid full Van Loan GSVD, the dual mixing matrix `D.Y = (D.X⁻¹)ᵀ` is invertible. -/
theorem FullVanLoanGSVD.IsFullGSVD.isUnit_Y {m d n : ℕ} {D : FullVanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsFullGSVD A B) :
    IsUnit D.Y :=
  FullVanLoanGSVD.Y_def D ▸ isUnit_transpose_of (Matrix.isUnit_nonsing_inv_iff.mpr h.2.2.1)

/-- Gram identity `D.gammaRectᵀ * D.gammaRect = Matrix.diagonal (fun i ↦ D.γ i ^ 2)` for a full
Van Loan GSVD. -/
theorem FullVanLoanGSVD.IsFullGSVD.transpose_gammaRect_mul_self {m d n : ℕ}
    {D : FullVanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsFullGSVD A B) :
    D.gammaRectᵀ * D.gammaRect = Matrix.diagonal fun i ↦ D.γ i ^ 2 :=
  transpose_rect_diag_mul_self D.γ h.2.2.2.2.2.2.2.2.1

/-- Gram identity `D.sigmaRectᵀ * D.sigmaRect = Matrix.diagonal (fun i ↦ D.σ i ^ 2)` for a full
Van Loan GSVD. -/
theorem FullVanLoanGSVD.IsFullGSVD.transpose_sigmaRect_mul_self {m d n : ℕ}
    {D : FullVanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsFullGSVD A B) :
    D.sigmaRectᵀ * D.sigmaRect = Matrix.diagonal fun i ↦ D.σ i ^ 2 :=
  transpose_rect_diag_mul_self D.σ h.2.2.2.2.2.2.2.2.2.1

/-- Congruence factorization `Aᵀ * A = D.Y * diag(γ²) * D.Yᵀ` for a full Van Loan GSVD. -/
theorem FullVanLoanGSVD.IsFullGSVD.transpose_mul_self_eq_Y_gamma {m d n : ℕ}
    {D : FullVanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsFullGSVD A B) :
    Aᵀ * A = D.Y * Matrix.diagonal (fun i ↦ D.γ i ^ 2) * D.Yᵀ :=
  h.2.2.2.2.2.2.2.2.2.2.1 ▸ transpose_mul_self_of_orth_rect h.1 h.transpose_gammaRect_mul_self

/-- Congruence factorization `Bᵀ * B = D.Y * diag(σ²) * D.Yᵀ` for a full Van Loan GSVD. -/
theorem FullVanLoanGSVD.IsFullGSVD.transpose_mul_self_eq_Y_sigma {m d n : ℕ}
    {D : FullVanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsFullGSVD A B) :
    Bᵀ * B = D.Y * Matrix.diagonal (fun i ↦ D.σ i ^ 2) * D.Yᵀ :=
  h.2.2.2.2.2.2.2.2.2.2.2 ▸ transpose_mul_self_of_orth_rect h.2.1 h.transpose_sigmaRect_mul_self

/-- Any pair admitting a full Van Loan GSVD `D : FullVanLoanGSVD m d n` necessarily has stacked
rank `(stackRows A B).rank = n`. -/
theorem FullVanLoanGSVD.IsFullGSVD.rank_stackRows_eq {m d n : ℕ} {D : FullVanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsFullGSVD A B) :
    (stackRows A B).rank = n :=
  rank_stackRows_eq_of_gram_diag h.isUnit_Y h.2.2.2.2.2.1 h.transpose_mul_self_eq_Y_gamma
    h.transpose_mul_self_eq_Y_sigma

/-- Extract the leading `n` columns of `D.U` and `D.V` from a `FullVanLoanGSVD m d n` when
`n ≤ m` and `n ≤ d` to form a reduced `VanLoanGSVD m d n`. -/
def FullVanLoanGSVD.toReduced {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) : VanLoanGSVD m d n :=
  ⟨D.U.submatrix id (Fin.castLE hnm), D.V.submatrix id (Fin.castLE hnd), D.X, D.γ, D.σ⟩

/-- Definitional expansion of `FullVanLoanGSVD.toReduced`. -/
theorem FullVanLoanGSVD.toReduced_def {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) : D.toReduced hnm hnd =
      ⟨D.U.submatrix id (Fin.castLE hnm), D.V.submatrix id (Fin.castLE hnd), D.X, D.γ, D.σ⟩ := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_U {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) :
    (D.toReduced hnm hnd).U = D.U.submatrix id (Fin.castLE hnm) := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_V {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) :
    (D.toReduced hnm hnd).V = D.V.submatrix id (Fin.castLE hnd) := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_X {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) : (D.toReduced hnm hnd).X = D.X := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_Y {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) : (D.toReduced hnm hnd).Y = D.Y := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_gamma {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) : (D.toReduced hnm hnd).γ = D.γ := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_sigma {m d n : ℕ} (hnm : n ≤ m) (hnd : n ≤ d)
    (D : FullVanLoanGSVD m d n) : (D.toReduced hnm hnd).σ = D.σ := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_gammaMat {m d n : ℕ} (hnm : n ≤ m)
    (hnd : n ≤ d) (D : FullVanLoanGSVD m d n) :
    (D.toReduced hnm hnd).gammaMat = Matrix.diagonal D.γ := rfl

@[simp, grind =] theorem FullVanLoanGSVD.toReduced_sigmaMat {m d n : ℕ} (hnm : n ≤ m)
    (hnd : n ≤ d) (D : FullVanLoanGSVD m d n) :
    (D.toReduced hnm hnd).sigmaMat = Matrix.diagonal D.σ := rfl

private lemma mul_rect_diag_eq_submatrix_mul_diagonal {p n : ℕ} (hnp : n ≤ p)
    (Q : Matrix (Fin p) (Fin p) ℝ) (w : Fin n → ℝ) :
    Q * Matrix.of (fun (i : Fin p) (j : Fin n) ↦ if i.1 = j.1 then w j else 0) =
      Q.submatrix id (Fin.castLE hnp) * Matrix.diagonal w := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Finset.sum_eq_single (Fin.castLE hnp j)]
  · simp
  · intro l _ hl
    have hne : l.1 ≠ j.1 := fun h ↦ hl (Fin.ext (by simpa using h))
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every full Van Loan GSVD induces a reduced Van Loan GSVD when `n ≤ m` and `n ≤ d`. -/
theorem FullVanLoanGSVD.IsFullGSVD.toReduced {m d n : ℕ} {D : FullVanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsFullGSVD A B) (hnm : n ≤ m) (hnd : n ≤ d) :
    (D.toReduced hnm hnd).IsGSVD A B := by
  rcases h with ⟨hU, hV, hX, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, _, _, hA, hB⟩
  have hU_orth := isOrthonormalCols_submatrix_cols
    (Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU))
    (Fin.castLE_injective hnm)
  have hV_orth := isOrthonormalCols_submatrix_cols
    (Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV))
    (Fin.castLE_injective hnd)
  refine ⟨hU_orth, hV_orth, hX, hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, ?_, ?_⟩
  · rw [hA, FullVanLoanGSVD.toReduced_U, FullVanLoanGSVD.toReduced_gammaMat,
      FullVanLoanGSVD.toReduced_Y, FullVanLoanGSVD.gammaRect_def,
      mul_rect_diag_eq_submatrix_mul_diagonal hnm D.U D.γ]
  · rw [hB, FullVanLoanGSVD.toReduced_V, FullVanLoanGSVD.toReduced_sigmaMat,
      FullVanLoanGSVD.toReduced_Y, FullVanLoanGSVD.sigmaRect_def,
      mul_rect_diag_eq_submatrix_mul_diagonal hnd D.V D.σ]

end VanLoanStructures

/-! ### 3. Unconditional Existence from Paige–Saunders GSVD -/

section Existence

private def cyclicShiftEquiv (d n : ℕ) (hnd : n ≤ d) : Fin d ≃ Fin d where
  toFun i := ⟨(i.1 + (d - n)) % d, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  invFun i := ⟨(i.1 + n) % d, Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  left_inv i := Fin.ext <| by
    dsimp only; rw [Nat.mod_add_mod, show i.1 + (d - n) + n = i.1 + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  right_inv i := Fin.ext <| by
    dsimp only; rw [Nat.mod_add_mod, show i.1 + n + (d - n) = i.1 + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]

private lemma cyclicShiftEquiv_add_eq_iff {d n : ℕ} (hnd : n ≤ d) (i : Fin d) (j : Fin n) :
    (cyclicShiftEquiv d n hnd i).1 + n = j.1 + d ↔ i.1 = j.1 := by
  dsimp only [cyclicShiftEquiv, Equiv.coe_fn_mk]
  by_cases hin : i.1 < n
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma padColsZero_gsvdSigmaB_eq {m n k r s : ℕ} (hk : k = n) (hk_le : k ≤ n)
    (β : Fin s → ℝ) :
    padColsZero hk_le (gsvdSigmaB m k r s β) =
      Matrix.of fun (i : Fin m) (j : Fin n) ↦
        if i.1 = j.1 then
          (if hr : j.1 < r then 1 else if h : j.1 < r + s then β ⟨j.1 - r, by omega⟩ else 0)
        else 0 := by
  ext i j
  have hjk : j.1 < k := hk.symm ▸ j.2
  simp only [padColsZero_apply, hjk, ↓reduceDIte, gsvdSigmaB_apply, Matrix.of_apply]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte, true_and]
    by_cases hjr : j.1 < r
    · simp [hjr]
    · by_cases hjs : j.1 < r + s
      · simp [hjr, hjs, show r ≤ j.1 by omega]
      · simp [hjr, hjs]
  · simp [hij]

private lemma submatrix_padColsZero_gsvdSigmaC_eq {d n k r s : ℕ} (hk : k = n) (hk_le : k ≤ n)
    (hnd : n ≤ d) (γ : Fin s → ℝ) :
    (padColsZero hk_le (gsvdSigmaC d k r s γ)).submatrix (cyclicShiftEquiv d n hnd) id =
      Matrix.of fun (i : Fin d) (j : Fin n) ↦
        if i.1 = j.1 then
          (if hr : j.1 < r then 0 else if h : j.1 < r + s then γ ⟨j.1 - r, by omega⟩ else 1)
        else 0 := by
  ext i j
  have hjk : j.1 < k := hk.symm ▸ j.2
  have hshift : (cyclicShiftEquiv d n hnd i).1 + k = j.1 + d ↔ i.1 = j.1 :=
    hk ▸ cyclicShiftEquiv_add_eq_iff hnd i j
  simp only [Matrix.submatrix_apply, id_eq, padColsZero_apply, hjk, ↓reduceDIte,
    gsvdSigmaC_apply, Matrix.of_apply]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte, hshift.mpr hij, and_true]
    by_cases hjr : j.1 < r
    · simp [hjr, show ¬ r ≤ j.1 by omega, show ¬ r + s ≤ j.1 by omega]
    · by_cases hjs : j.1 < r + s
      · simp [hjr, hjs, show r ≤ j.1 by omega]
      · simp [hjr, hjs, show r + s ≤ j.1 by omega]
  · simp [hij, mt hshift.mp hij]

/-- **Unconditional existence of the full Van Loan GSVD**: if `n ≤ d` and
`(stackRows A B).rank = n`, then `(A, B)` admits a `FullVanLoanGSVD m d n`. -/
theorem exists_fullVanLoanGSVD {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnd : n ≤ d) (hrank : (stackRows A B).rank = n) :
    ∃ D : FullVanLoanGSVD m d n, D.IsFullGSVD A B := by
  obtain ⟨hk_le_n, r, s, β, γs, U, V₀, M, hU_mem, hV₀_mem, hM_unit, _, hrs_m, _, hbg,
    hβ_anti, hγ_mono, hA_eq, hB_eq⟩ := exists_paigeSaundersGSVD_equivM A Bᵀ
  have hk_eq : (stackRows A Bᵀᵀ).rank = n := by simpa only [Matrix.transpose_transpose] using hrank
  let γ : Fin n → ℝ := fun j ↦
    if hr : j.1 < r then 1 else if h : j.1 < r + s then β ⟨j.1 - r, by omega⟩ else 0
  let σ : Fin n → ℝ := fun j ↦
    if hr : j.1 < r then 0 else if h : j.1 < r + s then γs ⟨j.1 - r, by omega⟩ else 1
  let τ := cyclicShiftEquiv d n hnd
  let V : Matrix (Fin d) (Fin d) ℝ := V₀.submatrix id τ
  let D : FullVanLoanGSVD m d n := ⟨U, V, M, γ, σ⟩
  have hV_mem : V ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    have hV₀_gram : V₀ᵀ * V₀ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hV₀_mem
    ext a b
    have hab := congrFun (congrFun hV₀_gram (τ a)) (τ b)
    simpa only [V, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, τ.injective.eq_iff] using hab
  have hγ_b : ∀ i, 0 ≤ γ i ∧ γ i ≤ 1 := fun i ↦ by
    dsimp only [γ]; split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨(hbg _).1.le, (hbg _).2.1.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hσ_b : ∀ i, 0 ≤ σ i ∧ σ i ≤ 1 := fun i ↦ by
    dsimp only [σ]; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨(hbg _).2.2.1.le, (hbg _).2.2.2.1.le⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hgs_sq : ∀ i, γ i ^ 2 + σ i ^ 2 = 1 := fun i ↦ by
    dsimp only [γ, σ]; split_ifs
    · norm_num
    · exact (hbg _).2.2.2.2
    · norm_num
  have hγ_anti : Antitone γ := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
    dsimp only [γ]
    by_cases ha1 : a.1 < r
    · simp only [ha1, ↓reduceDIte]; exact (hγ_b b).2
    · by_cases ha2 : a.1 < r + s
      · have hb1 : ¬ b.1 < r := by omega
        simp only [ha1, ↓reduceDIte, ha2, hb1]
        split_ifs with hb2
        · exact hβ_anti (Fin.mk_le_mk.mpr (by omega))
        · exact (hbg _).1.le
      · have hb1 : ¬ b.1 < r := by omega
        have hb2 : ¬ b.1 < r + s := by omega
        simp [ha1, ha2, hb1, hb2]
  have hσ_mono : Monotone σ := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := Fin.le_def.mp hab
    dsimp only [σ]
    by_cases ha1 : a.1 < r
    · simp only [ha1, ↓reduceDIte]; exact (hσ_b b).1
    · by_cases ha2 : a.1 < r + s
      · have hb1 : ¬ b.1 < r := by omega
        simp only [ha1, ↓reduceDIte, ha2, hb1]
        split_ifs with hb2
        · exact hγ_mono (Fin.mk_le_mk.mpr (by omega))
        · exact (hbg _).2.2.2.1.le
      · have hb1 : ¬ b.1 < r := by omega
        have hb2 : ¬ b.1 < r + s := by omega
        simp [ha1, ha2, hb1, hb2]
  have hγ_zero : ∀ j : Fin n, m ≤ j.1 → γ j = 0 := fun j hj ↦ by
    dsimp only [γ]
    have h1 : ¬ j.1 < r := by omega
    have h2 : ¬ j.1 < r + s := by omega
    simp [h1, h2]
  have hσ_zero : ∀ j : Fin n, d ≤ j.1 → σ j = 0 := fun j hj ↦ by omega
  have hU_mul_t : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).mp hU_mem
  have hV_mul_t : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hV_mem
  have hM_mul_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit)
  have hD_A : A = D.U * D.gammaRect * D.Yᵀ := by
    have hrect : D.gammaRect = padColsZero hk_le_n (gsvdSigmaB m _ r s β) := by
      rw [FullVanLoanGSVD.gammaRect_def, padColsZero_gsvdSigmaB_eq hk_eq hk_le_n β]
    calc A = (U * Uᵀ) * A * (M * M⁻¹) := by
          rw [hU_mul_t, hM_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᵀ * A * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D.U * D.gammaRect * D.Yᵀ := by rw [hA_eq, ← hrect, FullVanLoanGSVD.transpose_Y]
  have hD_B : B = D.V * D.sigmaRect * D.Yᵀ := by
    have hVBM : Vᵀ * B * M = (V₀ᵀ * Bᵀᵀ * M).submatrix τ id := by
      ext i j
      rw [Matrix.transpose_transpose, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [V, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
    have hrect : D.sigmaRect = (padColsZero hk_le_n (gsvdSigmaC d _ r s γs)).submatrix τ id := by
      rw [FullVanLoanGSVD.sigmaRect_def, submatrix_padColsZero_gsvdSigmaC_eq hk_eq hk_le_n hnd γs]
    calc B = (V * Vᵀ) * B * (M * M⁻¹) := by
          rw [hV_mul_t, hM_mul_inv, Matrix.one_mul, Matrix.mul_one]
      _ = V * (Vᵀ * B * M) * M⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D.V * D.sigmaRect * D.Yᵀ := by rw [hVBM, hB_eq, ← hrect, FullVanLoanGSVD.transpose_Y]
  exact ⟨D, hU_mem, hV_mem, hM_unit, hγ_b, hσ_b, hgs_sq, hγ_anti, hσ_mono, hγ_zero, hσ_zero,
    hD_A, hD_B⟩

/-- **Unconditional existence of the reduced Van Loan GSVD**: if `n ≤ m`, `n ≤ d`, and
`(stackRows A B).rank = n`, then `(A, B)` admits a `VanLoanGSVD m d n`. -/
theorem exists_vanLoanGSVD {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnm : n ≤ m) (hnd : n ≤ d)
    (hrank : (stackRows A B).rank = n) : ∃ D : VanLoanGSVD m d n, D.IsGSVD A B := by
  obtain ⟨D, hD⟩ := exists_fullVanLoanGSVD hnd hrank
  exact ⟨D.toReduced hnm hnd, hD.toReduced hnm hnd⟩

/-- Existence of a reduced Van Loan GSVD when `n ≤ m`, `n ≤ d`, and `B` has full column rank
`B.rank = n`. -/
theorem exists_vanLoanGSVD_of_rank_eq {m d n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {B : Matrix (Fin d) (Fin n) ℝ} (hnm : n ≤ m) (hnd : n ≤ d) (hB : B.rank = n) :
    ∃ D : VanLoanGSVD m d n, D.IsGSVD A B := by
  have hB_eq : B = (stackRows A B).submatrix (Fin.natAdd m) id := by
    ext i j; simp [stackRows_apply]
  have hle_stack : B.rank ≤ (stackRows A B).rank := by
    conv_lhs => rw [hB_eq]
    exact Matrix.rank_submatrix_le (stackRows A B) (Fin.natAdd m) id
  exact exists_vanLoanGSVD hnm hnd
    (le_antisymm (rank_stackRows_le_right A B) (by omega))

end Existence

/-! ### 4. Congruence, Rank, Similarity, Pseudoinverse, and Identity Specialization -/

section AlgebraicIdentities

private lemma transpose_mul_self_of_factor {p n : ℕ} {Q : Matrix (Fin p) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (S Y : Matrix (Fin n) (Fin n) ℝ) :
    (Q * S * Yᵀ)ᵀ * (Q * S * Yᵀ) = Y * (Sᵀ * S) * Yᵀ := by
  calc (Q * S * Yᵀ)ᵀ * (Q * S * Yᵀ)
      = Y * Sᵀ * (Qᵀ * Q) * S * Yᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Y * (Sᵀ * S) * Yᵀ := by
        rw [Matrix.isOrthonormalCols_iff.mp hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma rank_of_orthonormal_diag_unit {p n : ℕ} {Q : Matrix (Fin p) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {Y : Matrix (Fin n) (Fin n) ℝ} (hY : IsUnit Y) :
    (Q * Matrix.diagonal w * Yᵀ).rank = n ↔ ∀ i, 0 < w i := by
  rw [Matrix.mul_assoc, hQ.rank_mul_left, isUnit_mul_rank_right _ (isUnit_transpose_of hY)]
  have hiff : (Matrix.diagonal w).rank = n ↔ IsUnit (Matrix.diagonal w) := by
    rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.rank_eq_card_iff_mulVec_injective,
      Fintype.card_fin]
  rw [hiff, isUnit_diagonal_fin_iff]
  exact ⟨fun h i ↦ lt_of_le_of_ne (hw i) (h i).symm, fun h i ↦ (h i).ne'⟩

private lemma diag_sq_mul_inv_helper {n : ℕ} (a b : Fin n → ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (hY : IsUnit Y) (hb : ∀ i, b i ≠ 0) :
    (Y * Matrix.diagonal (fun i ↦ a i ^ 2) * Yᵀ) *
        (Y * Matrix.diagonal (fun i ↦ b i ^ 2) * Yᵀ)⁻¹ =
      Y * Matrix.diagonal (fun i ↦ a i ^ 2 / b i ^ 2) * Y⁻¹ := by
  have hY_det : IsUnit Y.det := (Matrix.isUnit_iff_isUnit_det Y).mp hY
  have hYt_det : IsUnit Yᵀ.det := (Matrix.isUnit_iff_isUnit_det Yᵀ).mp (isUnit_transpose_of hY)
  have hDb_inv : Matrix.diagonal (fun i ↦ b i ^ 2) * Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one; exact mul_inv_cancel₀ (pow_ne_zero 2 (hb _))
  have hinv : (Y * Matrix.diagonal (fun i ↦ b i ^ 2) * Yᵀ)⁻¹ =
      Yᵀ⁻¹ * Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹) * Y⁻¹ := Matrix.inv_eq_right_inv <| by
    calc (Y * Matrix.diagonal (fun i ↦ b i ^ 2) * Yᵀ) *
          (Yᵀ⁻¹ * Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹) * Y⁻¹)
        = Y * Matrix.diagonal (fun i ↦ b i ^ 2) * (Yᵀ * Yᵀ⁻¹) *
            Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹) * Y⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Y * (Matrix.diagonal (fun i ↦ b i ^ 2) * Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹)) *
            Y⁻¹ := by
          rw [Matrix.mul_nonsing_inv Yᵀ hYt_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDb_inv, Matrix.mul_one, Matrix.mul_nonsing_inv Y hY_det]
  rw [hinv]
  calc (Y * Matrix.diagonal (fun i ↦ a i ^ 2) * Yᵀ) *
        (Yᵀ⁻¹ * Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹) * Y⁻¹)
      = Y * Matrix.diagonal (fun i ↦ a i ^ 2) * (Yᵀ * Yᵀ⁻¹) *
          Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹) * Y⁻¹ := by simp only [Matrix.mul_assoc]
    _ = Y * (Matrix.diagonal (fun i ↦ a i ^ 2) * Matrix.diagonal (fun i ↦ (b i ^ 2)⁻¹)) *
          Y⁻¹ := by
        rw [Matrix.mul_nonsing_inv Yᵀ hYt_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Y * Matrix.diagonal (fun i ↦ a i ^ 2 / b i ^ 2) * Y⁻¹ := by
        rw [Matrix.diagonal_mul_diagonal]; simp only [div_eq_mul_inv]

/-- Congruence factorization of the left Gram matrix:
`Aᵀ * A = D.Y * (D.gammaMatᵀ * D.gammaMat) * D.Yᵀ`. -/
theorem VanLoanGSVD.IsGSVD.transpose_mul_self_eq_Y_gamma {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    Aᵀ * A = D.Y * (D.gammaMatᵀ * D.gammaMat) * D.Yᵀ := by
  rw [h.2.2.2.2.2.2.2.2.1]; exact transpose_mul_self_of_factor h.1 D.gammaMat D.Y

/-- Congruence factorization of the right Gram matrix:
`Bᵀ * B = D.Y * (D.sigmaMatᵀ * D.sigmaMat) * D.Yᵀ`. -/
theorem VanLoanGSVD.IsGSVD.transpose_mul_self_eq_Y_sigma {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    Bᵀ * B = D.Y * (D.sigmaMatᵀ * D.sigmaMat) * D.Yᵀ := by
  rw [h.2.2.2.2.2.2.2.2.2]; exact transpose_mul_self_of_factor h.2.1 D.sigmaMat D.Y

private lemma VanLoanGSVD.IsGSVD.transpose_mul_self_eq_Y_diag_sq {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) :
    Aᵀ * A = D.Y * Matrix.diagonal (fun i ↦ D.γ i ^ 2) * D.Yᵀ ∧
      Bᵀ * B = D.Y * Matrix.diagonal (fun i ↦ D.σ i ^ 2) * D.Yᵀ := by
  refine ⟨?_, ?_⟩
  · rw [h.transpose_mul_self_eq_Y_gamma, VanLoanGSVD.transpose_gammaMat,
      VanLoanGSVD.gammaMat_def, Matrix.diagonal_mul_diagonal]
    simp only [sq]
  · rw [h.transpose_mul_self_eq_Y_sigma, VanLoanGSVD.transpose_sigmaMat,
      VanLoanGSVD.sigmaMat_def, Matrix.diagonal_mul_diagonal]
    simp only [sq]

/-- Any pair admitting a Van Loan GSVD `D : VanLoanGSVD m d n` necessarily has stacked rank
`(stackRows A B).rank = n`. -/
theorem VanLoanGSVD.IsGSVD.rank_stackRows_eq {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    (stackRows A B).rank = n :=
  rank_stackRows_eq_of_gram_diag h.isUnit_Y h.2.2.2.2.2.1 h.transpose_mul_self_eq_Y_diag_sq.1
    h.transpose_mul_self_eq_Y_diag_sq.2

/-- The first matrix `A` has full column rank `n` if and only if every `D.γ i` is positive. -/
theorem VanLoanGSVD.IsGSVD.rank_left_eq_iff_forall_gamma_pos {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    A.rank = n ↔ ∀ i, 0 < D.γ i := by
  rw [h.2.2.2.2.2.2.2.2.1, VanLoanGSVD.gammaMat_def]
  exact rank_of_orthonormal_diag_unit h.1 D.γ (fun i ↦ (h.2.2.2.1 i).1) h.isUnit_Y

/-- The second matrix `B` has full column rank `n` if and only if every `D.σ i` is positive. -/
theorem VanLoanGSVD.IsGSVD.rank_right_eq_iff_forall_sigma_pos {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B) :
    B.rank = n ↔ ∀ i, 0 < D.σ i := by
  rw [h.2.2.2.2.2.2.2.2.2, VanLoanGSVD.sigmaMat_def]
  exact rank_of_orthonormal_diag_unit h.2.1 D.σ (fun i ↦ (h.2.2.2.2.1 i).1) h.isUnit_Y

/-- Similarity identity `(Bᵀ * B) * (Aᵀ * A)⁻¹ = D.Y * diag(σ² / γ²) * D.Y⁻¹` when
`A.rank = n`. -/
theorem VanLoanGSVD.IsGSVD.transpose_mul_self_right_mul_inv_left {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hA : A.rank = n) :
    (Bᵀ * B) * (Aᵀ * A)⁻¹ = D.Y * Matrix.diagonal (fun i ↦ D.σ i ^ 2 / D.γ i ^ 2) * D.Y⁻¹ := by
  have hγ_pos : ∀ i, 0 < D.γ i := h.rank_left_eq_iff_forall_gamma_pos.mp hA
  obtain ⟨hAA, hBB⟩ := h.transpose_mul_self_eq_Y_diag_sq
  rw [hAA, hBB]
  exact diag_sq_mul_inv_helper D.σ D.γ D.Y h.isUnit_Y (fun i ↦ (hγ_pos i).ne')

/-- Similarity identity `(Aᵀ * A) * (Bᵀ * B)⁻¹ = D.Y * diag(γ² / σ²) * D.Y⁻¹` when
`B.rank = n`. -/
theorem VanLoanGSVD.IsGSVD.transpose_mul_self_left_mul_inv_right {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) :
    (Aᵀ * A) * (Bᵀ * B)⁻¹ = D.Y * Matrix.diagonal (fun i ↦ D.γ i ^ 2 / D.σ i ^ 2) * D.Y⁻¹ := by
  have hσ_pos : ∀ i, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  obtain ⟨hAA, hBB⟩ := h.transpose_mul_self_eq_Y_diag_sq
  rw [hAA, hBB]
  exact diag_sq_mul_inv_helper D.γ D.σ D.Y h.isUnit_Y (fun i ↦ (hσ_pos i).ne')

/-- Closed-form Moore–Penrose pseudoinverse of `B` when `B.rank = n`:
`B.pinv = (D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * D.Vᵀ`. -/
theorem VanLoanGSVD.IsGSVD.pinv_right_eq {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) :
    B.pinv = (D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * D.Vᵀ := by
  have hσ_pos : ∀ i, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  have hσ_det : IsUnit D.sigmaMat.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, VanLoanGSVD.sigmaMat_def, isUnit_diagonal_fin_iff]
    exact fun i ↦ (hσ_pos i).ne'
  have hYt_det : IsUnit D.Yᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_of h.isUnit_Y)
  have hV_gram : D.Vᵀ * D.V = 1 := Matrix.isOrthonormalCols_iff.mp h.2.1
  let G : Matrix (Fin n) (Fin d) ℝ := (D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * D.Vᵀ
  have hBG : B * G = D.V * D.Vᵀ := by
    rw [h.2.2.2.2.2.2.2.2.2]
    calc (D.V * D.sigmaMat * D.Yᵀ) * ((D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * D.Vᵀ)
        = D.V * D.sigmaMat * (D.Yᵀ * (D.Yᵀ)⁻¹) * D.sigmaMat⁻¹ * D.Vᵀ := by
          simp only [Matrix.mul_assoc]
      _ = D.V * (D.sigmaMat * D.sigmaMat⁻¹) * D.Vᵀ := by
          rw [Matrix.mul_nonsing_inv D.Yᵀ hYt_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D.V * D.Vᵀ := by rw [Matrix.mul_nonsing_inv D.sigmaMat hσ_det, Matrix.mul_one]
  have hGB : G * B = 1 := by
    rw [h.2.2.2.2.2.2.2.2.2]
    calc ((D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * D.Vᵀ) * (D.V * D.sigmaMat * D.Yᵀ)
        = (D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * (D.Vᵀ * D.V) * D.sigmaMat * D.Yᵀ := by
          simp only [Matrix.mul_assoc]
      _ = (D.Yᵀ)⁻¹ * (D.sigmaMat⁻¹ * D.sigmaMat) * D.Yᵀ := by
          rw [hV_gram, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul D.sigmaMat hσ_det, Matrix.mul_one,
            Matrix.nonsing_inv_mul D.Yᵀ hYt_det]
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hBG, h.2.2.2.2.2.2.2.2.2]
    calc (D.V * D.Vᵀ) * (D.V * D.sigmaMat * D.Yᵀ)
        = D.V * (D.Vᵀ * D.V) * D.sigmaMat * D.Yᵀ := by simp only [Matrix.mul_assoc]
      _ = D.V * D.sigmaMat * D.Yᵀ := by rw [hV_gram, Matrix.mul_one]
  · rw [hGB, Matrix.one_mul]
  · exact hBG ▸ Matrix.isHermitian_mul_conjTranspose_self D.V
  · exact hGB ▸ Matrix.isHermitian_one

/-- Product formula `A * B.pinv = D.U * diag(γ / σ) * D.Vᵀ` when `B.rank = n`. -/
theorem VanLoanGSVD.IsGSVD.mul_pinv_right_eq {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) :
    A * B.pinv = D.U * Matrix.diagonal (fun i ↦ D.γ i / D.σ i) * D.Vᵀ := by
  have hσ_pos : ∀ i, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  have hYt_det : IsUnit D.Yᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_transpose_of h.isUnit_Y)
  have hσ_inv : D.sigmaMat⁻¹ = Matrix.diagonal (fun i ↦ (D.σ i)⁻¹) := by
    rw [VanLoanGSVD.sigmaMat_def]; exact inv_diagonal_of_ne_zero fun i ↦ (hσ_pos i).ne'
  rw [h.2.2.2.2.2.2.2.2.1, h.pinv_right_eq hB]
  calc (D.U * D.gammaMat * D.Yᵀ) * ((D.Yᵀ)⁻¹ * D.sigmaMat⁻¹ * D.Vᵀ)
      = D.U * D.gammaMat * (D.Yᵀ * (D.Yᵀ)⁻¹) * D.sigmaMat⁻¹ * D.Vᵀ := by
        simp only [Matrix.mul_assoc]
    _ = D.U * (D.gammaMat * D.sigmaMat⁻¹) * D.Vᵀ := by
        rw [Matrix.mul_nonsing_inv D.Yᵀ hYt_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = D.U * Matrix.diagonal (fun i ↦ D.γ i / D.σ i) * D.Vᵀ := by
        rw [VanLoanGSVD.gammaMat_def, hσ_inv, Matrix.diagonal_mul_diagonal]
        simp only [div_eq_mul_inv]

/-- Compact SVD of `A * B.pinv` induced by a Van Loan GSVD when `B.rank = n`. -/
theorem VanLoanGSVD.IsGSVD.isCompactSVD_mul_pinv_right {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) :
    ({ U := D.U, s := fun i ↦ D.γ i / D.σ i, V := D.V } : CompactSVD m d n).IsCompactSVD
      (A * B.pinv) :=
  ⟨h.1, h.2.1, fun i ↦ div_nonneg (h.2.2.2.1 i).1 (h.2.2.2.2.1 i).1,
    by rw [CompactSVD.eval_def, h.mul_pinv_right_eq hB]⟩

/-- Singular value identification `(A * B.pinv).singularValue i = D.γ i / D.σ i` when
`B.rank = n`. -/
theorem VanLoanGSVD.IsGSVD.singularValue_mul_pinv_right {m d n : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hB : B.rank = n) (i : Fin n) :
    (A * B.pinv).singularValue i = D.γ i / D.σ i := by
  have hσ_pos : ∀ j, 0 < D.σ j := h.rank_right_eq_iff_forall_sigma_pos.mp hB
  have hanti : Antitone (fun j ↦ D.γ j / D.σ j) := fun a b hab ↦
    div_le_div₀ (h.2.2.2.1 a).1 (h.2.2.2.2.2.2.1 hab) (hσ_pos a) (h.2.2.2.2.2.2.2.1 hab)
  rw [h.mul_pinv_right_eq hB, Matrix.mul_assoc, h.1.singularValue_mul_left,
    h.2.1.singularValue_mul_transpose_right]
  exact singularValue_diagonal_of_antitone
    (fun j ↦ div_nonneg (h.2.2.2.1 j).1 (hσ_pos j).le) hanti i

/-- Identity specialization: when `d = n` and `B = 1`, `D.Y = D.V * D.sigmaMat⁻¹`. -/
theorem VanLoanGSVD.IsGSVD.Y_eq_V_mul_sigmaMat_inv {m n : ℕ} {D : VanLoanGSVD m n n}
    {A : Matrix (Fin m) (Fin n) ℝ} (h : D.IsGSVD A (1 : Matrix (Fin n) (Fin n) ℝ)) :
    D.Y = D.V * D.sigmaMat⁻¹ := by
  have hB_rank : (1 : Matrix (Fin n) (Fin n) ℝ).rank = n := by
    simpa only [Fintype.card_fin] using (Matrix.rank_one (R := ℝ) (n := Fin n))
  have hσ_pos : ∀ i, 0 < D.σ i := h.rank_right_eq_iff_forall_sigma_pos.mp hB_rank
  have hσ_det : IsUnit D.sigmaMat.det := by
    rw [← Matrix.isUnit_iff_isUnit_det, VanLoanGSVD.sigmaMat_def, isUnit_diagonal_fin_iff]
    exact fun i ↦ (hσ_pos i).ne'
  have ht : (1 : Matrix (Fin n) (Fin n) ℝ) = D.Y * D.sigmaMat * D.Vᵀ := by
    have ht0 := congrArg Matrix.transpose h.2.2.2.2.2.2.2.2.2
    simpa only [Matrix.transpose_one, Matrix.transpose_mul, Matrix.transpose_transpose,
      VanLoanGSVD.transpose_sigmaMat, Matrix.mul_assoc] using ht0
  calc D.Y = D.Y * (D.sigmaMat * D.sigmaMat⁻¹) := by
        rw [Matrix.mul_nonsing_inv D.sigmaMat hσ_det, Matrix.mul_one]
    _ = (D.Y * D.sigmaMat * (D.Vᵀ * D.V)) * D.sigmaMat⁻¹ := by
        rw [Matrix.isOrthonormalCols_iff.mp h.2.1, Matrix.mul_one, Matrix.mul_assoc]
    _ = ((D.Y * D.sigmaMat * D.Vᵀ) * D.V) * D.sigmaMat⁻¹ := by simp only [Matrix.mul_assoc]
    _ = D.V * D.sigmaMat⁻¹ := by rw [← ht, Matrix.one_mul]

end AlgebraicIdentities

/-! ### 5. Truncated GSVD Extraction and Spectral Error Bounds -/

section TruncatedBounds

/-- Extract the leading `k` columns (`0 .. k - 1`) of a `p × n` matrix when `k ≤ n`. -/
def leadingCols {p n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin k) ℝ := M.submatrix id (Fin.castLE hk)

/-- Definitional expansion of `Matrix.leadingCols`. -/
theorem leadingCols_def {p n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin p) (Fin n) ℝ) :
    leadingCols hk M = M.submatrix id (Fin.castLE hk) := rfl

@[simp, grind =] theorem leadingCols_apply {p n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin p) (Fin n) ℝ)
    (i : Fin p) (j : Fin k) : leadingCols hk M i j = M i (Fin.castLE hk j) := rfl

/-- Extracting the leading `k` columns preserves `Matrix.IsOrthonormalCols`. -/
theorem IsOrthonormalCols.leadingCols {p n k : ℕ} {Q : Matrix (Fin p) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hk : k ≤ n) : (leadingCols hk Q).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_cols hQ (Fin.castLE_injective hk)

/-- Extract the trailing `n - k` columns (`k .. n - 1`) of a `p × n` matrix when `k ≤ n`. -/
def tailCols {p n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin p) (Fin (n - k)) ℝ :=
  M.submatrix id fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩

/-- Definitional expansion of `Matrix.tailCols`. -/
theorem tailCols_def {p n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin p) (Fin n) ℝ) :
    tailCols hk M = M.submatrix id fun j : Fin (n - k) ↦ ⟨k + j.1, by omega⟩ := rfl

@[simp, grind =] theorem tailCols_apply {p n k : ℕ} (hk : k ≤ n) (M : Matrix (Fin p) (Fin n) ℝ)
    (i : Fin p) (j : Fin (n - k)) : tailCols hk M i j = M i ⟨k + j.1, by omega⟩ := rfl

/-- Extracting the trailing `n - k` columns preserves `Matrix.IsOrthonormalCols`. -/
theorem IsOrthonormalCols.tailCols {p n k : ℕ} {Q : Matrix (Fin p) (Fin n) ℝ}
    (hQ : Q.IsOrthonormalCols) (hk : k ≤ n) : (tailCols hk Q).IsOrthonormalCols :=
  isOrthonormalCols_submatrix_cols hQ fun _ _ hab ↦
    Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; omega)

/-- Leading `k × k` diagonal block of `D.gammaMat`. -/
def VanLoanGSVD.gammaPrefix {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i : Fin k ↦ D.γ (Fin.castLE hk i)

/-- Definitional expansion of `VanLoanGSVD.gammaPrefix`. -/
theorem VanLoanGSVD.gammaPrefix_def {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    D.gammaPrefix hk = Matrix.diagonal fun i : Fin k ↦ D.γ (Fin.castLE hk i) := rfl

@[simp, grind =] theorem VanLoanGSVD.gammaPrefix_apply {m d n k : ℕ} (D : VanLoanGSVD m d n)
    (hk : k ≤ n) (i j : Fin k) :
    D.gammaPrefix hk i j = if i = j then D.γ (Fin.castLE hk i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Trailing `(n - k) × (n - k)` diagonal block of `D.gammaMat`. -/
def VanLoanGSVD.gammaTail {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  Matrix.diagonal fun i : Fin (n - k) ↦ D.γ ⟨k + i.1, by omega⟩

/-- Definitional expansion of `VanLoanGSVD.gammaTail`. -/
theorem VanLoanGSVD.gammaTail_def {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    D.gammaTail hk = Matrix.diagonal fun i : Fin (n - k) ↦ D.γ ⟨k + i.1, by omega⟩ := rfl

@[simp, grind =] theorem VanLoanGSVD.gammaTail_apply {m d n k : ℕ} (D : VanLoanGSVD m d n)
    (hk : k ≤ n) (i j : Fin (n - k)) :
    D.gammaTail hk i j = if i = j then D.γ ⟨k + i.1, by omega⟩ else 0 :=
  Matrix.diagonal_apply _ i j

/-- Leading `k × k` diagonal block of `D.sigmaMat`. -/
def VanLoanGSVD.sigmaPrefix {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal fun i : Fin k ↦ D.σ (Fin.castLE hk i)

/-- Definitional expansion of `VanLoanGSVD.sigmaPrefix`. -/
theorem VanLoanGSVD.sigmaPrefix_def {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    D.sigmaPrefix hk = Matrix.diagonal fun i : Fin k ↦ D.σ (Fin.castLE hk i) := rfl

@[simp, grind =] theorem VanLoanGSVD.sigmaPrefix_apply {m d n k : ℕ} (D : VanLoanGSVD m d n)
    (hk : k ≤ n) (i j : Fin k) :
    D.sigmaPrefix hk i j = if i = j then D.σ (Fin.castLE hk i) else 0 :=
  Matrix.diagonal_apply _ i j

/-- Trailing `(n - k) × (n - k)` diagonal block of `D.sigmaMat`. -/
def VanLoanGSVD.sigmaTail {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    Matrix (Fin (n - k)) (Fin (n - k)) ℝ :=
  Matrix.diagonal fun i : Fin (n - k) ↦ D.σ ⟨k + i.1, by omega⟩

/-- Definitional expansion of `VanLoanGSVD.sigmaTail`. -/
theorem VanLoanGSVD.sigmaTail_def {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    D.sigmaTail hk = Matrix.diagonal fun i : Fin (n - k) ↦ D.σ ⟨k + i.1, by omega⟩ := rfl

@[simp, grind =] theorem VanLoanGSVD.sigmaTail_apply {m d n k : ℕ} (D : VanLoanGSVD m d n)
    (hk : k ≤ n) (i j : Fin (n - k)) :
    D.sigmaTail hk i j = if i = j then D.σ ⟨k + i.1, by omega⟩ else 0 :=
  Matrix.diagonal_apply _ i j

/-- Rank-at-most-`k` truncated Van Loan GSVD approximation of `A`:
`leadingCols hk D.U * D.gammaPrefix hk * (leadingCols hk D.Y)ᵀ`. -/
noncomputable def VanLoanGSVD.truncApproxA {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    Matrix (Fin m) (Fin n) ℝ := leadingCols hk D.U * D.gammaPrefix hk * (leadingCols hk D.Y)ᵀ

/-- Definitional expansion of `VanLoanGSVD.truncApproxA`. -/
theorem VanLoanGSVD.truncApproxA_def {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    D.truncApproxA hk = leadingCols hk D.U * D.gammaPrefix hk * (leadingCols hk D.Y)ᵀ := rfl

@[simp, grind =] theorem VanLoanGSVD.truncApproxA_apply {m d n k : ℕ} (D : VanLoanGSVD m d n)
    (hk : k ≤ n) (i : Fin m) (j : Fin n) :
    D.truncApproxA hk i j = ∑ l : Fin k,
      D.U i (Fin.castLE hk l) * D.γ (Fin.castLE hk l) * D.Y j (Fin.castLE hk l) := by
  rw [VanLoanGSVD.truncApproxA_def, VanLoanGSVD.gammaPrefix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, leadingCols_apply, Matrix.transpose_apply, leadingCols_apply]

/-- Rank-at-most-`k` truncated Van Loan GSVD approximation of `B`:
`leadingCols hk D.V * D.sigmaPrefix hk * (leadingCols hk D.Y)ᵀ`. -/
noncomputable def VanLoanGSVD.truncApproxB {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    Matrix (Fin d) (Fin n) ℝ := leadingCols hk D.V * D.sigmaPrefix hk * (leadingCols hk D.Y)ᵀ

/-- Definitional expansion of `VanLoanGSVD.truncApproxB`. -/
theorem VanLoanGSVD.truncApproxB_def {m d n k : ℕ} (D : VanLoanGSVD m d n) (hk : k ≤ n) :
    D.truncApproxB hk = leadingCols hk D.V * D.sigmaPrefix hk * (leadingCols hk D.Y)ᵀ := rfl

@[simp, grind =] theorem VanLoanGSVD.truncApproxB_apply {m d n k : ℕ} (D : VanLoanGSVD m d n)
    (hk : k ≤ n) (i : Fin d) (j : Fin n) :
    D.truncApproxB hk i j = ∑ l : Fin k,
      D.V i (Fin.castLE hk l) * D.σ (Fin.castLE hk l) * D.Y j (Fin.castLE hk l) := by
  rw [VanLoanGSVD.truncApproxB_def, VanLoanGSVD.sigmaPrefix_def, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mul_diagonal, leadingCols_apply, Matrix.transpose_apply, leadingCols_apply]

private lemma matrix_mul_diagonal_mul_transpose_split {p q n k : ℕ} (hk : k ≤ n)
    (P : Matrix (Fin p) (Fin n) ℝ) (w : Fin n → ℝ) (Q : Matrix (Fin q) (Fin n) ℝ) :
    P * Matrix.diagonal w * Qᵀ =
      leadingCols hk P * Matrix.diagonal (fun l : Fin k ↦ w (Fin.castLE hk l)) *
        (leadingCols hk Q)ᵀ +
      tailCols hk P * Matrix.diagonal (fun l : Fin (n - k) ↦ w ⟨k + l.1, by omega⟩) *
        (tailCols hk Q)ᵀ := by
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, leadingCols_apply, tailCols_apply]
  rw [← Equiv.sum_comp e (fun l ↦ P i l * w l * Q j l), Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ ↦ ?_) (Finset.sum_congr rfl fun l _ ↦ ?_)
  · rw [show e (Sum.inl l) = Fin.castLE hk l from Fin.ext rfl]
  · rw [show e (Sum.inr l) = ⟨k + l.1, by omega⟩ from Fin.ext rfl]

/-- Exact residual of the `k`-term truncated Van Loan GSVD approximation of `A`:
`A - D.truncApproxA hk = tailCols hk D.U * D.gammaTail hk * (tailCols hk D.Y)ᵀ`. -/
theorem VanLoanGSVD.IsGSVD.sub_truncApproxA_eq {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hk : k ≤ n) :
    A - D.truncApproxA hk = tailCols hk D.U * D.gammaTail hk * (tailCols hk D.Y)ᵀ := by
  have hsplit := matrix_mul_diagonal_mul_transpose_split hk D.U D.γ D.Y
  change D.U * D.gammaMat * D.Yᵀ =
    leadingCols hk D.U * D.gammaPrefix hk * (leadingCols hk D.Y)ᵀ +
    tailCols hk D.U * D.gammaTail hk * (tailCols hk D.Y)ᵀ at hsplit
  rw [← h.2.2.2.2.2.2.2.2.1, ← VanLoanGSVD.truncApproxA_def] at hsplit
  exact sub_eq_iff_eq_add'.mpr hsplit

/-- Exact residual of the `k`-term truncated Van Loan GSVD approximation of `B`:
`B - D.truncApproxB hk = tailCols hk D.V * D.sigmaTail hk * (tailCols hk D.Y)ᵀ`. -/
theorem VanLoanGSVD.IsGSVD.sub_truncApproxB_eq {m d n k : ℕ} {D : VanLoanGSVD m d n}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ} (h : D.IsGSVD A B)
    (hk : k ≤ n) :
    B - D.truncApproxB hk = tailCols hk D.V * D.sigmaTail hk * (tailCols hk D.Y)ᵀ := by
  have hsplit := matrix_mul_diagonal_mul_transpose_split hk D.V D.σ D.Y
  change D.V * D.sigmaMat * D.Yᵀ =
    leadingCols hk D.V * D.sigmaPrefix hk * (leadingCols hk D.Y)ᵀ +
    tailCols hk D.V * D.sigmaTail hk * (tailCols hk D.Y)ᵀ at hsplit
  rw [← h.2.2.2.2.2.2.2.2.2, ← VanLoanGSVD.truncApproxB_def] at hsplit
  exact sub_eq_iff_eq_add'.mpr hsplit

private lemma VanLoanGSVD.IsGSVD.singularValue_eq_gammaMat_mul_transpose_Y {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) :
    D.gammaMat.singularValue i = D.γ i ∧ A.singularValue i = (D.gammaMat * D.Yᵀ).singularValue i :=
  ⟨by rw [VanLoanGSVD.gammaMat_def]
      exact singularValue_diagonal_of_antitone (fun j ↦ (h.2.2.2.1 j).1) h.2.2.2.2.2.2.1 i,
   by rw [h.2.2.2.2.2.2.2.2.1, Matrix.mul_assoc, h.1.singularValue_mul_left]⟩

private lemma VanLoanGSVD.IsGSVD.spectralNorm_sub_truncApproxA_eq {m d n k : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k < n) :
    spectralNorm (D.gammaTail hk.le) = D.γ ⟨k, hk⟩ ∧
      spectralNorm (A - D.truncApproxA hk.le) =
        spectralNorm (D.gammaTail hk.le * (tailCols hk.le D.Y)ᵀ) := by
  have hne : NeZero (n - k) := ⟨by omega⟩
  have hanti : Antitone (fun i : Fin (n - k) ↦ D.γ ⟨k + i.1, by omega⟩) := fun a b hab ↦
    h.2.2.2.2.2.2.1 (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Fin.le_def.mp hab) k))
  refine ⟨by rw [VanLoanGSVD.gammaTail_def,
      spectralNorm_diagonal_of_antitone (fun i ↦ (h.2.2.2.1 _).1) hanti]; rfl, ?_⟩
  rw [h.sub_truncApproxA_eq hk.le, Matrix.mul_assoc, (h.1.tailCols hk.le).spectralNorm_mul_left]

/-- Lower singular-value comparison: `D.γ i * D.Y.minSingularValue ≤ A.singularValue i`. -/
theorem VanLoanGSVD.IsGSVD.gamma_mul_minSingularValue_Y_le_singularValue {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) : D.γ i * D.Y.minSingularValue ≤ A.singularValue i := by
  obtain ⟨hγ, hA⟩ := h.singularValue_eq_gammaMat_mul_transpose_Y i
  rw [hA, ← hγ]
  simpa only [Matrix.transpose_transpose] using
    mul_transpose_minSingularValue_le_singularValue_mul D.gammaMat D.Yᵀ i

/-- Upper singular-value comparison: `A.singularValue i ≤ D.γ i * spectralNorm D.Y`. -/
theorem VanLoanGSVD.IsGSVD.singularValue_le_gamma_mul_spectralNorm_Y {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) : A.singularValue i ≤ D.γ i * spectralNorm D.Y := by
  obtain ⟨hγ, hA⟩ := h.singularValue_eq_gammaMat_mul_transpose_Y i
  rw [hA, ← hγ, ← spectralNorm_transpose D.Y]
  exact singularValue_mul_le_mul_spectralNorm D.gammaMat D.Yᵀ i

/-- Lower ratio bound on `D.γ i`: `A.singularValue i / spectralNorm D.Y ≤ D.γ i`. -/
theorem VanLoanGSVD.IsGSVD.singularValue_div_spectralNorm_Y_le_gamma {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) : A.singularValue i / spectralNorm D.Y ≤ D.γ i :=
  (div_le_iff₀ (spectralNorm_pos_of_isUnit (lt_of_le_of_lt (Nat.zero_le _) i.2) h.isUnit_Y)).mpr
    (h.singularValue_le_gamma_mul_spectralNorm_Y i)

/-- Upper ratio bound on `D.γ i`: `D.γ i ≤ A.singularValue i * spectralNorm D.Y⁻¹`. -/
theorem VanLoanGSVD.IsGSVD.gamma_le_singularValue_mul_spectralNorm_Y_inv {m d n : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (i : Fin n) : D.γ i ≤ A.singularValue i * spectralNorm D.Y⁻¹ := by
  have hne : NeZero n := ⟨Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
  have hpos := spectralNorm_pos_of_isUnit (lt_of_le_of_lt (Nat.zero_le _) i.2)
    (Matrix.isUnit_nonsing_inv_iff.mpr h.isUnit_Y)
  have hlow := h.gamma_mul_minSingularValue_Y_le_singularValue i
  rw [minSingularValue_eq_inv_spectralNorm_inv h.isUnit_Y] at hlow
  exact (inv_mul_le_iff₀' hpos).mp (by simpa only [mul_comm] using hlow)

/-- Truncated GSVD spectral error lower bound:
`D.γ ⟨k, hk⟩ * (tailCols hk.le D.Y).minSingularValue ≤ spectralNorm (A - D.truncApproxA hk.le)`. -/
theorem VanLoanGSVD.IsGSVD.gamma_mul_minSingularValue_tailColsY_le_spectralNorm_sub {m d n k : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k < n) :
    D.γ ⟨k, hk⟩ * (tailCols hk.le D.Y).minSingularValue ≤
      spectralNorm (A - D.truncApproxA hk.le) := by
  obtain ⟨htail_norm, hsub⟩ := h.spectralNorm_sub_truncApproxA_eq hk
  rw [hsub, ← htail_norm]
  simpa only [Matrix.transpose_transpose] using
    spectralNorm_mul_transpose_minSingularValue_le (D.gammaTail hk.le) (tailCols hk.le D.Y)ᵀ

/-- Truncated GSVD spectral error upper bound in terms of `tailCols hk.le D.Y`:
`spectralNorm (A - D.truncApproxA hk.le) ≤ D.γ ⟨k, hk⟩ * spectralNorm (tailCols hk.le D.Y)`. -/
theorem VanLoanGSVD.IsGSVD.spectralNorm_sub_le_gamma_mul_spectralNorm_tailColsY {m d n k : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k < n) :
    spectralNorm (A - D.truncApproxA hk.le) ≤
      D.γ ⟨k, hk⟩ * spectralNorm (tailCols hk.le D.Y) := by
  obtain ⟨htail_norm, hsub⟩ := h.spectralNorm_sub_truncApproxA_eq hk
  rw [hsub, ← htail_norm, ← spectralNorm_transpose (tailCols hk.le D.Y)]
  exact spectralNorm_mul_le (D.gammaTail hk.le) (tailCols hk.le D.Y)ᵀ

/-- Truncated GSVD spectral error upper bound in terms of `D.Y`:
`spectralNorm (A - D.truncApproxA hk.le) ≤ D.γ ⟨k, hk⟩ * spectralNorm D.Y`. -/
theorem VanLoanGSVD.IsGSVD.spectralNorm_sub_le_gamma_mul_spectralNorm_Y {m d n k : ℕ}
    {D : VanLoanGSVD m d n} {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin d) (Fin n) ℝ}
    (h : D.IsGSVD A B) (hk : k < n) :
    spectralNorm (A - D.truncApproxA hk.le) ≤ D.γ ⟨k, hk⟩ * spectralNorm D.Y := by
  open scoped Matrix.Norms.L2Operator in
  have hsub : spectralNorm (tailCols hk.le D.Y) ≤ spectralNorm D.Y := by
    rw [tailCols_def, spectralNorm_eq_l2OpNorm, spectralNorm_eq_l2OpNorm]
    exact l2_opNorm_submatrix_le D.Y Function.injective_id fun _ _ hab ↦
      Fin.ext (by have hv := congrArg Fin.val hab; dsimp at hv; omega)
  exact (h.spectralNorm_sub_le_gamma_mul_spectralNorm_tailColsY hk).trans
    (mul_le_mul_of_nonneg_left hsub (h.2.2.2.1 ⟨k, hk⟩).1)

end TruncatedBounds

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma fin_two_witness_gsvd_props :
    let γ : Fin 2 → ℝ := ![2 / Real.sqrt 5, 1 / Real.sqrt 2]
    let σ : Fin 2 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 2]
    (∀ i, 0 < γ i ∧ γ i < 1) ∧ (∀ i, 0 < σ i ∧ σ i < 1) ∧
      (∀ i, γ i ^ 2 + σ i ^ 2 = 1) ∧ Antitone γ ∧ Monotone σ ∧
      γ 1 < γ 0 ∧ σ 0 < σ 1 := by
  intro γ σ
  have h5 : (0 : ℝ) < Real.sqrt 5 := by positivity
  have h2 : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hγ0 : 2 / Real.sqrt 5 < 1 := (div_lt_one h5).mpr <| by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hσ0 : 1 / Real.sqrt 5 < 1 := (div_lt_one h5).mpr <| by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h12 : 1 / Real.sqrt 2 < 1 := (div_lt_one h2).mpr <| by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hγ_lt : 1 / Real.sqrt 2 < 2 / Real.sqrt 5 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, one_pow, hsq2, hsq5]; norm_num
  have hσ_lt : 1 / Real.sqrt 5 < 1 / Real.sqrt 2 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp <| by
      rw [div_pow, div_pow, one_pow, hsq5, hsq2]; norm_num
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, hγ_lt, hσ_lt⟩
  · fin_cases i
    · exact ⟨by simp [γ], hγ0⟩
    · exact ⟨by simp [γ], h12⟩
  · fin_cases i
    · exact ⟨by simp [σ], hσ0⟩
    · exact ⟨by simp [σ], h12⟩
  · fin_cases i
    · change (2 / Real.sqrt 5) ^ 2 + (1 / Real.sqrt 5) ^ 2 = 1
      rw [div_pow, div_pow, one_pow, hsq5]; norm_num
    · change (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1
      rw [div_pow, one_pow, hsq2]; norm_num
  · fin_cases i <;> fin_cases j <;> dsimp only [γ]
    · exact le_rfl
    · simpa using hγ_lt.le
    · exact absurd hij (by decide)
    · exact le_rfl
  · fin_cases i <;> fin_cases j <;> dsimp only [σ]
    · exact le_rfl
    · simpa using hσ_lt.le
    · exact absurd hij (by decide)
    · exact le_rfl

/-- Concrete `Fin 2` non-vacuity witness for `VanLoanGSVD.IsGSVD` on
`A = Matrix.diagonal ![2, 1]` and `B = 1`, with strictly separated active pairs
`γ = ![2 / √5, 1 / √2]` and `σ = ![1 / √5, 1 / √2]`. -/
theorem exists_vanLoanGSVD_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ D : VanLoanGSVD 2 2 2, D.IsGSVD A B ∧
      (∀ i, 0 < D.γ i ∧ D.γ i < 1 ∧ 0 < D.σ i ∧ D.σ i < 1) ∧
      D.γ 1 < D.γ 0 ∧ D.σ 0 < D.σ 1 := by
  intro A B
  let xvec : Fin 2 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 2]
  let yvec : Fin 2 → ℝ := ![Real.sqrt 5, Real.sqrt 2]
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal xvec
  let Y₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal yvec
  let γ : Fin 2 → ℝ := ![2 / Real.sqrt 5, 1 / Real.sqrt 2]
  let σ : Fin 2 → ℝ := ![1 / Real.sqrt 5, 1 / Real.sqrt 2]
  let D : VanLoanGSVD 2 2 2 := ⟨1, 1, X₀, γ, σ⟩
  have h5_ne : Real.sqrt 5 ≠ 0 := by positivity
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hXY : X₀ * Y₀ = 1 ∧ Y₀ * X₀ = 1 := ⟨by
      rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i
      fin_cases i <;> simp [xvec, yvec, h5_ne, h2_ne], by
      rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one with i
      fin_cases i <;> simp [xvec, yvec, h5_ne, h2_ne]⟩
  have hY_eq : D.Yᵀ = Y₀ := by
    rw [VanLoanGSVD.transpose_Y]; exact Matrix.inv_eq_right_inv hXY.1
  obtain ⟨hγ_b, hσ_b, hgs, hγ_anti, hσ_mono, hγ_lt, hσ_lt⟩ := fin_two_witness_gsvd_props
  have hA_eq : A = D.U * D.gammaMat * D.Yᵀ := by
    rw [hY_eq]; change A = 1 * Matrix.diagonal γ * Y₀
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, γ, yvec, h5_ne, h2_ne]
  have hB_eq : B = D.V * D.sigmaMat * D.Yᵀ := by
    rw [hY_eq]; change B = 1 * Matrix.diagonal σ * Y₀
    rw [Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, σ, yvec, h5_ne, h2_ne]
  exact ⟨D, ⟨Matrix.isOrthonormalCols_one, Matrix.isOrthonormalCols_one,
    ⟨⟨X₀, Y₀, hXY.1, hXY.2⟩, rfl⟩, fun i ↦ ⟨(hγ_b i).1.le, (hγ_b i).2.le⟩,
    fun i ↦ ⟨(hσ_b i).1.le, (hσ_b i).2.le⟩, hgs, hγ_anti, hσ_mono, hA_eq, hB_eq⟩,
    fun i ↦ ⟨(hγ_b i).1, (hγ_b i).2, (hσ_b i).1, (hσ_b i).2⟩, hγ_lt, hσ_lt⟩

/-- Concrete `Fin 2` non-vacuity witness for `FullVanLoanGSVD.IsFullGSVD` on
`A = Matrix.diagonal ![2, 1]` and `B = 1`. -/
theorem exists_fullVanLoanGSVD_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    ∃ D : FullVanLoanGSVD 2 2 2, D.IsFullGSVD A B := by
  intro A B
  obtain ⟨D, hD, -, -, -⟩ := exists_vanLoanGSVD_fin_two
  let F : FullVanLoanGSVD 2 2 2 := ⟨D.U, D.V, D.X, D.γ, D.σ⟩
  have hrect_γ : F.gammaRect = D.gammaMat := by
    ext i j; rw [FullVanLoanGSVD.gammaRect_apply, VanLoanGSVD.gammaMat_apply]
    by_cases hij : i = j
    · subst hij; simp [F]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  have hrect_σ : F.sigmaRect = D.sigmaMat := by
    ext i j; rw [FullVanLoanGSVD.sigmaRect_apply, VanLoanGSVD.sigmaMat_apply]
    by_cases hij : i = j
    · subst hij; simp [F]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      simp [hij, hne]
  exact ⟨F, (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hD.1),
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mpr (Matrix.isOrthonormalCols_iff.mp hD.2.1),
    hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1,
    hD.2.2.2.2.2.2.2.1, fun _ hj ↦ absurd hj (by omega), fun _ hj ↦ absurd hj (by omega),
    hrect_γ.symm ▸ hD.2.2.2.2.2.2.2.2.1, hrect_σ.symm ▸ hD.2.2.2.2.2.2.2.2.2⟩

/-- Concrete `m < n` witness for `FullVanLoanGSVD.IsFullGSVD` on `A = !![1, 0]` (`1 × 2`) and
`B = 1` (`2 × 2`): a full Van Loan GSVD exists, and every full Van Loan GSVD of `(A, B)` must
satisfy `D.γ 1 = 0` and `D.σ 1 = 1`. -/
theorem exists_fullVanLoanGSVD_fin_one_two :
    let A : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∃ D : FullVanLoanGSVD 1 2 2, D.IsFullGSVD A B) ∧
      ∀ D : FullVanLoanGSVD 1 2 2, D.IsFullGSVD A B → D.γ 1 = 0 ∧ D.σ 1 = 1 := by
  intro A B
  have hB_eq : B = (stackRows A B).submatrix (Fin.natAdd 1) id := by
    ext i j; simp [stackRows_apply]
  have hB_rank : B.rank = 2 := by
    simpa only [Fintype.card_fin] using (Matrix.rank_one (R := ℝ) (n := Fin 2))
  have hle : B.rank ≤ (stackRows A B).rank := by
    conv_lhs => rw [hB_eq]
    exact Matrix.rank_submatrix_le (stackRows A B) (Fin.natAdd 1) id
  refine ⟨exists_fullVanLoanGSVD (le_refl 2)
      (le_antisymm (rank_stackRows_le_right A B) (by omega)), fun D hD ↦ ?_⟩
  have hγ1 : D.γ 1 = 0 := hD.2.2.2.2.2.2.2.2.1 1 (by decide)
  have hsq := hD.2.2.2.2.2.1 1
  rw [hγ1, zero_pow two_ne_zero, zero_add] at hsq
  exact ⟨hγ1, by nlinarith [(hD.2.2.2.2.1 1).1]⟩

/-- Rank-deficiency sharpness witness: `(0 : Matrix (Fin 1) (Fin 1) ℝ, 0)` has stacked rank
`(stackRows 0 0).rank = 0 ≠ 1` and admits no `VanLoanGSVD 1 1 1`. -/
theorem not_exists_vanLoanGSVD_zero_fin_one :
    (stackRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ)).rank = 0 ∧
      ¬ ∃ D : VanLoanGSVD 1 1 1, D.IsGSVD 0 0 := by
  have hstack0 : stackRows (0 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 := by
    ext i j; simp [stackRows_apply]
  refine ⟨by rw [hstack0, Matrix.rank_zero], fun ⟨D, hD⟩ ↦ ?_⟩
  have hrank := hD.rank_stackRows_eq
  rw [hstack0, Matrix.rank_zero] at hrank
  exact absurd hrank (by decide)

end Witnesses

end Matrix
