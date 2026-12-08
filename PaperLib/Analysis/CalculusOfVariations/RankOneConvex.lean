/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul

/-!
# Rank-One Convexity, Cofactor Calculus, and Legendre–Hadamard Ellipticity

This module develops the Euclidean trace pairing and planar cofactor calculus on matrix spaces,
the outer-product characterization of matrices of rank at most one over arbitrary fields, universal
rank-one affineness of $n \times n$ determinants over commutative rings, and the directional
convexity and Legendre–Hadamard second-variation theory of rank-one convex matrix integrands.

## Main declarations

- `Matrix.frobInner`, `Matrix.frobInner_self_eq_norm_sq`, `Matrix.abs_frobInner_le_norm_mul_norm`:
  the Frobenius trace inner product
  $\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A B^{\mathsf{T}})$ on `Matrix m n ℝ` for
  arbitrary finite index types `m` and `n`, bridged directly to Mathlib's
  `Matrix.Norms.Frobenius` norm `‖A‖` with polarization and Cauchy–Schwarz inequalities.
- `Matrix.cofactorFinTwo`, `Matrix.rotQuarterFinTwo`, `Matrix.diagFinTwo`, `Matrix.IsSO2`:
  planar $2 \times 2$ cofactor operator $\mathrm{cof}(A) = (\mathrm{adj}\, A)^{\mathsf{T}}$,
  quarter-turn rotation $J$, diagonal constructor, and proper rotation predicate $\mathrm{SO}(2)$
  with full algebraic, norm, determinant, Hadamard bound, and quadratic expansion APIs.
- `Matrix.rank_le_one_iff_exists_vecMulVec`, `Matrix.det_add_vecMulVec_adjugate_sum`,
  `Matrix.det_add_smul_vecMulVec_adjugate`, `Matrix.det_add_smul_vecMulVec_fin_two`:
  characterization of $\mathrm{rank}(A) \le 1$ by outer products `Matrix.vecMulVec a b` over any
  field, vanishing of $2 \times 2$ submatrix determinants, and universal $n \times n$ rank-one
  affineness of `Matrix.det` over any commutative ring.
- `Matrix.rankOneLineAffineMap`, `Matrix.IsRankOneConvex`, `Matrix.IsSymmRankOneConvex`,
  `Matrix.isRankOneConvex_det`, `Matrix.isRankOneConvex_neg_det`,
  `Matrix.isRankOneConvex_iff_deriv2_nonneg`:
  affine matrix lines, rank-one and symmetric rank-one convexity predicates, convex-cone and
  linear-transformation invariance, rank-one convexity of $\pm \det$ in arbitrary dimension,
  non-vacuity witnesses, and the Legendre–Hadamard second-variation characterization.
-/

@[expose] public section

namespace Matrix

open scoped Matrix Matrix.Norms.Frobenius

/-! ### General Frobenius trace inner product and bridge to the Frobenius norm -/

section FrobeniusInner

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Frobenius trace inner product
$\langle A, B \rangle_{\mathrm{F}} = \mathrm{tr}(A B^{\mathsf{T}})$ of two real $m \times n$
matrices over finite index types $m$ and $n$. -/
def frobInner (A B : Matrix m n ℝ) : ℝ := (A * Bᵀ).trace

/-- Definitional trace formula for `Matrix.frobInner`. -/
lemma frobInner_def (A B : Matrix m n ℝ) : frobInner A B = (A * Bᵀ).trace := rfl

/-- Entrywise double-sum expansion of the Frobenius trace inner product. -/
lemma frobInner_eq_sum (A B : Matrix m n ℝ) : frobInner A B = ∑ i, ∑ j, A i j * B i j := by
  simp [frobInner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-- Symmetry of the Frobenius trace inner product. -/
lemma frobInner_comm (A B : Matrix m n ℝ) :
    frobInner A B = frobInner B A := by simp_rw [frobInner_eq_sum, mul_comm]

/-- Left additivity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_add_left (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp [frobInner_eq_sum, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_add_right (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp [frobInner_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Left real-scalar homogeneity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_smul_left (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner (c • A) B = c * frobInner A B := by simp [frobInner_eq_sum, mul_assoc, Finset.mul_sum]

/-- Right real-scalar homogeneity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_smul_right (c : ℝ) (A B : Matrix m n ℝ) :
    frobInner A (c • B) = c * frobInner A B := by
  simp_rw [frobInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_left_comm (A _ _) c,
    ← Finset.mul_sum]

/-- Left negation homogeneity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_neg_left (A B : Matrix m n ℝ) :
    frobInner (-A) B = -frobInner A B := by simpa using frobInner_smul_left (-1) A B

/-- Right negation homogeneity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_neg_right (A B : Matrix m n ℝ) :
    frobInner A (-B) = -frobInner A B := by simpa using frobInner_smul_right (-1) A B

/-- Left subtraction linearity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_sub_left (A₁ A₂ B : Matrix m n ℝ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  rw [sub_eq_add_neg, frobInner_add_left, frobInner_neg_left, sub_eq_add_neg]

/-- Right subtraction linearity of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_sub_right (A B₁ B₂ : Matrix m n ℝ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  rw [sub_eq_add_neg, frobInner_add_right, frobInner_neg_right, sub_eq_add_neg]

/-- Pairing `0` on the left with any matrix under `Matrix.frobInner` yields `0`. -/
@[simp, grind =] lemma frobInner_zero_left (B : Matrix m n ℝ) :
    frobInner 0 B = 0 := by simp [frobInner_eq_sum]

/-- Pairing any matrix with `0` on the right under `Matrix.frobInner` yields `0`. -/
@[simp, grind =] lemma frobInner_zero_right (A : Matrix m n ℝ) :
    frobInner A 0 = 0 := by simp [frobInner_eq_sum]

/-- Transposition invariance of `Matrix.frobInner`. -/
@[simp, grind =] lemma frobInner_transpose (A B : Matrix m n ℝ) :
    frobInner Aᵀ Bᵀ = frobInner A B := by
  rw [frobInner_eq_sum, frobInner_eq_sum, Finset.sum_comm]
  rfl

/-- Nonnegativity of the self Frobenius inner product $\langle A, A \rangle_{\mathrm{F}}$. -/
lemma frobInner_self_nonneg (A : Matrix m n ℝ) : 0 ≤ frobInner A A := by
  rw [frobInner_eq_sum]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (A i j)

/-- Bridge between `Matrix.frobInner` and Mathlib's Frobenius norm `‖A‖` (`Matrix.Norms.Frobenius`):
$\langle A, A \rangle_{\mathrm{F}} = \|A\|_{\mathrm{F}}^2$. -/
lemma frobInner_self_eq_norm_sq (A : Matrix m n ℝ) : frobInner A A = ‖A‖ ^ 2 := by
  have hsum : ∑ i, ∑ j, ‖A i j‖ ^ (2 : ℝ) = frobInner A A := by
    rw [frobInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq]
  rw [Matrix.frobenius_norm_def, hsum, ← Real.sqrt_eq_rpow, Real.sq_sqrt (frobInner_self_nonneg A)]

/-- Definiteness of `Matrix.frobInner`: `frobInner A A = 0` if and only if `A = 0`. -/
@[simp, grind =] lemma frobInner_self_eq_zero_iff {A : Matrix m n ℝ} :
    frobInner A A = 0 ↔ A = 0 := by rw [frobInner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Quadratic polarization expansion of $\langle A + B, A + B \rangle_{\mathrm{F}}$. -/
lemma frobInner_add_self (A B : Matrix m n ℝ) :
    frobInner (A + B) (A + B) = frobInner A A + 2 * frobInner A B + frobInner B B := by
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right, frobInner_comm B A]
  ring

/-- Cauchy–Schwarz inequality for `Matrix.frobInner` with respect to Mathlib's Frobenius norm. -/
theorem abs_frobInner_le_norm_mul_norm (A B : Matrix m n ℝ) : |frobInner A B| ≤ ‖A‖ * ‖B‖ := by
  have hinner : frobInner A B =
      @inner ℝ (PiLp 2 fun _ : m ↦ PiLp 2 fun _ : n ↦ ℝ) _
        (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)
        (WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j) := by
    rw [frobInner_eq_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  have hnormA : ‖(WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ A i j)‖ = ‖A‖ := rfl
  have hnormB : ‖(WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun j ↦ B i j)‖ = ‖B‖ := rfl
  rw [hinner, ← hnormA, ← hnormB]
  exact abs_real_inner_le_norm _ _

end FrobeniusInner

/-! ### Planar $2 \times 2$ cofactor calculus and $\mathrm{SO}(2)$ -/

section PlanarCofactor

/-- Explicit four-entry expansion of `Matrix.frobInner` on `Matrix (Fin 2) (Fin 2) ℝ`. -/
lemma frobInner_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A B = A 0 0 * B 0 0 + A 0 1 * B 0 1 + A 1 0 * B 1 0 + A 1 1 * B 1 1 := by
  simp only [frobInner_eq_sum, Fin.sum_univ_two]
  ring

/-- Explicit four-entry sum-of-squares expansion of `frobInner A A` on
`Matrix (Fin 2) (Fin 2) ℝ`. -/
lemma frobInner_self_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner A A = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := by
  rw [frobInner_fin_two]
  ring

/-- The planar $2 \times 2$ cofactor matrix
$\mathrm{cof}(A) = \begin{pmatrix} A_{11} & -A_{10} \\ -A_{01} & A_{00} \end{pmatrix}$. -/
def cofactorFinTwo (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![A 1 1, -A 1 0], ![-A 0 1, A 0 0]]

/-- Definitional matrix formula for `Matrix.cofactorFinTwo`. -/
lemma cofactorFinTwo_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A = Matrix.of ![![A 1 1, -A 1 0], ![-A 0 1, A 0 0]] := rfl

/-- The `(0, 0)` entry of `Matrix.cofactorFinTwo A` is `A 1 1`. -/
@[simp, grind =] lemma cofactorFinTwo_apply_zero_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A 0 0 = A 1 1 := rfl

/-- The `(0, 1)` entry of `Matrix.cofactorFinTwo A` is `-A 1 0`. -/
@[simp, grind =] lemma cofactorFinTwo_apply_zero_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A 0 1 = -A 1 0 := rfl

/-- The `(1, 0)` entry of `Matrix.cofactorFinTwo A` is `-A 0 1`. -/
@[simp, grind =] lemma cofactorFinTwo_apply_one_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A 1 0 = -A 0 1 := rfl

/-- The `(1, 1)` entry of `Matrix.cofactorFinTwo A` is `A 0 0`. -/
@[simp, grind =] lemma cofactorFinTwo_apply_one_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A 1 1 = A 0 0 := rfl

/-- The standard quarter-turn planar rotation matrix
$J = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
def rotQuarterFinTwo : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![1, 0]]

/-- Definitional matrix formula for `Matrix.rotQuarterFinTwo`. -/
lemma rotQuarterFinTwo_def : rotQuarterFinTwo = Matrix.of ![![0, -1], ![1, 0]] := rfl

/-- The `(0, 0)` entry of `Matrix.rotQuarterFinTwo` is `0`. -/
@[simp, grind =] lemma rotQuarterFinTwo_apply_zero_zero : rotQuarterFinTwo 0 0 = 0 := rfl

/-- The `(0, 1)` entry of `Matrix.rotQuarterFinTwo` is `-1`. -/
@[simp, grind =] lemma rotQuarterFinTwo_apply_zero_one : rotQuarterFinTwo 0 1 = -1 := rfl

/-- The `(1, 0)` entry of `Matrix.rotQuarterFinTwo` is `1`. -/
@[simp, grind =] lemma rotQuarterFinTwo_apply_one_zero : rotQuarterFinTwo 1 0 = 1 := rfl

/-- The `(1, 1)` entry of `Matrix.rotQuarterFinTwo` is `0`. -/
@[simp, grind =] lemma rotQuarterFinTwo_apply_one_one : rotQuarterFinTwo 1 1 = 0 := rfl

/-- The planar $2 \times 2$ diagonal matrix
$\mathrm{diag}_2(x, y) = \begin{pmatrix} x & 0 \\ 0 & y \end{pmatrix}$. -/
def diagFinTwo (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![x, 0], ![0, y]]

/-- Definitional matrix formula for `Matrix.diagFinTwo`. -/
lemma diagFinTwo_def (x y : ℝ) : diagFinTwo x y = Matrix.of ![![x, 0], ![0, y]] := rfl

/-- The `(0, 0)` entry of `Matrix.diagFinTwo x y` is `x`. -/
@[simp, grind =] lemma diagFinTwo_apply_zero_zero (x y : ℝ) : diagFinTwo x y 0 0 = x := rfl

/-- The `(0, 1)` entry of `Matrix.diagFinTwo x y` is `0`. -/
@[simp, grind =] lemma diagFinTwo_apply_zero_one (x y : ℝ) : diagFinTwo x y 0 1 = 0 := rfl

/-- The `(1, 0)` entry of `Matrix.diagFinTwo x y` is `0`. -/
@[simp, grind =] lemma diagFinTwo_apply_one_zero (x y : ℝ) : diagFinTwo x y 1 0 = 0 := rfl

/-- The `(1, 1)` entry of `Matrix.diagFinTwo x y` is `y`. -/
@[simp, grind =] lemma diagFinTwo_apply_one_one (x y : ℝ) : diagFinTwo x y 1 1 = y := rfl

/-- The determinant of `Matrix.diagFinTwo x y` is `x * y`. -/
@[simp, grind =] lemma det_diagFinTwo (x y : ℝ) : (diagFinTwo x y).det = x * y := by
  rw [Matrix.det_fin_two]
  simp

/-- The self Frobenius inner product of `Matrix.diagFinTwo x y` is `x ^ 2 + y ^ 2`. -/
@[simp, grind =] lemma frobInner_self_diagFinTwo (x y : ℝ) :
    frobInner (diagFinTwo x y) (diagFinTwo x y) = x ^ 2 + y ^ 2 := by
  rw [frobInner_self_fin_two]
  simp

/-- The planar cofactor of `Matrix.diagFinTwo x y` swaps its diagonal entries to
`Matrix.diagFinTwo y x`. -/
@[simp, grind =] lemma cofactorFinTwo_diagFinTwo (x y : ℝ) :
    cofactorFinTwo (diagFinTwo x y) = diagFinTwo y x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The planar cofactor of the zero matrix is `0`. -/
@[simp, grind =] lemma cofactorFinTwo_zero : cofactorFinTwo 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The planar cofactor of the identity matrix is `1`. -/
@[simp, grind =] lemma cofactorFinTwo_one : cofactorFinTwo 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additivity of `Matrix.cofactorFinTwo`. -/
@[simp, grind =] lemma cofactorFinTwo_add (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo (A + B) = cofactorFinTwo A + cofactorFinTwo B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [neg_add_rev, add_comm]

/-- Negation equivariance of `Matrix.cofactorFinTwo`. -/
@[simp, grind =] lemma cofactorFinTwo_neg (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo (-A) = -cofactorFinTwo A := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Subtraction linearity of `Matrix.cofactorFinTwo`. -/
@[simp, grind =] lemma cofactorFinTwo_sub (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo (A - B) = cofactorFinTwo A - cofactorFinTwo B := by
  rw [sub_eq_add_neg, cofactorFinTwo_add, cofactorFinTwo_neg, sub_eq_add_neg]

/-- Real-scalar homogeneity of `Matrix.cofactorFinTwo`. -/
@[simp, grind =] lemma cofactorFinTwo_smul (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo (c • A) = c • cofactorFinTwo A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_neg]

/-- `Matrix.cofactorFinTwo` commutes with matrix transposition. -/
@[simp, grind =] lemma cofactorFinTwo_transpose (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo Aᵀ = (cofactorFinTwo A)ᵀ := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Involutivity of `Matrix.cofactorFinTwo`. -/
@[simp, grind =] lemma cofactorFinTwo_cofactorFinTwo (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo (cofactorFinTwo A) = A := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The planar cofactor matrix equals the transpose of Mathlib's adjugate matrix:
$\mathrm{cof}(A) = (\mathrm{adj}\, A)^{\mathsf{T}}$. -/
theorem cofactorFinTwo_eq_transpose_adjugate (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A = A.adjugateᵀ := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  fin_cases i <;> fin_cases j <;> simp

/-- Conjugation of $A \in \mathbb{R}^{2 \times 2}$ by the quarter-turn rotation `rotQuarterFinTwo`
produces `cofactorFinTwo A`: $\mathrm{cof}(A) = J A J^{\mathsf{T}}$. -/
theorem cofactorFinTwo_eq_rotQuarterFinTwo_conj (A : Matrix (Fin 2) (Fin 2) ℝ) :
    cofactorFinTwo A = rotQuarterFinTwo * A * rotQuarterFinTwoᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Cofactor-determinant duality: $\langle \mathrm{cof}(A), A \rangle_{\mathrm{F}} = 2 \det A$. -/
theorem frobInner_cofactorFinTwo_self (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (cofactorFinTwo A) A = 2 * A.det := by
  rw [frobInner_fin_two, Matrix.det_fin_two]
  simp only [cofactorFinTwo_apply_zero_zero, cofactorFinTwo_apply_zero_one,
    cofactorFinTwo_apply_one_zero, cofactorFinTwo_apply_one_one]
  ring

/-- Symmetry (self-adjointness) of `cofactorFinTwo` with respect to `frobInner`. -/
theorem frobInner_cofactorFinTwo_comm (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (cofactorFinTwo A) B = frobInner A (cofactorFinTwo B) := by
  simp only [frobInner_fin_two, cofactorFinTwo_apply_zero_zero, cofactorFinTwo_apply_zero_one,
    cofactorFinTwo_apply_one_zero, cofactorFinTwo_apply_one_one]
  ring

/-- Isometry of `Matrix.cofactorFinTwo` with respect to the self Frobenius inner product. -/
@[simp, grind =] theorem frobInner_cofactorFinTwo_self_eq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (cofactorFinTwo A) (cofactorFinTwo A) = frobInner A A := by
  simp only [frobInner_self_fin_two, cofactorFinTwo_apply_zero_zero,
    cofactorFinTwo_apply_zero_one, cofactorFinTwo_apply_one_zero, cofactorFinTwo_apply_one_one]
  ring

/-- Isometric invariance of Mathlib's Frobenius norm under `cofactorFinTwo`. -/
@[simp, grind =] theorem norm_cofactorFinTwo (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖cofactorFinTwo A‖ = ‖A‖ := by
  have hsq : ‖cofactorFinTwo A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [← frobInner_self_eq_norm_sq, ← frobInner_self_eq_norm_sq, frobInner_cofactorFinTwo_self_eq]
  nlinarith [norm_nonneg (cofactorFinTwo A), norm_nonneg A]

/-- Determinant invariance under `Matrix.cofactorFinTwo`. -/
@[simp, grind =] theorem det_cofactorFinTwo (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (cofactorFinTwo A).det = A.det := by
  simp only [Matrix.det_fin_two, cofactorFinTwo_apply_zero_zero, cofactorFinTwo_apply_zero_one,
    cofactorFinTwo_apply_one_zero, cofactorFinTwo_apply_one_one]
  ring

/-- Planar Hadamard determinant inequality: $2 |\det A| \le \langle A, A \rangle_{\mathrm{F}}$. -/
theorem abs_det_le_half_frobInner_self (A : Matrix (Fin 2) (Fin 2) ℝ) :
    2 * |A.det| ≤ frobInner A A := by
  rcases le_or_gt 0 A.det with hdet | hdet
  · rw [abs_of_nonneg hdet, frobInner_self_fin_two, Matrix.det_fin_two]
    nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 0 1 + A 1 0)]
  · rw [abs_of_neg hdet, frobInner_self_fin_two, Matrix.det_fin_two]
    nlinarith [sq_nonneg (A 0 0 + A 1 1), sq_nonneg (A 0 1 - A 1 0)]

/-- Exact quadratic polynomial expansion of $\det(A + t B)$ for $2 \times 2$ real matrices. -/
theorem det_add_smul_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    (A + t • B).det = A.det + t * frobInner (cofactorFinTwo A) B + t ^ 2 * B.det := by
  simp only [Matrix.det_fin_two, frobInner_fin_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, cofactorFinTwo_apply_zero_zero, cofactorFinTwo_apply_zero_one,
    cofactorFinTwo_apply_one_zero, cofactorFinTwo_apply_one_one]
  ring

/-- Exact increment identity
$\det(A + B) - \det A = \langle \mathrm{cof}(A), B \rangle_{\mathrm{F}} + \det B$ for
$2 \times 2$ real matrices. -/
theorem det_add_sub_fin_two (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A + B).det - A.det = frobInner (cofactorFinTwo A) B + B.det := by
  have h := det_add_smul_fin_two A B 1
  rw [one_smul, one_mul, one_pow, one_mul] at h
  linarith

/-- Predicate stating that $R \in \mathbb{R}^{2 \times 2}$ is a proper planar rotation
($R \in \mathrm{SO}(2)$), defined by $R^{\mathsf{T}} R = 1$ and $\det R = 1$. -/
def IsSO2 (R : Matrix (Fin 2) (Fin 2) ℝ) : Prop := Rᵀ * R = 1 ∧ R.det = 1

/-- Characterization of `Matrix.IsSO2` by orthogonality and unit determinant. -/
@[simp, grind =] lemma isSO2_iff {R : Matrix (Fin 2) (Fin 2) ℝ} :
    IsSO2 R ↔ Rᵀ * R = 1 ∧ R.det = 1 := Iff.rfl

/-- Every proper planar rotation satisfies $R^{\mathsf{T}} R = 1$. -/
lemma IsSO2.transpose_mul_self {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsSO2 R) : Rᵀ * R = 1 := hR.1

/-- Every proper planar rotation satisfies $R R^{\mathsf{T}} = 1$. -/
lemma IsSO2.mul_transpose_self {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsSO2 R) : R * Rᵀ = 1 :=
  mul_eq_one_comm.mp hR.1

/-- Every proper planar rotation has determinant `1`. -/
lemma IsSO2.det_eq_one {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsSO2 R) : R.det = 1 := hR.2

/-- Left orthogonality identity $J^{\mathsf{T}} J = 1$ for `Matrix.rotQuarterFinTwo`. -/
@[simp, grind =] lemma rotQuarterFinTwo_transpose_mul_self :
    rotQuarterFinTwoᵀ * rotQuarterFinTwo = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right orthogonality identity $J J^{\mathsf{T}} = 1$ for `Matrix.rotQuarterFinTwo`. -/
@[simp, grind =] lemma rotQuarterFinTwo_mul_transpose_self :
    rotQuarterFinTwo * rotQuarterFinTwoᵀ = 1 :=
  mul_eq_one_comm.mp rotQuarterFinTwo_transpose_mul_self

/-- The quarter-turn rotation `Matrix.rotQuarterFinTwo` has determinant `1`. -/
@[simp, grind =] lemma det_rotQuarterFinTwo :
    rotQuarterFinTwo.det = 1 := by simp [Matrix.det_fin_two]

/-- The $2 \times 2$ identity matrix satisfies `Matrix.IsSO2`. -/
lemma isSO2_one : IsSO2 (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [isSO2_iff]

/-- The quarter-turn rotation `Matrix.rotQuarterFinTwo` satisfies `Matrix.IsSO2`. -/
lemma isSO2_rotQuarterFinTwo : IsSO2 rotQuarterFinTwo :=
  ⟨rotQuarterFinTwo_transpose_mul_self, det_rotQuarterFinTwo⟩

/-- Closure of `Matrix.IsSO2` under transposition. -/
theorem IsSO2.transpose {R : Matrix (Fin 2) (Fin 2) ℝ} (hR : IsSO2 R) : IsSO2 Rᵀ := by
  rw [isSO2_iff, Matrix.transpose_transpose, Matrix.det_transpose]
  exact ⟨hR.mul_transpose_self, hR.det_eq_one⟩

/-- Closure of `Matrix.IsSO2` under matrix multiplication. -/
theorem IsSO2.mul {R₁ R₂ : Matrix (Fin 2) (Fin 2) ℝ} (hR₁ : IsSO2 R₁) (hR₂ : IsSO2 R₂) :
    IsSO2 (R₁ * R₂) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R₁ᵀ, hR₁.transpose_mul_self,
      Matrix.one_mul, hR₂.transpose_mul_self]
  · rw [Matrix.det_mul, hR₁.det_eq_one, hR₂.det_eq_one, mul_one]

/-- The zero $2 \times 2$ matrix does not satisfy `Matrix.IsSO2`. -/
lemma not_isSO2_zero : ¬ IsSO2 (0 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [isSO2_iff]

/-- The reflection `Matrix.diagFinTwo 1 (-1)` does not satisfy `Matrix.IsSO2`. -/
lemma not_isSO2_diagFinTwo_one_neg_one : ¬ IsSO2 (diagFinTwo 1 (-1)) := by
  rintro ⟨_, hdet⟩
  rw [det_diagFinTwo] at hdet
  norm_num at hdet

/-- Positive non-vacuity witness for `Matrix.IsSO2`. -/
theorem exists_isSO2 : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, IsSO2 R :=
  ⟨rotQuarterFinTwo, isSO2_rotQuarterFinTwo⟩

/-- Negative non-tautology witness for `Matrix.IsSO2` (an orthogonal reflection outside
$\mathrm{SO}(2)$). -/
theorem exists_not_isSO2 : ∃ R : Matrix (Fin 2) (Fin 2) ℝ, ¬ IsSO2 R :=
  ⟨diagFinTwo 1 (-1), not_isSO2_diagFinTwo_one_neg_one⟩

end PlanarCofactor

/-! ### Outer products, rank-at-most-one characterization, and rank-one affineness of `det` -/

section RankOneDeterminant

/-- Over any field $K$, an $m \times n$ matrix (with $n$ finite) has rank at most $1$ if and only
if it factors as an outer product `Matrix.vecMulVec a b` for vectors $a : m \to K$ and
$b : n \to K$. -/
theorem rank_le_one_iff_exists_vecMulVec {K m n : Type*} [Field K] [Fintype n]
    {A : Matrix m n K} :
    A.rank ≤ 1 ↔ ∃ (a : m → K) (b : n → K), A = Matrix.vecMulVec a b := by
  constructor
  · intro hrank
    have : Module.Finite K (Submodule.span K (Set.range A.col)) :=
      Module.Finite.span_of_finite K (Set.finite_range A.col)
    rw [Matrix.rank_eq_finrank_span_cols, finrank_le_one_iff] at hrank
    obtain ⟨⟨a, _⟩, ha⟩ := hrank
    have hcol : ∀ j : n, ∃ c : K, c • a = A.col j := fun j ↦ by
      obtain ⟨c, hc⟩ := ha ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose b hb using hcol
    refine ⟨a, b, ?_⟩
    ext i j
    have hbij := congr_fun (hb j) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply] at hbij
    rw [Matrix.vecMulVec_apply, ← hbij, mul_comm]
  · rintro ⟨a, b, rfl⟩
    exact Matrix.rank_vecMulVec_le a b

/-- Every symmetric outer product $v \otimes v$ over a commutative semiring is symmetric. -/
theorem isSymm_vecMulVec_self {R n : Type*} [CommSemiring R] (v : n → R) :
    (Matrix.vecMulVec v v).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Every $2 \times 2$ submatrix determinant of a matrix over a field with rank at most $1$
vanishes. -/
theorem det_submatrix_fin_two_eq_zero_of_rank_le_one {K m n : Type*} [Field K] [Fintype n]
    {A : Matrix m n K} (hA : A.rank ≤ 1) (r : Fin 2 → m) (c : Fin 2 → n) :
    (A.submatrix r c).det = 0 := by
  have hsub : (A.submatrix r c).rank ≤ 1 :=
    (A.rank_submatrix_le r c).trans hA
  by_contra hdet
  have hrank := Matrix.rank_of_det_ne_zero hdet
  simp only [Fintype.card_fin] at hrank
  omega

/-- Over any commutative ring $R$, the $2 \times 2$ determinant of any outer product
`Matrix.vecMulVec a b` vanishes. -/
@[simp, grind =] theorem det_vecMulVec_fin_two {R : Type*} [CommRing R] (a b : Fin 2 → R) :
    (Matrix.vecMulVec a b).det = 0 :=
  Matrix.det_vecMulVec a b

/-- Universal rank-one perturbation formula for $n \times n$ determinants over any commutative ring:
$\det(A + a \otimes b) = \det A + \sum_{i, j} (\mathrm{adj}\, A)_{ji} \, a_i b_j$. -/
theorem det_add_vecMulVec_adjugate_sum {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (a b : n → R) :
    (A + Matrix.vecMulVec a b).det = A.det + ∑ i, ∑ j, A.adjugate j i * a i * b j := by
  let a' : n → n → R := fun i j ↦ A i j
  let u : n → n → R := fun i ↦ a i • b
  have hAu : Matrix.detRowAlternating (A + Matrix.vecMulVec a b) =
      Matrix.detRowAlternating (a' + u) := rfl
  rw [Matrix.det, hAu, AlternatingMap.map_add_univ]
  have hvanish : ∀ s : Finset n, 2 ≤ sᶜ.card →
      Matrix.detRowAlternating (s.piecewise a' u) = 0 := by
    intro s hs
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hs)
    have hsmul : s.piecewise a' u =
        fun k : n ↦ (if k ∈ s then (1 : R) else a k) • (if k ∈ s then a' k else b) := by
      ext k l
      by_cases hk : k ∈ s <;> simp [hk, a', u]
    rw [hsmul, AlternatingMap.map_smul_univ]
    have hzero : Matrix.detRowAlternating (fun k : n ↦ if k ∈ s then a' k else b) = 0 := by
      refine Matrix.detRowAlternating.map_eq_zero_of_eq _ ?_ hij
      have his : i ∉ s := Finset.mem_compl.mp hi
      have hjs : j ∉ s := Finset.mem_compl.mp hj
      simp [his, hjs]
    rw [hzero, smul_zero]
  have hsub : ∑ s : Finset n, Matrix.detRowAlternating (s.piecewise a' u) =
      Matrix.detRowAlternating (Finset.univ.piecewise a' u) +
        ∑ i : n, Matrix.detRowAlternating (({i}ᶜ : Finset n).piecewise a' u) := by
    have hsplit : ∑ s : Finset n, Matrix.detRowAlternating (s.piecewise a' u) =
        ∑ s : Finset n with sᶜ.card ≤ 1,
          Matrix.detRowAlternating (s.piecewise a' u) := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
      intro s _ hs
      rw [Finset.mem_filter] at hs
      push Not at hs
      exact hvanish s (hs (Finset.mem_univ s))
    rw [hsplit]
    have hle1 : Finset.filter (fun s : Finset n ↦ sᶜ.card ≤ 1) Finset.univ =
        insert Finset.univ (Finset.univ.image fun i : n ↦ ({i}ᶜ : Finset n)) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_image]
      constructor
      · intro hs
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with h0 | h1
        · left
          rwa [Finset.card_eq_zero, Finset.compl_eq_empty_iff] at h0
        · right
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
          exact ⟨i, compl_inj_iff.mp (by simp [hi])⟩
      · rintro (rfl | ⟨i, rfl⟩) <;> simp
    rw [hle1, Finset.sum_insert, Finset.sum_image]
    · intro i _ j _ hij
      exact Finset.singleton_injective (compl_inj_iff.mp (by simpa using hij))
    · simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro ⟨i, hi⟩
      have h1 := congr_arg compl hi
      simp at h1
  rw [hsub]
  congr 1
  · simp [Matrix.det, a']
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdet_upd : Matrix.detRowAlternating (({i}ᶜ : Finset n).piecewise a' u) =
        (A.updateRow i (a i • b)).det := by
      rw [Matrix.det]
      congr 1
      ext k l
      by_cases hk : k = i
      · subst hk
        simp [u]
      · simp [hk, a']
    rw [hdet_upd, Matrix.det_eq_sum_mul_adjugate_row _ i]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hadj : (A.updateRow i (a i • b)).adjugate j i = A.adjugate j i := by
      rw [Matrix.adjugate_apply, Matrix.adjugate_apply, Matrix.updateRow_idem]
    rw [hadj, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
    ring

/-- Universal rank-one affineness of $n \times n$ determinants over any commutative ring:
$t \mapsto \det(A + t(a \otimes b))$ is affine in $t$. -/
theorem det_add_smul_vecMulVec_adjugate {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix n n R) (a b : n → R) (t : R) :
    (A + t • Matrix.vecMulVec a b).det =
      A.det + t * ∑ i, ∑ j, A.adjugate j i * a i * b j := by
  rw [← Matrix.smul_vecMulVec, det_add_vecMulVec_adjugate_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Planar specialization of rank-one determinant affineness in terms of `Matrix.frobInner` and
`Matrix.cofactorFinTwo`. -/
theorem det_add_smul_vecMulVec_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (t : ℝ) :
    (A + t • Matrix.vecMulVec a b).det =
      A.det + t * frobInner (cofactorFinTwo A) (Matrix.vecMulVec a b) := by
  rw [det_add_smul_fin_two, det_vecMulVec_fin_two, mul_zero, add_zero]

end RankOneDeterminant

/-! ### Rank-one convexity, null-Lagrangian determinants, and Legendre–Hadamard ellipticity -/

section RankOneConvexity

/-- The affine line map $\ell_{A, B}(t) = A + t B$ in `Matrix m n ℝ`. -/
def rankOneLineAffineMap {m n : Type*} (A B : Matrix m n ℝ) : ℝ →ᵃ[ℝ] Matrix m n ℝ :=
  AffineMap.lineMap A (A + B)

/-- Definitional formula for `Matrix.rankOneLineAffineMap`. -/
lemma rankOneLineAffineMap_def {m n : Type*} (A B : Matrix m n ℝ) :
    rankOneLineAffineMap A B = AffineMap.lineMap A (A + B) := rfl

/-- Pointwise evaluation of `Matrix.rankOneLineAffineMap A B` at `t` yields `A + t • B`. -/
@[simp, grind =] lemma rankOneLineAffineMap_apply {m n : Type*} (A B : Matrix m n ℝ) (t : ℝ) :
    rankOneLineAffineMap A B t = A + t • B := by
  rw [rankOneLineAffineMap, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]

/-- A matrix integrand $W : \mathbb{R}^{m \times n} \to \mathbb{R}$ is *rank-one convex* if along
every line $t \mapsto A + t X$ directed by a matrix $X$ of rank at most $1$, the scalar restriction
is convex on $\mathbb{R}$. -/
def IsRankOneConvex {m n : Type*} [Fintype n] (W : Matrix m n ℝ → ℝ) : Prop :=
  ∀ A X : Matrix m n ℝ, X.rank ≤ 1 → ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (A + t • X))

/-- Characterization of `Matrix.IsRankOneConvex` by convexity along all rank-at-most-one lines. -/
@[simp, grind =] lemma isRankOneConvex_iff {m n : Type*} [Fintype n] {W : Matrix m n ℝ → ℝ} :
    IsRankOneConvex W ↔
      ∀ A X : Matrix m n ℝ, X.rank ≤ 1 → ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (A + t • X)) := Iff.rfl

/-- An integrand $W : \mathbb{R}^{n \times n} \to \mathbb{R}$ is *symmetric rank-one convex* if for
every symmetric matrix $A \in \mathbb{R}^{n \times n}$ and vector $v \in \mathbb{R}^n$, the scalar
restriction $t \mapsto W(A + t(v \otimes v))$ is convex on $\mathbb{R}$. -/
def IsSymmRankOneConvex {n : Type*} (W : Matrix n n ℝ → ℝ) : Prop :=
  ∀ (A : Matrix n n ℝ), A.IsSymm → ∀ v : n → ℝ,
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (A + t • Matrix.vecMulVec v v))

/-- Characterization of `Matrix.IsSymmRankOneConvex` by convexity along symmetric rank-one lines
$t \mapsto A + t(v \otimes v)$. -/
@[simp, grind =] lemma isSymmRankOneConvex_iff {n : Type*} {W : Matrix n n ℝ → ℝ} :
    IsSymmRankOneConvex W ↔
      ∀ (A : Matrix n n ℝ), A.IsSymm → ∀ v : n → ℝ,
        ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (A + t • Matrix.vecMulVec v v)) := Iff.rfl

/-- Characterization of `Matrix.IsRankOneConvex` via outer-product lines $A + t(a \otimes b)$. -/
theorem isRankOneConvex_iff_vecMulVec {m n : Type*} [Fintype n] {W : Matrix m n ℝ → ℝ} :
    IsRankOneConvex W ↔
      ∀ (A : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ),
        ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (A + t • Matrix.vecMulVec a b)) := by
  constructor
  · intro hW A a b
    exact hW A (Matrix.vecMulVec a b) (Matrix.rank_vecMulVec_le a b)
  · intro hW A X hX
    obtain ⟨a, b, rfl⟩ := rank_le_one_iff_exists_vecMulVec.mp hX
    exact hW A a b

/-- Restricting a rank-one convex integrand to any outer-product line $t \mapsto A + t(a \otimes b)$
yields a globally convex scalar function. -/
lemma IsRankOneConvex.convexOn_vecMulVec {m n : Type*} [Fintype n] {W : Matrix m n ℝ → ℝ}
    (hW : IsRankOneConvex W) (A : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ W (A + t • Matrix.vecMulVec a b)) :=
  isRankOneConvex_iff_vecMulVec.mp hW A a b

/-- Every globally convex integrand on `Matrix m n ℝ` is rank-one convex. -/
theorem _root_.ConvexOn.isRankOneConvex {m n : Type*} [Fintype n]
    {W : Matrix m n ℝ → ℝ} (hW : ConvexOn ℝ Set.univ W) :
    IsRankOneConvex W :=
  fun A X _ ↦ by simpa [Function.comp_def] using hW.comp_affineMap (rankOneLineAffineMap A X)

/-- Constant integrands on `Matrix m n ℝ` are rank-one convex. -/
theorem isRankOneConvex_const {m n : Type*} [Fintype n] (c : ℝ) :
    IsRankOneConvex (fun _ : Matrix m n ℝ ↦ c) := fun _ _ _ ↦ convexOn_const c convex_univ

/-- Rank-one convex integrands are closed under addition. -/
theorem IsRankOneConvex.add {m n : Type*} [Fintype n] {W₁ W₂ : Matrix m n ℝ → ℝ}
    (hW₁ : IsRankOneConvex W₁) (hW₂ : IsRankOneConvex W₂) :
    IsRankOneConvex (fun A ↦ W₁ A + W₂ A) := fun A X hX ↦ (hW₁ A X hX).add (hW₂ A X hX)

/-- Rank-one convex integrands are closed under multiplication by nonnegative scalars. -/
theorem IsRankOneConvex.smul {m n : Type*} [Fintype n] {W : Matrix m n ℝ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hW : IsRankOneConvex W) :
    IsRankOneConvex (fun A ↦ c * W A) := fun A X hX ↦ (hW A X hX).smul hc

private lemma IsRankOneConvex.comp_of_map_vecMulVec {m n m' n' : Type*} [Fintype n] [Fintype n']
    {W : Matrix m n ℝ → ℝ} (hW : IsRankOneConvex W) (Φ : Matrix m' n' ℝ → Matrix m n ℝ)
    (hΦ : ∀ (A : Matrix m' n' ℝ) (a : m' → ℝ) (b : n' → ℝ),
      ∃ (a' : m → ℝ) (b' : n → ℝ), ∀ t : ℝ,
        Φ (A + t • Matrix.vecMulVec a b) = Φ A + t • Matrix.vecMulVec a' b') :
    IsRankOneConvex (fun A ↦ W (Φ A)) := by
  rw [isRankOneConvex_iff_vecMulVec]
  intro A a b
  obtain ⟨a', b', hline⟩ := hΦ A a b
  refine (hW.convexOn_vecMulVec (Φ A) a' b').congr fun t _ ↦ ?_
  dsimp only
  rw [hline t]

/-- Rank-one convexity is invariant under right matrix translation $A \mapsto A + A_0$. -/
theorem IsRankOneConvex.comp_add_right {m n : Type*} [Fintype n] {W : Matrix m n ℝ → ℝ}
    (hW : IsRankOneConvex W) (A₀ : Matrix m n ℝ) :
    IsRankOneConvex (fun A ↦ W (A + A₀)) := by
  refine hW.comp_of_map_vecMulVec (fun A ↦ A + A₀) fun A a b ↦ ⟨a, b, fun t ↦ ?_⟩
  abel

/-- Rank-one convexity is invariant under left matrix translation $A \mapsto A_0 + A$. -/
theorem IsRankOneConvex.comp_add_left {m n : Type*} [Fintype n] {W : Matrix m n ℝ → ℝ}
    (hW : IsRankOneConvex W) (A₀ : Matrix m n ℝ) :
    IsRankOneConvex (fun A ↦ W (A₀ + A)) := by
  refine hW.comp_of_map_vecMulVec (fun A ↦ A₀ + A) fun A a b ↦ ⟨a, b, fun t ↦ ?_⟩
  rw [add_assoc]

/-- Rank-one convexity is invariant under matrix transposition. -/
theorem IsRankOneConvex.comp_transpose {m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix n m ℝ → ℝ} (hW : IsRankOneConvex W) :
    IsRankOneConvex (fun A : Matrix m n ℝ ↦ W Aᵀ) := by
  refine hW.comp_of_map_vecMulVec Matrix.transpose fun A a b ↦ ⟨b, a, fun t ↦ ?_⟩
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_vecMulVec]

/-- Rank-one convexity is invariant under left multiplication by a fixed matrix $P$. -/
theorem IsRankOneConvex.comp_mul_left {l m n : Type*} [Fintype m] [Fintype n]
    {W : Matrix l n ℝ → ℝ} (hW : IsRankOneConvex W) (P : Matrix l m ℝ) :
    IsRankOneConvex (fun A : Matrix m n ℝ ↦ W (P * A)) := by
  refine hW.comp_of_map_vecMulVec (fun A ↦ P * A) fun A a b ↦ ⟨P *ᵥ a, b, fun t ↦ ?_⟩
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec]

/-- Rank-one convexity is invariant under right multiplication by a fixed matrix $Q$. -/
theorem IsRankOneConvex.comp_mul_right {m n p : Type*} [Fintype n] [Fintype p]
    {W : Matrix m p ℝ → ℝ} (hW : IsRankOneConvex W) (Q : Matrix n p ℝ) :
    IsRankOneConvex (fun A : Matrix m n ℝ ↦ W (A * Q)) := by
  refine hW.comp_of_map_vecMulVec (fun A ↦ A * Q) fun A a b ↦ ⟨a, b ᵥ* Q, fun t ↦ ?_⟩
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul]

/-- Every rank-one convex integrand on $n \times n$ real matrices is symmetric rank-one convex. -/
theorem IsRankOneConvex.isSymmRankOneConvex {n : Type*} [Fintype n] {W : Matrix n n ℝ → ℝ}
    (hW : IsRankOneConvex W) :
    IsSymmRankOneConvex W := fun A _ v ↦ hW.convexOn_vecMulVec A v v

private lemma convexOn_univ_affine (c₀ c₁ : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ c₀ + t * c₁) :=
  (convexOn_const c₀ convex_univ).add ((LinearMap.mulRight ℝ c₁).convexOn convex_univ)

/-- The determinant $A \mapsto \det A$ on $n \times n$ real matrices is rank-one convex for any
finite index type $n$. -/
theorem isRankOneConvex_det {n : Type*} [Fintype n] [DecidableEq n] :
    IsRankOneConvex (fun A : Matrix n n ℝ ↦ A.det) := by
  rw [isRankOneConvex_iff_vecMulVec]
  intro A a b
  refine (convexOn_univ_affine A.det (∑ i, ∑ j, A.adjugate j i * a i * b j)).congr fun t _ ↦ ?_
  exact (det_add_smul_vecMulVec_adjugate A a b t).symm

/-- The negated determinant $A \mapsto -\det A$ on $n \times n$ real matrices is rank-one convex
for any finite index type $n$. -/
theorem isRankOneConvex_neg_det {n : Type*} [Fintype n] [DecidableEq n] :
    IsRankOneConvex (fun A : Matrix n n ℝ ↦ -A.det) := by
  rw [isRankOneConvex_iff_vecMulVec]
  intro A a b
  refine (convexOn_univ_affine (-A.det)
    (-(∑ i, ∑ j, A.adjugate j i * a i * b j))).congr fun t _ ↦ ?_
  dsimp only
  rw [det_add_smul_vecMulVec_adjugate]
  ring

private lemma convexOn_add_mul_sq (u w : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (u + t * w) ^ 2) := by
  simpa [Function.comp_def, AffineMap.lineMap_apply_module', add_comm] using
    (even_two.convexOn_pow (𝕜 := ℝ)).comp_affineMap (AffineMap.lineMap u (u + w))

private lemma not_convexOn_neg_sq : ¬ ConvexOn ℝ Set.univ (fun t : ℝ ↦ -(t ^ 2)) := by
  intro h
  have hle := h.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  norm_num at hle

/-- Any squared entry $A \mapsto A_{ij}^2$ on `Matrix m n ℝ` is rank-one convex. -/
lemma isRankOneConvex_sq_apply {m n : Type*} [Fintype n] (i : m) (j : n) :
    IsRankOneConvex (fun A : Matrix m n ℝ ↦ A i j ^ 2) :=
  fun A X _ ↦ (convexOn_add_mul_sq (A i j) (X i j)).congr fun _ _ ↦ rfl

/-- Any negated squared entry $A \mapsto -A_{ij}^2$ on `Matrix m n ℝ` fails rank-one convexity. -/
lemma not_isRankOneConvex_neg_sq_apply {m n : Type*} [Fintype n] (i : m) (j : n) :
    ¬ IsRankOneConvex (fun A : Matrix m n ℝ ↦ -A i j ^ 2) := fun h ↦
  not_convexOn_neg_sq <| (h.convexOn_vecMulVec 0 (fun _ ↦ 1) (fun _ ↦ 1)).congr fun t _ ↦ by
    simp [Matrix.vecMulVec_apply]

/-- Positive non-vacuity witness for `Matrix.IsRankOneConvex` on nonempty matrix spaces. -/
theorem exists_isRankOneConvex {m n : Type*} [Nonempty m] [Nonempty n] [Fintype n] :
    ∃ W : Matrix m n ℝ → ℝ, IsRankOneConvex W := by
  obtain ⟨i⟩ := ‹Nonempty m›
  obtain ⟨j⟩ := ‹Nonempty n›
  exact ⟨fun A ↦ A i j ^ 2, isRankOneConvex_sq_apply i j⟩

/-- Negative non-tautology witness for `Matrix.IsRankOneConvex` on nonempty matrix spaces. -/
theorem exists_not_isRankOneConvex {m n : Type*} [Nonempty m] [Nonempty n] [Fintype n] :
    ∃ W : Matrix m n ℝ → ℝ, ¬ IsRankOneConvex W := by
  obtain ⟨i⟩ := ‹Nonempty m›
  obtain ⟨j⟩ := ‹Nonempty n›
  exact ⟨fun A ↦ -A i j ^ 2, not_isRankOneConvex_neg_sq_apply i j⟩

/-- Positive non-vacuity witness for `Matrix.IsSymmRankOneConvex` on nonempty square matrix
spaces. -/
theorem exists_isSymmRankOneConvex {n : Type*} [Nonempty n] :
    ∃ W : Matrix n n ℝ → ℝ, IsSymmRankOneConvex W := by
  obtain ⟨i⟩ := ‹Nonempty n›
  exact ⟨fun A ↦ A i i ^ 2, fun A _ v ↦
    (convexOn_add_mul_sq (A i i) (Matrix.vecMulVec v v i i)).congr fun _ _ ↦ rfl⟩

/-- Negative non-tautology witness for `Matrix.IsSymmRankOneConvex` on nonempty square matrix
spaces. -/
theorem exists_not_isSymmRankOneConvex {n : Type*} [Nonempty n] :
    ∃ W : Matrix n n ℝ → ℝ, ¬ IsSymmRankOneConvex W := by
  obtain ⟨i⟩ := ‹Nonempty n›
  refine ⟨fun A ↦ -A i i ^ 2, fun h ↦ not_convexOn_neg_sq <|
    (h 0 Matrix.isSymm_zero (fun _ ↦ 1)).congr fun t _ ↦ by simp [Matrix.vecMulVec_apply]⟩

private lemma convexOn_univ_iff_deriv2_nonneg {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) :
    ConvexOn ℝ Set.univ g ↔ ∀ t : ℝ, 0 ≤ deriv (deriv g) t := by
  constructor
  · intro hconv t
    have hmono : Monotone (deriv g) := fun x y hxy ↦
      hconv.monotoneOn_deriv (fun z _ ↦ hg z) (Set.mem_univ x) (Set.mem_univ y) hxy
    exact hmono.deriv_nonneg
  · exact convexOn_univ_of_deriv2_nonneg hg hg'

/-- **Legendre–Hadamard Second-Variation Characterization of Rank-One Convexity**:
if along every rank-one line $g(s) = W(A + s(a \otimes b))$ both $g$ and $\mathrm{deriv}\, g$ are
differentiable on $\mathbb{R}$, then $W$ is rank-one convex if and only if
$0 \le \mathrm{deriv}(\mathrm{deriv}\, g)\, 0$ for all $A \in \mathbb{R}^{m \times n}$,
$a \in \mathbb{R}^m$, and $b \in \mathbb{R}^n$. -/
theorem isRankOneConvex_iff_deriv2_nonneg {m n : Type*} [Fintype n]
    {W : Matrix m n ℝ → ℝ}
    (hW₁ : ∀ (A : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ),
      Differentiable ℝ (fun s : ℝ ↦ W (A + s • Matrix.vecMulVec a b)))
    (hW₂ : ∀ (A : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ),
      Differentiable ℝ (deriv (fun s : ℝ ↦ W (A + s • Matrix.vecMulVec a b)))) :
    IsRankOneConvex W ↔
      ∀ (A : Matrix m n ℝ) (a : m → ℝ) (b : n → ℝ),
        0 ≤ deriv (deriv (fun s : ℝ ↦ W (A + s • Matrix.vecMulVec a b))) 0 := by
  rw [isRankOneConvex_iff_vecMulVec]
  constructor
  · intro hconv A a b
    exact (convexOn_univ_iff_deriv2_nonneg (hW₁ A a b) (hW₂ A a b)).mp (hconv A a b) 0
  · intro h0 A a b
    rw [convexOn_univ_iff_deriv2_nonneg (hW₁ A a b) (hW₂ A a b)]
    intro t
    let g : ℝ → ℝ := fun s ↦ W (A + s • Matrix.vecMulVec a b)
    have hshift : (fun s : ℝ ↦ W ((A + t • Matrix.vecMulVec a b) + s • Matrix.vecMulVec a b)) =
        fun s : ℝ ↦ g (s + t) := by
      ext s
      dsimp only [g]
      rw [add_comm s t, add_smul, ← add_assoc]
    have hd1 : deriv (fun s : ℝ ↦ g (s + t)) = fun s : ℝ ↦ deriv g (s + t) := by
      ext s
      exact deriv_comp_add_const g t s
    have hd2 : deriv (deriv (fun s : ℝ ↦ g (s + t))) 0 = deriv (deriv g) t := by
      rw [hd1, deriv_comp_add_const (deriv g) t 0, zero_add]
    have hnonneg := h0 (A + t • Matrix.vecMulVec a b) a b
    rwa [hshift, hd2] at hnonneg

end RankOneConvexity

end Matrix
