/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant

/-!
# Loewner-Order Log-Determinant Monotonicity and Subadditivity

For finite-dimensional Hermitian positive-semidefinite matrices over an `RCLike` scalar field `𝕜`
(`ℝ` or `ℂ`), this module develops the Loewner-order monotonicity, determinant submultiplicativity,
and Alexanderian–Saibaba subadditivity inequalities for the regularized log-determinant
`A ↦ Real.log (RCLike.re (1 + A).det)` and its real specialization `A ↦ Real.log (1 + A).det`:

1. Positivity, unit lower bounds, and nonnegativity of `Real.log (RCLike.re (1 + A).det)` and
   `Real.log (1 + A).det` for positive-semidefinite `A`.
2. Loewner monotonicity of `(1 + ·).det` and `Real.log (1 + ·).det` under `B.PosSemidef` and
   `B ≤ A`.
3. Determinant submultiplicativity `re (1 + A).det ≤ re (1 + B).det * re (1 + (A - B)).det`,
   Alexanderian–Saibaba Loewner difference subadditivity
   `0 ≤ log re (1 + A).det - log re (1 + B).det ≤ log re (1 + (A - B)).det` (and absolute-value
   form), sum subadditivity on the positive-semidefinite cone, two-sided Loewner perturbation
   bounds, and rectangular congruence and contractive compression bounds for `U * A * Uᴴ` and
   `U * A * Uᵀ`.
4. Concrete `Fin 2` witnesses establishing equality attainment, nontrivial orthogonal-support
   attainment, strict diagonal and non-commuting separation, and sharpness of both `B ≤ A` and
   `B.PosSemidef`.

## Main declarations

- **Positivity & monotonicity**: `Matrix.PosSemidef.one_le_re_det_one_add`,
  `Matrix.PosSemidef.re_det_one_add_pos`, `Matrix.PosSemidef.one_le_det_one_add_real`,
  `Matrix.PosSemidef.det_one_add_pos`, `Matrix.PosSemidef.log_re_det_one_add_nonneg`,
  `Matrix.PosSemidef.log_det_one_add_nonneg`,
  `Matrix.PosSemidef.re_det_one_add_le_re_det_one_add`,
  `Matrix.PosSemidef.det_one_add_le_det_one_add`,
  `Matrix.PosSemidef.log_re_det_one_add_le_log_re_det_one_add`,
  `Matrix.PosSemidef.log_det_one_add_le_log_det_one_add`.
- **Subadditivity & perturbation (Alexanderian–Saibaba)**:
  `Matrix.PosSemidef.re_det_one_add_le_mul`, `Matrix.PosSemidef.det_one_add_le_mul`,
  `Matrix.PosSemidef.log_re_det_one_add_sub_le`, `Matrix.PosSemidef.log_det_one_add_sub_le`,
  `Matrix.PosSemidef.abs_log_re_det_one_add_sub_le`,
  `Matrix.PosSemidef.abs_log_det_one_add_sub_le`, `Matrix.PosSemidef.re_det_one_add_add_le_mul`,
  `Matrix.PosSemidef.det_one_add_add_le_mul`, `Matrix.PosSemidef.log_re_det_one_add_add_le`,
  `Matrix.PosSemidef.log_det_one_add_add_le`,
  `Matrix.PosSemidef.abs_log_re_det_one_add_sub_le_of_le_add`,
  `Matrix.PosSemidef.abs_log_det_one_add_sub_le_of_le_add`.
- **Congruence & contraction variants**: `Matrix.PosSemidef.abs_log_re_det_one_add_conj_sub_le`,
  `Matrix.PosSemidef.abs_log_det_one_add_conj_sub_le`,
  `Matrix.PosSemidef.re_det_one_add_conj_le`, `Matrix.PosSemidef.det_one_add_conj_le`,
  `Matrix.PosSemidef.log_re_det_one_add_conj_le`, `Matrix.PosSemidef.log_det_one_add_conj_le`,
  `Matrix.PosSemidef.abs_log_re_det_one_add_conj_sub_le_of_le_one`,
  `Matrix.PosSemidef.abs_log_det_one_add_conj_sub_le_of_le_one`.
- **Witnesses (`Fin 2`)**: `Matrix.log_det_one_add_sub_attainment_fin_two`,
  `Matrix.log_det_one_add_sub_nontrivial_attainment_fin_two`,
  `Matrix.log_det_one_add_sub_strict_fin_two`,
  `Matrix.log_det_one_add_sub_noncomm_strict_fin_two`,
  `Matrix.not_log_det_one_add_sub_nonneg_of_not_le_fin_two`,
  `Matrix.not_log_det_one_add_sub_le_of_not_le_fin_two`,
  `Matrix.not_log_det_one_add_sub_le_of_not_posSemidef_fin_two`.
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

/-! ### Positivity, Lower Bounds, and Loewner Monotonicity -/

section MonotonicityRCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For a positive-semidefinite matrix `A` over `𝕜`, `1 ≤ RCLike.re (1 + A).det`. -/
theorem PosSemidef.one_le_re_det_one_add {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    1 ≤ RCLike.re (1 + A).det := by
  simpa using RCLike.re_le_re hA.one_le_det_one_add

/-- For a positive-semidefinite matrix `A` over `𝕜`, `0 < RCLike.re (1 + A).det`. -/
theorem PosSemidef.re_det_one_add_pos {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    0 < RCLike.re (1 + A).det :=
  zero_lt_one.trans_le hA.one_le_re_det_one_add

/-- For a positive-semidefinite matrix `A` over `𝕜`, `0 ≤ Real.log (RCLike.re (1 + A).det)`. -/
theorem PosSemidef.log_re_det_one_add_nonneg {A : Matrix ι ι 𝕜} (hA : A.PosSemidef) :
    0 ≤ Real.log (RCLike.re (1 + A).det) :=
  Real.log_nonneg hA.one_le_re_det_one_add

/-- Loewner monotonicity of `A ↦ RCLike.re (1 + A).det` on positive-semidefinite matrices:
if `B` is positive semidefinite and `B ≤ A`, then
`RCLike.re (1 + B).det ≤ RCLike.re (1 + A).det`. -/
theorem PosSemidef.re_det_one_add_le_re_det_one_add {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    RCLike.re (1 + B).det ≤ RCLike.re (1 + A).det := by
  have h1B : (1 + B).PosSemidef := (PosDef.one.add_posSemidef hB).posSemidef
  exact RCLike.re_le_re (h1B.det_le_det (add_le_add le_rfl hBA))

/-- Loewner monotonicity of `A ↦ Real.log (RCLike.re (1 + A).det)` on positive-semidefinite
matrices: if `B` is positive semidefinite and `B ≤ A`, then
`Real.log (RCLike.re (1 + B).det) ≤ Real.log (RCLike.re (1 + A).det)`. -/
theorem PosSemidef.log_re_det_one_add_le_log_re_det_one_add {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    Real.log (RCLike.re (1 + B).det) ≤ Real.log (RCLike.re (1 + A).det) :=
  Real.log_le_log hB.re_det_one_add_pos (hB.re_det_one_add_le_re_det_one_add hBA)

end MonotonicityRCLike

section MonotonicityReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real positive-semidefinite matrix `A`, `1 ≤ (1 + A).det`. -/
theorem PosSemidef.one_le_det_one_add_real {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    1 ≤ (1 + A).det :=
  hA.one_le_det_one_add

/-- For a real positive-semidefinite matrix `A`, `0 < (1 + A).det`. -/
theorem PosSemidef.det_one_add_pos {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 < (1 + A).det :=
  zero_lt_one.trans_le hA.one_le_det_one_add_real

/-- For a real positive-semidefinite matrix `A`, `0 ≤ Real.log (1 + A).det`. -/
theorem PosSemidef.log_det_one_add_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    0 ≤ Real.log (1 + A).det :=
  Real.log_nonneg hA.one_le_det_one_add_real

/-- Loewner monotonicity of `A ↦ (1 + A).det` on real positive-semidefinite matrices:
if `B` is positive semidefinite and `B ≤ A`, then `(1 + B).det ≤ (1 + A).det`. -/
theorem PosSemidef.det_one_add_le_det_one_add {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    (1 + B).det ≤ (1 + A).det := by
  simpa only [RCLike.re_to_real] using hB.re_det_one_add_le_re_det_one_add hBA

/-- Loewner monotonicity of `A ↦ Real.log (1 + A).det` on real positive-semidefinite matrices:
if `B` is positive semidefinite and `B ≤ A`, then
`Real.log (1 + B).det ≤ Real.log (1 + A).det`. -/
theorem PosSemidef.log_det_one_add_le_log_det_one_add {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    Real.log (1 + B).det ≤ Real.log (1 + A).det := by
  simpa only [RCLike.re_to_real] using hB.log_re_det_one_add_le_log_re_det_one_add hBA

end MonotonicityReal

/-! ### Alexanderian–Saibaba Loewner Subadditivity -/

section SubadditivityRCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- Determinant submultiplicativity for `1 + ·` in the Loewner order: if `B` is positive
semidefinite and `B ≤ A`, then
`RCLike.re (1 + A).det ≤ RCLike.re (1 + B).det * RCLike.re (1 + (A - B)).det`. -/
theorem PosSemidef.re_det_one_add_le_mul {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    RCLike.re (1 + A).det ≤ RCLike.re (1 + B).det * RCLike.re (1 + (A - B)).det := by
  have hAB : (A - B).PosSemidef := Matrix.le_iff.mp hBA
  have hA : A.PosSemidef := sub_add_cancel A B ▸ hAB.add hB
  have h1B : (1 + B).PosDef := PosDef.one.add_posSemidef hB
  have h1A : (1 + A).PosDef := PosDef.one.add_posSemidef hA
  have h1AB : (1 + (A - B)).PosDef := PosDef.one.add_posSemidef hAB
  let E : Matrix ι ι 𝕜 := CFC.sqrt (A - B)
  have hE_psd : E.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (A - B))
  have hE_herm : E.IsHermitian := hE_psd.isHermitian
  have hEE : E * E = A - B := CFC.sqrt_mul_sqrt_self (A - B) hAB.nonneg
  have h1_le_1B : (1 : Matrix ι ι 𝕜) ≤ 1 + B :=
    Matrix.le_iff.mpr (by simpa only [add_sub_cancel_left] using hB)
  have hinv_le : (1 + B)⁻¹ ≤ (1 : Matrix ι ι 𝕜) := by
    simpa only [inv_one] using PosDef.one.inv_le_inv h1_le_1B
  let M : Matrix ι ι 𝕜 := E * (1 + B)⁻¹ * E
  have hM_psd : M.PosSemidef := by
    simpa only [M, hE_herm.eq] using h1B.inv.posSemidef.mul_mul_conjTranspose_same E
  have hM_le : M ≤ A - B := by
    rw [Matrix.le_iff]
    have hsub : A - B - M = E * (1 - (1 + B)⁻¹) * Eᴴ := by
      simp only [M, ← hEE, hE_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    exact hsub ▸ (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same E
  have h1M : (1 + M).PosDef := PosDef.one.add_posSemidef hM_psd
  have h1M_det_le : (1 + M).det ≤ (1 + (A - B)).det :=
    h1M.posSemidef.det_le_det (add_le_add le_rfl hM_le)
  let _ : Invertible (1 + B) := h1B.isUnit.invertible
  have hfac : 1 + A = (1 + B) * (1 + (1 + B)⁻¹ * (E * E)) := by
    rw [hEE, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible,
      Matrix.one_mul, add_assoc, add_sub_cancel]
  have hdet_eq : (1 + A).det = (1 + B).det * (1 + M).det := by
    rw [hfac, det_mul, ← Matrix.mul_assoc, Matrix.det_one_add_mul_comm ((1 + B)⁻¹ * E) E,
      ← Matrix.mul_assoc]
  have hdet_re : RCLike.re (1 + A).det = RCLike.re (1 + B).det * RCLike.re (1 + M).det := by
    apply RCLike.ofReal_injective (K := 𝕜)
    rw [RCLike.ofReal_mul, h1A.isHermitian.ofReal_re_det, h1B.isHermitian.ofReal_re_det,
      h1M.isHermitian.ofReal_re_det, hdet_eq]
  rw [hdet_re]
  exact mul_le_mul_of_nonneg_left (RCLike.re_le_re h1M_det_le) hB.re_det_one_add_pos.le

/-- **Alexanderian–Saibaba Loewner subadditivity theorem**: if `B` is positive semidefinite and
`B ≤ A`, then
`0 ≤ Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det) ≤
Real.log (RCLike.re (1 + (A - B)).det)`. -/
theorem PosSemidef.log_re_det_one_add_sub_le {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    0 ≤ Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det) ∧
      Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det) ≤
        Real.log (RCLike.re (1 + (A - B)).det) := by
  have hAB : (A - B).PosSemidef := Matrix.le_iff.mp hBA
  have hA : A.PosSemidef := sub_add_cancel A B ▸ hAB.add hB
  refine ⟨sub_nonneg.mpr (hB.log_re_det_one_add_le_log_re_det_one_add hBA), ?_⟩
  have hlog := Real.log_le_log hA.re_det_one_add_pos (hB.re_det_one_add_le_mul hBA)
  rw [Real.log_mul hB.re_det_one_add_pos.ne' hAB.re_det_one_add_pos.ne'] at hlog
  linarith

/-- Absolute-value form of **Alexanderian–Saibaba Loewner subadditivity**: if `B` is positive
semidefinite and `B ≤ A`, then
`|Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det)| ≤
Real.log (RCLike.re (1 + (A - B)).det)`. -/
theorem PosSemidef.abs_log_re_det_one_add_sub_le {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    |Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det)| ≤
      Real.log (RCLike.re (1 + (A - B)).det) := by
  have h := hB.log_re_det_one_add_sub_le hBA
  rw [abs_of_nonneg h.1]
  exact h.2

/-- Determinant submultiplicativity for `1 + ·` on positive-semidefinite matrices: for `A, B ≥ 0`,
`RCLike.re (1 + (A + B)).det ≤ RCLike.re (1 + A).det * RCLike.re (1 + B).det`. -/
theorem PosSemidef.re_det_one_add_add_le_mul {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    RCLike.re (1 + (A + B)).det ≤ RCLike.re (1 + A).det * RCLike.re (1 + B).det := by
  have hle : B ≤ A + B := Matrix.le_iff.mpr (by simpa only [add_sub_cancel_right] using hA)
  simpa only [add_sub_cancel_right, mul_comm] using hB.re_det_one_add_le_mul hle

/-- Sum subadditivity of `A ↦ Real.log (RCLike.re (1 + A).det)` on the positive-semidefinite cone:
for `A, B ≥ 0`,
`Real.log (RCLike.re (1 + (A + B)).det) ≤
Real.log (RCLike.re (1 + A).det) + Real.log (RCLike.re (1 + B).det)`. -/
theorem PosSemidef.log_re_det_one_add_add_le {A B : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Real.log (RCLike.re (1 + (A + B)).det) ≤
      Real.log (RCLike.re (1 + A).det) + Real.log (RCLike.re (1 + B).det) := by
  have hle : B ≤ A + B := Matrix.le_iff.mpr (by simpa only [add_sub_cancel_right] using hA)
  have hsub := (hB.log_re_det_one_add_sub_le hle).2
  rw [add_sub_cancel_right] at hsub
  linarith

/-- Two-sided Loewner perturbation bound: if `A, B, C` are positive semidefinite with `A ≤ B + C`
and `B ≤ A + C`, then
`|Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det)| ≤
Real.log (RCLike.re (1 + C).det)`. -/
theorem PosSemidef.abs_log_re_det_one_add_sub_le_of_le_add {A B C : Matrix ι ι 𝕜}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hABC : A ≤ B + C) (hBAC : B ≤ A + C) :
    |Real.log (RCLike.re (1 + A).det) - Real.log (RCLike.re (1 + B).det)| ≤
      Real.log (RCLike.re (1 + C).det) := by
  have h1 := (hA.log_re_det_one_add_le_log_re_det_one_add hABC).trans
    (hB.log_re_det_one_add_add_le hC)
  have h2 := (hB.log_re_det_one_add_le_log_re_det_one_add hBAC).trans
    (hA.log_re_det_one_add_add_le hC)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SubadditivityRCLike

section SubadditivityReal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Determinant submultiplicativity for `1 + ·` in the Loewner order over `ℝ`: if `B` is positive
semidefinite and `B ≤ A`, then `(1 + A).det ≤ (1 + B).det * (1 + (A - B)).det`. -/
theorem PosSemidef.det_one_add_le_mul {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    (1 + A).det ≤ (1 + B).det * (1 + (A - B)).det := by
  simpa only [RCLike.re_to_real] using hB.re_det_one_add_le_mul hBA

/-- **Alexanderian–Saibaba Loewner subadditivity theorem** over `ℝ`: if `B` is positive
semidefinite and `B ≤ A`, then
`0 ≤ Real.log (1 + A).det - Real.log (1 + B).det ≤ Real.log (1 + (A - B)).det`. -/
theorem PosSemidef.log_det_one_add_sub_le {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    0 ≤ Real.log (1 + A).det - Real.log (1 + B).det ∧
      Real.log (1 + A).det - Real.log (1 + B).det ≤ Real.log (1 + (A - B)).det := by
  simpa only [RCLike.re_to_real] using hB.log_re_det_one_add_sub_le hBA

/-- Absolute-value form of **Alexanderian–Saibaba Loewner subadditivity** over `ℝ`: if `B` is
positive semidefinite and `B ≤ A`, then
`|Real.log (1 + A).det - Real.log (1 + B).det| ≤ Real.log (1 + (A - B)).det`. -/
theorem PosSemidef.abs_log_det_one_add_sub_le {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) :
    |Real.log (1 + A).det - Real.log (1 + B).det| ≤ Real.log (1 + (A - B)).det := by
  simpa only [RCLike.re_to_real] using hB.abs_log_re_det_one_add_sub_le hBA

/-- Determinant submultiplicativity for `1 + ·` on real positive-semidefinite matrices: for
`A, B ≥ 0`, `(1 + (A + B)).det ≤ (1 + A).det * (1 + B).det`. -/
theorem PosSemidef.det_one_add_add_le_mul {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (1 + (A + B)).det ≤ (1 + A).det * (1 + B).det := by
  simpa only [RCLike.re_to_real] using hA.re_det_one_add_add_le_mul hB

/-- Sum subadditivity of `A ↦ Real.log (1 + A).det` on the real positive-semidefinite cone:
for `A, B ≥ 0`, `Real.log (1 + (A + B)).det ≤ Real.log (1 + A).det + Real.log (1 + B).det`. -/
theorem PosSemidef.log_det_one_add_add_le {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Real.log (1 + (A + B)).det ≤ Real.log (1 + A).det + Real.log (1 + B).det := by
  simpa only [RCLike.re_to_real] using hA.log_re_det_one_add_add_le hB

/-- Two-sided Loewner perturbation bound over `ℝ`: if `A, B, C` are positive semidefinite with
`A ≤ B + C` and `B ≤ A + C`, then
`|Real.log (1 + A).det - Real.log (1 + B).det| ≤ Real.log (1 + C).det`. -/
theorem PosSemidef.abs_log_det_one_add_sub_le_of_le_add {A B C : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (hC : C.PosSemidef)
    (hABC : A ≤ B + C) (hBAC : B ≤ A + C) :
    |Real.log (1 + A).det - Real.log (1 + B).det| ≤ Real.log (1 + C).det := by
  simpa only [RCLike.re_to_real] using hA.abs_log_re_det_one_add_sub_le_of_le_add hB hC hABC hBAC

end SubadditivityReal

/-! ### Congruence and Contractive Compression Bounds -/

section CongruenceRCLike

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Congruence variant of **Alexanderian–Saibaba Loewner subadditivity**: for any `B ≥ 0` with
`B ≤ A` and any rectangular matrix `U : Matrix κ ι 𝕜`,
`|Real.log (RCLike.re (1 + U * A * Uᴴ).det) - Real.log (RCLike.re (1 + U * B * Uᴴ).det)| ≤
Real.log (RCLike.re (1 + U * (A - B) * Uᴴ).det)`. -/
theorem PosSemidef.abs_log_re_det_one_add_conj_sub_le {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) (U : Matrix κ ι 𝕜) :
    |Real.log (RCLike.re (1 + U * A * Uᴴ).det) -
        Real.log (RCLike.re (1 + U * B * Uᴴ).det)| ≤
      Real.log (RCLike.re (1 + U * (A - B) * Uᴴ).det) := by
  have hUB : (U * B * Uᴴ).PosSemidef := hB.mul_mul_conjTranspose_same U
  have hdiff : U * A * Uᴴ - U * B * Uᴴ = U * (A - B) * Uᴴ := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
  have hUBA : U * B * Uᴴ ≤ U * A * Uᴴ :=
    Matrix.le_iff.mpr (hdiff ▸ (Matrix.le_iff.mp hBA).mul_mul_conjTranspose_same U)
  simpa only [hdiff] using hUB.abs_log_re_det_one_add_sub_le hUBA

variable [DecidableEq ι]

/-- Contractive determinant compression: if `C` is positive semidefinite and `Uᴴ * U ≤ 1`, then
`RCLike.re (1 + U * C * Uᴴ).det ≤ RCLike.re (1 + C).det`. -/
theorem PosSemidef.re_det_one_add_conj_le {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    {U : Matrix κ ι 𝕜} (hU : Uᴴ * U ≤ 1) :
    RCLike.re (1 + U * C * Uᴴ).det ≤ RCLike.re (1 + C).det := by
  let S : Matrix ι ι 𝕜 := CFC.sqrt C
  have hS_psd : S.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)
  have hS_herm : S.IsHermitian := hS_psd.isHermitian
  have hSS : S * S = C := CFC.sqrt_mul_sqrt_self C hC.nonneg
  have hconj_psd : (S * (Uᴴ * U) * S).PosSemidef := by
    simpa only [hS_herm.eq] using (posSemidef_conjTranspose_mul_self U).mul_mul_conjTranspose_same S
  have hconj_le : S * (Uᴴ * U) * S ≤ C := by
    rw [Matrix.le_iff]
    have hsub : C - S * (Uᴴ * U) * S = S * (1 - Uᴴ * U) * Sᴴ := by
      simp only [← hSS, hS_herm.eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
    exact hsub ▸ (Matrix.le_iff.mp hU).mul_mul_conjTranspose_same S
  have hdet_eq : (1 + U * C * Uᴴ).det = (1 + S * (Uᴴ * U) * S).det := by
    calc (1 + U * C * Uᴴ).det
        = (1 + (U * S) * (S * Uᴴ)).det := by simp only [← hSS, Matrix.mul_assoc]
      _ = (1 + (S * Uᴴ) * (U * S)).det := Matrix.det_one_add_mul_comm (U * S) (S * Uᴴ)
      _ = (1 + S * (Uᴴ * U) * S).det := by simp only [Matrix.mul_assoc]
  have hdet_le : (1 + S * (Uᴴ * U) * S).det ≤ (1 + C).det :=
    (PosDef.one.add_posSemidef hconj_psd).posSemidef.det_le_det (add_le_add le_rfl hconj_le)
  rw [hdet_eq]
  exact RCLike.re_le_re hdet_le

/-- Contractive log-determinant compression: if `C` is positive semidefinite and `Uᴴ * U ≤ 1`,
then `Real.log (RCLike.re (1 + U * C * Uᴴ).det) ≤ Real.log (RCLike.re (1 + C).det)`. -/
theorem PosSemidef.log_re_det_one_add_conj_le {C : Matrix ι ι 𝕜} (hC : C.PosSemidef)
    {U : Matrix κ ι 𝕜} (hU : Uᴴ * U ≤ 1) :
    Real.log (RCLike.re (1 + U * C * Uᴴ).det) ≤ Real.log (RCLike.re (1 + C).det) :=
  Real.log_le_log (hC.mul_mul_conjTranspose_same U).re_det_one_add_pos
    (hC.re_det_one_add_conj_le hU)

/-- Contractive congruence perturbation bound: if `B` is positive semidefinite, `B ≤ A`, and
`Uᴴ * U ≤ 1`, then
`|Real.log (RCLike.re (1 + U * A * Uᴴ).det) - Real.log (RCLike.re (1 + U * B * Uᴴ).det)| ≤
Real.log (RCLike.re (1 + (A - B)).det)`. -/
theorem PosSemidef.abs_log_re_det_one_add_conj_sub_le_of_le_one {A B : Matrix ι ι 𝕜}
    (hB : B.PosSemidef) (hBA : B ≤ A) {U : Matrix κ ι 𝕜} (hU : Uᴴ * U ≤ 1) :
    |Real.log (RCLike.re (1 + U * A * Uᴴ).det) -
        Real.log (RCLike.re (1 + U * B * Uᴴ).det)| ≤
      Real.log (RCLike.re (1 + (A - B)).det) :=
  (hB.abs_log_re_det_one_add_conj_sub_le hBA U).trans
    ((Matrix.le_iff.mp hBA).log_re_det_one_add_conj_le hU)

end CongruenceRCLike

section CongruenceReal

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Congruence variant of **Alexanderian–Saibaba Loewner subadditivity** over `ℝ`: for any `B ≥ 0`
with `B ≤ A` and any rectangular matrix `U : Matrix κ ι ℝ`,
`|Real.log (1 + U * A * Uᵀ).det - Real.log (1 + U * B * Uᵀ).det| ≤
Real.log (1 + U * (A - B) * Uᵀ).det`. -/
theorem PosSemidef.abs_log_det_one_add_conj_sub_le {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) (U : Matrix κ ι ℝ) :
    |Real.log (1 + U * A * Uᵀ).det - Real.log (1 + U * B * Uᵀ).det| ≤
      Real.log (1 + U * (A - B) * Uᵀ).det := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hB.abs_log_re_det_one_add_conj_sub_le hBA U

variable [DecidableEq ι]

/-- Contractive determinant compression over `ℝ`: if `C` is positive semidefinite and
`Uᵀ * U ≤ 1`, then `(1 + U * C * Uᵀ).det ≤ (1 + C).det`. -/
theorem PosSemidef.det_one_add_conj_le {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {U : Matrix κ ι ℝ} (hU : Uᵀ * U ≤ 1) :
    (1 + U * C * Uᵀ).det ≤ (1 + C).det := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hC.re_det_one_add_conj_le (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)

/-- Contractive log-determinant compression over `ℝ`: if `C` is positive semidefinite and
`Uᵀ * U ≤ 1`, then `Real.log (1 + U * C * Uᵀ).det ≤ Real.log (1 + C).det`. -/
theorem PosSemidef.log_det_one_add_conj_le {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    {U : Matrix κ ι ℝ} (hU : Uᵀ * U ≤ 1) :
    Real.log (1 + U * C * Uᵀ).det ≤ Real.log (1 + C).det := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hC.log_re_det_one_add_conj_le (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)

/-- Contractive congruence perturbation bound over `ℝ`: if `B` is positive semidefinite, `B ≤ A`,
and `Uᵀ * U ≤ 1`, then
`|Real.log (1 + U * A * Uᵀ).det - Real.log (1 + U * B * Uᵀ).det| ≤ Real.log (1 + (A - B)).det`. -/
theorem PosSemidef.abs_log_det_one_add_conj_sub_le_of_le_one {A B : Matrix ι ι ℝ}
    (hB : B.PosSemidef) (hBA : B ≤ A) {U : Matrix κ ι ℝ} (hU : Uᵀ * U ≤ 1) :
    |Real.log (1 + U * A * Uᵀ).det - Real.log (1 + U * B * Uᵀ).det| ≤
      Real.log (1 + (A - B)).det := by
  simpa only [← conjTranspose_eq_transpose_of_trivial, RCLike.re_to_real] using
    hB.abs_log_re_det_one_add_conj_sub_le_of_le_one hBA
      (by simpa only [conjTranspose_eq_transpose_of_trivial] using hU)

end CongruenceReal

/-! ### Concrete Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma diagonal_fin_two_posSemidef (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagonal ![a, b] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> assumption

private lemma not_le_of_diag_gt {A B : Matrix (Fin 2) (Fin 2) ℝ} (i : Fin 2)
    (h : A i i < B i i) : ¬ B ≤ A := by
  intro hBA
  have hdiag := (Matrix.le_iff.mp hBA).diag_nonneg (i := i)
  rw [Matrix.sub_apply] at hdiag
  linarith

/-- Equality attainment witness on `Fin 2`: at `B = 0` and `A = diagonal ![1, 2]`, `B.PosSemidef`,
`B ≤ A`, and `Real.log (1 + A).det - Real.log (1 + B).det = Real.log (1 + (A - B)).det`. -/
theorem log_det_one_add_sub_attainment_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    B.PosSemidef ∧ B ≤ A ∧
      Real.log (1 + A).det - Real.log (1 + B).det = Real.log (1 + (A - B)).det := by
  intro B A
  have hBA : B ≤ A := by
    rw [Matrix.le_iff, sub_zero]
    exact diagonal_fin_two_posSemidef 1 2 (by norm_num) (by norm_num)
  refine ⟨PosSemidef.zero, hBA, ?_⟩
  simp [B, A]

/-- Nontrivial equality attainment witness on `Fin 2` with `B ≠ 0` and `B ≠ A`: at
`B = diagonal ![0, 1]` and `A = diagonal ![1, 1]`, `B.PosSemidef`, `B ≤ A`, `B ≠ 0`, `B ≠ A`,
and `Real.log (1 + A).det - Real.log (1 + B).det = Real.log (1 + (A - B)).det`. -/
theorem log_det_one_add_sub_nontrivial_attainment_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    B.PosSemidef ∧ B ≤ A ∧ B ≠ 0 ∧ B ≠ A ∧
      Real.log (1 + A).det - Real.log (1 + B).det = Real.log (1 + (A - B)).det := by
  intro B A
  have hB : B.PosSemidef := diagonal_fin_two_posSemidef 0 1 (by norm_num) (by norm_num)
  have hAB_eq : A - B = diagonal ![1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  have hBA : B ≤ A := Matrix.le_iff.mpr
    (hAB_eq ▸ diagonal_fin_two_posSemidef 1 0 (by norm_num) (by norm_num))
  have hB0 : B ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    norm_num [B] at h11
  have hne : B ≠ A := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [A, B] at h00
  have h1A : (1 + A).det = 4 := by
    rw [det_fin_two]; simp [A]; norm_num
  have h1B : (1 + B).det = 2 := by
    rw [det_fin_two]; simp [B]; norm_num
  have h1AB : (1 + (A - B)).det = 2 := by
    rw [det_fin_two]; simp [A, B]; norm_num
  refine ⟨hB, hBA, hB0, hne, ?_⟩
  rw [h1A, h1B, h1AB, ← Real.log_div (by norm_num) (by norm_num)]
  norm_num

/-- Strict separation witness on `Fin 2`: at `A = diagonal ![2, 2]` and `B = diagonal ![1, 1]`,
`B.PosSemidef`, `B ≤ A`, and
`0 < Real.log (1 + A).det - Real.log (1 + B).det < Real.log (1 + (A - B)).det`. -/
theorem log_det_one_add_sub_strict_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    B.PosSemidef ∧ B ≤ A ∧
      0 < Real.log (1 + A).det - Real.log (1 + B).det ∧
      Real.log (1 + A).det - Real.log (1 + B).det < Real.log (1 + (A - B)).det := by
  intro A B
  have hB : B.PosSemidef := diagonal_fin_two_posSemidef 1 1 (by norm_num) (by norm_num)
  have hAB_eq : A - B = diagonal ![1, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  have hBA : B ≤ A := Matrix.le_iff.mpr
    (hAB_eq ▸ diagonal_fin_two_posSemidef 1 1 (by norm_num) (by norm_num))
  have h1A : (1 + A).det = 9 := by
    rw [det_fin_two]; simp [A]; norm_num
  have h1B : (1 + B).det = 4 := by
    rw [det_fin_two]; simp [B]; norm_num
  have h1AB : (1 + (A - B)).det = 4 := by rw [hAB_eq]; exact h1B
  refine ⟨hB, hBA, ?_, ?_⟩
  · rw [h1A, h1B, ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  · rw [h1A, h1B, h1AB, ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Non-commuting strict separation witness on `Fin 2`: at `B = diagonal ![1, 0]` and
`A = Matrix.of (fun i j ↦ if i = j then 2 else 1)`, `B.PosSemidef`, `B ≤ A`, `A * B ≠ B * A`, and
`0 < Real.log (1 + A).det - Real.log (1 + B).det < Real.log (1 + (A - B)).det`. -/
theorem log_det_one_add_sub_noncomm_strict_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    B.PosSemidef ∧ B ≤ A ∧ A * B ≠ B * A ∧
      0 < Real.log (1 + A).det - Real.log (1 + B).det ∧
      Real.log (1 + A).det - Real.log (1 + B).det < Real.log (1 + (A - B)).det := by
  intro B A
  have hB : B.PosSemidef := diagonal_fin_two_posSemidef 1 0 (by norm_num) (by norm_num)
  have hAB_eq : A - B = vecMulVec ![1, 1] ![1, 1] + diagonal ![0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
  have hBA : B ≤ A := by
    rw [Matrix.le_iff, hAB_eq]
    exact (posSemidef_vecMulVec_self_star (![1, 1] : Fin 2 → ℝ)).add
      (diagonal_fin_two_posSemidef 0 1 (by norm_num) (by norm_num))
  have hnc : A * B ≠ B * A := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    simp [A, B, Matrix.mul_apply] at h01
  have h1A : (1 + A).det = 8 := by
    rw [det_fin_two]; simp [A]; norm_num
  have h1B : (1 + B).det = 2 := by
    rw [det_fin_two]; simp [B]; norm_num
  have h1AB : (1 + (A - B)).det = 5 := by
    rw [det_fin_two]; simp [A, B]; norm_num
  refine ⟨hB, hBA, hnc, ?_, ?_⟩
  · rw [h1A, h1B, ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_pos (by norm_num)
  · rw [h1A, h1B, h1AB, ← Real.log_div (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Sharpness witness without `B ≤ A` for the nonnegativity half: at `B = diagonal ![4, 0]` and
`A = 1`, `B.PosSemidef`, `A.PosDef`, `¬ B ≤ A`, and
`Real.log (1 + A).det - Real.log (1 + B).det < 0`. -/
theorem not_log_det_one_add_sub_nonneg_of_not_le_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    B.PosSemidef ∧ A.PosDef ∧ ¬ B ≤ A ∧
      Real.log (1 + A).det - Real.log (1 + B).det < 0 := by
  intro B A
  have hB : B.PosSemidef := diagonal_fin_two_posSemidef 4 0 (by norm_num) (by norm_num)
  have hnBA : ¬ B ≤ A := not_le_of_diag_gt 0 (by simp [A, B])
  have h1A : (1 + A).det = 4 := by
    rw [det_fin_two]; simp [A]; norm_num
  have h1B : (1 + B).det = 5 := by
    rw [det_fin_two]; simp [B]; norm_num
  refine ⟨hB, PosDef.one, hnBA, ?_⟩
  rw [h1A, h1B, sub_lt_zero]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Sharpness witness without `B ≤ A` for the upper bound even while `(1 + (A - B)).PosDef`: at
`B = diagonal ![3 / 2, 0]` and `A = 1`, `B.PosSemidef`, `A.PosDef`, `(1 + (A - B)).PosDef`,
`¬ B ≤ A`, and
`Real.log (1 + (A - B)).det < Real.log (1 + A).det - Real.log (1 + B).det`. -/
theorem not_log_det_one_add_sub_le_of_not_le_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(3 / 2 : ℝ), 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    B.PosSemidef ∧ A.PosDef ∧ (1 + (A - B)).PosDef ∧ ¬ B ≤ A ∧
      Real.log (1 + (A - B)).det < Real.log (1 + A).det - Real.log (1 + B).det := by
  intro B A
  have hB : B.PosSemidef := diagonal_fin_two_posSemidef (3 / 2) 0 (by norm_num) (by norm_num)
  have h1AB_pd : (1 + (A - B)).PosDef := by
    rw [show 1 + (A - B) = diagonal ![(1 / 2 : ℝ), 2] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num,
      posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hnBA : ¬ B ≤ A := not_le_of_diag_gt 0 (by simp [A, B]; norm_num)
  have h1A : (1 + A).det = 4 := by
    rw [det_fin_two]; simp [A]; norm_num
  have h1B : (1 + B).det = 5 / 2 := by
    rw [det_fin_two]; simp [B]; norm_num
  have h1AB : (1 + (A - B)).det = 1 := by
    rw [det_fin_two]; simp [A, B]; norm_num
  refine ⟨hB, PosDef.one, h1AB_pd, hnBA, ?_⟩
  rw [h1AB, h1A, h1B, Real.log_one, ← Real.log_div (by norm_num) (by norm_num)]
  exact Real.log_pos (by norm_num)

/-- Sharpness witness without `B.PosSemidef` even while `(1 + B).PosDef` and `B ≤ A`: at
`B = diagonal ![-(1 / 2), 0]` and `A = 0`, `(1 + B).PosDef`, `B ≤ A`, `¬ B.PosSemidef`, and
`Real.log (1 + (A - B)).det < Real.log (1 + A).det - Real.log (1 + B).det`. -/
theorem not_log_det_one_add_sub_le_of_not_posSemidef_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-(1 / 2 : ℝ), 0]
    let A : Matrix (Fin 2) (Fin 2) ℝ := 0
    (1 + B).PosDef ∧ B ≤ A ∧ ¬ B.PosSemidef ∧
      Real.log (1 + (A - B)).det < Real.log (1 + A).det - Real.log (1 + B).det := by
  intro B A
  have h1B_pd : (1 + B).PosDef := by
    rw [show 1 + B = diagonal ![(1 / 2 : ℝ), 1] by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]; norm_num,
      posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hBA : B ≤ A := by
    rw [Matrix.le_iff, zero_sub,
      show -B = diagonal ![(1 / 2 : ℝ), 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [B]]
    exact diagonal_fin_two_posSemidef (1 / 2) 0 (by norm_num) (by norm_num)
  have hnB : ¬ B.PosSemidef := fun h ↦ by
    have h0 := h.diag_nonneg (i := 0)
    norm_num [B] at h0
  have h1A : (1 + A).det = 1 := by simp [A]
  have h1B : (1 + B).det = 1 / 2 := by
    rw [det_fin_two]; simp [B]; norm_num
  have h1AB : (1 + (A - B)).det = 3 / 2 := by
    rw [det_fin_two]; simp [A, B]; norm_num
  refine ⟨h1B_pd, hBA, hnB, ?_⟩
  rw [h1AB, h1A, h1B, Real.log_one, zero_sub, ← Real.log_inv]
  exact Real.log_lt_log (by norm_num) (by norm_num)

end Witnesses

end Matrix
