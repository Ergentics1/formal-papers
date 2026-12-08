module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Hermitian Log-Determinant Inequalities, Frobenius Trace Bridges, and Rank-One Correlation Matrices

Reusable Hermitian matrix analysis and log-determinant inequalities over `ℝ` and `ℂ` (`[RCLike 𝕜]`)
extending `Mathlib.Analysis.Matrix.PosDef`, `TauCeti.Analysis.Matrix.Frobenius`,
`TauCeti.Analysis.Matrix.PosSemidef.Determinant`, and `TauCeti.Analysis.Matrix.Spectrum`:

* **Frobenius norm and Gram trace bridges** (`open scoped Matrix.Norms.Frobenius`):
  `Matrix.re_trace_conjTranspose_mul_eq_norm_sq`, `Matrix.re_trace_mul_conjTranspose_eq_norm_sq`,
  `Matrix.re_trace_mul_conjTranspose_nonneg`, and `Matrix.re_trace_conjTranspose_mul_nonneg`.
* **Positive definiteness, determinant positivity, and shift identities**:
  `Matrix.posDef_real_smul_one_add_mul_conjTranspose`, `Matrix.re_det_pos_of_posDef`,
  `Matrix.det_real_smul_add`, `Matrix.re_det_real_smul_add`, and
  `Matrix.re_det_one_add_mul_conjTranspose_comm`.
* **Midpoint log-determinant concavity and Jensen trace bound**:
  `Matrix.PosDef.sq_re_det_midpoint_ge`, `Matrix.PosDef.log_re_det_midpoint_ge`, and
  `Matrix.PosSemidef.log_re_det_one_add_le`.
* **Rank-one Hermitian unit-diagonal outer product factorization**:
  `Matrix.PosSemidef.exists_unit_norm_vecMulVec_of_rank_le_one`.
* **Concrete `Fin 2` non-vacuity and sharpness witnesses**:
  `Matrix.finTwo_posDef_loewner_and_midpoint_witness`,
  `Matrix.finTwo_log_re_det_one_add_sharpness_witness`, and
  `Matrix.finTwo_rank_one_unit_diag_witness`.
-/

public section

open scoped ComplexConjugate ComplexOrder Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Matrix

/-! ### 1. Frobenius norm and Gram trace bridges -/

section FrobeniusTraces

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The real part of `(Aᴴ * A).trace` equals the squared Frobenius norm `‖A‖ ^ 2`. -/
theorem re_trace_conjTranspose_mul_eq_norm_sq (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = ‖A‖ ^ 2 := by
  rw [← frobenius_inner_eq_trace_conjTranspose_mul A A, inner_self_eq_norm_sq_to_K,
    ← RCLike.ofReal_pow, RCLike.ofReal_re]

/-- The real part of `(A * Aᴴ).trace` equals the squared Frobenius norm `‖A‖ ^ 2`. -/
theorem re_trace_mul_conjTranspose_eq_norm_sq (A : Matrix m n 𝕜) :
    RCLike.re (A * Aᴴ).trace = ‖A‖ ^ 2 := by
  rw [trace_mul_comm, re_trace_conjTranspose_mul_eq_norm_sq]

/-- The real part of `(A * Aᴴ).trace` is nonnegative. -/
theorem re_trace_mul_conjTranspose_nonneg (A : Matrix m n 𝕜) :
    0 ≤ RCLike.re (A * Aᴴ).trace := by
  rw [re_trace_mul_conjTranspose_eq_norm_sq]
  exact sq_nonneg _

/-- The real part of `(Aᴴ * A).trace` is nonnegative. -/
theorem re_trace_conjTranspose_mul_nonneg (A : Matrix m n 𝕜) :
    0 ≤ RCLike.re (Aᴴ * A).trace := by
  rw [re_trace_conjTranspose_mul_eq_norm_sq]
  exact sq_nonneg _

end FrobeniusTraces

/-! ### 2. Positive definiteness, Hermitian determinant reality, and shift identities -/

section DeterminantBasics

/-- Adding a positive real scalar multiple of the identity to a Gram matrix `X * Xᴴ` produces a
positive-definite matrix. -/
theorem posDef_real_smul_one_add_mul_conjTranspose {𝕜 m n : Type*} [RCLike 𝕜] [Finite m]
    [Fintype n] [DecidableEq m] {σSq : ℝ} (hσ : 0 < σSq) (X : Matrix m n 𝕜) :
    ((σSq : 𝕜) • (1 : Matrix m m 𝕜) + X * Xᴴ).PosDef := by
  let _ : Fintype m := Fintype.ofFinite m
  exact (PosDef.one.smul (RCLike.ofReal_pos.mpr hσ)).add_posSemidef
    (posSemidef_self_mul_conjTranspose X)

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]

/-- The determinant of a positive-definite matrix over `𝕜` has strictly positive real part. -/
theorem re_det_pos_of_posDef [DecidableEq m] {A : Matrix m m 𝕜} (hA : A.PosDef) :
    0 < RCLike.re A.det :=
  (RCLike.pos_iff.mp hA.det_pos).1

/-- Factoring a nonzero real scalar `c` out of `(c : 𝕜) • 1 + A` scales the determinant by
`(c : 𝕜) ^ Fintype.card m`. -/
theorem det_real_smul_add [DecidableEq m] {c : ℝ} (hc : c ≠ 0) (A : Matrix m m 𝕜) :
    ((c : 𝕜) • (1 : Matrix m m 𝕜) + A).det =
      (c : 𝕜) ^ Fintype.card m * (1 + (c⁻¹ : 𝕜) • A).det := by
  have hmat : (c : 𝕜) • (1 : Matrix m m 𝕜) + A = (c : 𝕜) • (1 + (c⁻¹ : 𝕜) • A) := by
    rw [smul_add, smul_smul, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul, mul_inv_cancel₀ hc,
      RCLike.ofReal_one, one_smul]
  rw [hmat, det_smul]

/-- Real-part scaling identity for `RCLike.re ((c : 𝕜) • 1 + A).det` when `c ≠ 0`. -/
theorem re_det_real_smul_add [DecidableEq m] {c : ℝ} (hc : c ≠ 0) (A : Matrix m m 𝕜) :
    RCLike.re ((c : 𝕜) • (1 : Matrix m m 𝕜) + A).det =
      c ^ Fintype.card m * RCLike.re (1 + (c⁻¹ : 𝕜) • A).det := by
  rw [det_real_smul_add hc A, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul]

/-- Sylvester's determinant identity for `1 + X * Xᴴ` and `1 + Xᴴ * X`. -/
theorem re_det_one_add_mul_conjTranspose_comm [Fintype n] [DecidableEq m] [DecidableEq n]
    (X : Matrix m n 𝕜) :
    RCLike.re (1 + X * Xᴴ).det = RCLike.re (1 + Xᴴ * X).det :=
  congrArg RCLike.re (det_one_add_mul_comm X Xᴴ)

end DeterminantBasics

/-! ### 3. Midpoint log-det concavity and Jensen trace bound -/

section LogDetInequalities

variable {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m]

/-- Congruence normalizer for a positive-definite matrix `A`: using `U = hA.1.eigenvectorUnitary`
and `S = U * diagonal (fun i ↦ ((Real.sqrt (hA.1.eigenvalues i))⁻¹ : 𝕜)) * Uᴴ`, we obtain
`Sᴴ = S`, `S * A * Sᴴ = 1`, and a strictly positive real scaling factor `p > 0` such that
`RCLike.re (S * M * Sᴴ).det = p ^ 2 * RCLike.re M.det` for every Hermitian matrix `M`. -/
private theorem PosDef.exists_hermitian_congruence_eq_one {A : Matrix m m 𝕜} (hA : A.PosDef) :
    ∃ (S : Matrix m m 𝕜) (p : ℝ), 0 < p ∧ Sᴴ = S ∧ S * A * Sᴴ = 1 ∧
      ∀ M : Matrix m m 𝕜, M.IsHermitian →
        RCLike.re (S * M * Sᴴ).det = p ^ 2 * RCLike.re M.det := by
  let U : Matrix m m 𝕜 := hA.1.eigenvectorUnitary
  let d : m → ℝ := fun i ↦ (Real.sqrt (hA.1.eigenvalues i))⁻¹
  let D : Matrix m m 𝕜 := diagonal fun i ↦ (d i : 𝕜)
  let S : Matrix m m 𝕜 := U * D * Uᴴ
  let p : ℝ := ∏ i : m, d i
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hA.1.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hA.1.eigenvectorUnitary.2
  have hD_herm : Dᴴ = D := by
    ext i j
    simp only [D, diagonal_conjTranspose, diagonal_apply]
    split_ifs <;> simp
  have hS_herm : Sᴴ = S := by
    simp only [S, conjTranspose_mul, conjTranspose_conjTranspose, hD_herm, Matrix.mul_assoc]
  have hd_pos : ∀ i : m, 0 < d i := fun i ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (hA.eigenvalues_pos i))
  have hp_pos : 0 < p := Finset.prod_pos fun i _ ↦ hd_pos i
  have hSAS : S * A * Sᴴ = 1 := by
    have hdiag : D * diagonal (fun i : m ↦ (hA.1.eigenvalues i : 𝕜)) * D = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      have hne : Real.sqrt (hA.1.eigenvalues i) ≠ 0 :=
        (Real.sqrt_pos.mpr (hA.eigenvalues_pos i)).ne'
      have hreal : d i * hA.1.eigenvalues i * d i = 1 := by
        calc d i * hA.1.eigenvalues i * d i
            = (Real.sqrt (hA.1.eigenvalues i))⁻¹ *
                (Real.sqrt (hA.1.eigenvalues i) * Real.sqrt (hA.1.eigenvalues i)) *
                (Real.sqrt (hA.1.eigenvalues i))⁻¹ := by
                  rw [Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
          _ = 1 := by field_simp [hne]
      exact_mod_cast hreal
    calc S * A * Sᴴ
        = S * (U * diagonal (fun i : m ↦ (hA.1.eigenvalues i : 𝕜)) * Uᴴ) * Sᴴ := by
            conv_lhs => rw [hA.1.spectral_theorem]
            rfl
      _ = U * (D * (Uᴴ * U) * diagonal (fun i : m ↦ (hA.1.eigenvalues i : 𝕜)) *
            (Uᴴ * U) * D) * Uᴴ := by
            rw [hS_herm]
            simp only [S, Matrix.mul_assoc]
      _ = U * (D * diagonal (fun i : m ↦ (hA.1.eigenvalues i : 𝕜)) * D) * Uᴴ := by
            rw [hU'U, Matrix.mul_one, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by rw [hdiag]
      _ = 1 := by rw [Matrix.mul_one, hUU]
  have hSdet : S.det = (p : 𝕜) := by
    calc S.det = U.det * D.det * Uᴴ.det := by simp only [S, det_mul]
      _ = (U * Uᴴ).det * D.det := by rw [det_mul]; ring
      _ = D.det := by rw [hUU, det_one, one_mul]
      _ = (p : 𝕜) := by simp [D, p, det_diagonal]
  refine ⟨S, p, hp_pos, hS_herm, hSAS, fun M hM ↦ ?_⟩
  have hdet : (S * M * Sᴴ).det = ((p ^ 2 * RCLike.re M.det : ℝ) : 𝕜) := by
    rw [det_mul, det_mul, hS_herm, hSdet]
    nth_rewrite 1 [← hM.ofReal_re_det]
    push_cast
    ring
  rw [hdet, RCLike.ofReal_re]

/-- **Minkowski / Ky Fan determinant midpoint inequality**: for positive-definite matrices
`A, B : Matrix m m 𝕜`,
`RCLike.re A.det * RCLike.re B.det ≤ RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det ^ 2`. -/
theorem PosDef.sq_re_det_midpoint_ge {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    RCLike.re A.det * RCLike.re B.det ≤ RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det ^ 2 := by
  obtain ⟨S, p, hp_pos, _, hSAS, hcong⟩ := hA.exists_hermitian_congruence_eq_one
  set M : Matrix m m 𝕜 := S * B * Sᴴ
  have hM : M.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_mul_mul_conjTranspose S hB.1) fun x hx ↦ ?_
    have hSx_ne : Sᴴ *ᵥ x ≠ 0 := by
      intro h0
      have h1 : (S * A * Sᴴ) *ᵥ x = x := by rw [hSAS, one_mulVec]
      rw [← mulVec_mulVec, h0, mulVec_zero] at h1
      exact hx h1.symm
    have hquad : star x ⬝ᵥ M *ᵥ x = star (Sᴴ *ᵥ x) ⬝ᵥ B *ᵥ (Sᴴ *ᵥ x) := by
      simp only [M, star_mulVec, dotProduct_mulVec, vecMul_vecMul, conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [hquad]
    exact hB.dotProduct_mulVec_pos hSx_ne
  have hmid_herm : ((2⁻¹ : 𝕜) • (A + B)).IsHermitian := by
    ext i j
    simp [hA.1.apply i j, hB.1.apply i j]
    ring
  have hmid_cong : S * ((2⁻¹ : 𝕜) • (A + B)) * Sᴴ = (2⁻¹ : 𝕜) • (1 + M) := by
    calc S * ((2⁻¹ : 𝕜) • (A + B)) * Sᴴ
        = (2⁻¹ : 𝕜) • (S * A * Sᴴ + S * B * Sᴴ) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      _ = (2⁻¹ : 𝕜) • (1 + M) := by rw [hSAS]
  have hMdet : RCLike.re M.det = ∏ i : m, hM.1.eigenvalues i := by
    have h : M.det = ((∏ i : m, hM.1.eigenvalues i : ℝ) : 𝕜) := by
      rw [hM.1.det_eq_prod_eigenvalues, RCLike.ofReal_prod]
    rw [h, RCLike.ofReal_re]
  have hmid_det :
      RCLike.re ((2⁻¹ : 𝕜) • (1 + M)).det = ∏ i : m, ((1 + hM.1.eigenvalues i) / 2) := by
    have h1 : (1 + M).det = ((∏ i : m, (1 + hM.1.eigenvalues i) : ℝ) : 𝕜) := by
      have h := hM.1.det_one_sub_smul (-1 : 𝕜)
      simp only [neg_smul, one_smul, sub_neg_eq_add, neg_mul, one_mul] at h
      rw [h, RCLike.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      rfl
    have hdet : ((2⁻¹ : 𝕜) • (1 + M)).det =
        ((∏ i : m, ((1 + hM.1.eigenvalues i) / 2) : ℝ) : 𝕜) := by
      rw [det_smul, h1]
      have h2 : (2⁻¹ : 𝕜) ^ Fintype.card m = (((2⁻¹ : ℝ) ^ Fintype.card m : ℝ) : 𝕜) := by
        push_cast
        rfl
      rw [h2, ← RCLike.ofReal_mul]
      congr 1
      rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      ring
    rw [hdet, RCLike.ofReal_re]
  have hprod : RCLike.re M.det ≤ RCLike.re ((2⁻¹ : 𝕜) • (1 + M)).det ^ 2 := by
    rw [hMdet, hmid_det, ← Finset.prod_pow]
    induction (Finset.univ : Finset m) using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (by nlinarith [sq_nonneg (1 - hM.1.eigenvalues a)]) ih
        (Finset.prod_nonneg fun i _ ↦ (hM.eigenvalues_pos i).le)
        (sq_nonneg ((1 + hM.1.eigenvalues a) / 2))
  have hA_eq : p ^ 2 * RCLike.re A.det = 1 := by
    rw [← hcong A hA.1, hSAS, det_one, RCLike.one_re]
  have hB_eq : p ^ 2 * RCLike.re B.det = RCLike.re M.det := (hcong B hB.1).symm
  have hmid_eq :
      p ^ 2 * RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det = RCLike.re ((2⁻¹ : 𝕜) • (1 + M)).det := by
    rw [← hcong _ hmid_herm, hmid_cong]
  have hp4 : 0 < p ^ 4 := pow_pos hp_pos 4
  have hscaled : p ^ 4 * (RCLike.re A.det * RCLike.re B.det) ≤
      p ^ 4 * RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det ^ 2 := by
    calc p ^ 4 * (RCLike.re A.det * RCLike.re B.det)
        = (p ^ 2 * RCLike.re A.det) * (p ^ 2 * RCLike.re B.det) := by ring
      _ = RCLike.re M.det := by rw [hA_eq, hB_eq, one_mul]
      _ ≤ RCLike.re ((2⁻¹ : 𝕜) • (1 + M)).det ^ 2 := hprod
      _ = (p ^ 2 * RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det) ^ 2 := by rw [hmid_eq]
      _ = p ^ 4 * RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det ^ 2 := by ring
  exact le_of_mul_le_mul_left hscaled hp4

/-- **Log-determinant midpoint concavity**: for positive-definite matrices `A, B : Matrix m m 𝕜`,
`(Real.log (RCLike.re A.det) + Real.log (RCLike.re B.det)) / 2 ≤`
`Real.log (RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det)`. -/
theorem PosDef.log_re_det_midpoint_ge {A B : Matrix m m 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (Real.log (RCLike.re A.det) + Real.log (RCLike.re B.det)) / 2 ≤
      Real.log (RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det) := by
  have hA_pos : 0 < RCLike.re A.det := re_det_pos_of_posDef hA
  have hB_pos : 0 < RCLike.re B.det := re_det_pos_of_posDef hB
  have hlog : Real.log (RCLike.re A.det * RCLike.re B.det) ≤
      Real.log (RCLike.re ((2⁻¹ : 𝕜) • (A + B)).det ^ 2) :=
    Real.log_le_log (mul_pos hA_pos hB_pos) (hA.sq_re_det_midpoint_ge hB)
  rw [Real.log_mul hA_pos.ne' hB_pos.ne', Real.log_pow, Nat.cast_two] at hlog
  linarith

/-- **Jensen trace upper bound for `log det (1 + c • A)`**: for a positive-semidefinite matrix
`A : Matrix m m 𝕜` on a nonempty finite index type `m` and any `0 ≤ c`,
`Real.log (RCLike.re (1 + (c : 𝕜) • A).det) ≤`
`Fintype.card m * Real.log (1 + c / Fintype.card m * RCLike.re A.trace)`. -/
theorem PosSemidef.log_re_det_one_add_le [Nonempty m] {A : Matrix m m 𝕜} (hA : A.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    Real.log (RCLike.re (1 + (c : 𝕜) • A).det) ≤
      Fintype.card m * Real.log (1 + c / Fintype.card m * RCLike.re A.trace) := by
  let n : ℝ := Fintype.card m
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let lam : m → ℝ := hA.1.eigenvalues
  have hlam : ∀ i : m, 0 ≤ lam i := fun i ↦ hA.eigenvalues_nonneg i
  have hdet : RCLike.re (1 + (c : 𝕜) • A).det = ∏ i : m, (1 + c * lam i) := by
    have h1 := hA.1.det_one_sub_smul (-(c : 𝕜))
    simp only [neg_smul, sub_neg_eq_add, neg_mul] at h1
    have h2 : (1 + (c : 𝕜) • A).det = ((∏ i : m, (1 + c * lam i) : ℝ) : 𝕜) := by
      rw [h1, RCLike.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      push_cast
      rfl
    rw [h2, RCLike.ofReal_re]
  have htr : RCLike.re A.trace = ∑ i : m, lam i := by
    have h1 := hA.1.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one] at h1
    rw [h1, map_sum]
    simp [lam]
  let mu : ℝ := 1 + c / n * RCLike.re A.trace
  have hmu_pos : 0 < mu := by
    have htr_nn : 0 ≤ RCLike.re A.trace := by
      rw [htr]
      exact Finset.sum_nonneg fun i _ ↦ hlam i
    have hnonneg : 0 ≤ c / n * RCLike.re A.trace := mul_nonneg (div_nonneg hc hn.le) htr_nn
    dsimp [mu]
    linarith
  have hsum_div : ∑ i : m, ((1 + c * lam i) / mu - 1) = 0 := by
    have hsum_num : ∑ i : m, (1 + c * lam i) = n * mu := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, ← htr]
      dsimp [n, mu]
      field_simp
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    dsimp [n] at hsum_num ⊢
    rw [hsum_num, mul_div_cancel_right₀ _ hmu_pos.ne', sub_self]
  have hfactor_pos : ∀ i : m, 0 < 1 + c * lam i := fun i ↦ by
    have := mul_nonneg hc (hlam i)
    linarith
  have hlog_prod : Real.log (RCLike.re (1 + (c : 𝕜) • A).det) =
      ∑ i : m, Real.log (1 + c * lam i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (hfactor_pos i).ne']
  have hineq : ∑ i : m, (Real.log (1 + c * lam i) - Real.log mu) ≤ 0 := by
    calc ∑ i : m, (Real.log (1 + c * lam i) - Real.log mu)
        = ∑ i : m, Real.log ((1 + c * lam i) / mu) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact (Real.log_div (hfactor_pos i).ne' hmu_pos.ne').symm
      _ ≤ ∑ i : m, ((1 + c * lam i) / mu - 1) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact Real.log_le_sub_one_of_pos (div_pos (hfactor_pos i) hmu_pos)
      _ = 0 := hsum_div
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hineq
  rw [hlog_prod]
  dsimp [n, mu] at hineq ⊢
  linarith

end LogDetInequalities

/-! ### 4. Rank-one Hermitian unit-diagonal factorization -/

section RankOneCorrelation

/-- Every positive-semidefinite matrix `Θ : Matrix m m 𝕜` of rank at most `1` with unit diagonal
entries (`∀ i, Θ i i = 1`) factors as `Matrix.vecMulVec u (star u)` for a unit-modulus vector
`u`. -/
theorem PosSemidef.exists_unit_norm_vecMulVec_of_rank_le_one {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {Θ : Matrix m m 𝕜} (hΘ : Θ.PosSemidef) (hrk : Θ.rank ≤ 1) (hdiag : ∀ i, Θ i i = 1) :
    ∃ u : m → 𝕜, (∀ i, ‖u i‖ = 1) ∧ Θ = Matrix.vecMulVec u (star u) := by
  classical
  cases isEmpty_or_nonempty m with
  | inl hempty =>
    refine ⟨isEmptyElim, fun i ↦ isEmptyElim i, ?_⟩
    ext i
    exact isEmptyElim i
  | inr hne =>
    let i₀ : m := Classical.arbitrary m
    let u : m → 𝕜 := fun i ↦ Θ i i₀
    let v₀ : m → 𝕜 := Θ.col i₀
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h1 : v₀ i₀ = 0 := congrFun h0 i₀
      have h2 : v₀ i₀ = 1 := hdiag i₀
      exact zero_ne_one (h1.symm.trans h2)
    have hv₀_mem : v₀ ∈ LinearMap.range Θ.mulVecLin := by
      rw [range_mulVecLin]
      exact Submodule.subset_span (Set.mem_range_self i₀)
    have hspan_eq : LinearMap.range Θ.mulVecLin = Submodule.span 𝕜 {v₀} := by
      refine (Submodule.eq_of_le_of_finrank_le
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₀_mem)) ?_).symm
      rw [finrank_span_singleton hv₀_ne]
      exact hrk
    have hfac : Θ = Matrix.vecMulVec u (star u) := by
      ext i j
      have hj_mem : Θ.col j ∈ Submodule.span 𝕜 {v₀} := by
        rw [← hspan_eq, range_mulVecLin]
        exact Submodule.subset_span (Set.mem_range_self j)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hj_mem
      have hc_val : c = star (u j) := by
        have hi₀ := congrFun hc i₀
        simp only [Pi.smul_apply, smul_eq_mul, v₀, col_apply, hdiag i₀, mul_one] at hi₀
        have hherm : Θ i₀ j = star (Θ j i₀) := (hΘ.isHermitian.apply i₀ j).symm
        exact hi₀.trans hherm
      have hij := congrFun hc i
      simp only [Pi.smul_apply, smul_eq_mul, v₀, col_apply] at hij
      rw [← hij, hc_val, vecMulVec_apply, Pi.star_apply, mul_comm]
    refine ⟨u, fun i ↦ ?_, hfac⟩
    have hii : (1 : 𝕜) = u i * star (u i) := by
      have h := congrFun (congrFun hfac i) i
      simpa only [hdiag i, vecMulVec_apply, Pi.star_apply] using h
    have hsq : ‖u i‖ ^ 2 = 1 := by
      have hre : (1 : ℝ) = RCLike.re (u i * star (u i)) := by
        simpa using congrArg RCLike.re hii
      rw [mul_comm, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
        RCLike.ofReal_re] at hre
      exact hre.symm
    nlinarith [norm_nonneg (u i)]

end RankOneCorrelation

/-! ### 5. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `2 × 2` positive-definite witness demonstrating strict Loewner monotonicity and
strict midpoint log-determinant concavity (`det.re A = 1 < det.re B = 3` and
`1 * 3 = 3 < 2 ^ 2 = 4`). -/
theorem finTwo_posDef_loewner_and_midpoint_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosDef ∧ B.PosDef ∧ A ≤ B ∧
        A.det.re < B.det.re ∧
        A.det.re * B.det.re < ((2⁻¹ : ℂ) • (A + B)).det.re ^ 2 ∧
        (Real.log A.det.re + Real.log B.det.re) / 2 <
          Real.log ((2⁻¹ : ℂ) • (A + B)).det.re := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, 1], ![1, 2]]
  have hA : A.PosDef := PosDef.one
  have hBA : (B - A).PosSemidef := by
    let u : Fin 2 → ℂ := ![1, 1]
    have heq : B - A = Matrix.vecMulVec (star u) u := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B, A, u, vecMulVec_apply] <;> norm_num
    rw [heq]
    exact posSemidef_vecMulVec_star_self u
  have hle : A ≤ B := Matrix.le_iff.mpr hBA
  have hB : B.PosDef := by
    have hsum : B = A + (B - A) := (add_sub_cancel A B).symm
    rw [hsum]
    exact hA.add_posSemidef hBA
  have hAdet : A.det.re = 1 := by simp [A]
  have hBdet : B.det.re = 3 := by
    simp [B, det_fin_two]
    norm_num
  have hMdet : ((2⁻¹ : ℂ) • (A + B)).det.re = 2 := by
    have hM : (2⁻¹ : ℂ) • (A + B) = Matrix.of ![![3 / 2, 2⁻¹], ![2⁻¹, 3 / 2]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [A, B] <;> norm_num
    rw [hM, det_fin_two]
    norm_num
  have hlt_sq : A.det.re * B.det.re < ((2⁻¹ : ℂ) • (A + B)).det.re ^ 2 := by
    rw [hAdet, hBdet, hMdet]
    norm_num
  refine ⟨A, B, hA, hB, hle, ?_, hlt_sq, ?_⟩
  · linarith
  · have hlog : Real.log A.det.re + Real.log B.det.re <
        2 * Real.log ((2⁻¹ : ℂ) • (A + B)).det.re := by
      have h0 := Real.log_lt_log (by positivity : (0 : ℝ) < A.det.re * B.det.re) hlt_sq
      rw [Real.log_mul (by linarith) (by linarith), Real.log_pow, Nat.cast_two] at h0
      exact h0
    linarith

/-- Concrete `2 × 2` sharpness witness for `Matrix.PosSemidef.log_re_det_one_add_le`:
equality holds on the identity matrix `1` for every `0 ≤ c`, while strict inequality holds on
`diagonal ![2, 0]` at `c = 1`. -/
theorem finTwo_log_re_det_one_add_sharpness_witness :
    (∀ c : ℝ, 0 ≤ c →
      Real.log ((1 + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re) =
        Fintype.card (Fin 2) *
          Real.log (1 + c / Fintype.card (Fin 2) *
            (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re)) ∧
      ∃ E : Matrix (Fin 2) (Fin 2) ℂ, E.PosSemidef ∧
        Real.log ((1 + (1 : ℂ) • E).det.re) <
          Fintype.card (Fin 2) *
            Real.log (1 + 1 / Fintype.card (Fin 2) * E.trace.re) := by
  refine ⟨fun c _ ↦ ?_, diagonal ![2, 0], ?_, ?_⟩
  · have hdet : (1 + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det.re = (1 + c) ^ 2 := by
      have hmat : 1 + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![((1 + c : ℝ) : ℂ), ((1 + c : ℝ) : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      rw [hmat, det_diagonal]
      simp [sq]
    have htr : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 := by
      simp [trace_one]
    rw [hdet, htr, Fintype.card_fin]
    have hdiv : (1 + c / (2 : ℕ) * 2) = 1 + c := by norm_num
    rw [hdiv, Real.log_pow]
  · exact posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  · have hdet : (1 + (1 : ℂ) • (diagonal ![2, 0] : Matrix (Fin 2) (Fin 2) ℂ)).det.re = 3 := by
      have hmat : 1 + (1 : ℂ) • (diagonal ![2, 0] : Matrix (Fin 2) (Fin 2) ℂ) =
          diagonal ![3, 1] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp; norm_num
      rw [hmat, det_diagonal]
      simp
    have htr : (diagonal ![2, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 := by
      simp [trace_diagonal]
    rw [hdet, htr, Fintype.card_fin]
    have hdiv : (1 + (1 : ℝ) / (2 : ℕ) * 2) = 2 := by norm_num
    rw [hdiv, ← Real.log_pow]
    exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Concrete `2 × 2` rank-one unit-diagonal positive-semidefinite correlation matrix witness
with nonreal off-diagonal entry `I`. -/
theorem finTwo_rank_one_unit_diag_witness :
    ∃ Θ : Matrix (Fin 2) (Fin 2) ℂ,
      Θ.PosSemidef ∧ Θ.rank ≤ 1 ∧ ∀ i, Θ i i = 1 := by
  let u : Fin 2 → ℂ := ![1, Complex.I]
  let Θ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u (star u)
  have hpsd : Θ.PosSemidef := by
    simpa only [Θ, star_star] using posSemidef_vecMulVec_star_self (star u)
  refine ⟨Θ, hpsd, ?_, fun i ↦ ?_⟩
  · let L : Matrix (Fin 2) Unit ℂ := Matrix.of fun i _ ↦ u i
    let R : Matrix Unit (Fin 2) ℂ := Matrix.of fun _ j ↦ star (u j)
    have hmul : Θ = L * R := by
      ext i j
      simp [Θ, L, R, vecMulVec_apply, Matrix.mul_apply]
    rw [hmul]
    exact (rank_mul_le L R).trans
      ((min_le_left _ _).trans (by simpa using rank_le_card_width L))
  · fin_cases i <;> simp [Θ, u, RCLike.star_def, Complex.I_mul_I]

end Witnesses

end Matrix
