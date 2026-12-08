/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerNormalCoord

import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldHarnack
import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldPoisson
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Błocki's `C⁰` A Priori Estimate for the Complex Monge–Ampère Equation

This module establishes the zeroth-order oscillation estimate (Błocki 2005 ABP contact-set method
combined with the global Moser weak Harnack `L¹` bound from `ManifoldHarnack`) for smooth Kähler
solutions `τ = σ + i∂∂̄ φ` of the complex Monge–Ampère equation
`(τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x` on a compact connected Hausdorff
complex `n`-manifold (`n ≥ 1`).

## Main declarations

* `TauCeti.det_hermMat_eq_exp_mul_det_of_wedgePow`: coordinate Hermitian determinant identity
  `(hermMat τ₂ w).det.re = Real.exp (F (Ψ w)) * (hermMat σ₂ w).det.re`.
* `TauCeti.yau_c0_osc_bound`: Błocki's uniform `C⁰` oscillation bound `|φ x - φ y| ≤ C_osc`
  depending only on `(cov, σ, c₀, C₀, M_F)`.

## References

* Z. Błocki, *On uniform estimate in Calabi–Yau theorem*, Sci. China Ser. A 48 (2005), 244–247.
* S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère
  equation, I*, Comm. Pure Appl. Math. 31 (1978), 339–411.
-/

public section
noncomputable section

open Bundle Manifold MeasureTheory Metric Filter Set Topology TopologicalSpace
open scoped ComplexOrder ContDiff RealInnerProductSpace Matrix BigOperators NNReal
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Real and Hermitian determinant inequalities -/

section MatrixDeterminantInequalities

/-- For real symmetric positive-definite matrices `A, B`, `det A * det B ≤ (det ((A + B)/2))^2`. -/
private lemma real_posDef_det_mul_le_sq_det_avg {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    A.det * B.det ≤ (((2 : ℝ)⁻¹ • (A + B)).det) ^ 2 := by
  let U : Matrix (Fin m) (Fin m) ℝ := hA.isHermitian.eigenvectorUnitary
  let evA : Fin m → ℝ := hA.isHermitian.eigenvalues
  have hevA_pos : ∀ k, 0 < evA k := hA.eigenvalues_pos
  have hU_mul : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hA_spec : A = U * Matrix.diagonal evA * Uᵀ := by
    have h := hA.isHermitian.spectral_theorem
    simpa [U, evA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let Dinv : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal fun k ↦ (Real.sqrt (evA k))⁻¹
  let R : Matrix (Fin m) (Fin m) ℝ := U * Dinv
  have hR_A : Rᵀ * A * R = 1 := by
    have hD_tr : Dinvᵀ = Dinv := Matrix.diagonal_transpose _
    calc Rᵀ * A * R
        = Dinv * (Uᵀ * U) * Matrix.diagonal evA * (Uᵀ * U) * Dinv := by
          rw [hA_spec]
          simp only [R, Matrix.transpose_mul, hD_tr, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal evA * Dinv := by rw [hU_mul, Matrix.mul_one, Matrix.mul_one]
      _ = Matrix.diagonal fun k ↦ (Real.sqrt (evA k))⁻¹ * evA k * (Real.sqrt (evA k))⁻¹ := by
          simp [Dinv, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hsq : Real.sqrt (evA i) ≠ 0 := (Real.sqrt_pos.mpr (hevA_pos i)).ne'
            simp [Matrix.diagonal_apply_eq]
            field_simp [hsq]
            exact (Real.sq_sqrt (hevA_pos i).le).symm
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hR_det_ne : R.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det hR_A
    simp [Matrix.det_mul, Matrix.det_transpose, h0] at h1
  let C : Matrix (Fin m) (Fin m) ℝ := Rᵀ * B * R
  have hC_pos : C.PosDef := by
    have hR_inj : Function.Injective R.mulVec := fun v w hvw ↦ by
      have hdetU : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det_ne
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetU] using congrArg (R⁻¹ *ᵥ ·) hvw
    simpa [C, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hB.conjTranspose_mul_mul_same hR_inj
  let V : Matrix (Fin m) (Fin m) ℝ := hC_pos.isHermitian.eigenvectorUnitary
  let μ : Fin m → ℝ := hC_pos.isHermitian.eigenvalues
  have hμ_pos : ∀ k, 0 < μ k := hC_pos.eigenvalues_pos
  have hV_mul : Vᵀ * V = 1 := by
    have h := Unitary.coe_star_mul_self hC_pos.isHermitian.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hV_mul' : V * Vᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hC_pos.isHermitian.eigenvectorUnitary
    simpa [V, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hC_spec : C = V * Matrix.diagonal μ * Vᵀ := by
    have h := hC_pos.isHermitian.spectral_theorem
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdetC : C.det = ∏ k, μ k := by
    simpa [μ] using hC_pos.isHermitian.det_eq_prod_eigenvalues
  have havg_eq : (2 : ℝ)⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + C) =
      V * Matrix.diagonal (fun k ↦ (1 + μ k) / 2) * Vᵀ := by
    have h1 : (1 : Matrix (Fin m) (Fin m) ℝ) = V * (1 : Matrix (Fin m) (Fin m) ℝ) * Vᵀ := by
      rw [Matrix.mul_one, hV_mul']
    calc (2 : ℝ)⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + C)
        = (2 : ℝ)⁻¹ • (V * (1 + Matrix.diagonal μ) * Vᵀ) := by
          rw [hC_spec]; nth_rw 1 [h1]; simp [Matrix.mul_add, Matrix.add_mul]
      _ = V * ((2 : ℝ)⁻¹ • (1 + Matrix.diagonal μ)) * Vᵀ := by
          rw [← smul_mul_assoc, ← mul_smul_comm]
      _ = V * Matrix.diagonal (fun k ↦ (1 + μ k) / 2) * Vᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp [Matrix.diagonal_apply_eq]; ring
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hdetV_sq : V.det * V.det = 1 := by
    have h := congrArg Matrix.det hV_mul
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hdet_avg : ((2 : ℝ)⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + C)).det =
      ∏ k, (1 + μ k) / 2 := by
    rw [havg_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have : V.det * (∏ k, (1 + μ k) / 2) * V.det = (V.det * V.det) * ∏ k, (1 + μ k) / 2 := by ring
    rw [this, hdetV_sq, one_mul]
  have hprod_le : C.det ≤ (((2 : ℝ)⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + C)).det) ^ 2 := by
    rw [hdetC, hdet_avg, ← Finset.prod_pow]
    exact Finset.prod_le_prod₀ (fun k _ ↦ (hμ_pos k).le) fun k _ ↦ by
      nlinarith [sq_nonneg (1 - μ k)]
  have h1_det : R.det ^ 2 * A.det = 1 := by
    have h := congrArg Matrix.det hR_A
    simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    linarith [show R.det * A.det * R.det = R.det ^ 2 * A.det by ring]
  have hC_det : C.det = R.det ^ 2 * B.det := by
    simp only [C, Matrix.det_mul, Matrix.det_transpose]; ring
  have hM_eq : (2 : ℝ)⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + C) =
      Rᵀ * ((2 : ℝ)⁻¹ • (A + B)) * R := by
    rw [← hR_A]; simp only [C, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc]
  have hM_det : ((2 : ℝ)⁻¹ • ((1 : Matrix (Fin m) (Fin m) ℝ) + C)).det =
      R.det ^ 2 * ((2 : ℝ)⁻¹ • (A + B)).det := by
    rw [hM_eq]; simp only [Matrix.det_mul, Matrix.det_transpose]; ring
  rw [hC_det, hM_det] at hprod_le
  have hR4_pos : 0 < R.det ^ 4 := by positivity
  have hmul : R.det ^ 4 * (A.det * B.det) ≤ R.det ^ 4 * (((2 : ℝ)⁻¹ • (A + B)).det) ^ 2 := by
    have hl : R.det ^ 4 * (A.det * B.det) = (R.det ^ 2 * A.det) * (R.det ^ 2 * B.det) := by ring
    have hr : (R.det ^ 2 * ((2 : ℝ)⁻¹ • (A + B)).det) ^ 2 =
        R.det ^ 4 * (((2 : ℝ)⁻¹ • (A + B)).det) ^ 2 := by ring
    rw [hl, h1_det, one_mul, ← hr]
    exact hprod_le
  exact le_of_mul_le_mul_left hmul hR4_pos

/-- For real symmetric positive-semidefinite matrices `A, B`, `0 ≤ det A` and
`det A * det B ≤ (det ((A + B)/2))^2`. -/
private lemma real_psd_det_mul_le_sq_det_avg {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hAsym : A.IsHermitian) (hBsym : B.IsHermitian)
    (hA : ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ A *ᵥ v) (hB : ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ B *ᵥ v) :
    0 ≤ A.det ∧ A.det * B.det ≤ (((2 : ℝ)⁻¹ • (A + B)).det) ^ 2 := by
  have hpos (M : Matrix (Fin m) (Fin m) ℝ) (hMsym : M.IsHermitian)
      (hM : ∀ v, 0 ≤ v ⬝ᵥ M *ᵥ v) {t : ℝ} (ht : 0 < t) : (M + t • (1 : Matrix _ _ ℝ)).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one]
      have hMt : Mᵀ = M := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hMsym.eq
      rw [hMt]
    · have hdot : 0 < v ⬝ᵥ v := by
        obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := Function.ne_iff.mp hv
        exact lt_of_lt_of_le (mul_self_pos.mpr hk)
          (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ k))
      have h1 : star v ⬝ᵥ (M + t • (1 : Matrix _ _ ℝ)) *ᵥ v = v ⬝ᵥ M *ᵥ v + t * (v ⬝ᵥ v) := by
        simp [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
          dotProduct_smul, smul_eq_mul]
      rw [h1]; linarith [hM v, mul_pos ht hdot]
  have hAt : Tendsto (fun t : ℝ ↦ (A + t • (1 : Matrix _ _ ℝ)).det) (𝓝[>] 0) (𝓝 A.det) := by
    have h0 : Continuous fun t : ℝ ↦ (A + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hBt : Tendsto (fun t : ℝ ↦ (B + t • (1 : Matrix _ _ ℝ)).det) (𝓝[>] 0) (𝓝 B.det) := by
    have h0 : Continuous fun t : ℝ ↦ (B + t • (1 : Matrix (Fin m) (Fin m) ℝ)).det :=
      (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  have hMt : Tendsto (fun t : ℝ ↦
      (((2 : ℝ)⁻¹ • ((A + t • 1) + (B + t • 1))).det) ^ 2)
      (𝓝[>] 0) (𝓝 ((((2 : ℝ)⁻¹ • (A + B)).det) ^ 2)) := by
    have hmat : Continuous fun t : ℝ ↦
        (2 : ℝ)⁻¹ • ((A + t • (1 : Matrix (Fin m) (Fin m) ℝ)) + (B + t • 1)) := by fun_prop
    have h0 : Continuous fun t : ℝ ↦
        (((2 : ℝ)⁻¹ • ((A + t • (1 : Matrix (Fin m) (Fin m) ℝ)) + (B + t • 1))).det) ^ 2 :=
      hmat.matrix_det.pow 2
    simpa using (h0.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · refine ge_of_tendsto hAt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hpos A hAsym hA ht).det_pos.le
  · refine le_of_tendsto_of_tendsto (hAt.mul hBt) hMt ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact real_posDef_det_mul_le_sq_det_avg (hpos A hAsym hA ht) (hpos B hBsym hB ht)

/-- Monotonicity of Hermitian determinants: if `0 ≤ M₁ ≤ M₂` with `M₂` positive definite, then
`0 ≤ M₁.det.re ≤ M₂.det.re`. -/
private lemma herm_psd_det_le_of_le {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℂ}
    (h1H : M₁.IsHermitian) (h1_psd : ∀ v : Fin n → ℂ, 0 ≤ (star v ⬝ᵥ M₁ *ᵥ v).re)
    (h2_pos : M₂.PosDef)
    (hle : ∀ v : Fin n → ℂ, (star v ⬝ᵥ M₁ *ᵥ v).re ≤ (star v ⬝ᵥ M₂ *ᵥ v).re) :
    0 ≤ M₁.det.re ∧ M₁.det.re ≤ M₂.det.re := by
  let U : Matrix (Fin n) (Fin n) ℂ := h2_pos.isHermitian.eigenvectorUnitary
  let ev : Fin n → ℝ := h2_pos.isHermitian.eigenvalues
  have hev_pos : ∀ k, 0 < ev k := h2_pos.eigenvalues_pos
  have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self h2_pos.isHermitian.eigenvectorUnitary
  have h2_spec : M₂ = U * Matrix.diagonal (fun k ↦ (ev k : ℂ)) * Uᴴ := by
    have h := h2_pos.isHermitian.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
      using h
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun k ↦ ((Real.sqrt (ev k))⁻¹ : ℂ)
  let R : Matrix (Fin n) (Fin n) ℂ := U * Dinv
  have hD_ct : Dinvᴴ = Dinv := by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Dinv, Matrix.diagonal_apply_eq]
    · simp [Dinv, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (Ne.symm hij)]
  have hR_2 : Rᴴ * M₂ * R = 1 := by
    calc Rᴴ * M₂ * R
        = Dinv * (Uᴴ * U) * Matrix.diagonal (fun k ↦ (ev k : ℂ)) * (Uᴴ * U) * Dinv := by
          rw [h2_spec]; simp only [R, Matrix.conjTranspose_mul, hD_ct, Matrix.mul_assoc]
      _ = Dinv * Matrix.diagonal (fun k ↦ (ev k : ℂ)) * Dinv := by
          rw [hU_mul, Matrix.mul_one, Matrix.mul_one]
      _ = 1 := by
          ext i j
          by_cases hij : i = j
          · subst hij
            have hsq : Real.sqrt (ev i) ≠ 0 := (Real.sqrt_pos.mpr (hev_pos i)).ne'
            simp only [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
              Matrix.one_apply_eq]
            exact_mod_cast (show (Real.sqrt (ev i))⁻¹ * ev i * (Real.sqrt (ev i))⁻¹ = 1 by
              field_simp [hsq]; exact (Real.sq_sqrt (hev_pos i).le).symm)
          · simp [Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_ne _ hij,
              Matrix.one_apply_ne hij]
  let C : Matrix (Fin n) (Fin n) ℂ := Rᴴ * M₁ * R
  have hC_H : C.IsHermitian := by
    simp only [Matrix.IsHermitian, C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, h1H.eq]
  have hC_ev_bounds (k : Fin n) : 0 ≤ hC_H.eigenvalues k ∧ hC_H.eigenvalues k ≤ 1 := by
    let vk : Fin n → ℂ := hC_H.eigenvectorBasis k
    have hnorm : (star vk ⬝ᵥ vk).re = 1 := by
      have hn : ‖hC_H.eigenvectorBasis k‖ = 1 := hC_H.eigenvectorBasis.orthonormal.1 k
      have h1 : (star vk ⬝ᵥ vk).re = ‖hC_H.eigenvectorBasis k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
          Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, vk]
      rw [h1, hn, one_pow]
    have heig : C *ᵥ vk = (hC_H.eigenvalues k : ℂ) • vk := by
      simpa [vk] using hC_H.mulVec_eigenvectorBasis k
    have hval : (star vk ⬝ᵥ C *ᵥ vk).re = hC_H.eigenvalues k := by
      rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hnorm, mul_one]
    have hquad (M : Matrix (Fin n) (Fin n) ℂ) :
        star vk ⬝ᵥ (Rᴴ * M * R) *ᵥ vk = star (R *ᵥ vk) ⬝ᵥ M *ᵥ (R *ᵥ vk) := by
      rw [show (Rᴴ * M * R) *ᵥ vk = Rᴴ *ᵥ (M *ᵥ (R *ᵥ vk)) by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc], Matrix.dotProduct_mulVec]
      congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    constructor
    · rw [← hval, show C = Rᴴ * M₁ * R from rfl, hquad M₁]; exact h1_psd (R *ᵥ vk)
    · rw [← hval, show C = Rᴴ * M₁ * R from rfl, hquad M₁]
      calc (star (R *ᵥ vk) ⬝ᵥ M₁ *ᵥ (R *ᵥ vk)).re
          ≤ (star (R *ᵥ vk) ⬝ᵥ M₂ *ᵥ (R *ᵥ vk)).re := hle (R *ᵥ vk)
        _ = (star vk ⬝ᵥ (Rᴴ * M₂ * R) *ᵥ vk).re := by rw [hquad M₂]
        _ = 1 := by rw [hR_2, Matrix.one_mulVec, hnorm]
  have hC_det_eq : C.det = ((∏ k, hC_H.eigenvalues k : ℝ) : ℂ) := by
    simp only [hC_H.det_eq_prod_eigenvalues, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_prod]
  have hC_det_re : C.det.re = ∏ k, hC_H.eigenvalues k := by rw [hC_det_eq, Complex.ofReal_re]
  have hC_prod_nn : 0 ≤ C.det.re := by
    rw [hC_det_re]; exact Finset.prod_nonneg fun k _ ↦ (hC_ev_bounds k).1
  have hC_prod_le : C.det.re ≤ 1 := by
    rw [hC_det_re]
    calc ∏ k : Fin n, hC_H.eigenvalues k ≤ ∏ _k : Fin n, (1 : ℝ) :=
          Finset.prod_le_prod₀ (fun k _ ↦ (hC_ev_bounds k).1) fun k _ ↦ (hC_ev_bounds k).2
      _ = 1 := by simp
  have hdet_mul (M : Matrix (Fin n) (Fin n) ℂ) :
      (Rᴴ * M * R).det = (Complex.normSq R.det : ℂ) * M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
    have hns : star R.det * R.det = (Complex.normSq R.det : ℂ) := by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq]
    linear_combination M.det * hns
  have hR_ns_pos : 0 < Complex.normSq R.det := by
    have h1 := congrArg (fun z : ℂ ↦ z.re) (hdet_mul M₂)
    rw [hR_2, Matrix.det_one, Complex.one_re, Complex.re_ofReal_mul] at h1
    by_contra hle0
    have h0 : Complex.normSq R.det = 0 := le_antisymm (not_lt.mp hle0) (Complex.normSq_nonneg _)
    rw [h0, zero_mul] at h1; norm_num at h1
  have h1_rel : C.det.re = Complex.normSq R.det * M₁.det.re := by
    have h := congrArg (fun z : ℂ ↦ z.re) (hdet_mul M₁)
    simpa [C, Complex.re_ofReal_mul] using h
  have h2_rel : (1 : ℝ) = Complex.normSq R.det * M₂.det.re := by
    have h := congrArg (fun z : ℂ ↦ z.re) (hdet_mul M₂)
    simpa [hR_2, Matrix.det_one, Complex.re_ofReal_mul] using h
  constructor
  · exact nonneg_of_mul_nonneg_right (h1_rel ▸ hC_prod_nn) hR_ns_pos
  · exact le_of_mul_le_mul_left (by rw [← h1_rel, ← h2_rel]; exact hC_prod_le) hR_ns_pos

/-- Real gradient map `z ↦ (∂_{x_j} v(z) + i ∂_{y_j} v(z))_j` of a real function on `Fin n → ℂ`. -/
private def realGradMap {n : ℕ} (v : (Fin n → ℂ) → ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ ⟨fderiv ℝ v z (stdReVec j), fderiv ℝ v z (stdImVec j)⟩

/-- Standard real basis `{stdReVec j, stdImVec j}` of `Fin n → ℂ` indexed by `Fin n ⊕ Fin n`. -/
private def realStdBasis (n : ℕ) : Module.Basis (Fin n ⊕ Fin n) ℝ (Fin n → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun v ↦ Sum.elim (fun j ↦ (v j).re) (fun j ↦ (v j).im)
      invFun := fun f j ↦ ⟨f (Sum.inl j), f (Sum.inr j)⟩
      map_add' := fun u v ↦ by ext (j | j) <;> simp
      map_smul' := fun r v ↦ by ext (j | j) <;> simp
      left_inv := fun v ↦ by ext j; simp
      right_inv := fun f ↦ by ext (j | j) <;> simp }

private lemma realStdBasis_inl {n : ℕ} (j : Fin n) :
    realStdBasis n (Sum.inl j) = stdReVec j := by
  funext k; apply Complex.ext <;>
    (simp only [realStdBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk, stdReVec_apply];
      by_cases hkj : k = j <;> simp [hkj])

private lemma realStdBasis_inr {n : ℕ} (j : Fin n) :
    realStdBasis n (Sum.inr j) = stdImVec j := by
  funext k; apply Complex.ext <;>
    (simp only [realStdBasis, Module.Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk, stdImVec_apply];
      by_cases hkj : k = j <;> simp [hkj])

private lemma realStdBasis_repr_inl {n : ℕ} (v : Fin n → ℂ) (j : Fin n) :
    (realStdBasis n).repr v (Sum.inl j) = (v j).re := rfl

private lemma realStdBasis_repr_inr {n : ℕ} (v : Fin n → ℂ) (j : Fin n) :
    (realStdBasis n).repr v (Sum.inr j) = (v j).im := rfl

private lemma fderiv_apply_eq_sndFDeriv {n : ℕ} {v : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hv : ContDiffAt ℝ 2 v z) (u w : Fin n → ℂ) :
    fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ u) z w = fderiv ℝ (fderiv ℝ v) z w u := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by simp)
  have h := ((ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp z hfd.hasFDerivAt).fderiv
  simpa [Function.comp_def] using congrArg (fun L ↦ L w) h

private lemma hasFDerivAt_realGradMap {n : ℕ} {v : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hv : ContDiffAt ℝ 2 v z) :
    HasFDerivAt (realGradMap v)
      (ContinuousLinearMap.pi fun j ↦
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (stdReVec j)).comp
          (fderiv ℝ (fderiv ℝ v) z))) +
        ((Complex.I • Complex.ofRealCLM).comp ((ContinuousLinearMap.apply ℝ ℝ (stdImVec j)).comp
          (fderiv ℝ (fderiv ℝ v) z)))) z := by
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by simp)
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  have hre := Complex.ofRealCLM.hasFDerivAt.comp z
    ((ContinuousLinearMap.apply ℝ ℝ (stdReVec j)).hasFDerivAt.comp z hfd_diff.hasFDerivAt)
  have him := (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp z
    ((ContinuousLinearMap.apply ℝ ℝ (stdImVec j)).hasFDerivAt.comp z hfd_diff.hasFDerivAt)
  convert hre.add him using 1
  funext w; exact Complex.ext (by simp [realGradMap]) (by simp [realGradMap])

/-- Real-to-complex PSD Hessian determinant inequality on `Fin n → ℂ`:
when `v` is `C²` at `z` with PSD real Hessian, the complex Hessian matrix
`Hv_{a b} = 2 ∂_{ā} ∂_b v(z)` is Hermitian PSD, and
`0 ≤ det_ℝ(D (realGradMap v)(z)) ≤ (Hv.det.re)^2`. -/
private lemma det_fderiv_realGradMap_le_sq_det_wirt {n : ℕ} {v : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hv : ContDiffAt ℝ 2 v z)
    (hpsd : ∀ u : Fin n → ℂ, 0 ≤ fderiv ℝ (fun w ↦ fderiv ℝ v w u) z u) :
    let Hv : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ 2 * wirtDelBar (fun w ↦ wirtDel (fun u ↦ (v u : ℂ)) w b) z a
    Hv.IsHermitian ∧
    (∀ u : Fin n → ℂ, 0 ≤ (star u ⬝ᵥ Hv *ᵥ u).re) ∧
    0 ≤ LinearMap.det ((fderiv ℝ (realGradMap v) z).toLinearMap) ∧
    LinearMap.det ((fderiv ℝ (realGradMap v) z).toLinearMap) ≤ (Hv.det.re) ^ 2 := by
  intro Hv
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ v) z :=
    (hv.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by simp)
  have hsym : ∀ u w : Fin n → ℂ,
      fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ u) z w = fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ w) z u := by
    intro u w
    rw [fderiv_apply_eq_sndFDeriv hv u w, fderiv_apply_eq_sndFDeriv hv w u]
    exact hv.isSymmSndFDerivAt (by simp) w u
  have hgrad_has := hasFDerivAt_realGradMap hv
  let L : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (fderiv ℝ (realGradMap v) z).toLinearMap
  have hL_re (w : Fin n → ℂ) (j : Fin n) :
      (L w j).re = fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (stdReVec j)) z w := by
    change ((fderiv ℝ (realGradMap v) z) w j).re = _
    rw [hgrad_has.fderiv, fderiv_apply_eq_sndFDeriv hv]; simp
  have hL_im (w : Fin n → ℂ) (j : Fin n) :
      (L w j).im = fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (stdImVec j)) z w := by
    change ((fderiv ℝ (realGradMap v) z) w j).im = _
    rw [hgrad_has.fderiv, fderiv_apply_eq_sndFDeriv hv]; simp
  let eIdx : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  let b : Module.Basis (Fin (n + n)) ℝ (Fin n → ℂ) := (realStdBasis n).reindex eIdx
  let A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ := LinearMap.toMatrix b b L
  have hA_entry (p q : Fin n ⊕ Fin n) :
      A (eIdx p) (eIdx q) = fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (realStdBasis n p)) z
        (realStdBasis n q) := by
    simp only [A, b, LinearMap.toMatrix_apply, Module.Basis.reindex_apply,
      Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply]
    cases p with
    | inl j => rw [realStdBasis_repr_inl, realStdBasis_inl, hL_re]
    | inr j => rw [realStdBasis_repr_inr, realStdBasis_inr, hL_im]
  have hA_sym : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    obtain ⟨p, rfl⟩ := eIdx.surjective i
    obtain ⟨q, rfl⟩ := eIdx.surjective j
    simp only [Matrix.transpose_apply, hA_entry]
    exact hsym _ _
  have hA_psd (x : Fin (n + n) → ℝ) : 0 ≤ x ⬝ᵥ A *ᵥ x := by
    let u : Fin n → ℂ := b.equivFun.symm x
    have hx : ∀ k, b.repr u k = x k := fun k ↦ by
      change b.equivFun (b.equivFun.symm x) k = x k; rw [LinearEquiv.apply_symm_apply]
    have hdot : x ⬝ᵥ A *ᵥ x = fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ u) z u := by
      have h1 : x ⬝ᵥ A *ᵥ x = ∑ i, ∑ j, x i * (A i j * x j) := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [h1]
      have hu_sum : u = ∑ i : Fin (n + n), x i • b i := by
        simpa [hx] using (b.sum_repr u).symm
      have hlin_r : ∀ y : Fin n → ℂ,
          fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ y) z u =
            ∑ j : Fin (n + n), x j * fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ y) z (b j) := by
        intro y
        conv_lhs => rw [hu_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      have hlin_l (j : Fin (n + n)) :
          fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ u) z (b j) =
            ∑ i : Fin (n + n), x i * fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (b i)) z (b j) := by
        rw [hsym u (b j)]
        conv_lhs => rw [hu_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, hsym (b j) (b i)]
      rw [hlin_r u]
      simp_rw [hlin_l, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      obtain ⟨p, rfl⟩ := eIdx.surjective i
      obtain ⟨q, rfl⟩ := eIdx.surjective j
      rw [hA_entry]
      simp only [b, Module.Basis.reindex_apply, Equiv.symm_apply_apply]
      ring
    rw [hdot]; exact hpsd u
  let Jlin : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun u ↦ Complex.I • u
      map_add' := fun u w ↦ smul_add _ _ _
      map_smul' := fun r u ↦ by simp only [RingHom.id_apply, smul_comm r Complex.I u] }
  let Jmat : Matrix (Fin (n + n)) (Fin (n + n)) ℝ := LinearMap.toMatrix b b Jlin
  have hJmat_tr : Jmatᵀ = -Jmat := by
    ext i j
    obtain ⟨p, rfl⟩ := eIdx.surjective i
    obtain ⟨q, rfl⟩ := eIdx.surjective j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, Jmat, b, LinearMap.toMatrix_apply,
      Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, Jlin,
      LinearMap.coe_mk, AddHom.coe_mk]
    cases p with
    | inl a =>
      cases q with
      | inl c =>
        simp only [realStdBasis_repr_inl, realStdBasis_inl, Pi.smul_apply, smul_eq_mul,
          stdReVec_apply]
        by_cases hac : a = c <;> simp [hac, Ne.symm]
      | inr c =>
        simp only [realStdBasis_repr_inl, realStdBasis_repr_inr, realStdBasis_inl, realStdBasis_inr,
          Pi.smul_apply, smul_eq_mul, stdReVec_apply, stdImVec_apply]
        by_cases hac : a = c <;> simp [hac, Ne.symm]
    | inr a =>
      cases q with
      | inl c =>
        simp only [realStdBasis_repr_inl, realStdBasis_repr_inr, realStdBasis_inl, realStdBasis_inr,
          Pi.smul_apply, smul_eq_mul, stdReVec_apply, stdImVec_apply]
        by_cases hac : a = c <;> simp [hac, Ne.symm]
      | inr c =>
        simp only [realStdBasis_repr_inr, realStdBasis_inr, Pi.smul_apply, smul_eq_mul,
          stdImVec_apply]
        by_cases hac : a = c <;> simp [hac, Ne.symm]
  have hJlin_sq : Jlin.comp Jlin = -LinearMap.id := by
    apply LinearMap.ext; intro u; funext j
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply, Jlin,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hJmat_orth : Jmatᵀ * Jmat = 1 := by
    rw [hJmat_tr, Matrix.neg_mul, ← LinearMap.toMatrix_comp, hJlin_sq, map_neg,
      LinearMap.toMatrix_id, neg_neg]
  let B : Matrix (Fin (n + n)) (Fin (n + n)) ℝ := Jmatᵀ * A * Jmat
  have hB_sym : B.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    simp only [B, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hAt : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA_sym.eq
    rw [hAt]
  have hB_psd (x : Fin (n + n) → ℝ) : 0 ≤ x ⬝ᵥ B *ᵥ x := by
    have h1 : x ⬝ᵥ B *ᵥ x = (Jmat *ᵥ x) ⬝ᵥ A *ᵥ (Jmat *ᵥ x) := by
      rw [show B *ᵥ x = Jmatᵀ *ᵥ (A *ᵥ (Jmat *ᵥ x)) by
        simp [B, Matrix.mulVec_mulVec, Matrix.mul_assoc],
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [h1]; exact hA_psd (Jmat *ᵥ x)
  have hB_det : B.det = A.det := by
    have hJsq : Jmat.det * Jmat.det = 1 := by
      have h := congrArg Matrix.det hJmat_orth
      simpa [Matrix.det_mul, Matrix.det_transpose] using h
    calc B.det = Jmat.det * A.det * Jmat.det := by simp [B, Matrix.det_mul, Matrix.det_transpose]
      _ = (Jmat.det * Jmat.det) * A.det := by ring
      _ = A.det := by rw [hJsq, one_mul]
  let LℂR : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (2 : ℝ)⁻¹ • (L - Jlin.comp (L.comp Jlin))
  have hLℂ_I (u : Fin n → ℂ) : LℂR (Complex.I • u) = Complex.I • LℂR u := by
    simp only [LℂR, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, Jlin,
      LinearMap.coe_mk, AddHom.coe_mk, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg,
      sub_neg_eq_add]
    rw [← smul_comm (2 : ℝ)⁻¹ Complex.I, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul,
      sub_neg_eq_add, add_comm]
  let Lℂ : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := LℂR
      map_add' := LℂR.map_add
      map_smul' := fun c u ↦ by
        rw [show c = (c.re : ℂ) + (c.im : ℂ) * Complex.I from (Complex.re_add_im c).symm]
        simp only [add_smul, mul_smul, map_add, RingHom.id_apply]
        have h1 : ∀ r : ℝ, ∀ w : Fin n → ℂ, LℂR ((r : ℂ) • w) = (r : ℂ) • LℂR w := fun r w ↦ by
          change LℂR (r • w) = r • LℂR w; exact LℂR.map_smul r w
        rw [h1 c.re u, h1 c.im (Complex.I • u), hLℂ_I] }
  have hLℂ_mat_real : LinearMap.toMatrix b b (Lℂ.restrictScalars ℝ) = (2 : ℝ)⁻¹ • (A + B) := by
    have hrest : Lℂ.restrictScalars ℝ = LℂR := rfl
    rw [hrest]
    simp only [LℂR, map_smul, map_sub]
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b]
    simp only [A, Jmat, B, hJmat_tr, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
  have hLℂ_eq_Hv (a c : Fin n) : (Lℂ (stdReVec c)) a = Hv a c := by
    have h1 : (Lℂ (stdReVec c)) a =
        ((2 : ℝ)⁻¹ : ℂ) * ((L (stdReVec c)) a - Complex.I * (L (stdImVec c)) a) := by
      change (LℂR (stdReVec c)) a = _
      simp only [LℂR, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, Jlin,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, I_smul_stdReVec,
        Complex.real_smul, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hwirt : wirtDelBar (fun w ↦ wirtDel (fun u ↦ (v u : ℂ)) w c) z a =
        ((4 : ℂ)⁻¹) *
          (((fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (stdReVec c)) z (stdReVec a) +
             fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (stdImVec c)) z (stdImVec a) : ℝ) : ℂ) +
           Complex.I *
            ((fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (stdReVec c)) z (stdImVec a) -
              fderiv ℝ (fun ξ ↦ fderiv ℝ v ξ (stdImVec c)) z (stdReVec a) : ℝ) : ℂ)) := by
      have hw_eq : (fun w ↦ wirtDel (fun u ↦ (v u : ℂ)) w c) =
          fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ v w (stdReVec c) : ℂ) -
            Complex.I * (fderiv ℝ v w (stdImVec c) : ℂ)) := by
        funext w
        rw [wirtDel_def]
        have hcomp : fderiv ℝ (fun u ↦ (v u : ℂ)) w = Complex.ofRealCLM.comp (fderiv ℝ v w) := by
          by_cases hd : DifferentiableAt ℝ v w
          · exact (Complex.ofRealCLM.hasFDerivAt.comp w hd.hasFDerivAt).fderiv
          · have hnd : ¬DifferentiableAt ℝ (fun u ↦ (v u : ℂ)) w := fun h ↦
              hd (Complex.reCLM.differentiableAt.comp w h)
            rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd,
              ContinuousLinearMap.comp_zero]
        rw [hcomp]; simp [smul_eq_mul]
      rw [hw_eq, wirtDelBar_def]
      have hfd1 : HasFDerivAt (fun w ↦ (fderiv ℝ v w (stdReVec c) : ℂ))
          (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ (stdReVec c)).comp
            (fderiv ℝ (fderiv ℝ v) z))) z :=
        Complex.ofRealCLM.hasFDerivAt.comp z
          ((ContinuousLinearMap.apply ℝ ℝ (stdReVec c)).hasFDerivAt.comp z hfd_diff.hasFDerivAt)
      have hfd2 : HasFDerivAt (fun w ↦ Complex.I * (fderiv ℝ v w (stdImVec c) : ℂ))
          ((Complex.I • Complex.ofRealCLM).comp ((ContinuousLinearMap.apply ℝ ℝ (stdImVec c)).comp
            (fderiv ℝ (fderiv ℝ v) z))) z :=
        (Complex.I • Complex.ofRealCLM).hasFDerivAt.comp z
          ((ContinuousLinearMap.apply ℝ ℝ (stdImVec c)).hasFDerivAt.comp z hfd_diff.hasFDerivAt)
      have hfd_tot := (hfd1.fun_sub hfd2).const_mul (2 : ℂ)⁻¹
      rw [hfd_tot.fderiv]
      simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, Complex.ofRealCLM_apply, smul_eq_mul,
        ← fderiv_apply_eq_sndFDeriv hv (stdReVec c),
        ← fderiv_apply_eq_sndFDeriv hv (stdImVec c),
        Complex.ofReal_add, Complex.ofReal_sub]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [h1]
    simp only [Hv, Matrix.of_apply, hwirt]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hL_re, hL_im,
        hsym (stdReVec a) (stdReVec c), hsym (stdImVec a) (stdImVec c)]
      norm_num; ring
    · simp only [Complex.mul_im, Complex.sub_im, Complex.add_im, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hL_re, hL_im,
        hsym (stdImVec a) (stdReVec c), hsym (stdReVec a) (stdImVec c)]
      norm_num; ring
  have hLℂ_mat_C : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) Lℂ = Hv := by
    ext a c
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    have hpi : Pi.single c (1 : ℂ) = stdReVec c := by
      ext j; simp [Pi.single_apply, stdReVec_apply]
    rw [hpi]
    exact hLℂ_eq_Hv a c
  have hHv_H : Hv.IsHermitian := by
    ext a c
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, ← hLℂ_eq_Hv]
    have hre_eq : ((Lℂ (stdReVec c)) a).re = ((Lℂ (stdReVec a)) c).re := by
      change ((LℂR (stdReVec c)) a).re = ((LℂR (stdReVec a)) c).re
      simp only [LℂR, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, Jlin,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, I_smul_stdReVec,
        Complex.real_smul, smul_eq_mul, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hL_re, hL_im,
        hsym (stdReVec a) (stdReVec c), hsym (stdImVec a) (stdImVec c)]
      ring
    have him_eq : -((Lℂ (stdReVec a)) c).im = ((Lℂ (stdReVec c)) a).im := by
      change -((LℂR (stdReVec a)) c).im = ((LℂR (stdReVec c)) a).im
      simp only [LℂR, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, Jlin,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, I_smul_stdReVec,
        Complex.real_smul, smul_eq_mul, Complex.mul_im, Complex.sub_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hL_re, hL_im,
        hsym (stdImVec a) (stdReVec c), hsym (stdReVec a) (stdImVec c)]
      ring
    exact Complex.ext (by simpa using hre_eq.symm) (by simpa using him_eq)
  have hHv_psd (u : Fin n → ℂ) : 0 ≤ (star u ⬝ᵥ Hv *ᵥ u).re := by
    have hLℂ_mul : Hv *ᵥ u = Lℂ u := by
      rw [← hLℂ_mat_C]; simp
    rw [hLℂ_mul]
    have hquad : (star u ⬝ᵥ Lℂ u).re = (b.repr u) ⬝ᵥ ((2 : ℝ)⁻¹ • (A + B)) *ᵥ (b.repr u) := by
      rw [← hLℂ_mat_real, LinearMap.toMatrix_mulVec_repr]
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      rw [← eIdx.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
      simp only [b, Module.Basis.repr_reindex_apply, Equiv.symm_apply_apply, realStdBasis_repr_inl,
        realStdBasis_repr_inr, LinearMap.restrictScalars_apply]
    rw [hquad]
    simp only [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]
    linarith [hA_psd (b.repr u), hB_psd (b.repr u)]
  have hHv_det_im : Hv.det.im = 0 := by
    simp only [hHv_H.det_eq_prod_eigenvalues, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_prod, Complex.ofReal_im]
  have hdet_avg_eq : (((2 : ℝ)⁻¹ • (A + B)).det) = (Hv.det.re) ^ 2 := by
    rw [← hLℂ_mat_real, LinearMap.det_toMatrix, LinearMap.det_restrictScalars_eq_normSq,
      ← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin n)), hLℂ_mat_C, Complex.normSq_apply,
      hHv_det_im, mul_zero, add_zero, sq]
  have hL_det_eq : LinearMap.det L = A.det := (LinearMap.det_toMatrix b L).symm
  obtain ⟨hA_nn, hAB_le⟩ := real_psd_det_mul_le_sq_det_avg hA_sym hB_sym hA_psd hB_psd
  rw [hB_det, hdet_avg_eq] at hAB_le
  refine ⟨hHv_H, hHv_psd, hL_det_eq ▸ hA_nn, ?_⟩
  rw [hL_det_eq]
  nlinarith [sq_nonneg Hv.det.re]

end MatrixDeterminantInequalities

/-! ### Part 2: Monge–Ampère determinant identity and Błocki's `C⁰` oscillation bound -/

section BlockiC0Estimate

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Pulling back a pointwise Monge–Ampère volume-ratio equation
`(τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x` by any local biholomorphism `Ψ : W → M`
gives the exact Hermitian determinant identity
`(hermMat τ₂ w).det.re = Real.exp (F (Ψ w)) * (hermMat σ₂ w).det.re`. -/
theorem det_hermMat_eq_exp_mul_det_of_wedgePow {n : ℕ} {W : Opens (Fin n → ℂ)}
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ_inv : σ.Invariant (.ofComplexManifold E M))
    (hτ_inv : τ.Invariant (.ofComplexManifold E M))
    {F : M → ℝ}
    (hMA : ∀ x : M, (τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x)
    {Ψ : W → M} (hΨ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ Ψ) (w : W) :
    (hermMat (SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff τ) w).det.re =
      Real.exp (F (Ψ w)) *
        (hermMat (SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff σ) w).det.re := by
  let hΨR : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, E) ∞ Ψ := (hΨ.restrictScalars ℝ).contMDiff
  let σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W := SmoothForm.mpullback Ψ hΨR σ
  let τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W := SmoothForm.mpullback Ψ hΨR τ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hΨ.contMDiff.mdifferentiable (by simp))
  have hpb_inv : ∀ {α : SmoothTwoForm 𝓘(ℝ, E) M},
      α.Invariant (.ofComplexManifold E M) →
      SmoothTwoForm.Invariant (SmoothForm.mpullback Ψ hΨR α)
        (.ofComplexManifold (Fin n → ℂ) W) := fun {α} hα ↦
    SmoothTwoForm.invariant_iff.mpr fun z u v ↦ by
      rw [SmoothForm.eval₂_mpullback, SmoothForm.eval₂_mpullback,
        (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute,
        (isPseudoholomorphic_iff.mp hJ z).mfderiv_apply_commute]
      exact SmoothTwoForm.invariant_iff.mp hα (Ψ z) _ _
  have hLHS := wedgePow_interleaveStd_eq_factorial_mul_det_re (hpb_inv hτ_inv) w
  have hRHS := wedgePow_interleaveStd_eq_factorial_mul_det_re (hpb_inv hσ_inv) w
  let v : Fin (2 * n) → TangentSpace 𝓘(ℝ, Fin n → ℂ) w := interleaveStd n
  have heval : (τ₂.wedgePow n).1 w v = Real.exp (F (Ψ w)) * (σ₂.wedgePow n).1 w v := by
    have hτw := congrArg (fun α ↦ α.1 w v) (mpullback_wedgePow Ψ hΨR τ n)
    have hσw := congrArg (fun α ↦ α.1 w v) (mpullback_wedgePow Ψ hΨR σ n)
    rw [← hτw, ← hσw]
    simp only [SmoothForm.mpullback_apply, hMA (Ψ w), ContinuousAlternatingMap.smul_apply,
      smul_eq_mul]
  rw [hLHS, hRHS] at heval
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac (by linarith)

/-- Uniform Riemannian volume lower bound for measurable subsets inside the radius-`3/2` balls
of a `HolomorphicCover`. -/
private lemma exists_cover_volume_lower_bound [FiniteDimensional ℂ E] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {n : ℕ} (cov : HolomorphicCover E M n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    let _ := kahlerRiemannianBundle hσ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    ∃ c_meas : ℝ, 0 < c_meas ∧ ∀ (i : Fin cov.count) (Q : Set (Fin n → ℂ)),
      MeasurableSet Q → Q ⊆ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) →
      MeasurableSet (cov.chart i '' { z : cov.dom i | z.1 ∈ Q }) ∧
      c_meas * (volume Q).toReal ≤
        (riemannianVolume 𝓘(ℝ, E) M (cov.chart i '' { z : cov.dom i | z.1 ∈ Q })).toReal := by
  classical
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have _ : IsManifold 𝓘(ℝ, E) (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  let _ : MeasurableSpace E := extChartAtMeasurableSpaceE (E := E)
  let _ : BorelSpace E := extChartAtBorelSpaceE (E := E)
  have hchart (i : Fin cov.count) : ∃ c_i : ℝ, 0 < c_i ∧ ∀ (Q : Set (Fin n → ℂ)),
      MeasurableSet Q → Q ⊆ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) →
      MeasurableSet (cov.chart i '' { z : cov.dom i | z.1 ∈ Q }) ∧
      c_i * (volume Q).toReal ≤
        (riemannianVolume 𝓘(ℝ, E) M (cov.chart i '' { z : cov.dom i | z.1 ∈ Q })).toReal := by
    let p : M := cov.basePt i
    let e₀ := chartAt E p
    let c₀E : E := e₀ p
    let r_i : ℝ := cov.radius i
    have hr_ne : r_i ≠ 0 := (cov.radius_pos i).ne'
    let L_i : (Fin n → ℂ) ≃L[ℝ] E :=
      { toFun := fun z ↦ cov.linEquiv (r_i • z)
        invFun := fun y ↦ r_i⁻¹ • cov.linEquiv.symm y
        map_add' := fun u v ↦ by rw [smul_add, map_add]
        map_smul' := fun c v ↦ by
          change cov.linEquiv (r_i • (c • v)) = c • cov.linEquiv (r_i • v)
          rw [smul_comm]
          exact cov.linEquiv.map_smul_of_tower c (r_i • v)
        left_inv := fun v ↦ by simp [smul_smul, hr_ne]
        right_inv := fun y ↦ by
          dsimp only
          rw [smul_smul, mul_inv_cancel₀ hr_ne, one_smul]
          exact cov.linEquiv.apply_symm_apply y
        continuous_toFun := cov.linEquiv.continuous.comp (continuous_id.const_smul r_i)
        continuous_invFun := cov.linEquiv.symm.continuous.const_smul r_i⁻¹ }
    let T_i : (Fin n → ℂ) ≃ₜ E := L_i.toHomeomorph.trans (Homeomorph.addRight c₀E)
    have hT_apply (z : Fin n → ℂ) : T_i z = cov.linEquiv (cov.radius i • z) + c₀E := rfl
    let Ksub : Set (cov.dom i) :=
      { z : cov.dom i | z.1 ∈ Metric.closedBall (0 : Fin n → ℂ) (3 / 2) }
    have hKsub_comp : IsCompact Ksub := by
      have hsub : (Subtype.val : cov.dom i → Fin n → ℂ) '' Ksub =
          Metric.closedBall (0 : Fin n → ℂ) (3 / 2) := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hz
          refine ⟨⟨z, cov.mem_dom_of_norm_le_two i (by
            have : ‖z‖ ≤ (3 : ℝ) / 2 := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hz
            linarith)⟩, hz, rfl⟩
      exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (hsub ▸ isCompact_closedBall 0 (3 / 2))
    let K_i : Set M := cov.chart i '' Ksub
    have hKi_comp : IsCompact K_i :=
      hKsub_comp.image ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff.continuous
    have hKi_ne : K_i.Nonempty :=
      ⟨cov.chart i ⟨0, cov.zero_mem_dom i⟩, ⟨0, cov.zero_mem_dom i⟩,
        by dsimp [Ksub]; rw [Metric.mem_closedBall, dist_self]; norm_num, rfl⟩
    have hKi_sub : K_i ⊆ e₀.source := by
      rintro _ ⟨z, -, rfl⟩
      exact e₀.map_target (cov.maps_to_target i z)
    have hdens_cont : ContinuousOn (chartVolumeDensity (I := 𝓘(ℝ, E)) p) K_i :=
      (contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := 0) p).continuousOn.mono hKi_sub
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := hKi_comp.exists_isMinOn hKi_ne hdens_cont
    let ρ_min : ℝ := chartVolumeDensity (I := 𝓘(ℝ, E)) p x_min
    have hρ_pos : 0 < ρ_min := chartVolumeDensity_pos (I := 𝓘(ℝ, E)) p (hKi_sub hx_min_mem)
    have _ : Measure.IsAddHaarMeasure ((volume : Measure (Fin n → ℂ)).map L_i) :=
      L_i.isAddHaarMeasure_map (volume : Measure (Fin n → ℂ))
    let ν : Measure E := (Module.finBasis ℝ E).addHaar
    let α : ℝ≥0 := Measure.addHaarScalarFactor ((volume : Measure (Fin n → ℂ)).map L_i) ν
    have hα_pos : 0 < α :=
      Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure
        ((volume : Measure (Fin n → ℂ)).map L_i) ν
    have hhaar_eq : (volume : Measure (Fin n → ℂ)).map L_i = (α : ENNReal) • ν :=
      Measure.isAddLeftInvariant_eq_smul ((volume : Measure (Fin n → ℂ)).map L_i) ν
    refine ⟨ρ_min * (α : ℝ)⁻¹, by positivity, fun Q hQ_meas hQ_sub ↦ ?_⟩
    let S : Set M := cov.chart i '' { z : cov.dom i | z.1 ∈ Q }
    have hS_sub_Ki : S ⊆ K_i := by
      rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hQ_sub hz, rfl⟩
    have hS_sub_src : S ⊆ e₀.source := hS_sub_Ki.trans hKi_sub
    have hS_img : (extChartAt 𝓘(ℝ, E) p) '' S = T_i '' Q := by
      ext y; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨z.1, hz, ?_⟩
        simp only [extChartAt_coe, HolomorphicCover.chart_apply, hT_apply, c₀E, e₀,
          modelWithCornersSelf_coe, Function.comp_apply, id_eq]
        exact ((chartAt E p).right_inv (cov.maps_to_target i z)).symm
      · rintro ⟨z, hz, rfl⟩
        have hz_dom : z ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by
          have : ‖z‖ ≤ (3 : ℝ) / 2 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hQ_sub hz
          linarith)
        refine ⟨cov.chart i ⟨z, hz_dom⟩, ⟨⟨z, hz_dom⟩, hz, rfl⟩, ?_⟩
        simp only [extChartAt_coe, HolomorphicCover.chart_apply, hT_apply, c₀E, e₀,
          modelWithCornersSelf_coe, Function.comp_apply, id_eq]
        exact (chartAt E p).right_inv (cov.maps_to_target i ⟨z, hz_dom⟩)
    have hS_meas : MeasurableSet S := by
      have hTiQ_meas : MeasurableSet (T_i '' Q) :=
        T_i.toMeasurableEquiv.measurableSet_image.mpr hQ_meas
      have hS_eq : S = e₀.source ∩ e₀ ⁻¹' (T_i '' Q) := by
        ext x; constructor
        · intro hx
          exact ⟨hS_sub_src hx, by rw [← hS_img]; exact ⟨x, hx, rfl⟩⟩
        · rintro ⟨hx_src, hx_pre⟩
          rw [← hS_img] at hx_pre
          rcases hx_pre with ⟨x', hx', heq⟩
          have hxx' : x' = x := by
            have := congrArg e₀.symm heq
            simpa [extChartAt_coe, e₀, e₀.left_inv (hS_sub_src hx'), e₀.left_inv hx_src] using this
          exact hxx' ▸ hx'
      have hcont_sub : Continuous (e₀.source.domRestrict e₀) :=
        continuousOn_iff_continuous_domRestrict.mp e₀.continuousOn
      have hS_sub : S = Subtype.val '' (e₀.source.domRestrict e₀ ⁻¹' (T_i '' Q)) := by
        rw [hS_eq]; ext x; constructor
        · rintro ⟨hx, hmem⟩; exact ⟨⟨x, hx⟩, hmem, rfl⟩
        · rintro ⟨⟨x, hx⟩, hmem, rfl⟩; exact ⟨hx, hmem⟩
      rw [hS_sub]
      exact e₀.open_source.isOpenEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr
        (hcont_sub.measurable hTiQ_meas)
    have hvol_S : (riemannianVolume 𝓘(ℝ, E) M S).toReal =
        ∫ y in T_i '' Q,
          chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm y) ∂ν := by
      have h := setIntegral_riemannianVolume_of_subset (I := 𝓘(ℝ, E)) hS_sub_src hS_meas
        (fun _ : M ↦ (1 : ℝ))
      rw [hS_img] at h
      simpa [Measure.real_def] using h
    have hTiQ_meas : MeasurableSet (T_i '' Q) :=
      T_i.toMeasurableEquiv.measurableSet_image.mpr hQ_meas
    have hTiQ_fin : ν (T_i '' Q) < ⊤ := by
      have hsub_comp : T_i '' Q ⊆ T_i '' Metric.closedBall (0 : Fin n → ℂ) (3 / 2) :=
        image_mono hQ_sub
      exact (measure_mono hsub_comp).trans_lt
        ((isCompact_closedBall (0 : Fin n → ℂ) (3 / 2)).image T_i.continuous).measure_lt_top
    have hν_TiQ : (ν (T_i '' Q)).toReal = (α : ℝ)⁻¹ * (volume Q).toReal := by
      have htr : ν (T_i '' Q) = ν (L_i '' Q) := by
        have hset : T_i '' Q = (fun y ↦ y + (-c₀E)) ⁻¹' (L_i '' Q) := by
          ext y; constructor
          · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, by simp [T_i]⟩
          · rintro ⟨z, hz, h⟩; exact ⟨z, hz, by change L_i z + c₀E = y; rw [h]; simp [add_assoc]⟩
        rw [hset, measure_preimage_add_right]
      have hLiQ_meas : MeasurableSet (L_i '' Q) :=
        L_i.toHomeomorph.toMeasurableEquiv.measurableSet_image.mpr hQ_meas
      have hmap : ((volume : Measure (Fin n → ℂ)).map L_i) (L_i '' Q) = volume Q := by
        rw [Measure.map_apply L_i.continuous.measurable hLiQ_meas, L_i.injective.preimage_image]
      have hsmul : volume Q = (α : ENNReal) * ν (L_i '' Q) := by
        rw [← hmap, hhaar_eq]; rfl
      rw [htr, hsmul, ENNReal.toReal_mul, ENNReal.coe_toReal]
      have hαne : (α : ℝ) ≠ 0 := by exact_mod_cast hα_pos.ne'
      field_simp [hαne]
    have hint_ge : ρ_min * (ν (T_i '' Q)).toReal ≤
        ∫ y in T_i '' Q,
          chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm y) ∂ν := by
      have hconst : ρ_min * (ν (T_i '' Q)).toReal = ∫ _y in T_i '' Q, ρ_min ∂ν := by
        simp [Measure.real_def, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const hTiQ_fin.ne) ?_ hTiQ_meas fun y hy ↦ ?_
      · have hcomp_im : IsCompact (T_i '' Metric.closedBall (0 : Fin n → ℂ) (3 / 2)) :=
          (isCompact_closedBall (0 : Fin n → ℂ) (3 / 2)).image T_i.continuous
        have hcont_y : ContinuousOn
            (fun y ↦ chartVolumeDensity (I := 𝓘(ℝ, E)) p ((extChartAt 𝓘(ℝ, E) p).symm y))
            (T_i '' Metric.closedBall (0 : Fin n → ℂ) (3 / 2)) := by
          refine hdens_cont.comp ?_ ?_
          · refine (e₀.continuousOn_symm).mono ?_
            rintro _ ⟨z, hz, rfl⟩
            have hz_dom : z ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by
              have : ‖z‖ ≤ (3 : ℝ) / 2 := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hz
              linarith)
            exact cov.maps_to_target i ⟨z, hz_dom⟩
          · rintro _ ⟨z, hz, rfl⟩
            have hz_dom : z ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by
              have : ‖z‖ ≤ (3 : ℝ) / 2 := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hz
              linarith)
            exact ⟨⟨z, hz_dom⟩, hz, rfl⟩
        exact (hcont_y.integrableOn_compact hcomp_im).mono_set (image_mono hQ_sub)
      · rcases hy with ⟨z, hz, rfl⟩
        have hz_dom : z ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by
          have : ‖z‖ ≤ (3 : ℝ) / 2 := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hQ_sub hz
          linarith)
        exact hx_min_le ⟨⟨z, hz_dom⟩, hQ_sub hz, rfl⟩
    refine ⟨hS_meas, ?_⟩
    rw [hvol_S, mul_assoc]
    rw [hν_TiQ] at hint_ge
    exact hint_ge
  by_cases h0 : cov.count = 0
  · refine ⟨1, zero_lt_one, fun i ↦ Fin.elim0 (h0 ▸ i)⟩
  · choose c hc_pos hc_bd using hchart
    have hne : (Finset.univ : Finset (Fin cov.count)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero h0⟩, Finset.mem_univ _⟩
    let c_meas : ℝ := Finset.univ.inf' hne c
    have hc_meas_pos : 0 < c_meas := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hc_pos i
    refine ⟨c_meas, hc_meas_pos, fun i Q hQ hQsub ↦ ⟨(hc_bd i Q hQ hQsub).1, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_univ i))
      ENNReal.toReal_nonneg).trans (hc_bd i Q hQ hQsub).2

/-- Błocki's local ABP volume lower bound in the chart around a global minimum `x_min` of `φ`:
produces a measurable subset `Q ⊆ closedBall 0 (3/2)` in some chart `cov.dom i` on which
`φ ∘ cov.chart i ≤ φ x_min + c₀ / 32` and whose Lebesgue measure is bounded below by
`vBall / (exp M_F * C₀ ^ n) ^ 2`. -/
private lemma blocki_abp_local_volume [FiniteDimensional ℂ E] {n : ℕ} (hn_pos : 1 ≤ n)
    (cov : HolomorphicCover E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hcov_ell : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      ∀ v : Fin n → ℂ,
        c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re)
    {M_F : ℝ} (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahlerForm E)
    (F : M → ℝ) (hF_bd : ∀ x, |F x| ≤ M_F)
    (hMA : ∀ x, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x)
    (x_min : M) (hx_min : IsMinOn φ Set.univ x_min) :
    let ε : ℝ := c₀ / 4
    let r_p : ℝ := ε / (4 * (n : ℝ))
    let M_det : ℝ := (Real.exp M_F * C₀ ^ n) ^ 2
    ∃ (i : Fin cov.count) (Q : Set (Fin n → ℂ)),
      MeasurableSet Q ∧ Q ⊆ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) ∧
      (volume (Metric.ball (0 : Fin n → ℂ) r_p)).toReal / M_det ≤ (volume Q).toReal ∧
      ∀ z : cov.dom i, z.1 ∈ Q → φ (cov.chart i z) ≤ φ x_min + ε / 8 := by
  classical
  let τ := σ.perturbedForm φ
  let m : ℝ := φ x_min
  let ε : ℝ := c₀ / 4
  have hε_pos : 0 < ε := by positivity
  let r_p : ℝ := ε / (4 * (n : ℝ))
  let M_det : ℝ := (Real.exp M_F * C₀ ^ n) ^ 2
  have hMdet_pos : 0 < M_det := by positivity
  obtain ⟨i, z_min, hz_min_lt, hchart_min⟩ := cov.cover x_min
  let σi := cov.pullbackForm σ i
  let τi := cov.pullbackForm τ i
  let φ_loc : (Fin n → ℂ) → ℝ :=
    fun y ↦ extZero (F := ℝ) (fun z : cov.dom i ↦ φ (cov.chart i z)) (z_min.1 + y)
  let q_quad : (Fin n → ℂ) → ℝ := fun y ↦ ∑ j : Fin n, ‖y j‖ ^ 2
  let u_loc : (Fin n → ℂ) → ℝ := fun y ↦ φ_loc y + ε * q_quad y
  have hball_maps : ∀ y ∈ Metric.closedBall (0 : Fin n → ℂ) ((1 : ℝ) / 2),
      z_min.1 + y ∈ cov.dom i ∧ ‖z_min.1 + y‖ ≤ (3 : ℝ) / 2 := by
    intro y hy
    have hy_le : ‖y‖ ≤ (1 : ℝ) / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hnorm : ‖z_min.1 + y‖ ≤ (3 : ℝ) / 2 := by
      calc ‖z_min.1 + y‖ ≤ ‖z_min.1‖ + ‖y‖ := norm_add_le _ _
        _ ≤ 1 + (1 : ℝ) / 2 := add_le_add hz_min_lt.le hy_le
        _ = (3 : ℝ) / 2 := by norm_num
    exact ⟨cov.mem_dom_of_norm_le_two i (by linarith), hnorm⟩
  have hφ_loc_eq {y : Fin n → ℂ} (hy : y ∈ Metric.closedBall (0 : Fin n → ℂ) ((1 : ℝ) / 2)) :
      φ_loc y = φ (cov.chart i ⟨z_min.1 + y, (hball_maps y hy).1⟩) := by
    simp only [φ_loc]; rw [extZero_of_mem _ (hball_maps y hy).1]
  have hφ_loc_0 : φ_loc 0 = m := by
    rw [hφ_loc_eq (by simp)]
    have hz0 : (⟨z_min.1 + 0, (hball_maps 0 (by simp)).1⟩ : cov.dom i) = z_min := by ext; simp
    rw [hz0]; exact congrArg φ hchart_min
  have hφ_loc_ge {y : Fin n → ℂ} (hy : y ∈ Metric.closedBall (0 : Fin n → ℂ) ((1 : ℝ) / 2)) :
      m ≤ φ_loc y := by
    rw [hφ_loc_eq hy]; exact hx_min (mem_univ _)
  have hq_cd : ContDiff ℝ ∞ q_quad := by
    refine ContDiff.sum fun j _ ↦ ?_
    have heq : (fun y : Fin n → ℂ ↦ ‖y j‖ ^ 2) =
        fun y ↦ (y j).re * (y j).re + (y j).im * (y j).im := by
      funext y; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [heq]
    have hre : ContDiff ℝ ∞ fun y : Fin n → ℂ ↦ (y j).re := (Complex.reCLM.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).restrictScalars ℝ)).contDiff
    have him : ContDiff ℝ ∞ fun y : Fin n → ℂ ↦ (y j).im := (Complex.imCLM.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).restrictScalars ℝ)).contDiff
    exact (hre.mul hre).add (him.mul him)
  have hu_cd_at {y : Fin n → ℂ} (hy : y ∈ Metric.closedBall (0 : Fin n → ℂ) ((1 : ℝ) / 2)) :
      ContDiffAt ℝ ∞ u_loc y := by
    have hmd : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun z : cov.dom i ↦ φ (cov.chart i z)) :=
      φ.contMDiff.comp ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff
    have h1 : ContDiffAt ℝ ∞ (extZero (F := ℝ) (fun z : cov.dom i ↦ φ (cov.chart i z)))
        (z_min.1 + y) :=
      contDiffAt_extZero_of_contMDiffAt (k := ∞) (hmd ⟨z_min.1 + y, (hball_maps y hy).1⟩)
    exact (h1.comp y (contDiffAt_const.add contDiffAt_id)).add
      (contDiffAt_const.mul hq_cd.contDiffAt)
  let P : Set (Fin n → ℂ) :=
    { y ∈ Metric.ball (0 : Fin n → ℂ) ((1 : ℝ) / 2) |
      φ_loc y ≤ m + ε / 8 ∧ ∀ v : Fin n → ℂ, 0 ≤ fderiv ℝ (fun w ↦ fderiv ℝ u_loc w v) y v }
  have hP_meas : MeasurableSet P := by
    have hP_eq : P = Metric.ball (0 : Fin n → ℂ) ((1 : ℝ) / 2) ∩ closure P := by
      ext y; constructor
      · intro hy; exact ⟨hy.1, subset_closure hy⟩
      · rintro ⟨hy_ball, hy_cl⟩
        have hy_clb := Metric.ball_subset_closedBall hy_ball
        have hnhds_ne : (𝓝[P] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
        refine ⟨hy_ball, ?_, fun v ↦ ?_⟩
        · have hcont : ContinuousAt φ_loc y := by
            have h1 := ((hu_cd_at hy_clb).continuousAt).sub
              (((continuous_const (y := ε)).mul hq_cd.continuous).continuousAt)
            convert h1 using 1; funext x; simp [u_loc]
          exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall (s := P) fun w hw ↦ hw.2.1)
        · have hcd2 : ContDiffAt ℝ 2 u_loc y := (hu_cd_at hy_clb).of_le (by simp)
          have hcont : ContinuousAt (fun w ↦ fderiv ℝ (fun ξ ↦ fderiv ℝ u_loc ξ v) w v) y := by
            have h1 : ContinuousAt (fderiv ℝ (fderiv ℝ u_loc)) y :=
              ((hcd2.fderiv_right (m := (1 : ℕ∞ω)) (by norm_num)).fderiv_right
                (m := (0 : ℕ∞ω)) (by norm_num)).continuousAt
            have h2 := (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
              ((ContinuousLinearMap.apply ℝ ((Fin n → ℂ) →L[ℝ] ℝ) v).continuous.continuousAt.comp
                h1)
            refine h2.congr ?_
            filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with w hw
            exact (fderiv_apply_eq_sndFDeriv
              ((hu_cd_at (Metric.ball_subset_closedBall hw)).of_le (by simp)) v v).symm
          exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall (s := P) fun w hw ↦ hw.2.2 v)
    rw [hP_eq]; exact Metric.isOpen_ball.measurableSet.inter isClosed_closure.measurableSet
  have hball_sub_img : Metric.ball (0 : Fin n → ℂ) r_p ⊆ realGradMap u_loc '' P := by
    intro p hp
    have hp_lt : ‖p‖ < r_p := by simpa [Metric.mem_ball, dist_zero_right] using hp
    let ip : (Fin n → ℂ) →L[ℝ] ℝ :=
      ∑ j : Fin n,
        (((p j).re • Complex.reCLM + (p j).im • Complex.imCLM).comp
          ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).restrictScalars ℝ))
    have hip_apply (y : Fin n → ℂ) :
        ip y = ∑ j : Fin n, ((p j).re * (y j).re + (p j).im * (y j).im) := by
      simp [ip]
    have hip_le (y : Fin n → ℂ) (hy : ‖y‖ ≤ (1 : ℝ) / 2) : |ip y| < ε / 8 := by
      have hsum : |ip y| ≤ (n : ℝ) * ‖p‖ * ((1 : ℝ) / 2) := by
        rw [hip_apply]
        calc |∑ j : Fin n, ((p j).re * (y j).re + (p j).im * (y j).im)|
            ≤ ∑ j : Fin n, |(p j).re * (y j).re + (p j).im * (y j).im| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, ‖p j‖ * ‖y j‖ := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hcs : ((p j).re * (y j).re + (p j).im * (y j).im) ^ 2 ≤
                  (‖p j‖ * ‖y j‖) ^ 2 := by
                rw [mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
                  Complex.normSq_apply, Complex.normSq_apply]
                nlinarith [sq_nonneg ((p j).re * (y j).im - (p j).im * (y j).re)]
              exact abs_le_of_sq_le_sq hcs (by positivity)
          _ ≤ ∑ _j : Fin n, ‖p‖ * ((1 : ℝ) / 2) := Finset.sum_le_sum fun j _ ↦
              mul_le_mul (norm_le_pi_norm p j) ((norm_le_pi_norm y j).trans hy) (norm_nonneg _)
                (norm_nonneg _)
          _ = (n : ℝ) * ‖p‖ * ((1 : ℝ) / 2) := by simp; ring
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hr : (n : ℝ) * r_p * ((1 : ℝ) / 2) = ε / 8 := by
        simp only [r_p]; field_simp [hnR.ne']; ring
      nlinarith
    let f_p : (Fin n → ℂ) → ℝ := fun y ↦ u_loc y - ip y
    have hfp_cont : ContinuousOn f_p (Metric.closedBall (0 : Fin n → ℂ) ((1 : ℝ) / 2)) :=
      fun y hy ↦ ((hu_cd_at hy).continuousAt.sub ip.continuous.continuousAt).continuousWithinAt
    obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
      (isCompact_closedBall (0 : Fin n → ℂ) ((1 : ℝ) / 2)).exists_isMinOn
        (Metric.nonempty_closedBall.mpr (by norm_num)) hfp_cont
    have hy₀_le0 : f_p y₀ ≤ m := by
      have h0 := hy₀_min (by simp : (0 : Fin n → ℂ) ∈ Metric.closedBall 0 ((1 : ℝ) / 2))
      simpa [f_p, u_loc, hφ_loc_0, q_quad] using h0
    have hy₀_ball : y₀ ∈ Metric.ball (0 : Fin n → ℂ) ((1 : ℝ) / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      have hy₀_le : ‖y₀‖ ≤ (1 : ℝ) / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_mem
      by_contra hge
      have heq : ‖y₀‖ = (1 : ℝ) / 2 := le_antisymm hy₀_le (not_lt.mp hge)
      have hq_ge : (1 : ℝ) / 4 ≤ q_quad y₀ := by
        obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin n)))
          ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ (fun j ↦ ‖y₀ j‖₊)
        have hnorm_j : ‖y₀ j₀‖ = (1 : ℝ) / 2 := by
          have : ‖y₀‖ = ‖y₀ j₀‖ := by
            rw [Pi.norm_def]; exact congrArg NNReal.toReal hj₀
          linarith
        calc (1 : ℝ) / 4 = ‖y₀ j₀‖ ^ 2 := by rw [hnorm_j]; norm_num
          _ ≤ ∑ j : Fin n, ‖y₀ j‖ ^ 2 :=
              Finset.single_le_sum (f := fun j ↦ ‖y₀ j‖ ^ 2)
                (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
      have hip_y₀ := (abs_lt.mp (hip_le y₀ hy₀_le)).2
      have hφ_y₀ := hφ_loc_ge hy₀_mem
      dsimp only [f_p, u_loc] at hy₀_le0
      nlinarith
    have hloc_min : IsLocalMin f_p y₀ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy₀_ball] with w hw
      exact hy₀_min (Metric.ball_subset_closedBall hw)
    have hfd_fp0 : fderiv ℝ f_p y₀ = 0 := hloc_min.fderiv_eq_zero
    have hgrad_p : realGradMap u_loc y₀ = p := by
      have hsub : fderiv ℝ f_p y₀ = fderiv ℝ u_loc y₀ - ip := by
        have h1 := ((hu_cd_at hy₀_mem).differentiableAt (by simp)).hasFDerivAt.sub ip.hasFDerivAt
        exact h1.fderiv
      have heq_clm : fderiv ℝ u_loc y₀ = ip := sub_eq_zero.mp (hsub ▸ hfd_fp0)
      funext j; apply Complex.ext
      · change fderiv ℝ u_loc y₀ (stdReVec j) = (p j).re
        rw [heq_clm, hip_apply]
        simp [stdReVec_apply, apply_ite Complex.re, apply_ite Complex.im]
      · change fderiv ℝ u_loc y₀ (stdImVec j) = (p j).im
        rw [heq_clm, hip_apply]
        simp [stdImVec_apply, apply_ite Complex.re, apply_ite Complex.im]
    have hpsd_y₀ (v : Fin n → ℂ) : 0 ≤ fderiv ℝ (fun w ↦ fderiv ℝ u_loc w v) y₀ v := by
      have hfp_diff : ∀ᶠ w in 𝓝 y₀, DifferentiableAt ℝ f_p w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hy₀_ball] with w hw
        exact ((hu_cd_at (Metric.ball_subset_closedBall hw)).differentiableAt (by simp)).sub
          ip.differentiableAt
      have hnn := fderiv_fderiv_self_nonneg_of_isLocalMin hfp_diff hloc_min v
      have heq_f2 : fderiv ℝ (fderiv ℝ f_p) y₀ = fderiv ℝ (fderiv ℝ u_loc) y₀ := by
        have hev : fderiv ℝ f_p =ᶠ[𝓝 y₀] fun w ↦ fderiv ℝ u_loc w - ip := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hy₀_ball] with w hw
          exact (((hu_cd_at (Metric.ball_subset_closedBall hw)).differentiableAt
            (by simp)).hasFDerivAt.sub ip.hasFDerivAt).fderiv
        rw [hev.fderiv_eq]
        have hd1 : DifferentiableAt ℝ (fderiv ℝ u_loc) y₀ :=
          (((hu_cd_at hy₀_mem).of_le (by simp) : ContDiffAt ℝ 2 u_loc y₀).fderiv_right
            (m := (1 : ℕ∞ω)) (by norm_num)).differentiableAt (by simp)
        simpa using (hd1.hasFDerivAt.fun_sub (hasFDerivAt_const ip y₀)).fderiv
      rw [fderiv_apply_eq_sndFDeriv ((hu_cd_at hy₀_mem).of_le (by simp)), ← heq_f2]
      exact hnn
    have hφ_y₀_le : φ_loc y₀ ≤ m + ε / 8 := by
      have hq_nn : 0 ≤ q_quad y₀ := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hy₀_le : ‖y₀‖ ≤ (1 : ℝ) / 2 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy₀_mem
      have hip_y₀ := (abs_lt.mp (hip_le y₀ hy₀_le)).2
      dsimp only [f_p, u_loc] at hy₀_le0
      nlinarith
    exact ⟨y₀, ⟨hy₀_ball, hφ_y₀_le, hpsd_y₀⟩, hgrad_p⟩
  have hdet_P (y : Fin n → ℂ) (hy : y ∈ P) :
      0 ≤ LinearMap.det ((fderiv ℝ (realGradMap u_loc) y).toLinearMap) ∧
      LinearMap.det ((fderiv ℝ (realGradMap u_loc) y).toLinearMap) ≤ M_det := by
    have hy_cl := Metric.ball_subset_closedBall hy.1
    obtain ⟨hHv_H, hHv_psd, hL_nn, hL_le⟩ :=
      det_fderiv_realGradMap_le_sq_det_wirt ((hu_cd_at hy_cl).of_le (by simp)) hy.2.2
    let z : cov.dom i := ⟨z_min.1 + y, (hball_maps y hy_cl).1⟩
    let Hv : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun a b ↦ 2 * wirtDelBar (fun w ↦ wirtDel (fun ξ ↦ (u_loc ξ : ℂ)) w b) y a
    have hHv_eq : Hv = hermMat τi z - hermMat σi z + ((2 * ε : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) := by
      let φi : C^∞⟮𝓘(ℝ, Fin n → ℂ), cov.dom i; 𝓘(ℝ, ℝ), ℝ⟯ :=
        ⟨fun w ↦ φ (cov.chart i w),
          φ.contMDiff.comp ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff⟩
      have hτi_eq : τi = σi + realIDelDelBar (Fin n → ℂ) φi := by
        have hpert : τ = σ + realIDelDelBar E φ := SmoothTwoForm.perturbedForm_def σ φ
        have h1 : τi = SmoothForm.mpullback (cov.chart i)
            (by simpa using (cov.chart_isLocalDiffeomorph i).contMDiff.restrictScalars ℝ)
            (σ + realIDelDelBar E φ) := by rw [← hpert]; rfl
        rw [h1, map_add, mpullback_realIDelDelBar (cov.chart_isLocalDiffeomorph i).contMDiff φ]
        rfl
      have hdd_eq (a b : Fin n) :
          2 * wirtDelBar (fun w ↦ wirtDel (fun ξ ↦ (φ_loc ξ : ℂ)) w b) y a =
            hermMat τi z a b - hermMat σi z a b := by
        have htr : hermMat τi z a b - hermMat σi z a b =
            hermMat (realIDelDelBar (Fin n → ℂ) φi) z a b := by
          rw [hτi_eq, hermMat_add]; simp
        rw [htr, hermMat_realIDelDelBar φi z a b]
        congr 1
        have hdel_shift (w : Fin n → ℂ) :
            wirtDel (fun ξ ↦ (φ_loc ξ : ℂ)) w b =
              wirtDel (fun ξ ↦ (extZero (F := ℝ) (φi : cov.dom i → ℝ) ξ : ℂ))
                (z_min.1 + w) b := by
          rw [wirtDel_def, wirtDel_def]
          have hfd := fderiv_comp_add_left (𝕜 := ℝ)
            (f := fun u ↦ (extZero (F := ℝ) (φi : cov.dom i → ℝ) u : ℂ)) (x := w) z_min.1
          change (2 : ℂ)⁻¹ •
            ((fderiv ℝ (fun ξ ↦ (extZero (F := ℝ) (φi : cov.dom i → ℝ) (z_min.1 + ξ) : ℂ)) w)
              (stdReVec b) - Complex.I •
              (fderiv ℝ (fun ξ ↦ (extZero (F := ℝ) (φi : cov.dom i → ℝ) (z_min.1 + ξ) : ℂ)) w)
              (stdImVec b)) = _
          rw [hfd]
        simp_rw [hdel_shift]
        rw [wirtDelBar_def, wirtDelBar_def]
        have hfd2 := fderiv_comp_add_left (𝕜 := ℝ)
          (f := fun u ↦ wirtDel (fun ξ ↦ (extZero (F := ℝ) (φi : cov.dom i → ℝ) ξ : ℂ)) u b)
          (x := y) z_min.1
        rw [hfd2]
      have hq_wirt (a b : Fin n) :
          2 * wirtDelBar (fun w ↦ wirtDel (fun ξ ↦ (ε * q_quad ξ : ℂ)) w b) y a =
            ((2 * ε : ℝ) : ℂ) * (1 : Matrix (Fin n) (Fin n) ℂ) a b := by
        have hq_del (w : Fin n → ℂ) :
            wirtDel (fun ξ ↦ (ε * q_quad ξ : ℂ)) w b = (ε : ℂ) * star (w b) := by
          have h1 : (fun ξ ↦ (ε * q_quad ξ : ℂ)) =
              fun ξ ↦ (ε : ℂ) * ∑ j : Fin n, Complex.conjCLE (ξ j) * ξ j := by
            funext ξ; simp only [q_quad, Complex.ofReal_sum, Complex.ofReal_pow,
              Complex.conj_mul', Complex.conjCLE_apply]
          rw [h1]
          have hsum := (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
            ((Complex.conjCLE.toContinuousLinearMap.comp
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).restrictScalars
                ℝ)).hasFDerivAt (x := w)).fun_mul
              (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j).restrictScalars
                ℝ).hasFDerivAt (x := w))).const_mul (ε : ℂ)
          have hfd_sum :
              fderiv ℝ (fun ξ : Fin n → ℂ ↦ (ε : ℂ) * ∑ j : Fin n, Complex.conjCLE (ξ j) * ξ j) w =
                _ := hsum.fderiv
          rw [wirtDel_def, hfd_sum]
          simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply,
            ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, stdReVec_apply, stdImVec_apply,
            smul_eq_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
            apply_ite (starRingEnd ℂ), map_one, map_zero, Complex.conj_I,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, RCLike.star_def]
          ring_nf; simp only [Complex.I_sq]; ring
        simp_rw [hq_del]
        let Cb : (Fin n → ℂ) →L[ℝ] ℂ :=
          ((ε : ℂ) • Complex.conjCLE.toContinuousLinearMap).comp
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) b).restrictScalars ℝ)
        have hfd : fderiv ℝ (fun w : Fin n → ℂ ↦ (ε : ℂ) * star (w b)) y = Cb := by
          have h : HasFDerivAt (fun w : Fin n → ℂ ↦ (ε : ℂ) * star (w b)) Cb y := by
            convert Cb.hasFDerivAt (x := y) using 1
            funext w; simp [Cb, RCLike.star_def]
          exact h.fderiv
        rw [wirtDelBar_def, hfd]
        simp only [Cb, ContinuousLinearMap.comp_apply, smul_apply,
          ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply,
          stdReVec_apply, stdImVec_apply, smul_eq_mul, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp; ring_nf; simp only [Complex.I_sq]; ring
        · simp [hab, Ne.symm hab]
      ext a b
      simp only [Hv, Matrix.of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hcd_φ : ContDiffAt ℝ 2 (fun ξ ↦ (φ_loc ξ : ℂ)) y := by
        have h1 : ContDiffAt ℝ ∞ φ_loc y := by
          have h := (hu_cd_at hy_cl).sub ((contDiffAt_const (c := ε)).mul hq_cd.contDiffAt)
          convert h using 1; funext ξ; simp [u_loc]
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp y h1).of_le (by simp)
      have hcd_q : ContDiffAt ℝ 2 (fun ξ ↦ (ε * q_quad ξ : ℂ)) y :=
        contDiffAt_const.mul ((Complex.ofRealCLM.contDiff (n := (2 : ℕ∞ω))).contDiffAt.comp y
          (hq_cd.contDiffAt.of_le (by simp)))
      have hdel_add : (fun w ↦ wirtDel (fun ξ ↦ (u_loc ξ : ℂ)) w b) =ᶠ[𝓝 y]
          fun w ↦ wirtDel (fun ξ ↦ (φ_loc ξ : ℂ)) w b +
            wirtDel (fun ξ ↦ (ε * q_quad ξ : ℂ)) w b := by
        filter_upwards [hcd_φ.eventually (by simp : (2 : ℕ∞ω) ≠ ∞),
          hcd_q.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)] with w h1 h2
        have hu_eq : (fun ξ ↦ (u_loc ξ : ℂ)) =
            (fun ξ ↦ (φ_loc ξ : ℂ)) + (fun ξ ↦ (ε * q_quad ξ : ℂ)) := by
          funext ξ; simp [u_loc]
        rw [hu_eq]
        exact wirtDel_add (h1.differentiableAt (by simp)) (h2.differentiableAt (by simp)) b
      rw [wirtDelBar_congr_of_eventuallyEq hdel_add a,
        wirtDelBar_add (contDiffAt_wirtDel (k := 1) hcd_φ b |>.differentiableAt (by simp))
          (contDiffAt_wirtDel (k := 1) hcd_q b |>.differentiableAt (by simp)) a,
        mul_add, hdd_eq a b, hq_wirt a b]
    have hHv_le_τ (v : Fin n → ℂ) :
        (star v ⬝ᵥ Hv *ᵥ v).re ≤ (star v ⬝ᵥ hermMat τi z *ᵥ v).re := by
      have hσ_ge := (hcov_ell i z (hball_maps y hy_cl).2 v).1
      have hdiff : (star v ⬝ᵥ Hv *ᵥ v).re =
          (star v ⬝ᵥ hermMat τi z *ᵥ v).re - (star v ⬝ᵥ hermMat σi z *ᵥ v).re +
          2 * ε * (star v ⬝ᵥ v).re := by
        rw [hHv_eq]
        simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_sub, dotProduct_smul, Complex.add_re, Complex.sub_re,
          smul_eq_mul, Complex.re_ofReal_mul]
      have hvv_nn : 0 ≤ (star v ⬝ᵥ v).re := by
        simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re]
        exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have h2ε : 2 * ε ≤ c₀ := by simp only [ε]; linarith
      nlinarith
    have hτi_pos : (hermMat τi z).PosDef := hermMat_posDef (cov.pullbackForm_isKahler hτ i) z
    have hdet_Hv_le_τ := herm_psd_det_le_of_le hHv_H hHv_psd hτi_pos hHv_le_τ
    have hdet_τ_eq : (hermMat τi z).det.re =
        Real.exp (F (cov.chart i z)) * (hermMat σi z).det.re :=
      det_hermMat_eq_exp_mul_det_of_wedgePow hσ.invariant hτ.invariant hMA
        (cov.chart_isLocalDiffeomorph i) z
    have hdet_σ_le : (hermMat σi z).det.re ≤ C₀ ^ n := by
      let Cmat : Matrix (Fin n) (Fin n) ℂ := (C₀ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
      have hC_pos : Cmat.PosDef := by
        refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
        · ext a b; by_cases hab : a = b <;> simp [Cmat, hab, Ne.symm]
        · have hvv : 0 < (star v ⬝ᵥ v).re := by
            obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
            have h1 : 0 < ‖v k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
            simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def,
              Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2)
              (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k))
          have him : (star v ⬝ᵥ Cmat *ᵥ v).im = 0 := by
            simp only [Cmat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Complex.im_sum,
              Pi.star_apply, Pi.smul_apply, smul_eq_mul, RCLike.star_def]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
              Complex.ofReal_im]
          have hre : 0 < (star v ⬝ᵥ Cmat *ᵥ v).re := by
            simp only [Cmat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
              Complex.re_ofReal_mul]
            exact mul_pos hC₀ hvv
          exact RCLike.pos_iff.mpr ⟨hre, him⟩
      have hσ_pos := hermMat_posDef (cov.pullbackForm_isKahler hσ i) z
      have hle_C (v : Fin n → ℂ) :
          (star v ⬝ᵥ hermMat σi z *ᵥ v).re ≤ (star v ⬝ᵥ Cmat *ᵥ v).re := by
        simpa [Cmat, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.re_ofReal_mul] using (hcov_ell i z (hball_maps y hy_cl).2 v).2
      have hbd := (herm_psd_det_le_of_le hσ_pos.isHermitian
        (fun v ↦ by
          by_cases hv : v = 0
          · simp [hv]
          · exact (RCLike.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.mp hσ_pos).2 hv)).1.le)
        hC_pos hle_C).2
      have hC_det : Cmat.det.re = C₀ ^ n := by
        rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      exact hC_det ▸ hbd
    have hHv_det_bd : Hv.det.re ≤ Real.exp M_F * C₀ ^ n := by
      calc Hv.det.re ≤ (hermMat τi z).det.re := hdet_Hv_le_τ.2
        _ = Real.exp (F (cov.chart i z)) * (hermMat σi z).det.re := hdet_τ_eq
        _ ≤ Real.exp M_F * C₀ ^ n := by
            have hσ_nn : 0 ≤ (hermMat σi z).det.re :=
              (RCLike.pos_iff.mp (hermMat_posDef (cov.pullbackForm_isKahler hσ i) z).det_pos).1.le
            exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hF_bd _))) hdet_σ_le
              hσ_nn (Real.exp_pos _).le
    exact ⟨hL_nn, hL_le.trans (pow_le_pow_left₀ hdet_Hv_le_τ.1 hHv_det_bd 2)⟩
  have hvolP_ge :
      (volume (Metric.ball (0 : Fin n → ℂ) r_p)).toReal / M_det ≤ (volume P).toReal := by
    have h1 : volume (Metric.ball (0 : Fin n → ℂ) r_p) ≤
        ∫⁻ y in P, ENNReal.ofReal |(fderiv ℝ (realGradMap u_loc) y).det| ∂volume := by
      calc volume (Metric.ball (0 : Fin n → ℂ) r_p)
          ≤ volume (realGradMap u_loc '' P) := measure_mono hball_sub_img
        _ ≤ ∫⁻ y in P, ENNReal.ofReal |(fderiv ℝ (realGradMap u_loc) y).det| ∂volume :=
            addHaar_image_le_lintegral_abs_det_fderiv volume hP_meas fun y hy ↦ by
              have hhas := hasFDerivAt_realGradMap
                ((hu_cd_at (Metric.ball_subset_closedBall hy.1)).of_le (by simp))
              exact hhas.differentiableAt.hasFDerivAt.hasFDerivWithinAt
    have h2 : ∫⁻ y in P, ENNReal.ofReal |(fderiv ℝ (realGradMap u_loc) y).det| ∂volume ≤
        ENNReal.ofReal M_det * volume P := by
      calc ∫⁻ y in P, ENNReal.ofReal |(fderiv ℝ (realGradMap u_loc) y).det| ∂volume
          ≤ ∫⁻ _y in P, ENNReal.ofReal M_det ∂volume := by
            refine setLIntegral_mono' hP_meas fun y hy ↦ ENNReal.ofReal_le_ofReal ?_
            have ⟨hnn, hle⟩ := hdet_P y hy
            simpa [abs_of_nonneg hnn] using hle
        _ = ENNReal.ofReal M_det * volume P := by simp
    have h3 : volume (Metric.ball (0 : Fin n → ℂ) r_p) ≤ ENNReal.ofReal M_det * volume P :=
      h1.trans h2
    have hP_fin : volume P < ⊤ :=
      (measure_mono (s := P) (t := Metric.ball (0 : Fin n → ℂ) ((1 : ℝ) / 2))
        fun y hy ↦ hy.1).trans_lt Metric.isBounded_ball.measure_lt_top
    have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_fin.ne) h3
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hMdet_pos.le] at h4
    exact (div_le_iff₀' hMdet_pos).mpr h4
  let Q : Set (Fin n → ℂ) := (fun y ↦ z_min.1 + y) '' P
  have hQ_meas : MeasurableSet Q :=
    ((Homeomorph.addLeft z_min.1).toMeasurableEquiv.measurableSet_image).mpr hP_meas
  have hQ_sub : Q ⊆ Metric.closedBall (0 : Fin n → ℂ) ((3 : ℝ) / 2) := by
    rintro _ ⟨y, hy, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (hball_maps y (Metric.ball_subset_closedBall hy.1)).2
  have hvolQ : volume Q = volume P := by
    have hset : Q = (fun w ↦ (-z_min.1) + w) ⁻¹' P := by ext w; simp [Q]
    rw [hset, measure_preimage_add]
  refine ⟨i, Q, hQ_meas, hQ_sub, hvolQ.symm ▸ hvolP_ge, ?_⟩
  rintro z ⟨y, hy, hyz⟩
  have hy_cl := Metric.ball_subset_closedBall hy.1
  rw [show z = ⟨z_min.1 + y, (hball_maps y hy_cl).1⟩ from Subtype.ext hyz.symm, ← hφ_loc_eq hy_cl]
  exact hy.2.1

/-- **Błocki's `C⁰` oscillation estimate** (Błocki 2005 + Moser weak Harnack): on a compact
connected Hausdorff complex `n`-manifold (`n ≥ 1`), there exists `C_osc > 0` depending only on
`(cov, σ, c₀, C₀, M_F)` such that every smooth Kähler solution `τ = σ + i∂∂̄ φ` of
`(τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x` with `|F| ≤ M_F` satisfies
`∀ x y, |φ x - φ y| ≤ C_osc`. -/
theorem yau_c0_osc_bound [FiniteDimensional ℂ E] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    (cov : HolomorphicCover E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hcov_ell : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      ∀ v : Fin n → ℂ,
        c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re)
    {M_F : ℝ} (_hMF_nn : 0 ≤ M_F) :
    ∃ C_osc : ℝ, 0 < C_osc ∧
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯), (σ.perturbedForm φ).IsKahlerForm E →
        ∀ (F : M → ℝ), (∀ x, |F x| ≤ M_F) →
        (∀ x, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x) →
        ∀ x y : M, |φ x - φ y| ≤ C_osc := by
  classical
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundle hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  have _ : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have hdimR : 1 ≤ Module.finrank ℝ E := by
    have h2 : Module.finrank ℝ E = 2 * n := by
      have := Module.finrank_mul_finrank ℝ ℂ E
      rw [Complex.finrank_real_complex, hn] at this; omega
    omega
  obtain ⟨C_H, hCH_pos, hHarnack⟩ :=
    TauCeti.Manifold.exists_integral_neg_le_of_laplaceBeltrami_ge (I := 𝓘(ℝ, E)) (M := M) hdimR
  obtain ⟨c_meas, hc_meas_pos, hvol_cov⟩ := exists_cover_volume_lower_bound cov hσ
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let ε : ℝ := c₀ / 4
  have hε_pos : 0 < ε := by positivity
  let r_p : ℝ := ε / (4 * (n : ℝ))
  have hr_p_pos : 0 < r_p := by positivity
  let vBall : ℝ := (volume (Metric.ball (0 : Fin n → ℂ) r_p)).toReal
  have hvBall_pos : 0 < vBall := by
    have hpos : 0 < volume (Metric.ball (0 : Fin n → ℂ) r_p) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr_p_pos)
    have hlt : volume (Metric.ball (0 : Fin n → ℂ) r_p) < ⊤ :=
      Metric.isBounded_ball.measure_lt_top
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  let M_det : ℝ := (Real.exp M_F * C₀ ^ n) ^ 2
  have hMdet_pos : 0 < M_det := by positivity
  let δ_vol : ℝ := c_meas * (vBall / M_det)
  have hδ_pos : 0 < δ_vol := by positivity
  let C_osc : ℝ := ε / 8 + C_H * (2 * (n : ℝ)) / δ_vol
  have hCosc_pos : 0 < C_osc := by positivity
  refine ⟨C_osc, hCosc_pos, fun φ hτ F hF_bd hMA ↦ ?_⟩
  let τ := σ.perturbedForm φ
  obtain ⟨x_min, -, hx_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  obtain ⟨x_max, -, hx_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  let m : ℝ := φ x_min
  let Mmax : ℝ := φ x_max
  have hL1 : ∫ x, (Mmax - φ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤ C_H * (2 * (n : ℝ)) := by
    let u : M → ℝ := fun x ↦ φ x - Mmax
    have hu_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u :=
      (φ.contMDiff.of_le (by simp)).sub contMDiff_const
    have hu_nonpos (x : M) : u x ≤ 0 := sub_nonpos.mpr (hx_max (mem_univ x))
    have hu_zero : ∃ x₀, u x₀ = 0 := ⟨x_max, sub_self _⟩
    have hK_pos : 0 < 2 * (n : ℝ) := by positivity
    have hu_lap (x : M) : -(2 * (n : ℝ)) ≤ TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
      have htr_pos : 0 < kahlerTrace hσ τ x := by
        obtain ⟨b', -, hb'J, -, -, -⟩ := exists_unitaryBasis_isDiag hσ hn hτ.invariant x
        rw [kahlerTrace_eq_sum_unitary hσ hτ.invariant x b' hb'J]
        have hpos_j (j : Fin n) : 0 < τ.eval₂ x (b' (j, 0)) (b' (j, 1)) := by
          rw [hb'J j]
          exact SmoothTwoForm.tames_iff.mp hτ.tames x (b' (j, 0)) (b'.orthonormal.ne_zero (j, 0))
        exact Finset.sum_pos (fun j _ ↦ hpos_j j) ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
      have htr_σ : kahlerTrace hσ σ x = (n : ℝ) := by
        obtain ⟨b', -, hb'J, hσ_diag, -, -⟩ := exists_unitaryBasis_isDiag hσ hn hσ.invariant x
        rw [kahlerTrace_eq_sum_unitary hσ hσ.invariant x b' hb'J]
        have h1 (j : Fin n) : σ.eval₂ x (b' (j, 0)) (b' (j, 1)) = 1 := by
          simpa [SmoothBundleForm.eval₂_apply] using hσ_diag.2.2 j j
        simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have htr_dd : kahlerTrace hσ (realIDelDelBar E φ) x =
          (2 : ℝ)⁻¹ * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x := by
        simpa using kahlerTrace_realIDelDelBar hσ φ x
      have htr_eq : kahlerTrace hσ τ x =
          (n : ℝ) + (2 : ℝ)⁻¹ * TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x := by
        dsimp only [τ]; rw [SmoothTwoForm.perturbedForm_def, kahlerTrace_add, htr_σ, htr_dd]
      have hlap_u : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) u x =
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x := by
        have hφ2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 φ := φ.contMDiff.of_le (m := (2 : ℕ∞ω)) (by simp)
        have hsub := TauCeti.Manifold.laplaceBeltrami_sub 𝓘(ℝ, E) hφ2
          (contMDiff_const (c := Mmax)) x
        have hc0 : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) (fun _ : M ↦ Mmax) x = 0 := by
          simp [TauCeti.Manifold.laplaceBeltrami_const]
        change TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) ((⇑φ) - fun _ ↦ Mmax) x = _
        simpa [hc0] using hsub
      rw [hlap_u]; linarith
    simpa [u] using hHarnack (2 * (n : ℝ)) hK_pos u hu_cd hu_nonpos hu_zero hu_lap
  obtain ⟨i, Q, hQ_meas, hQ_sub, hvolQ_ge, hQ_le⟩ :=
    blocki_abp_local_volume hn_pos cov hσ hc₀ hC₀ hcov_ell φ hτ F hF_bd hMA x_min hx_min
  let A : Set M := cov.chart i '' { z : cov.dom i | z.1 ∈ Q }
  have hA_meas : MeasurableSet A := (hvol_cov i Q hQ_meas hQ_sub).1
  have hvolA_ge : δ_vol ≤ (riemannianVolume 𝓘(ℝ, E) M A).toReal :=
    (mul_le_mul_of_nonneg_left hvolQ_ge hc_meas_pos.le).trans (hvol_cov i Q hQ_meas hQ_sub).2
  have hA_sub : ∀ x ∈ A, Mmax - m - ε / 8 ≤ Mmax - φ x := by
    rintro _ ⟨z, hz, rfl⟩; dsimp only [m, ε]; linarith [hQ_le z hz]
  have hosc_le : Mmax - m ≤ C_osc := by
    have hint_M : Integrable (fun x : M ↦ Mmax - φ x) (riemannianVolume 𝓘(ℝ, E) M) :=
      (continuous_const.sub φ.contMDiff.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hmarkov : (Mmax - m - ε / 8) * (riemannianVolume 𝓘(ℝ, E) M A).toReal ≤
        ∫ x, (Mmax - φ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
      have h1 : (Mmax - m - ε / 8) * (riemannianVolume 𝓘(ℝ, E) M A).toReal =
          ∫ _x in A, (Mmax - m - ε / 8) ∂riemannianVolume 𝓘(ℝ, E) M := by
        simp [Measure.real_def, mul_comm]
      rw [h1]
      calc ∫ _x in A, (Mmax - m - ε / 8) ∂riemannianVolume 𝓘(ℝ, E) M
          ≤ ∫ x in A, (Mmax - φ x) ∂riemannianVolume 𝓘(ℝ, E) M :=
            setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
              hint_M.integrableOn hA_meas hA_sub
        _ ≤ ∫ x, (Mmax - φ x) ∂riemannianVolume 𝓘(ℝ, E) M :=
            setIntegral_le_integral hint_M
              (Filter.Eventually.of_forall fun x ↦ sub_nonneg.mpr (hx_max (mem_univ x)))
    by_cases hle0 : Mmax - m - ε / 8 ≤ 0
    · dsimp only [C_osc]
      linarith [div_pos (mul_pos hCH_pos (show 0 < 2 * (n : ℝ) by linarith)) hδ_pos]
    · have hpos_diff : 0 < Mmax - m - ε / 8 := not_le.mp hle0
      have hprod : (Mmax - m - ε / 8) * δ_vol ≤ C_H * (2 * (n : ℝ)) :=
        (mul_le_mul_of_nonneg_left hvolA_ge hpos_diff.le).trans (hmarkov.trans hL1)
      have hdiv : Mmax - m - ε / 8 ≤ C_H * (2 * (n : ℝ)) / δ_vol :=
        (le_div_iff₀ hδ_pos).mpr hprod
      dsimp only [C_osc]; linarith
  intro x y
  have hx1 : m ≤ φ x := hx_min (mem_univ x); have hx2 : φ x ≤ Mmax := hx_max (mem_univ x)
  have hy1 : m ≤ φ y := hx_min (mem_univ y); have hy2 : φ y ≤ Mmax := hx_max (mem_univ y)
  rw [abs_le]; constructor <;> linarith

end BlockiC0Estimate

end TauCeti

end
