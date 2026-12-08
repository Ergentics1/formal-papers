/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.EllipticBootstrap
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerHolder
import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauLaplacian
import PaperLib.Geometry.ComplexGeometricAnalysis.HermitianFrame

/-!
# Complex Hessian in Charts and Matrix `log det` Calculus

This file defines the complex `(1,1)`-Hessian `complexHessianOfBilin` of a real bilinear form and
the perturbed chart Hermitian matrix `perturbedChartHerm 𝒜 σ u` of a `C²` potential `u`, establishes
its Wirtinger-derivative identity and holomorphic coordinate-change law, proves that chartwise
positive definiteness makes `σ.perturbedForm φ` Kähler, and develops matrix `log det` calculus and
uniform quadratic bounds for positive definite Hermitian matrix fields.

## Main declarations

- `TauCeti.SmoothTwoForm.IsKahler.complexHessianOfBilin`
- `TauCeti.SmoothTwoForm.IsKahler.perturbedChartHerm`
- `TauCeti.SmoothTwoForm.IsKahler.perturbedChartHerm_eq_chartHerm_perturbedForm`
- `TauCeti.SmoothTwoForm.IsKahler.perturbedChartHerm_coordChange`
- `TauCeti.SmoothTwoForm.IsKahler.isKahler_perturbedForm_of_chartPosDef`
- `TauCeti.SmoothTwoForm.IsKahler.hasDerivAt_det`
- `TauCeti.SmoothTwoForm.IsKahler.hasDerivAt_real_log_det_re`
- `TauCeti.SmoothTwoForm.IsKahler.real_log_det_re_sub_eq_integral_trace_inv_mul_sub`
- `TauCeti.SmoothTwoForm.IsKahler.exists_uniform_quad_bounds_of_continuousOn_posDef`
- `TauCeti.SmoothTwoForm.IsKahler.hasCkHolderOn_matrix_inv_re_im`
-/

public section
noncomputable section

open ContinuousLinearMap Filter Manifold Metric Module PaperLib.Analysis.PDE Set TauCeti
  TauCeti.PDE Topology
open scoped ComplexOrder ContDiff Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

/-! ### Part 1: Complex Hessian of a real bilinear form and `perturbedChartHerm` -/

section ComplexHessian

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Complex `(1,1)`-Hessian matrix associated to a real continuous bilinear form
`H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ`, normalized so that for
`H = D²(u ∘ realCoordEquiv.symm)` it matches `chartHerm b (realIDelDelBar E u) = 2 ∂_α ∂_{β̄} u`. -/
def complexHessianOfBilin (H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun α β ↦
    let e (a : Fin (m + 1)) (j : Fin 2) : RealModel m :=
      EuclideanSpace.single (pairEquiv m (a, j)) (1 : ℝ)
    ((2⁻¹ : ℝ) * (H (e α 0) (e β 0) + H (e α 1) (e β 1)) : ℂ) +
      Complex.I * ((2⁻¹ : ℝ) * (H (e α 0) (e β 1) - H (e α 1) (e β 0)) : ℂ)

@[simp]
theorem complexHessianOfBilin_zero :
    complexHessianOfBilin (0 : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) = 0 := by
  ext α β
  simp [complexHessianOfBilin]

@[simp]
theorem complexHessianOfBilin_re (H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ)
    (α β : Fin (m + 1)) :
    (complexHessianOfBilin H α β).re =
      2⁻¹ * (H (EuclideanSpace.single (pairEquiv m (α, 0)) (1 : ℝ))
          (EuclideanSpace.single (pairEquiv m (β, 0)) (1 : ℝ)) +
        H (EuclideanSpace.single (pairEquiv m (α, 1)) (1 : ℝ))
          (EuclideanSpace.single (pairEquiv m (β, 1)) (1 : ℝ))) := by
  simp only [complexHessianOfBilin, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.im_ofReal_mul,
    Complex.add_im, Complex.sub_im, zero_mul, sub_zero, add_zero, sub_self, mul_zero]

@[simp]
theorem complexHessianOfBilin_im (H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ)
    (α β : Fin (m + 1)) :
    (complexHessianOfBilin H α β).im =
      2⁻¹ * (H (EuclideanSpace.single (pairEquiv m (α, 0)) (1 : ℝ))
          (EuclideanSpace.single (pairEquiv m (β, 1)) (1 : ℝ)) -
        H (EuclideanSpace.single (pairEquiv m (α, 1)) (1 : ℝ))
          (EuclideanSpace.single (pairEquiv m (β, 0)) (1 : ℝ))) := by
  simp only [complexHessianOfBilin, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.add_re, Complex.sub_re, zero_mul, one_mul, zero_add, add_zero, mul_zero]

theorem complexHessianOfBilin_add (H₁ H₂ : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) :
    complexHessianOfBilin (H₁ + H₂) = complexHessianOfBilin H₁ + complexHessianOfBilin H₂ := by
  ext α β
  simp only [complexHessianOfBilin, Matrix.add_apply, add_apply]
  push_cast
  ring

theorem complexHessianOfBilin_sub (H₁ H₂ : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) :
    complexHessianOfBilin (H₁ - H₂) = complexHessianOfBilin H₁ - complexHessianOfBilin H₂ := by
  ext α β
  simp only [complexHessianOfBilin, Matrix.sub_apply, sub_apply]
  push_cast
  ring

theorem complexHessianOfBilin_smul (r : ℝ) (H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) :
    complexHessianOfBilin (r • H) = (r : ℂ) • complexHessianOfBilin H := by
  ext α β
  simp only [complexHessianOfBilin, Matrix.smul_apply, smul_apply, smul_eq_mul]
  push_cast
  ring

theorem complexHessianOfBilin_isHermitian {H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ}
    (hH : ∀ x y, H x y = H y x) :
    (complexHessianOfBilin H).IsHermitian := by
  ext α β
  simp only [Matrix.conjTranspose_apply, complexHessianOfBilin, Complex.star_def, map_add,
    map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [hH (EuclideanSpace.single (pairEquiv m (β, 0)) (1 : ℝ))
      (EuclideanSpace.single (pairEquiv m (α, 0)) (1 : ℝ)),
    hH (EuclideanSpace.single (pairEquiv m (β, 1)) (1 : ℝ))
      (EuclideanSpace.single (pairEquiv m (α, 1)) (1 : ℝ)),
    hH (EuclideanSpace.single (pairEquiv m (β, 0)) (1 : ℝ))
      (EuclideanSpace.single (pairEquiv m (α, 1)) (1 : ℝ)),
    hH (EuclideanSpace.single (pairEquiv m (β, 1)) (1 : ℝ))
      (EuclideanSpace.single (pairEquiv m (α, 0)) (1 : ℝ))]
  push_cast
  ring

theorem complexHessianOfBilin_entry_norm_le (H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ)
    (α β : Fin (m + 1)) :
    ‖complexHessianOfBilin H α β‖ ≤ 2 * ‖H‖ := by
  have hev (p q : Fin (2 * m + 1 + 1)) :
      |H (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))| ≤ ‖H‖ := by
    calc |H (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))|
        = ‖H (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ))‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖H (EuclideanSpace.single p (1 : ℝ))‖ * ‖EuclideanSpace.single q (1 : ℝ)‖ :=
          le_opNorm _ _
      _ ≤ (‖H‖ * ‖EuclideanSpace.single p (1 : ℝ)‖) *
            ‖EuclideanSpace.single q (1 : ℝ)‖ :=
          mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
      _ = ‖H‖ := by
          rw [(EuclideanSpace.orthonormal_single (ι := Fin (2 * m + 1 + 1)) (𝕜 := ℝ)).1 _,
            (EuclideanSpace.orthonormal_single (ι := Fin (2 * m + 1 + 1)) (𝕜 := ℝ)).1 _,
            mul_one, mul_one]
  have hre : |(complexHessianOfBilin H α β).re| ≤ ‖H‖ := by
    rw [complexHessianOfBilin_re, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have h1 := (abs_add_le _ _).trans
      (add_le_add (hev (pairEquiv m (α, 0)) (pairEquiv m (β, 0)))
        (hev (pairEquiv m (α, 1)) (pairEquiv m (β, 1))))
    linarith
  have him : |(complexHessianOfBilin H α β).im| ≤ ‖H‖ := by
    rw [complexHessianOfBilin_im, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have h1 := (abs_sub _ _).trans
      (add_le_add (hev (pairEquiv m (α, 0)) (pairEquiv m (β, 1)))
        (hev (pairEquiv m (α, 1)) (pairEquiv m (β, 0))))
    linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- Pure algebraic trace identity linking `complexHessianOfBilin` with `realifyHerm`. -/
theorem trace_mul_complexHessianOfBilin_re
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (H : RealModel m →L[ℝ] RealModel m →L[ℝ] ℝ) :
    ((A * complexHessianOfBilin H).trace).re =
      2⁻¹ * ∑ p : Fin (2 * m + 1 + 1), ∑ q : Fin (2 * m + 1 + 1),
        realifyHerm A p q *
          H (EuclideanSpace.single p (1 : ℝ)) (EuclideanSpace.single q (1 : ℝ)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [← Equiv.sum_comp (pairEquiv m), Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp (pairEquiv m), Fintype.sum_prod_type, Fin.sum_univ_two,
    realifyHerm_apply_pair, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Complex.mul_re, complexHessianOfBilin_re, complexHessianOfBilin_im]
  ring

/-- Local Wirtinger-derivative identity for `complexHessianOfBilin`: for any `C²` real function `u`
on `RealModel m`, `complexHessianOfBilin (D² u (L z)) α β = 2 ∂_α ∂_{β̄} (u ∘ L)(z)`. -/
theorem complexHessianOfBilin_eq_two_mul_wirtinger
    (b : Basis (Fin (m + 1)) ℂ E) {u : RealModel m → ℝ} {z : E}
    (hu : ContDiffAt ℝ 2 u (realCoordEquiv b z)) (α β : Fin (m + 1)) :
    complexHessianOfBilin (fderiv ℝ (fderiv ℝ u) (realCoordEquiv b z)) α β =
      2 * wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (u (realCoordEquiv b w) : ℂ))) z := by
  let L := realCoordEquiv b
  let ξ := L z
  have hfc : ContDiffAt ℝ 2 (fun w ↦ u (L w)) z := hu.comp z L.contDiff.contDiffAt
  have hfd_ofReal (w : E) (hw : DifferentiableAt ℝ (fun y ↦ u (L y)) w) (v : E) :
      fderiv ℝ (fun y ↦ (u (L y) : ℂ)) w v = (fderiv ℝ (fun y ↦ u (L y)) w v : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp w hw.hasFDerivAt).fderiv
    exact congrArg (fun T : E →L[ℝ] ℂ ↦ T v) h
  have h1 : wirtingerDelBar b β (fun w ↦ (u (L w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ (fun y ↦ u (L y)) w (b β) : ℂ) +
        Complex.I * (fderiv ℝ (fun y ↦ u (L y)) w (Complex.I • b β) : ℂ)) := by
    filter_upwards [(hfc.of_le (m := 1) (by norm_num)).eventually (by simp)] with w hw
    have hd := hw.differentiableAt one_ne_zero
    rw [wirtingerDelBar_def, hfd_ofReal w hd (b β), hfd_ofReal w hd (Complex.I • b β)]
  have hd_dir (v : E) :
      HasFDerivAt (fun w ↦ (fderiv ℝ (fun y ↦ u (L y)) w v : ℂ))
        (Complex.ofRealCLM.comp (((fderiv ℝ (fderiv ℝ u) ξ).flip (L v)).comp
          L.toContinuousLinearMap)) z := by
    have hev_fn : (fun y' ↦ fderiv ℝ (fun y'' ↦ u (L y'')) y' v) =ᶠ[𝓝 z]
        fun y' ↦ fderiv ℝ u (L y') (L v) := by
      have hu1 := (hu.of_le (m := 1) (by norm_num)).eventually (by simp)
      filter_upwards [L.continuous.continuousAt.preimage_mem_nhds hu1] with y' hy'
      have hy1 : ContDiffAt ℝ 1 u (L y') := hy'
      have hd : DifferentiableAt ℝ u (L y') := hy1.differentiableAt one_ne_zero
      have hfd := (hd.hasFDerivAt.comp y' L.hasFDerivAt).fderiv
      exact congrArg (fun T : E →L[ℝ] ℝ ↦ T v) hfd
    have hstep1 : HasFDerivAt (fun y' ↦ fderiv ℝ u (L y') (L v))
        (((fderiv ℝ (fderiv ℝ u) ξ).flip (L v)).comp L.toContinuousLinearMap) z :=
      (hu.hasFDerivAt_fderiv_apply le_rfl (L v)).comp z L.hasFDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp z (hstep1.congr_of_eventuallyEq hev_fn)
  have hbar_fd :
      HasFDerivAt (fun w ↦ (2 : ℂ)⁻¹ * ((fderiv ℝ (fun y ↦ u (L y)) w (b β) : ℂ) +
          Complex.I * (fderiv ℝ (fun y ↦ u (L y)) w (Complex.I • b β) : ℂ)))
        ((2 : ℂ)⁻¹ • (Complex.ofRealCLM.comp
          (((fderiv ℝ (fderiv ℝ u) ξ).flip (L (b β))).comp L.toContinuousLinearMap) +
          Complex.I • Complex.ofRealCLM.comp
          (((fderiv ℝ (fderiv ℝ u) ξ).flip (L (Complex.I • b β))).comp
            L.toContinuousLinearMap))) z :=
    ((hd_dir (b β)).add ((hd_dir (Complex.I • b β)).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  rw [wirtingerDel_def, h1.fderiv_eq, hbar_fd.fderiv]
  simp only [smul_apply, add_apply, comp_apply, Complex.ofRealCLM_apply, flip_apply,
    ContinuousLinearEquiv.coe_coe, smul_eq_mul, L, realCoordEquiv_apply_basis,
    realCoordEquiv_apply_I_basis, complexHessianOfBilin]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination
    (2⁻¹ : ℂ) * (fderiv ℝ (fderiv ℝ u) ξ (EuclideanSpace.single (pairEquiv m (α, 1)) 1)
      (EuclideanSpace.single (pairEquiv m (β, 1)) 1) : ℂ) * hI2

/-- Holomorphic chain rule for `∂_α ∂_{β̄} (v ∘ T)` with `T` holomorphic (`C²` over `ℂ`) and `v`
real-valued `C²`. -/
private lemma wirtingerDel_wirtingerDelBar_comp_holo
    (b : Basis (Fin (m + 1)) ℂ E) {T : E → E} {v : E → ℝ} {z : E}
    (hT : ContDiffAt ℂ 2 T z) (hv : ContDiffAt ℝ 2 v (T z)) (α β : Fin (m + 1)) :
    let P := LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap
    wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (v (T w) : ℂ))) z =
      ∑ δ : Fin (m + 1), ∑ γ : Fin (m + 1),
        P δ α * wirtingerDel b δ (wirtingerDelBar b γ (fun y ↦ (v y : ℂ))) (T z) *
          star (P γ β) := by
  let _ : FiniteDimensional ℂ E := Module.Finite.of_basis b
  let Pfun : E → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    fun w ↦ LinearMap.toMatrix b b (fderiv ℂ T w).toLinearMap
  have hT_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℂ 2 T w := hT.eventually (by simp)
  have hv_ev : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ 2 v (T w) :=
    hT.continuousAt.preimage_mem_nhds (hv.eventually (by simp))
  have hsmul_split (c : ℂ) (γ : Fin (m + 1)) :
      c • b γ = c.re • b γ + c.im • (Complex.I • b γ) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
    congr 1
    apply Complex.ext <;> simp
  -- Step 1: First-order `∂̄` chain rule on a neighborhood of `z`.
  have hbar_comp : wirtingerDelBar b β (fun w ↦ (v (T w) : ℂ)) =ᶠ[𝓝 z]
      fun w ↦ ∑ γ : Fin (m + 1),
        star (Pfun w γ β) * wirtingerDelBar b γ (fun y ↦ (v y : ℂ)) (T w) := by
    filter_upwards [hT_ev, hv_ev] with w hTw hvw
    have hTdC : DifferentiableAt ℂ T w := hTw.differentiableAt (by simp)
    have hTdR : HasFDerivAt T ((fderiv ℂ T w).restrictScalars ℝ) w :=
      hTdC.hasFDerivAt.restrictScalars ℝ
    have hvd : DifferentiableAt ℝ (fun y ↦ (v y : ℂ)) (T w) :=
      Complex.ofRealCLM.differentiableAt.comp (T w) (hvw.differentiableAt (by simp))
    have hcomp_fd : fderiv ℝ (fun y ↦ (v (T y) : ℂ)) w =
        (fderiv ℝ (fun y ↦ (v y : ℂ)) (T w)).comp ((fderiv ℂ T w).restrictScalars ℝ) :=
      (hvd.hasFDerivAt.comp w hTdR).fderiv
    have hfd_v_ofReal (u : E) :
        fderiv ℝ (fun y ↦ (v y : ℂ)) (T w) u = (fderiv ℝ v (T w) u : ℂ) :=
      congrArg (fun L : E →L[ℝ] ℂ ↦ L u)
        (Complex.ofRealCLM.hasFDerivAt.comp (T w)
          (hvw.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hTb : fderiv ℂ T w (b β) = ∑ γ : Fin (m + 1), Pfun w γ β • b γ := by
      have h := (b.sum_repr (fderiv ℂ T w (b β))).symm
      refine h.trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
      simp [Pfun, LinearMap.toMatrix_apply]
    have hTIb : fderiv ℂ T w (Complex.I • b β) =
        ∑ γ : Fin (m + 1), (Complex.I * Pfun w γ β) • b γ := by
      rw [map_smul, hTb, Finset.smul_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by rw [smul_smul]
    have heval (c : ℂ) (γ : Fin (m + 1)) :
        fderiv ℝ v (T w) (c • b γ) =
          c.re * fderiv ℝ v (T w) (b γ) + c.im * fderiv ℝ v (T w) (Complex.I • b γ) := by
      rw [hsmul_split c γ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [wirtingerDelBar_def, hcomp_fd]
    simp only [comp_apply, ContinuousLinearMap.coe_restrictScalars', hfd_v_ofReal, hTb, hTIb,
      map_sum]
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [wirtingerDelBar_def, hfd_v_ofReal, hfd_v_ofReal,
      heval (Pfun w γ β) γ, heval (Complex.I * Pfun w γ β) γ]
    have hIr : (Complex.I * Pfun w γ β).re = -(Pfun w γ β).im := by simp
    have hIi : (Complex.I * Pfun w γ β).im = (Pfun w γ β).re := by simp
    have hconj : star (Pfun w γ β) = (Pfun w γ β).re - Complex.I * (Pfun w γ β).im := by
      apply Complex.ext <;> simp
    rw [hIr, hIi, hconj]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (2⁻¹ : ℂ) * ((Pfun w γ β).im : ℂ) * (fderiv ℝ v (T w) (Complex.I • b γ) : ℂ) * hI2
  -- Step 2: `star (Pfun · γ β)` is antiholomorphic (`∂_α = 0`).
  have hP_holo (γ : Fin (m + 1)) : DifferentiableAt ℂ (fun w ↦ Pfun w γ β) z := by
    have hfd1 : DifferentiableAt ℂ (fderiv ℂ T) z :=
      (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h1 : DifferentiableAt ℂ (fun w ↦ fderiv ℂ T w (b β)) z :=
      (ContinuousLinearMap.apply ℂ E (b β)).differentiableAt.comp z hfd1
    let coordCLM : E →L[ℂ] ℂ := (b.coord γ).toContinuousLinearMap
    have hrew : (fun w ↦ Pfun w γ β) = fun w ↦ coordCLM (fderiv ℂ T w (b β)) := by
      funext w; simp [Pfun, coordCLM, LinearMap.toMatrix_apply]
    rw [hrew]
    exact coordCLM.differentiableAt.comp z h1
  have hP_star_diff (γ : Fin (m + 1)) : DifferentiableAt ℝ (fun w ↦ star (Pfun w γ β)) z :=
    Complex.conjCLE.differentiableAt.comp z ((hP_holo γ).restrictScalars ℝ)
  have hP_star_del (γ : Fin (m + 1)) : wirtingerDel b α (fun w ↦ star (Pfun w γ β)) z = 0 := by
    have hfd : fderiv ℝ (fun w ↦ star (Pfun w γ β)) z =
        Complex.conjCLE.toContinuousLinearMap.comp
          ((fderiv ℂ (fun w ↦ Pfun w γ β) z).restrictScalars ℝ) :=
      (Complex.conjCLE.hasFDerivAt.comp z ((hP_holo γ).hasFDerivAt.restrictScalars ℝ)).fderiv
    rw [wirtingerDel_def, hfd]
    simp only [comp_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_smul, smul_eq_mul, map_mul,
      Complex.conj_I]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (2⁻¹ : ℂ) * (starRingEnd ℂ (fderiv ℂ (fun w ↦ Pfun w γ β) z (b α))) * hI2
  -- Step 3: Differentiability and `∂_α` chain rule for `w ↦ ∂̄_γ v (T w)`.
  have hbar_diff (γ : Fin (m + 1)) :
      DifferentiableAt ℝ (wirtingerDelBar b γ (fun y ↦ (v y : ℂ))) (T z) := by
    have hvC : ContDiffAt ℝ 2 (fun y ↦ (v y : ℂ)) (T z) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (T z) hv
    have hf1 : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (v y : ℂ))) (T z) :=
      (hvC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    let ev1 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (b γ)
    let ev2 : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Complex.I • b γ)
    have hfn : wirtingerDelBar b γ (fun y ↦ (v y : ℂ)) = fun y ↦
        (2 : ℂ)⁻¹ * (ev1 (fderiv ℝ (fun y' ↦ (v y' : ℂ)) y) +
          Complex.I * ev2 (fderiv ℝ (fun y' ↦ (v y' : ℂ)) y)) :=
      funext fun y ↦ wirtingerDelBar_def b γ _ y
    rw [hfn]
    exact ((ev1.differentiableAt.comp (T z) hf1).add
      ((ev2.differentiableAt.comp (T z) hf1).const_mul Complex.I)).const_mul (2 : ℂ)⁻¹
  have hTdR : DifferentiableAt ℝ T z := (hT.differentiableAt (by simp)).restrictScalars ℝ
  have hbar_comp_diff (γ : Fin (m + 1)) :
      DifferentiableAt ℝ (fun w ↦ wirtingerDelBar b γ (fun y ↦ (v y : ℂ)) (T w)) z :=
    (hbar_diff γ).comp z hTdR
  have hdel_comp (γ : Fin (m + 1)) :
      wirtingerDel b α (fun w ↦ wirtingerDelBar b γ (fun y ↦ (v y : ℂ)) (T w)) z =
        ∑ δ : Fin (m + 1), Pfun z δ α *
          wirtingerDel b δ (wirtingerDelBar b γ (fun y ↦ (v y : ℂ))) (T z) := by
    let g := wirtingerDelBar b γ (fun y ↦ (v y : ℂ))
    have hfd_T : HasFDerivAt T ((fderiv ℂ T z).restrictScalars ℝ) z :=
      (hT.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
    have hcomp_fd : fderiv ℝ (fun w ↦ g (T w)) z =
        (fderiv ℝ g (T z)).comp ((fderiv ℂ T z).restrictScalars ℝ) :=
      ((hbar_diff γ).hasFDerivAt.comp z hfd_T).fderiv
    have hTa : fderiv ℂ T z (b α) = ∑ δ : Fin (m + 1), Pfun z δ α • b δ := by
      have h := (b.sum_repr (fderiv ℂ T z (b α))).symm
      refine h.trans (Finset.sum_congr rfl fun δ _ ↦ ?_)
      simp [Pfun, LinearMap.toMatrix_apply]
    have hTIa : fderiv ℂ T z (Complex.I • b α) =
        ∑ δ : Fin (m + 1), (Complex.I * Pfun z δ α) • b δ := by
      rw [map_smul, hTa, Finset.smul_sum]
      refine Finset.sum_congr rfl fun δ _ ↦ by rw [smul_smul]
    have heval (c : ℂ) (δ : Fin (m + 1)) :
        fderiv ℝ g (T z) (c • b δ) =
          (c.re : ℂ) * fderiv ℝ g (T z) (b δ) +
            (c.im : ℂ) * fderiv ℝ g (T z) (Complex.I • b δ) := by
      rw [hsmul_split c δ, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    rw [wirtingerDel_def, hcomp_fd]
    simp only [comp_apply, ContinuousLinearMap.coe_restrictScalars', hTa, hTIa, map_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    rw [wirtingerDel_def, heval (Pfun z δ α) δ, heval (Complex.I * Pfun z δ α) δ]
    have hIr : (Complex.I * Pfun z δ α).re = -(Pfun z δ α).im := by simp
    have hIi : (Complex.I * Pfun z δ α).im = (Pfun z δ α).re := by simp
    have hsplit : Pfun z δ α = (Pfun z δ α).re + Complex.I * (Pfun z δ α).im := by
      apply Complex.ext <;> simp
    rw [hIr, hIi]
    conv_rhs => rw [hsplit]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      (2⁻¹ : ℂ) * ((Pfun z δ α).im : ℂ) * fderiv ℝ g (T z) (Complex.I • b δ) * hI2
  -- Step 4: Combine via product rule for `wirtingerDel`.
  let F : Fin (m + 1) → E → ℂ :=
    fun γ w ↦ star (Pfun w γ β) * wirtingerDelBar b γ (fun y ↦ (v y : ℂ)) (T w)
  have h1 : wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (v (T w) : ℂ))) z =
      wirtingerDel b α (fun w ↦ ∑ γ : Fin (m + 1), F γ w) z := by
    simp only [wirtingerDel_def, F, hbar_comp.fderiv_eq]
  have hF_diff : ∀ γ ∈ (Finset.univ : Finset (Fin (m + 1))), DifferentiableAt ℝ (F γ) z :=
    fun γ _ ↦ (hP_star_diff γ).mul (hbar_comp_diff γ)
  rw [h1, wirtingerDel_sum b α Finset.univ hF_diff]
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have hmul := wirtingerDel_mul b α (hP_star_diff γ) (hbar_comp_diff γ)
  change wirtingerDel b α (F γ) z = _ at hmul
  rw [hmul, hP_star_del γ, zero_mul, zero_add, hdel_comp γ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun δ _ ↦ by ring

section AtlasPerturbed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Perturbed chart Hermitian matrix `H_σ(ξ) + i∂∂̄ u(ξ)` in the `k`-th chart of `𝒜`, defined for
any function `u : M → ℝ` (in particular any `C²` function). -/
def perturbedChartHerm (𝒜 : FiniteHolomorphicAtlas b M) (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (u : M → ℝ) (k : Fin 𝒜.N) (ξ : RealModel m) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) +
    complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ)

theorem perturbedChartHerm_def (𝒜 : FiniteHolomorphicAtlas b M) (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (u : M → ℝ) (k : Fin 𝒜.N) (ξ : RealModel m) :
    perturbedChartHerm 𝒜 σ u k ξ =
      chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ) +
        complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ) := by rfl

/-- For a smooth potential `φ`, `perturbedChartHerm 𝒜 σ φ k ξ` coincides with the chart Hermitian
matrix of `σ.perturbedForm φ`. -/
theorem perturbedChartHerm_eq_chartHerm_perturbedForm
    (𝒜 : FiniteHolomorphicAtlas b M) (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (k : Fin 𝒜.N) {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k)) :
    perturbedChartHerm 𝒜 σ φ k ξ =
      chartHerm b (σ.perturbedForm φ) (𝒜.pt k) ((realCoordEquiv b).symm ξ) := by
  let L := realCoordEquiv b
  let z : E := L.symm ξ
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall hξ)
  have hu_cd : ContDiffOn ℝ ∞ (fun η ↦ φ (𝒜.chartInv k η)) (ball (𝒜.center k) (𝒜.rad k)) := by
    have h1 : ContMDiffOn 𝓘(ℝ, RealModel m) 𝓘(ℝ, ℝ) ∞ (fun η ↦ φ (𝒜.chartInv k η))
        (ball (𝒜.center k) (𝒜.rad k)) :=
      φ.contMDiff.comp_contMDiffOn ((𝒜.contMDiffOn_chartInv k).mono ball_subset_closedBall)
    exact contMDiffOn_iff_contDiffOn.1 h1
  have hu_at : ContDiffAt ℝ 2 (fun η ↦ φ (𝒜.chartInv k η)) (L z) := by
    have hLz : L z = ξ := L.apply_symm_apply ξ
    rw [hLz]
    exact (hu_cd.contDiffAt (isOpen_ball.mem_nhds hξ)).of_le (by simp)
  ext α β
  rw [perturbedChartHerm, Matrix.add_apply]
  have hLz : L z = ξ := L.apply_symm_apply ξ
  have hhess : complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun η ↦ φ (𝒜.chartInv k η))) ξ) α β =
      chartHerm b (realIDelDelBar E φ) (𝒜.pt k) z α β := by
    rw [← hLz, complexHessianOfBilin_eq_two_mul_wirtinger b hu_at α β,
      chartHerm_realIDelDelBar b φ (𝒜.pt k) hz α β]
    have hfn : (fun w ↦ (φ (𝒜.chartInv k (L w)) : ℂ)) =
        fun w ↦ (φ ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm w) : ℂ) := by
      funext w
      rw [𝒜.chartInv_def, L.symm_apply_apply]
    rw [hfn]
  rw [hhess]
  simp only [chartHerm_apply, SmoothTwoForm.perturbedForm_def, RoughForm.inChartAt_apply]
  have hadd (v : Fin 2 → TangentSpace 𝓘(ℝ, E) ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z)) :
      (σ + realIDelDelBar E φ).1 ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z) v =
        σ.1 ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z) v +
          (realIDelDelBar E φ).1 ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z) v := rfl
  rw [hadd, hadd]
  push_cast
  ring

/-- Holomorphic coordinate-change law for `perturbedChartHerm`: for any `C²` function `u : M → ℝ`,
`perturbedChartHerm 𝒜 σ u` transforms by `Pᵀ * · * conj(P)` on chart overlaps. -/
theorem perturbedChartHerm_coordChange [FiniteDimensional ℂ E]
    (𝒜 : FiniteHolomorphicAtlas b M) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    {k j : Fin 𝒜.N} {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k))
    (hj : 𝒜.chartInv k ξ ∈ chartPreimage b (𝒜.pt j) (𝒜.rad j)) :
    let L := realCoordEquiv b
    let z := L.symm ξ
    let T := extChartAt 𝓘(ℂ, E) (𝒜.pt j) ∘ (extChartAt 𝓘(ℂ, E) (𝒜.pt k)).symm
    let P := LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap
    perturbedChartHerm 𝒜 σ u k ξ =
      Pᵀ * perturbedChartHerm 𝒜 σ u j (𝒜.chartMap j (𝒜.chartInv k ξ)) * P.map star ∧
      IsUnit P := by
  let L := realCoordEquiv b
  let z : E := L.symm ξ
  let x : M := 𝒜.chartInv k ξ
  let η : RealModel m := 𝒜.chartMap j x
  let T : E → E := extChartAt 𝓘(ℂ, E) (𝒜.pt j) ∘ (extChartAt 𝓘(ℂ, E) (𝒜.pt k)).symm
  let P := LinearMap.toMatrix b b (fderiv ℂ T z).toLinearMap
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall hξ)
  have hx_eq : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z = x := (𝒜.chartInv_def k ξ).symm
  have hx_j : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source :=
    𝒜.mem_source_of_mem_chartPreimage j hj
  have hx_j' : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := by
    rwa [hx_eq]
  have hη_ball : η ∈ ball (𝒜.center j) (𝒜.rad j) :=
    𝒜.chartMap_mem_ball_of_mem_chartPreimage j hj
  have hTz : T z = L.symm η := by
    change extChartAt 𝓘(ℝ, E) (𝒜.pt j) ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z) = L.symm η
    rw [hx_eq]
    dsimp only [η]
    rw [𝒜.chartMap_def, L.symm_apply_apply]
  obtain ⟨hσ_cc, hP_unit⟩ := chartHerm_coordChange b hσ.invariant hz hx_j'
  refine ⟨?_, hP_unit⟩
  have hσ_eq : chartHerm b σ (𝒜.pt k) z =
      Pᵀ * chartHerm b σ (𝒜.pt j) (L.symm η) * P.map star := by
    have hTz' : extChartAt 𝓘(ℝ, E) (𝒜.pt j) ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z) = L.symm η :=
      hTz
    simpa only [hTz'] using hσ_cc
  -- Chart `C²` regularity of `u` in charts `k` and `j`.
  have huk_cd : ContDiffOn ℝ 2 (fun ζ ↦ u (𝒜.chartInv k ζ)) (ball (𝒜.center k) (𝒜.rad k)) :=
    contMDiffOn_iff_contDiffOn.1
      (hu.comp_contMDiffOn (((𝒜.contMDiffOn_chartInv k).mono ball_subset_closedBall).of_le
        (by simp)))
  have huj_cd : ContDiffOn ℝ 2 (fun ζ ↦ u (𝒜.chartInv j ζ)) (ball (𝒜.center j) (𝒜.rad j)) :=
    contMDiffOn_iff_contDiffOn.1
      (hu.comp_contMDiffOn (((𝒜.contMDiffOn_chartInv j).mono ball_subset_closedBall).of_le
        (by simp)))
  have huk_at : ContDiffAt ℝ 2 (fun ζ ↦ u (𝒜.chartInv k ζ)) (L z) := by
    rw [L.apply_symm_apply]; exact huk_cd.contDiffAt (isOpen_ball.mem_nhds hξ)
  have huj_at : ContDiffAt ℝ 2 (fun ζ ↦ u (𝒜.chartInv j ζ)) (L (T z)) := by
    rw [hTz, L.apply_symm_apply]; exact huj_cd.contDiffAt (isOpen_ball.mem_nhds hη_ball)
  have hT_cd : ContDiffAt ℂ 2 T z := by
    have h := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ, E)) (n := ∞) (𝒜.pt j) (𝒜.pt k)
      (by rw [PartialEquiv.trans_source, PartialEquiv.symm_source]; exact ⟨hz, hx_j'⟩)
    rw [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h
    exact h.of_le (by simp)
  let v : E → ℝ := fun y ↦ u ((extChartAt 𝓘(ℝ, E) (𝒜.pt j)).symm y)
  have hv_at : ContDiffAt ℝ 2 v (T z) := by
    have hrew : v = fun y ↦ u (𝒜.chartInv j (L y)) := by
      funext y; simp only [v, 𝒜.chartInv_def, L, ContinuousLinearEquiv.symm_apply_apply]
    rw [hrew]
    exact huj_at.comp (T z) L.contDiff.contDiffAt
  -- On a neighborhood of `z`, `u (chartInv k (L w)) = v (T w)`.
  have hev_uv : (fun w ↦ (u (𝒜.chartInv k (L w)) : ℂ)) =ᶠ[𝓝 z] fun w ↦ (v (T w) : ℂ) := by
    have hpre : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source ∈
        𝓝 z :=
      (continuousAt_extChartAt_symm'' hz).preimage_mem_nhds (extChartAt_source_mem_nhds' hx_j')
    filter_upwards [hpre] with w hw
    rw [𝒜.chartInv_def, L.symm_apply_apply]
    change (u ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm w) : ℂ) =
      (u ((extChartAt 𝓘(ℝ, E) (𝒜.pt j)).symm
        (extChartAt 𝓘(ℝ, E) (𝒜.pt j) ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm w))) : ℂ)
    rw [(extChartAt 𝓘(ℝ, E) (𝒜.pt j)).left_inv hw]
  have hhess_eq :
      complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun ζ ↦ u (𝒜.chartInv k ζ))) ξ) =
        Pᵀ * complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun ζ ↦ u (𝒜.chartInv j ζ))) η) *
          P.map star := by
    ext α β
    have hLz : L z = ξ := L.apply_symm_apply ξ
    have hLTz : L (T z) = η := by rw [hTz, L.apply_symm_apply]
    rw [← hLz, complexHessianOfBilin_eq_two_mul_wirtinger b huk_at α β]
    have hdelbar_ev :
        wirtingerDelBar b β (fun w ↦ (u (𝒜.chartInv k (L w)) : ℂ)) =ᶠ[𝓝 z]
          wirtingerDelBar b β (fun w ↦ (v (T w) : ℂ)) := by
      filter_upwards [hev_uv.eventuallyEq_nhds] with w hw
      simp only [wirtingerDelBar_def, hw.fderiv_eq]
    have hdel_eq :
        wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (u (𝒜.chartInv k (L w)) : ℂ))) z =
          wirtingerDel b α (wirtingerDelBar b β (fun w ↦ (v (T w) : ℂ))) z := by
      simp only [wirtingerDel_def, hdelbar_ev.fderiv_eq]
    rw [hdel_eq, wirtingerDel_wirtingerDelBar_comp_holo b hT_cd hv_at α β]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    have h1 := complexHessianOfBilin_eq_two_mul_wirtinger b huj_at γ δ
    rw [hLTz] at h1
    have hfn : (fun w ↦ (u (𝒜.chartInv j (L w)) : ℂ)) = fun w ↦ (v w : ℂ) := by
      funext w; simp only [v, 𝒜.chartInv_def, L, ContinuousLinearEquiv.symm_apply_apply]
    rw [hfn] at h1
    rw [h1]
    change 2 * (P γ α * wirtingerDel b γ (wirtingerDelBar b δ fun y ↦ (v y : ℂ)) (T z) *
      star (P δ β)) =
      P γ α * (2 * wirtingerDel b γ (wirtingerDelBar b δ fun w ↦ (v w : ℂ)) (T z)) * star (P δ β)
    ring
  change chartHerm b σ (𝒜.pt k) z +
      complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun ζ ↦ u (𝒜.chartInv k ζ))) ξ) =
    Pᵀ * (chartHerm b σ (𝒜.pt j) (L.symm η) +
      complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun ζ ↦ u (𝒜.chartInv j ζ))) η)) * P.map star
  rw [hσ_eq, hhess_eq, Matrix.mul_add, Matrix.add_mul]

/-- A smooth potential `φ` produces a Kähler form `σ.perturbedForm φ` whenever its perturbed chart
Hermitian matrix is positive definite on the quarter-radius ball of every chart of `𝒜`. -/
theorem isKahler_perturbedForm_of_chartPosDef [FiniteDimensional ℂ E]
    (𝒜 : FiniteHolomorphicAtlas b M) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hpos : ∀ k : Fin 𝒜.N, ∀ ξ ∈ ball (𝒜.center k) (𝒜.rad k / 4),
      (perturbedChartHerm 𝒜 σ φ k ξ).PosDef) :
    (σ.perturbedForm φ).IsKahlerForm E := by
  let τ := σ.perturbedForm φ
  rw [hσ.isKahler_perturbedForm_iff φ, SmoothTwoForm.mem_kahlerPotentials_iff,
    SmoothTwoForm.tames_iff]
  intro x v hv
  obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
  have hx_src : x ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).source :=
    𝒜.mem_source_of_mem_chartPreimage k hk
  let ξ : RealModel m := 𝒜.chartMap k x
  have hξ_q : ξ ∈ ball (𝒜.center k) (𝒜.rad k / 4) :=
    𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk
  have hξ_r : ξ ∈ ball (𝒜.center k) (𝒜.rad k) :=
    ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ_q
  let z : E := (realCoordEquiv b).symm ξ
  have hz_eq : extChartAt 𝓘(ℝ, E) (𝒜.pt k) x = z := by
    dsimp only [z, ξ]
    rw [𝒜.chartMap_def, (realCoordEquiv b).symm_apply_apply]
  have hz_tgt : z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall hξ_r)
  have hH_pos : (chartHerm b τ (𝒜.pt k) z).PosDef := by
    rw [← perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ φ k hξ_r]
    exact hpos k ξ hξ_q
  let w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)) x v
  have hsymm_w :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z w : E) = (v : E) := by
    have hloc : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ∘ extChartAt 𝓘(ℝ, E) (𝒜.pt k) =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_extChartAt_source (𝒜.pt k)).mem_nhds hx_src] with y hy
      exact (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).left_inv hy
    have hchart : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)) x :=
      mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (by simpa using hx_src)
    have hsymm_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm
        (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) := by
      have hz_nhds : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target ∈
          𝓝 (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) :=
        (isOpen_extChartAt_target (𝒜.pt k)).mem_nhds
          ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).map_source hx_src)
      exact ((contMDiffOn_extChartAt_symm (n := (1 : ℕ∞)) (𝒜.pt k)).contMDiffAt
        hz_nhds).mdifferentiableAt one_ne_zero
    have h1 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ∘ extChartAt 𝓘(ℝ, E) (𝒜.pt k)) x =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E) x) :=
      ((hasMFDerivAt_id (I := 𝓘(ℝ, E)) (x := x)).congr_of_eventuallyEq hloc).mfderiv
    have h2 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm ∘ extChartAt 𝓘(ℝ, E) (𝒜.pt k)) x =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm
          (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x)).comp
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)) x) :=
      mfderiv_comp x hsymm_md hchart
    have h3 : @Eq E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm
        (extChartAt 𝓘(ℝ, E) (𝒜.pt k) x) w) v :=
      congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x ↦ L v)
        (h2.symm.trans h1)
    have hrew : ∀ (z' : E), z' = z →
        @Eq E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z' w) v →
        @Eq E (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z w) v := by
      rintro _ rfl h; exact h
    exact hrew _ hz_eq h3
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv
    have hv0 : @Eq E v 0 := by
      rw [← hsymm_w]
      have h0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z
          (0 : TangentSpace 𝓘(ℝ, E) z) = 0 := map_zero _
      have hw0' : w = (0 : TangentSpace 𝓘(ℝ, E) z) := hw0
      rw [hw0']
      exact h0
    exact hv0
  have hτ_inv : τ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M) := by
    rw [SmoothTwoForm.invariant_iff]
    intro y u₁ u₂
    have h1 := SmoothTwoForm.invariant_iff.mp hσ.invariant y u₁ u₂
    have h2 := SmoothTwoForm.invariant_iff.mp (invariant_realIDelDelBar φ) y u₁ u₂
    simp only [SmoothBundleForm.eval₂_apply] at h1 h2 ⊢
    have hadd (u : Fin 2 → TangentSpace 𝓘(ℝ, E) y) :
        τ.1 y u = σ.1 y u + (realIDelDelBar E φ).1 y u := by
      dsimp only [τ]; rw [SmoothTwoForm.perturbedForm_def]; rfl
    rw [hadd, hadd, h1, h2]
  have hη_inv := inChartAt_invariant hτ_inv (𝒜.pt k) hz_tgt
  have hev := hermForm_eval_eq_sum b hη_inv w w
  have hdiag : RoughForm.inChartAt (I := 𝓘(ℝ, E)) τ.1 (𝒜.pt k) z ![w, w] = 0 :=
    (RoughForm.inChartAt (I := 𝓘(ℝ, E)) τ.1 (𝒜.pt k) z).map_eq_zero_of_eq ![w, w] (by simp)
      (by decide : (0 : Fin 2) ≠ 1)
  simp only [hdiag, Complex.ofReal_zero, mul_zero, sub_zero] at hev
  let c : Fin (m + 1) → ℂ := fun α ↦ star (b.repr w α)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hw_ne
    apply b.repr.injective
    ext α
    have h := congrFun hc0 α
    simp only [c, Pi.zero_apply, star_eq_zero] at h
    simpa using h
  have hdot : (RoughForm.inChartAt (I := 𝓘(ℝ, E)) τ.1 (𝒜.pt k) z ![w, Complex.I • w] : ℂ) =
      star c ⬝ᵥ (chartHerm b τ (𝒜.pt k) z).mulVec c := by
    rw [hev]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, c, star_star, Finset.mul_sum,
      chartHerm_def, hermMatrixOfForm_apply]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hpos_inChart :
      0 < RoughForm.inChartAt (I := 𝓘(ℝ, E)) τ.1 (𝒜.pt k) z ![w, Complex.I • w] := by
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hH_pos).2 hc_ne
    rw [← hdot] at hq
    exact_mod_cast hq
  -- Relate `inChartAt` at `(w, I • w)` back to `τ.eval₂ x v (J_M x v)`.
  have hsymm_z : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z = x := by
    rw [← hz_eq]; exact (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).left_inv hx_src
  have heval_eq :
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) τ.1 (𝒜.pt k) z ![w, Complex.I • w] =
        τ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
    rw [RoughForm.inChartAt_apply]
    have hvec : (fun i : Fin 2 ↦
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm (range 𝓘(ℝ, E)) z
          (![w, Complex.I • w] i)) =
        ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z w,
          SmoothAlmostComplexStructure.ofComplexManifold E M
            ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z w)] := by
      ext i; fin_cases i
      · simp [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
      · simp only [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
        exact holoChart_mfderiv_symm_smul_I (𝒜.pt k) hz_tgt w
    rw [hvec]
    have hcast : ∀ (y : M) (_hy : y = x)
        (a : TangentSpace 𝓘(ℝ, E) y) (u : TangentSpace 𝓘(ℝ, E) x),
        (a : E) = (u : E) →
        τ.1 y ![a, SmoothAlmostComplexStructure.ofComplexManifold E M y a] =
          τ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x u) := by
      intro y hy a u hau
      subst hy
      have h : a = u := hau
      subst h
      rw [SmoothBundleForm.eval₂_apply]
    exact hcast _ hsymm_z _ v hsymm_w
  rwa [← heval_eq]

end AtlasPerturbed

end ComplexHessian

/-! ### Part 2: Matrix `log det` calculus and uniform quadratic bounds -/

section MatrixLogDetCalculus

/-- The quadratic form `star v ⬝ᵥ H *ᵥ v` of a complex Hermitian matrix has zero imaginary part. -/
theorem isHermitian_quad_im_eq_zero {ι : Type*} [Fintype ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ H *ᵥ v).im = 0 := by
  have hconj : star (star v ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ v := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.star_def,
      map_sum, map_mul, starRingEnd_self_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : starRingEnd ℂ (H j i) = H i j := congrFun (congrFun hH.eq i) j
    rw [hij]
    ring
  exact Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using hconj)

/-- The determinant of any complex Hermitian matrix is real. -/
theorem isHermitian_det_im_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    H.det.im = 0 := by
  have hconj : star H.det = H.det := by
    have h1 : (H.map star).det = star H.det := by
      simpa [Matrix.map_apply] using (RingHom.map_det (starRingEnd ℂ) H).symm
    have h2 : Hᴴ = (H.map star)ᵀ := by ext i j; rfl
    rw [← h1, ← Matrix.det_transpose, ← h2, hH.eq]
  exact Complex.conj_eq_iff_im.1 (by simpa [Complex.star_def] using hconj)

theorem posDef_det_re_pos_and_im_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.PosDef) :
    0 < H.det.re ∧ H.det.im = 0 := by
  have h := Complex.pos_iff.mp hH.det_pos
  exact ⟨h.1, h.2.symm⟩

/-- Jacobi's formula for the derivative of the determinant of a `C¹` curve of complex matrices. -/
theorem hasDerivAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {s₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) s₀) :
    HasDerivAt (fun s ↦ (M s).det) (∑ α : ι, ∑ β : ι, (M s₀).adjugate β α * M' α β) s₀ := by
  have hdet_eq : (fun s ↦ (M s).det) =
      fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, M s (σ i) i := by
    funext s; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
  have hprod (σ : Equiv.Perm ι) :
      HasDerivAt (fun s ↦ ∏ i : ι, M s (σ i) i)
        (∑ k : ι, M' (σ k) k * ∏ j ∈ Finset.univ.erase k, M s₀ (σ j) j) s₀ := by
    have hgen : ∀ (S : Finset ι),
        HasDerivAt (fun s ↦ ∏ i ∈ S, M s (σ i) i)
          (∑ k ∈ S, M' (σ k) k * ∏ j ∈ S.erase k, M s₀ (σ j) j) s₀ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simpa using hasDerivAt_const s₀ (1 : ℂ)
      | @insert a S ha ih =>
        have hstep : (fun s ↦ ∏ i ∈ insert a S, M s (σ i) i) =
            fun s ↦ M s (σ a) a * ∏ i ∈ S, M s (σ i) i :=
          funext fun s ↦ Finset.prod_insert ha
        rw [hstep]
        have hm := (hM (σ a) a).mul ih
        convert hm using 1
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne : a ≠ k := fun h ↦ ha (h ▸ hk)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
        ring
    exact hgen Finset.univ
  have hsum : HasDerivAt (fun s ↦ (M s).det)
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
        ∑ k : ι, M' (σ k) k * ∏ j ∈ Finset.univ.erase k, M s₀ (σ j) j) s₀ := by
    rw [hdet_eq]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦
      (hprod σ).const_mul (Equiv.Perm.sign σ : ℂ)
  convert hsum using 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  have hadj (β α : ι) : (M s₀).adjugate β α =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ β = α),
        (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase β, M s₀ (σ j) j := by
    rw [Matrix.adjugate_apply, Matrix.det_apply]
    have hupd (σ : Equiv.Perm ι) :
        Equiv.Perm.sign σ • ∏ j : ι, (M s₀).updateRow α (Pi.single β (1 : ℂ)) (σ j) j =
          if σ β = α then (Equiv.Perm.sign σ : ℂ) * ∏ j ∈ Finset.univ.erase β, M s₀ (σ j) j
          else 0 := by
      rw [Units.smul_def, zsmul_eq_mul,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ β)]
      by_cases hσ : σ β = α
      · simp only [hσ, ↓reduceIte, Matrix.updateRow_self, Pi.single_eq_same, one_mul]
        congr 1
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hne : σ j ≠ α :=
          fun heq ↦ (Finset.ne_of_mem_erase hj) (σ.injective (heq.trans hσ.symm))
        rw [Matrix.updateRow_ne hne]
      · simp only [hσ, ↓reduceIte]
        have hmem : σ.symm α ∈ Finset.univ.erase β :=
          Finset.mem_erase.mpr
            ⟨fun h ↦ hσ (by simpa [h] using σ.apply_symm_apply α), Finset.mem_univ _⟩
        have hzero : ∏ j ∈ Finset.univ.erase β,
            (M s₀).updateRow α (Pi.single β (1 : ℂ)) (σ j) j = 0 := by
          refine Finset.prod_eq_zero hmem ?_
          rw [σ.apply_symm_apply, Matrix.updateRow_self,
            Pi.single_eq_of_ne (Finset.ne_of_mem_erase hmem)]
        rw [hzero, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl fun σ _ ↦ hupd σ, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hpart : ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
      (M' (σ β) β * ∏ j ∈ Finset.univ.erase β, M s₀ (σ j) j) =
      ∑ α : ι, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ β = α),
        (Equiv.Perm.sign σ : ℂ) * (M' (σ β) β * ∏ j ∈ Finset.univ.erase β, M s₀ (σ j) j) :=
    (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun σ : Equiv.Perm ι ↦ σ β) (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hpart]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hadj β α, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.mem_filter] at hσ
  rw [hσ.2]
  ring

/-- Derivative of `s ↦ Real.log (M s).det.re` for a differentiable curve of Hermitian matrices
with positive determinant at `s₀`. -/
theorem hasDerivAt_real_log_det_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {s₀ : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) s₀)
    (hH : (M s₀).IsHermitian) (hpos : 0 < (M s₀).det.re) :
    HasDerivAt (fun s ↦ Real.log (M s).det.re) ((((M s₀)⁻¹ * M').trace).re) s₀ := by
  have hdet := hasDerivAt_det hM
  have hre : HasDerivAt (fun s ↦ (M s).det.re)
      ((∑ α : ι, ∑ β : ι, (M s₀).adjugate β α * M' α β).re) s₀ := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s₀ hdet
    simpa only [Function.comp_def, Complex.reCLM_apply] using h
  have hlog : HasDerivAt (fun s ↦ Real.log (M s).det.re)
      (((M s₀).det.re)⁻¹ * (∑ α : ι, ∑ β : ι, (M s₀).adjugate β α * M' α β).re) s₀ := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp s₀ hre
  convert hlog using 1
  have him : (M s₀).det.im = 0 := isHermitian_det_im_eq_zero hH
  have hdet_eq : (M s₀).det = ((M s₀).det.re : ℂ) := Complex.ext rfl (by simp [him])
  have htr : ((M s₀)⁻¹ * M').trace =
      ((M s₀).det.re : ℂ)⁻¹ * ∑ α : ι, ∑ β : ι, (M s₀).adjugate β α * M' α β := by
    conv_lhs => rw [Matrix.inv_def, Ring.inverse_eq_inv', hdet_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  rw [htr, show ((M s₀).det.re : ℂ)⁻¹ = (((M s₀).det.re)⁻¹ : ℝ) from by push_cast; rfl,
    Complex.re_ofReal_mul]

/-- Convex-segment FTC formula for `log det`: for any two positive definite Hermitian matrices
`H₀, H₁`, `log(det H₁) - log(det H₀) = ∫₀¹ Re tr(H_s⁻¹ (H₁ - H₀)) ds` where
`H_s = (1 - s) H₀ + s H₁`. -/
theorem real_log_det_re_sub_eq_integral_trace_inv_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H₀ H₁ : Matrix ι ι ℂ} (h0 : H₀.PosDef) (h1 : H₁.PosDef) :
    Real.log H₁.det.re - Real.log H₀.det.re =
      ∫ s in (0 : ℝ)..1,
        (((((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁)⁻¹ * (H₁ - H₀)).trace).re := by
  let M : ℝ → Matrix ι ι ℂ := fun s ↦ ((1 - s : ℝ) : ℂ) • H₀ + (s : ℂ) • H₁
  have hH (s : ℝ) : (M s).IsHermitian := by
    ext i j
    simp only [M, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
    have h0' : starRingEnd ℂ (H₀ j i) = H₀ i j := congrFun (congrFun h0.1 i) j
    have h1' : starRingEnd ℂ (H₁ j i) = H₁ i j := congrFun (congrFun h1.1 i) j
    rw [h0', h1']
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (M s).PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hH s, fun v hv ↦ ?_⟩
    have h0v : 0 < (star v ⬝ᵥ H₀ *ᵥ v).re ∧ (star v ⬝ᵥ H₀ *ᵥ v).im = 0 := by
      have h := Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.1 h0).2 hv)
      exact ⟨h.1, h.2.symm⟩
    have h1v : 0 < (star v ⬝ᵥ H₁ *ᵥ v).re ∧ (star v ⬝ᵥ H₁ *ᵥ v).im = 0 := by
      have h := Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.1 h1).2 hv)
      exact ⟨h.1, h.2.symm⟩
    have hexp : star v ⬝ᵥ (M s) *ᵥ v =
        ((1 - s : ℝ) : ℂ) * (star v ⬝ᵥ H₀ *ᵥ v) + (s : ℂ) * (star v ⬝ᵥ H₁ *ᵥ v) := by
      simp only [M, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hexp, Complex.pos_iff]
    simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      h0v.2, h1v.2, mul_zero, add_zero, and_true]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · linarith
    · nlinarith [hs.2]
  have hM_deriv (s : ℝ) (i j : ι) :
      HasDerivAt (fun t ↦ M t i j) ((H₁ - H₀) i j) s := by
    have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1 : ℝ) s := by
      simpa only [zero_sub] using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id' s)
    have h1' : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ)) (-1 : ℂ) s := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hsub
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_neg,
        Complex.ofReal_one] using h
    have h2' : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) s := by
      have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id' s)
      simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one] using h
    have h3 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * H₀ i j + (t : ℂ) * H₁ i j)
        ((-1 : ℂ) * H₀ i j + (1 : ℂ) * H₁ i j) s :=
      (h1'.mul_const (H₀ i j)).add (h2'.mul_const (H₁ i j))
    have hfn : (fun t ↦ M t i j) =
        fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * H₀ i j + (t : ℂ) * H₁ i j := by
      funext t; simp [M]
    have hval : (H₁ - H₀) i j = (-1 : ℂ) * H₀ i j + (1 : ℂ) * H₁ i j := by
      simp only [Matrix.sub_apply]; ring
    rw [hfn, hval]
    exact h3
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t ↦ Real.log (M t).det.re)
        ((((M s)⁻¹ * (H₁ - H₀)).trace).re) s := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    exact hasDerivAt_real_log_det_re (hM_deriv s) (hH s)
      (posDef_det_re_pos_and_im_zero (hpos s hs)).1
  have hcont : ContinuousOn (fun s ↦ (((M s)⁻¹ * (H₁ - H₀)).trace).re) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hM_cont (i j : ι) : Continuous (fun s ↦ M s i j) :=
      ((Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_id)).mul continuous_const).add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    have hdet_cont : Continuous (fun s ↦ (M s).det) := by
      have hrew : (fun s ↦ (M s).det) =
          fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) * ∏ i, M s (σ i) i := by
        funext s; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      exact continuous_finsetSum _ fun σ _ ↦
        continuous_const.mul (continuous_finsetProd _ fun i _ ↦ hM_cont (σ i) i)
    have hadj_cont (i j : ι) : Continuous (fun s ↦ (M s).adjugate i j) := by
      have hrew : (fun s ↦ (M s).adjugate i j) =
          fun s ↦ ∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : ℂ) *
            ∏ k : ι, (M s).updateRow j (Pi.single i (1 : ℂ)) (σ k) k := by
        funext s; rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [hrew]
      refine continuous_finsetSum _ fun σ _ ↦
        continuous_const.mul (continuous_finsetProd _ fun k _ ↦ ?_)
      by_cases hkj : σ k = j
      · simpa [hkj, Matrix.updateRow_self] using continuous_const
      · simpa [Matrix.updateRow_ne hkj] using hM_cont (σ k) k
    have hinv_cont (i j : ι) : ContinuousOn (fun s ↦ (M s)⁻¹ i j) (Icc 0 1) := by
      refine ((hdet_cont.continuousOn.inv₀ fun s hs ↦
        (hpos s hs).det_pos.ne').mul (hadj_cont i j).continuousOn).congr fun s _ ↦ ?_
      simp only [Pi.mul_apply, Pi.inv_apply]
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    have htr_cont : ContinuousOn (fun s ↦ ((M s)⁻¹ * (H₁ - H₀)).trace) (Icc 0 1) := by
      simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        (hinv_cont i j).mul continuousOn_const
    exact Complex.continuous_re.comp_continuousOn htr_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hM0 : M 0 = H₀ := by simp [M]
  have hM1 : M 1 = H₁ := by simp [M]
  rw [hM0, hM1] at hftc
  exact hftc.symm

/-- On any compact set `K`, a continuous family of positive definite Hermitian matrices admits
uniform positive quadratic bounds `lam₀ I ≤ H ξ ≤ Lam₀ I`. -/
theorem exists_uniform_quad_bounds_of_continuousOn_posDef
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty)
    {n : ℕ} {H : X → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hH_cont : ∀ i j, ContinuousOn (fun ξ ↦ H ξ i j) K)
    (hH_pos : ∀ ξ ∈ K, (H ξ).PosDef) :
    ∃ (lam₀ Lam₀ : ℝ), 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧
      ∀ ξ ∈ K, ∀ v : Fin (n + 1) → ℂ,
        lam₀ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ H ξ *ᵥ v).re ∧
        (star v ⬝ᵥ H ξ *ᵥ v).re ≤ Lam₀ * ∑ i, ‖v i‖ ^ 2 := by
  let S : Set (EuclideanSpace ℂ (Fin (n + 1))) := sphere 0 1
  have hS_cpt : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single 0 (1 : ℂ), by simp [S]⟩
  let Q : X × EuclideanSpace ℂ (Fin (n + 1)) → ℝ :=
    fun p ↦ (star p.2.ofLp ⬝ᵥ H p.1 *ᵥ p.2.ofLp).re
  have hQ_cont : ContinuousOn Q (K ×ˢ S) := by
    have hrew : Q = fun p ↦ ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        (star (p.2.ofLp i) * (H p.1 i j * p.2.ofLp j)).re := by
      funext p
      simp only [Q, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, Complex.re_sum]
    rw [hrew]
    refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    have hvi : ContinuousOn (fun p : X × EuclideanSpace ℂ (Fin (n + 1)) ↦ p.2.ofLp i) (K ×ˢ S) :=
      ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
    have hvj : ContinuousOn (fun p : X × EuclideanSpace ℂ (Fin (n + 1)) ↦ p.2.ofLp j) (K ×ˢ S) :=
      ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
    have hHij : ContinuousOn (fun p : X × EuclideanSpace ℂ (Fin (n + 1)) ↦ H p.1 i j) (K ×ˢ S) :=
      (hH_cont i j).comp continuousOn_fst fun p hp ↦ hp.1
    exact Complex.continuous_re.comp_continuousOn
      ((continuous_star.comp_continuousOn hvi).mul (hHij.mul hvj))
  obtain ⟨pmin, hpmin_mem, hpmin⟩ :=
    (hK_cpt.prod hS_cpt).exists_isMinOn (hK_ne.prod hS_ne) hQ_cont
  obtain ⟨pmax, hpmax_mem, hpmax⟩ :=
    (hK_cpt.prod hS_cpt).exists_isMaxOn (hK_ne.prod hS_ne) hQ_cont
  have hpmin_ne : pmin.2.ofLp ≠ 0 := by
    intro h0
    have h1 : ‖pmin.2‖ = 1 := by simpa [S, mem_sphere_zero_iff_norm] using hpmin_mem.2
    have h2 : pmin.2 = 0 := by ext i; exact congrFun h0 i
    rw [h2, norm_zero] at h1
    norm_num at h1
  have hlam_pos : 0 < Q pmin :=
    (Complex.pos_iff.mp ((Matrix.posDef_iff_dotProduct_mulVec.1
      (hH_pos pmin.1 hpmin_mem.1)).2 hpmin_ne)).1
  have hlam_le : Q pmin ≤ Q pmax := hpmin hpmax_mem
  refine ⟨Q pmin, Q pmax, hlam_pos, hlam_le, fun ξ hξ v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp [dotProduct, Matrix.mulVec]
  · let w : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 v
    have hw_sq : ‖w‖ ^ 2 = ∑ i : Fin (n + 1), ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    have hw_pos : 0 < ‖w‖ :=
      norm_pos_iff.2 fun h0 ↦ hv (by
        ext i; exact congrArg (fun u : EuclideanSpace ℂ _ ↦ u.ofLp i) h0)
    let u : EuclideanSpace ℂ (Fin (n + 1)) := (‖w‖⁻¹ : ℝ) • w
    have hu_S : u ∈ S := by
      simp [S, u, norm_smul, hw_pos.ne']
    have hscale : (star v ⬝ᵥ H ξ *ᵥ v).re = ‖w‖ ^ 2 * Q (ξ, u) := by
      have hv_eq : v = ((‖w‖ : ℂ)) • u.ofLp := by
        ext i
        simp [u, w, Pi.smul_apply, Complex.real_smul, hw_pos.ne']
      have hdot : star v ⬝ᵥ H ξ *ᵥ v = ((‖w‖ ^ 2 : ℝ) : ℂ) * (star u.ofLp ⬝ᵥ H ξ *ᵥ u.ofLp) := by
        conv_lhs => rw [hv_eq]
        simp only [star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
          Complex.star_def, Complex.conj_ofReal]
        push_cast; ring
      rw [hdot, Complex.re_ofReal_mul]
    have hmin : Q pmin ≤ Q (ξ, u) := hpmin ⟨hξ, hu_S⟩
    have hmax : Q (ξ, u) ≤ Q pmax := hpmax ⟨hξ, hu_S⟩
    rw [hscale, ← hw_sq]
    exact ⟨by nlinarith [sq_nonneg ‖w‖], by nlinarith [sq_nonneg ‖w‖]⟩

/-- `HasCkHolderOn` regularity of the inverse of a positive definite Hermitian matrix field whose
real and imaginary parts are `HasCkHolderOn`. -/
theorem hasCkHolderOn_matrix_inv_re_im {n m : ℕ} {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1)
    {c : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    {k : ℕ} {H : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hH : ∀ i j, HasCkHolderOn α c R k (fun ξ ↦ (H ξ i j).re) ∧
      HasCkHolderOn α c R k (fun ξ ↦ (H ξ i j).im))
    (hpos : ∀ ξ ∈ ball c R, (H ξ).PosDef) :
    ∀ i j, HasCkHolderOn α c R k (fun ξ ↦ ((H ξ)⁻¹ i j).re) ∧
      HasCkHolderOn α c R k (fun ξ ↦ ((H ξ)⁻¹ i j).im) := by
  have hcmul {f g : EuclideanSpace ℝ (Fin (n + 1)) → ℂ}
      (hf : HasCkHolderOn α c R k (fun ξ ↦ (f ξ).re) ∧ HasCkHolderOn α c R k (fun ξ ↦ (f ξ).im))
      (hg : HasCkHolderOn α c R k (fun ξ ↦ (g ξ).re) ∧ HasCkHolderOn α c R k (fun ξ ↦ (g ξ).im)) :
      HasCkHolderOn α c R k (fun ξ ↦ (f ξ * g ξ).re) ∧
        HasCkHolderOn α c R k (fun ξ ↦ (f ξ * g ξ).im) := by
    refine ⟨?_, ?_⟩
    · refine hasCkHolderOn_congr (fun ξ _ ↦ (Complex.mul_re _ _).symm)
        (hasCkHolderOn_sub (hasCkHolderOn_mul hα0 hα1 hf.1 hg.1)
          (hasCkHolderOn_mul hα0 hα1 hf.2 hg.2))
    · refine hasCkHolderOn_congr (fun ξ _ ↦ (Complex.mul_im _ _).symm)
        (hasCkHolderOn_add (hasCkHolderOn_mul hα0 hα1 hf.1 hg.2)
          (hasCkHolderOn_mul hα0 hα1 hf.2 hg.1))
  have hcprod {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
      (hf : ∀ a ∈ s, HasCkHolderOn α c R k (fun ξ ↦ (f a ξ).re) ∧
        HasCkHolderOn α c R k (fun ξ ↦ (f a ξ).im)) :
      HasCkHolderOn α c R k (fun ξ ↦ (∏ a ∈ s, f a ξ).re) ∧
        HasCkHolderOn α c R k (fun ξ ↦ (∏ a ∈ s, f a ξ).im) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty, Complex.one_re, Complex.one_im]
      exact ⟨hasCkHolderOn_const hα1 k 1, hasCkHolderOn_const hα1 k 0⟩
    | @insert a s ha ih =>
      have h1 := hcmul (hf a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      exact ⟨hasCkHolderOn_congr (fun ξ _ ↦ by simp [Finset.prod_insert ha]) h1.1,
        hasCkHolderOn_congr (fun ξ _ ↦ by simp [Finset.prod_insert ha]) h1.2⟩
  have hcsum {ι : Type} (s : Finset ι) (f : ι → EuclideanSpace ℝ (Fin (n + 1)) → ℂ)
      (hf : ∀ a ∈ s, HasCkHolderOn α c R k (fun ξ ↦ (f a ξ).re) ∧
        HasCkHolderOn α c R k (fun ξ ↦ (f a ξ).im)) :
      HasCkHolderOn α c R k (fun ξ ↦ (∑ a ∈ s, f a ξ).re) ∧
        HasCkHolderOn α c R k (fun ξ ↦ (∑ a ∈ s, f a ξ).im) :=
    ⟨hasCkHolderOn_congr (fun ξ _ ↦ (Complex.re_sum _ _).symm)
        (hasCkHolderOn_sum hα1 s fun a ha ↦ (hf a ha).1),
     hasCkHolderOn_congr (fun ξ _ ↦ (Complex.im_sum _ _).symm)
        (hasCkHolderOn_sum hα1 s fun a ha ↦ (hf a ha).2)⟩
  have hdet_reg : HasCkHolderOn α c R k (fun ξ ↦ (H ξ).det.re) := by
    have h1 := hcsum Finset.univ
      (fun (σ : Equiv.Perm (Fin (m + 1))) ξ ↦ (Equiv.Perm.sign σ : ℂ) * ∏ a, H ξ (σ a) a)
      fun σ _ ↦ hcmul ⟨hasCkHolderOn_const hα1 k _, hasCkHolderOn_const hα1 k _⟩
        (hcprod Finset.univ _ fun a _ ↦ hH (σ a) a)
    refine hasCkHolderOn_congr (fun ξ _ ↦ congrArg Complex.re ?_) h1.1
    rw [Matrix.det_apply]
    exact (Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]).symm
  have hdet_inv : HasCkHolderOn α c R k (fun ξ ↦ ((H ξ).det.re)⁻¹) :=
    hasCkHolderOn_inv hα0 hα1 hdet_reg fun ξ hξ ↦ (posDef_det_re_pos_and_im_zero (hpos ξ hξ)).1.ne'
  intro i j
  have hadj_reg : HasCkHolderOn α c R k (fun ξ ↦ ((H ξ).adjugate i j).re) ∧
      HasCkHolderOn α c R k (fun ξ ↦ ((H ξ).adjugate i j).im) := by
    have h1 := hcsum Finset.univ
      (fun (σ : Equiv.Perm (Fin (m + 1))) ξ ↦ (Equiv.Perm.sign σ : ℂ) *
        ∏ a : Fin (m + 1), (H ξ).updateRow j (Pi.single i (1 : ℂ)) (σ a) a)
      fun σ _ ↦ hcmul ⟨hasCkHolderOn_const hα1 k _, hasCkHolderOn_const hα1 k _⟩
        (hcprod Finset.univ _ fun a _ ↦ by
          by_cases ha : σ a = j
          · simp only [ha, Matrix.updateRow_self]
            exact ⟨hasCkHolderOn_const hα1 k _, hasCkHolderOn_const hα1 k _⟩
          · simp only [Matrix.updateRow_ne ha]
            exact hH (σ a) a)
    refine ⟨hasCkHolderOn_congr (fun ξ _ ↦ congrArg Complex.re ?_) h1.1,
      hasCkHolderOn_congr (fun ξ _ ↦ congrArg Complex.im ?_) h1.2⟩
    · rw [Matrix.adjugate_apply, Matrix.det_apply]
      exact (Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]).symm
    · rw [Matrix.adjugate_apply, Matrix.det_apply]
      exact (Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]).symm
  have hinv_eq (ξ : EuclideanSpace ℝ (Fin (n + 1))) (hξ : ξ ∈ ball c R) :
      (H ξ)⁻¹ i j = (((H ξ).det.re)⁻¹ : ℝ) * (H ξ).adjugate i j := by
    have hdet : (H ξ).det = ((H ξ).det.re : ℂ) :=
      Complex.ext rfl (by simp [(posDef_det_re_pos_and_im_zero (hpos ξ hξ)).2])
    rw [Matrix.inv_def, Ring.inverse_eq_inv', hdet, Matrix.smul_apply, smul_eq_mul]
    push_cast; rfl
  refine ⟨hasCkHolderOn_congr (fun ξ hξ ↦ ?_) (hasCkHolderOn_mul hα0 hα1 hdet_inv hadj_reg.1),
    hasCkHolderOn_congr (fun ξ hξ ↦ ?_) (hasCkHolderOn_mul hα0 hα1 hdet_inv hadj_reg.2)⟩
  · rw [hinv_eq ξ hξ, Complex.re_ofReal_mul]
  · rw [hinv_eq ξ hξ, Complex.im_ofReal_mul]

end MatrixLogDetCalculus

end TauCeti.SmoothTwoForm.IsKahler
