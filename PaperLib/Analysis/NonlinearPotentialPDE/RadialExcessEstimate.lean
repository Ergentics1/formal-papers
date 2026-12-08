/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.RadialMoserBound

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Weighted Hessian Estimates and Not-Case-A `L²` Gradient Excess

This module provides the weighted Hessian integral bound and the Not-Case-A small `L²` gradient
excess estimate needed for scale-invariant gradient excess decay for regularized radial elliptic
equations `-div (w.flux (∇ hcl)) = 0`:

1. **Weighted Hessian integral bound** (`exists_weighted_hessian_integral_le`): testing the
   differentiated energy PDE against `ψ² / (κ + W_M - W)` yields
   `∫_{B_{r/2}} hessianEnergyDensity / (κ + W_M - W) ≤ C(n, θLo, θHi) r⁻² |B_{r/2}|`.
2. **Energy-to-norm lower bound** (`norm_ge_of_two_energy_ge`): a half-maximum radial energy
   lower bound `w.energy M ≤ 2 * w.energy ξ` implies a scale-invariant lower bound `c M ≤ ‖ξ‖`.
3. **Not-Case-A small `L²` gradient excess** (`exists_grad_excess_le_of_small_levelSet`): if the
   lower energy level set occupies at most a `θ`-fraction of `B_{r/2}`, then there is a non-zero
   vector `ξ₀` with `c₀ M ≤ ‖ξ₀‖ ≤ M` such that
   `∫_{B_{r/2}} ‖∇ hcl - ξ₀‖² ≤ C (√δ + √θ) M² |B_{r/2}|`.

The companion secant-matrix ellipticity, Meyers higher integrability, and second-order flux
linearization estimates are developed in
`PaperLib.Analysis.NonlinearPotentialPDE.RadialSecantBounds`.

## References

* P. Tolksdorf, *J. Differential Equations* 51 (1984), 126--150.
* E. DiBenedetto, *Nonlinear Anal.* 7 (1983), 827--850.
* J. Manfredi, *Proc. Amer. Math. Soc.* 103 (1988), 473--479.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

namespace TauCeti.PDE

/-! ### 1. Weighted Hessian Integral Bound -/

section WeightedHessianBound

variable {n : ℕ}

private lemma gradient_eq_of_hasFDerivAt_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x g : E}
    (hf : HasFDerivAt f (innerSL ℝ g) x) : ∇ f x = g := by
  rw [_root_.gradient, hf.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_apply g

private lemma hasFDerivAt_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) : HasFDerivAt f (innerSL ℝ (∇ f x)) x := by
  have heq : innerSL ℝ (∇ f x) = fderiv ℝ f x := by
    ext v; rw [innerSL_apply_apply, _root_.gradient, InnerProductSpace.toDual_symm_apply]
  rw [heq]; exact hf.hasFDerivAt

private lemma contDiffOn_gradient_of_contDiffOn_two
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) :
    ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.contDiff
    (n := (1 : ℕ∞ω))).comp_contDiffOn (hhcl.fderiv_of_isOpen Ω.isOpen (by norm_num))

private lemma continuousOn_gradient_of_contDiffOn_one {U : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hU : IsOpen U) {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (∇ f) U :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp_continuousOn
    (hf.continuousOn_fderiv_of_isOpen hU le_rfl))

private lemma continuous_gradient_of_contDiff {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (∇ f) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).symm.continuous.comp
    (hf.continuous_fderiv one_ne_zero)

private lemma continuousOn_matrixBilinearForm {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {a : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (ha : ContinuousOn a s) (hg₁ : ContinuousOn g₁ s) (hg₂ : ContinuousOn g₂ s) :
    ContinuousOn (fun x ↦ matrixBilinearForm (a x) (g₁ x) (g₂ x)) s := by
  have heq : (fun x ↦ matrixBilinearForm (a x) (g₁ x) (g₂ x)) =
      fun x ↦ ∑ i : Fin (n + 1), g₁ x i * ∑ j : Fin (n + 1), a x i j * g₂ x j := by
    ext x; simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec]
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun i _ ↦
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hg₁).mul
      (continuousOn_finsetSum Finset.univ fun j _ ↦
        (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn ha).mul
          ((EuclideanSpace.proj j).continuous.comp_continuousOn hg₂))

private lemma neg_bilinear_test_le_young {lam Lam ψ D ngW ngψ BWW BψW : ℝ}
    (hlam : 0 < lam) (hψ : 0 ≤ ψ) (hD : 0 < D)
    (hBWW : lam * ngW ^ 2 ≤ BWW) (hBψW : |BψW| ≤ Lam * ngψ * ngW) :
    -((2 * ψ * D⁻¹) * BψW + (ψ ^ 2 * D⁻¹ ^ 2) * BWW) ≤ (Lam ^ 2 / lam) * ngψ ^ 2 := by
  have h1 : -Lam * ngψ * ngW ≤ BψW := by
    have := neg_le_of_abs_le hBψW
    linarith only [this]
  have h2 : 0 ≤ 2 * ψ * D⁻¹ := by positivity
  have h3 : (2 * ψ * D⁻¹) * (-Lam * ngψ * ngW) ≤ (2 * ψ * D⁻¹) * BψW :=
    mul_le_mul_of_nonneg_left h1 h2
  have h4 : (ψ ^ 2 * D⁻¹ ^ 2) * (lam * ngW ^ 2) ≤ (ψ ^ 2 * D⁻¹ ^ 2) * BWW :=
    mul_le_mul_of_nonneg_left hBWW (by positivity)
  have hsq : 0 ≤ (lam * (ψ * D⁻¹ * ngW) - Lam * ngψ) ^ 2 / lam := by positivity
  have hexp : (lam * (ψ * D⁻¹ * ngW) - Lam * ngψ) ^ 2 / lam =
      (ψ ^ 2 * D⁻¹ ^ 2) * (lam * ngW ^ 2) + (2 * ψ * D⁻¹) * (-Lam * ngψ * ngW) +
        (Lam ^ 2 / lam) * ngψ ^ 2 := by
    field_simp [hlam.ne']
    ring
  linarith only [h3, h4, hsq, hexp]

private lemma gradient_cutoff_sq_div_sub {ψ W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {c : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hψ : DifferentiableAt ℝ ψ x) (hW : DifferentiableAt ℝ W x) (hD : c - W x ≠ 0) :
    ∇ (fun z ↦ ψ z ^ 2 * (c - W z)⁻¹) x =
      (2 * ψ x * (c - W x)⁻¹) • ∇ ψ x + (ψ x ^ 2 * (c - W x)⁻¹ ^ 2) • ∇ W x := by
  have hdψ : HasFDerivAt ψ (innerSL ℝ (∇ ψ x)) x := hasFDerivAt_innerSL_gradient hψ
  have hdW : HasFDerivAt W (innerSL ℝ (∇ W x)) x := hasFDerivAt_innerSL_gradient hW
  have hdψ2 : HasFDerivAt (fun z ↦ ψ z ^ 2) ((2 * ψ x) • innerSL ℝ (∇ ψ x)) x := by
    convert hdψ.pow 2 using 1
    ext v; simp [mul_comm]
  have hdsub : HasFDerivAt (fun z ↦ c - W z) (-innerSL ℝ (∇ W x)) x := by
    simpa only [zero_sub] using (hasFDerivAt_const c x).fun_sub hdW
  have hdinv : HasFDerivAt (fun z ↦ (c - W z)⁻¹) ((c - W x)⁻¹ ^ 2 • innerSL ℝ (∇ W x)) x := by
    have hcomp : HasFDerivAt (fun z ↦ (c - W z)⁻¹)
        ((-(((c - W x) ^ 2)⁻¹)) • (-innerSL ℝ (∇ W x))) x :=
      (hasDerivAt_inv hD).comp_hasFDerivAt x hdsub
    convert hcomp using 1
    ext v
    change (c - W x)⁻¹ ^ 2 * innerSL ℝ (∇ W x) v =
      (-(((c - W x) ^ 2)⁻¹)) * (-(innerSL ℝ (∇ W x) v))
    rw [neg_mul_neg, inv_pow]
  have hmul : HasFDerivAt (fun z ↦ ψ z ^ 2 * (c - W z)⁻¹)
      (innerSL ℝ ((2 * ψ x * (c - W x)⁻¹) • ∇ ψ x + (ψ x ^ 2 * (c - W x)⁻¹ ^ 2) • ∇ W x)) x := by
    convert hdψ2.mul hdinv using 1
    ext v
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      innerSL_apply_apply, smul_eq_mul, inner_add_left, real_inner_smul_left]
    ring
  exact gradient_eq_of_hasFDerivAt_innerSL hmul

/-- **Weighted Hessian integral estimate on half-balls.**
For any `C²` solution `hcl` of `-div (w.flux (∇ hcl)) = 0` on `Ω` with `closedBall y r ⊆ Ω`,
`‖∇ hcl‖ ≤ M` on `ball y r`, and any `κ > 0`,
`∫_{ball y (r/2)} hessianEnergyDensity w hcl x / (κ + 2 w.energy M - 2 w.energy (∇ hcl x)) ≤
  C(n, θLo, θHi) * r⁻² * volume.real (ball y (r/2))`. -/
theorem exists_weighted_hessian_integral_le {θLo θHi : ℝ} (hθLo : θLo < 1) (hθHi : 0 ≤ θHi) :
    ∃ C : ℝ, 0 < C ∧ ∀ (w : RadialEllipticWeight),
      w.θLo ≤ θLo → w.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {y : EuclideanSpace ℝ (Fin (n + 1))} {r M κ : ℝ},
      ContDiffOn ℝ 2 hcl (Ω : Set _) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
      0 < r → closedBall y r ⊆ (Ω : Set _) → 0 < M →
      (∀ x ∈ ball y r, ‖∇ hcl x‖ ≤ M) → 0 < κ →
      ∫ x in ball y (r / 2),
        hessianEnergyDensity w hcl x / (κ + 2 * w.energy M - 2 * w.energy (∇ hcl x)) ≤
          C * r ^ (-2 : ℤ) * volume.real (ball y (r / 2)) := by
  refine Exists.elim (exists_forall_contDiff_cutoff_closedBall
      (E := EuclideanSpace ℝ (Fin (n + 1)))) fun c_cut hc_cut ↦ ?_
  have hc_nn := hc_cut.1
  have hcut := hc_cut.2
  let C : ℝ := ((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1)) ^ 2 * (2 : ℝ) ^ (n + 1)
  have hlam : 0 < 1 - θLo := by linarith only [hθLo]
  have hLam : 0 < 1 + θHi := by linarith only [hθHi]
  refine ⟨C, by positivity, ?_⟩
  intro w hwLo hwHi Ω hcl y r M κ hhcl hh hr hrΩ hM hMbound hκ
  refine Exists.elim (hcut y (by linarith only [hr] : 0 ≤ r / 2)
      (by linarith only [hr] : r / 2 < 3 * r / 4)) fun ψ hψ ↦ ?_
  have hψ_cd := hψ.1
  have hψ_range := hψ.2.1
  have hψ_one := hψ.2.2.1
  have hψ_ts := hψ.2.2.2.1
  have hψ_grad := hψ.2.2.2.2.1
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball y (7 * r / 8), isOpen_ball⟩
  have hclV_sub : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball y r :=
    (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      (closedBall_subset_ball (by linarith only [hr]))
  have hV_sub_r : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball y r :=
    subset_closure.trans hclV_sub
  have hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hclV_sub.trans (ball_subset_closedBall.trans hrΩ)
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isCompact_closedBall y (7 * r / 8)).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)
  refine Exists.elim (exists_energy_sol_eq_neg_hessian w hhcl hh hVc hVΩ) fun uW huW ↦ ?_
  have huW_grad := huW.2.1
  have huW_eq := huW.2.2
  let W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ 2 * w.energy (∇ hcl x)
  let WM : ℝ := 2 * w.energy M
  let f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ψ x ^ 2 * (κ + WM - W x)⁻¹
  have hD_ge : ∀ x ∈ ball y r, κ ≤ κ + WM - W x := fun x hx ↦ by
    have hE := energy_mono_of_norm_le w hM.le (hMbound x hx)
    dsimp only [W, WM]; linarith only [hE]
  have hD_pos : ∀ x ∈ ball y r, 0 < κ + WM - W x := fun x hx ↦ lt_of_lt_of_le hκ (hD_ge x hx)
  have hW_c1 : ContDiffOn ℝ 1 W (ball y r) :=
    (contDiffOn_two_energy w hhcl).mono (ball_subset_closedBall.trans hrΩ)
  have hf_c1 : ContDiffOn ℝ 1 f (ball y r) := by
    have h1 : ContDiffOn ℝ 1 (fun x ↦ ψ x ^ 2) (ball y r) :=
      ((hψ_cd.of_le (by simp)).pow 2).contDiffOn
    have h2 : ContDiffOn ℝ 1 (fun x ↦ (κ + WM - W x)⁻¹) (ball y r) :=
      (contDiffOn_const.sub hW_c1).inv fun x hx ↦ (hD_pos x hx).ne'
    exact h1.mul h2
  refine Exists.elim (W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := V) (p := 2) isOpen_ball hf_c1 hVc subset_closure hclV_sub)
    fun v hv ↦ ?_
  have hv_val := hv.1
  have hv_grad := hv.2
  have hK_sub : closedBall y (3 * r / 4) ⊆ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    closedBall_subset_ball (by linarith only [hr])
  have hv_mem : v ∈ w1p0Submodule volume V 2 := by
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) (isCompact_closedBall y (3 * r / 4))
      hK_sub ?_
    filter_upwards [hv_val] with x hxv hxK
    rw [hxv]
    have hxts : x ∉ tsupport ψ := fun h ↦ hxK (hψ_ts h)
    simp [f, image_eq_zero_of_notMem_tsupport hxts]
  have heq := huW_eq ⟨v, hv_mem⟩
  rw [energyFormH1_zero_zero_eq_setIntegral] at heq
  have huell := uniformlyEllipticOn_normDiffMatrix_of_le w hθLo hwLo hwHi (V : Set _) (∇ hcl)
  have hB_ae : ∀ᵐ x ∂volume.restrict (V : Set _),
      -(matrixBilinearForm (w.normDiffMatrix (∇ hcl x)) (W1p.gradient v x)
        (W1p.gradient uW x)) ≤ ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2 := by
    filter_upwards [hv_grad, huW_grad, ae_restrict_mem V.isOpen.measurableSet] with x hgv hgw hxV
    have hxr : x ∈ ball y r := hV_sub_r hxV
    have hψd : DifferentiableAt ℝ ψ x := (hψ_cd.differentiable (by simp)) x
    have hWd : DifferentiableAt ℝ W x :=
      (hW_c1.contDiffAt (isOpen_ball.mem_nhds hxr)).differentiableAt one_ne_zero
    have hgf := gradient_cutoff_sq_div_sub hψd hWd (hD_pos x hxr).ne'
    rw [hgv, hgw, hgf, map_add, map_smul, map_smul, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hψ0 : 0 ≤ ψ x := (hψ_range (mem_range_self x)).1
    have hlo : (1 - θLo) * ‖∇ W x‖ ^ 2 ≤
        matrixBilinearForm (w.normDiffMatrix (∇ hcl x)) (∇ W x) (∇ W x) := by
      simpa only [matrixBilinearForm_self] using huell.lower_bound hxV (∇ W x)
    have hup : |matrixBilinearForm (w.normDiffMatrix (∇ hcl x)) (∇ ψ x) (∇ W x)| ≤
        (1 + θHi) * ‖∇ ψ x‖ * ‖∇ W x‖ := by
      simpa only [matrixBilinearForm_apply, mul_assoc] using huell.upper_bound hxV (∇ ψ x) (∇ W x)
    exact neg_bilinear_test_le_young hlam hψ0 (hD_pos x hxr) hlo hup
  have hH_cont : ContinuousOn (fun x ↦ hessianEnergyDensity w hcl x) (Ω : Set _) :=
    continuousOn_hessianEnergyDensity w hhcl
  have hHf_int : IntegrableOn (fun x ↦ hessianEnergyDensity w hcl x * f x) (V : Set _) volume := by
    have hc : ContinuousOn (fun x ↦ hessianEnergyDensity w hcl x * f x)
        (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      (hH_cont.mono hVΩ).mul (hf_c1.continuousOn.mono hclV_sub)
    exact (hc.integrableOn_compact hVc).mono_set subset_closure
  have hB_int : IntegrableOn
      (fun x ↦ -(matrixBilinearForm (w.normDiffMatrix (∇ hcl x)) (W1p.gradient v x)
        (W1p.gradient uW x))) (V : Set _) volume := by
    have hcont_B : ContinuousOn (fun x ↦ -(matrixBilinearForm (w.normDiffMatrix (∇ hcl x))
        (∇ f x) (∇ W x))) (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
      have hgrad_c1 := contDiffOn_gradient_of_contDiffOn_two hhcl
      have ha_c : ContinuousOn (fun x ↦ w.normDiffMatrix (∇ hcl x)) (closure (V : Set _)) :=
        w.continuous_normDiffMatrix.comp_continuousOn (hgrad_c1.continuousOn.mono hVΩ)
      have hgf_c : ContinuousOn (∇ f) (closure (V : Set _)) :=
        (continuousOn_gradient_of_contDiffOn_one isOpen_ball hf_c1).mono hclV_sub
      have hgW_c : ContinuousOn (∇ W) (closure (V : Set _)) :=
        (continuousOn_gradient_of_contDiffOn_one isOpen_ball hW_c1).mono hclV_sub
      exact (continuousOn_matrixBilinearForm ha_c hgf_c hgW_c).neg
    have hcl_int := (hcont_B.integrableOn_compact (μ := volume) hVc).mono_set subset_closure
    refine hcl_int.congr_fun_ae ?_
    filter_upwards [hv_grad, huW_grad] with x hgv hgw
    rw [hgv, hgw]
  have hψ_int : IntegrableOn (fun x ↦ ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2)
      (V : Set _) volume := by
    have hcont : Continuous (fun x ↦ ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2) :=
      continuous_const.mul ((continuous_gradient_of_contDiff (hψ_cd.of_le (by simp))).norm.pow 2)
    exact (hcont.continuousOn.integrableOn_compact hVc).mono_set subset_closure
  have hV_le : ∫ x in (V : Set _), hessianEnergyDensity w hcl x * f x ≤
      ∫ x in (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2 := by
    have hlhs_eq : ∫ x in (V : Set _), hessianEnergyDensity w hcl x * f x =
        ∫ x in (V : Set _), -(matrixBilinearForm (w.normDiffMatrix (∇ hcl x))
          (W1p.gradient v x) (W1p.gradient uW x)) := by
      rw [integral_neg]
      have h1 : ∫ x in (V : Set _), hessianEnergyDensity w hcl x * f x =
          ∫ x in (V : Set _), hessianEnergyDensity w hcl x * W1p.value v x :=
        integral_congr_ae (hv_val.mono fun x hxv ↦ by dsimp only; rw [hxv])
      rw [h1]
      exact neg_eq_iff_eq_neg.mp heq.symm
    rw [hlhs_eq]
    exact integral_mono_ae hB_int hψ_int hB_ae
  have hhalf_sub : ball y (r / 2) ⊆ (V : Set _) := ball_subset_ball (by linarith only [hr])
  have hhalf_eq : ∫ x in ball y (r / 2),
      hessianEnergyDensity w hcl x / (κ + WM - W x) =
      ∫ x in ball y (r / 2), hessianEnergyDensity w hcl x * f x := by
    refine setIntegral_congr_fun isOpen_ball.measurableSet fun x hx ↦ ?_
    have h1 : ψ x = 1 := hψ_one (ball_subset_closedBall hx)
    simp only [f, h1, one_pow, one_mul, div_eq_mul_inv]
  have hhalf_le_V : ∫ x in ball y (r / 2), hessianEnergyDensity w hcl x * f x ≤
      ∫ x in (V : Set _), hessianEnergyDensity w hcl x * f x := by
    refine setIntegral_mono_set hHf_int ?_ (Eventually.of_forall hhalf_sub)
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hxV
    exact mul_nonneg (hessianEnergyDensity_nonneg w hcl x)
      (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hD_pos x (hV_sub_r hxV)).le))
  have hψ_bound : ∫ x in (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2 ≤
      C * r ^ (-2 : ℤ) * volume.real (ball y (r / 2)) := by
    have hpt : ∀ x ∈ (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2 ≤
        ((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2 := fun x _ ↦ by
      gcongr
      have hg := hψ_grad x
      have hsub : 3 * r / 4 - r / 2 = r / 4 := by ring
      rw [hsub, div_div_eq_mul_div, mul_comm c_cut 4] at hg
      have : 4 * c_cut / r ≤ 4 * (c_cut + 1) / r := by gcongr; linarith only []
      exact hg.trans this
    have hconst_int : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦
          ((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2)
        (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have h1 : ∫ x in (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2 ≤
        volume.real (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
          (((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2) := by
      calc ∫ x in (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2
          ≤ ∫ _ in (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2 :=
            setIntegral_mono_on hψ_int hconst_int V.isOpen.measurableSet hpt
        _ = volume.real (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
              (((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul]
    have hvol : volume.real (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ≤
        (2 : ℝ) ^ (n + 1) * volume.real (ball y (r / 2)) := by
      change volume.real (ball y (7 * r / 8)) ≤ _
      rw [volume_real_ball_eq y (by positivity : 0 < 7 * r / 8),
        volume_real_ball_eq y (half_pos hr)]
      have hv1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
          measure_ball_lt_top.ne
      have hpow : (7 * r / 8) ^ (n + 1) ≤ (2 : ℝ) ^ (n + 1) * (r / 2) ^ (n + 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) _
      nlinarith only [hpow, hv1]
    calc ∫ x in (V : Set _), ((1 + θHi) ^ 2 / (1 - θLo)) * ‖∇ ψ x‖ ^ 2
        ≤ volume.real (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) *
            (((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2) := h1
      _ ≤ ((2 : ℝ) ^ (n + 1) * volume.real (ball y (r / 2))) *
            (((1 + θHi) ^ 2 / (1 - θLo)) * (4 * (c_cut + 1) / r) ^ 2) :=
          mul_le_mul_of_nonneg_right hvol (by positivity)
      _ = C * r ^ (-2 : ℤ) * volume.real (ball y (r / 2)) := by
          dsimp only [C]
          rw [zpow_neg, zpow_two, div_pow]
          field_simp [hr.ne', hlam.ne']
  exact (hhalf_eq.trans_le (hhalf_le_V.trans (hV_le.trans hψ_bound)))

end WeightedHessianBound

/-! ### 2. Small `L²` Gradient Excess Outside Case A -/

section NotCaseAExcess

variable {n : ℕ}

private lemma opNorm_sq_le_sum_basis_norm_sq
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
    ‖L‖ ^ 2 ≤ ∑ j : Fin (n + 1), ‖L (EuclideanSpace.basisFun (Fin (n + 1)) ℝ j)‖ ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let S : ℝ := ∑ j : Fin (n + 1), ‖L (b j)‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hop : ‖L‖ ≤ Real.sqrt S := by
    refine ContinuousLinearMap.opNorm_le_bound L (Real.sqrt_nonneg S) fun v ↦ ?_
    have hv : v = ∑ j : Fin (n + 1), ⟪b j, v⟫_ℝ • b j := (b.sum_repr' v).symm
    have hLv : L v = ∑ j : Fin (n + 1), ⟪b j, v⟫_ℝ • L (b j) := by
      conv_lhs => rw [hv]
      simp only [map_sum, map_smul]
    have hnorm_le : ‖L v‖ ≤ ∑ j : Fin (n + 1), |⟪b j, v⟫_ℝ| * ‖L (b j)‖ := by
      rw [hLv]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (n + 1)))
      (fun j ↦ |⟪b j, v⟫_ℝ|) (fun j ↦ ‖L (b j)‖)
    have hvn : ∑ j : Fin (n + 1), |⟪b j, v⟫_ℝ| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sq_abs, Real.norm_eq_abs, sq_abs]
      have hbj : ⟪b j, v⟫_ℝ = v j := by
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      rw [hbj]
    have hsq : ‖L v‖ ^ 2 ≤ (Real.sqrt S * ‖v‖) ^ 2 := by
      calc ‖L v‖ ^ 2
          ≤ (∑ j : Fin (n + 1), |⟪b j, v⟫_ℝ| * ‖L (b j)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ ≤ (∑ j : Fin (n + 1), |⟪b j, v⟫_ℝ| ^ 2) * S := hcs
        _ = ‖v‖ ^ 2 * S := by rw [hvn]
        _ = (Real.sqrt S * ‖v‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS]; ring
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg S) (norm_nonneg v))
  calc ‖L‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = S := Real.sq_sqrt hS

private lemma norm_fderiv_vMap_grad_sq_le {θLo θHi : ℝ} (hθLo : θLo < 1) (hθHi : 0 ≤ θHi)
    (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi)
    {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hhcl : ContDiffOn ℝ 2 hcl (Ω : Set _)) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (Ω : Set _)) :
    ‖fderiv ℝ (fun z ↦ w.vMap (∇ hcl z)) x‖ ^ 2 ≤
      ((2 + θHi / 2) ^ 2 / (2 * (1 - θLo))) * hessianEnergyDensity w hcl x := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hdg : DifferentiableAt ℝ (∇ hcl) x :=
    ((contDiffOn_gradient_of_contDiffOn_two hhcl).contDiffAt
      (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hfd : fderiv ℝ (fun z ↦ w.vMap (∇ hcl z)) x =
      (w.vMapDeriv (∇ hcl x)).comp (fderiv ℝ (∇ hcl) x) :=
    ((w.hasFDerivAt_vMap (∇ hcl x)).comp x hdg.hasFDerivAt).fderiv
  have hmax : 1 + max w.θLo w.θHi / 2 ≤ 2 + θHi / 2 := by
    have h1 : w.θLo ≤ 1 := w.hθ_lo_lt.le
    have h2 : max w.θLo w.θHi ≤ 1 + θHi :=
      max_le (by linarith only [h1, hθHi]) (by linarith only [hwHi])
    linarith only [h2]
  have hμ0 : 0 ≤ w.μ (‖∇ hcl x‖ ^ 2) := w.μ_nonneg (sq_nonneg _)
  have hsum : ∑ j : Fin (n + 1), ‖fderiv ℝ (fun z ↦ w.vMap (∇ hcl z)) x (b j)‖ ^ 2 ≤
      (2 + θHi / 2) ^ 2 * w.μ (‖∇ hcl x‖ ^ 2) *
        ∑ j : Fin (n + 1), ‖fderiv ℝ (∇ hcl) x (b j)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [hfd, ContinuousLinearMap.comp_apply]
    have hbd := (w.norm_vMapDeriv_bounds (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))).2
    have hbd2 : ‖w.vMapDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))‖ ≤
        (2 + θHi / 2) * Real.sqrt (w.μ (‖∇ hcl x‖ ^ 2)) * ‖fderiv ℝ (∇ hcl) x (b j)‖ := by
      refine hbd.trans ?_
      gcongr
    calc ‖w.vMapDeriv (∇ hcl x) (fderiv ℝ (∇ hcl) x (b j))‖ ^ 2
        ≤ ((2 + θHi / 2) * Real.sqrt (w.μ (‖∇ hcl x‖ ^ 2)) * ‖fderiv ℝ (∇ hcl) x (b j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd2 2
      _ = (2 + θHi / 2) ^ 2 * w.μ (‖∇ hcl x‖ ^ 2) * ‖fderiv ℝ (∇ hcl) x (b j)‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hμ0]
  have hge := hessianEnergyDensity_ge w hcl x
  have hlam : 0 < 1 - θLo := by linarith only [hθLo]
  have hge2 : 2 * (1 - θLo) * w.μ (‖∇ hcl x‖ ^ 2) *
      ∑ j : Fin (n + 1), ‖fderiv ℝ (∇ hcl) x (b j)‖ ^ 2 ≤ hessianEnergyDensity w hcl x := by
    refine le_trans ?_ hge
    have hsn : 0 ≤ ∑ j : Fin (n + 1), ‖fderiv ℝ (∇ hcl) x (b j)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have : 2 * (1 - θLo) ≤ 2 * (1 - w.θLo) := by linarith only [hwLo]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hμ0) hsn
  have hdiv : w.μ (‖∇ hcl x‖ ^ 2) * ∑ j : Fin (n + 1), ‖fderiv ℝ (∇ hcl) x (b j)‖ ^ 2 ≤
      hessianEnergyDensity w hcl x / (2 * (1 - θLo)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hge2]
  calc ‖fderiv ℝ (fun z ↦ w.vMap (∇ hcl z)) x‖ ^ 2
      ≤ ∑ j : Fin (n + 1), ‖fderiv ℝ (fun z ↦ w.vMap (∇ hcl z)) x (b j)‖ ^ 2 :=
        opNorm_sq_le_sum_basis_norm_sq _
    _ ≤ (2 + θHi / 2) ^ 2 * (w.μ (‖∇ hcl x‖ ^ 2) *
          ∑ j : Fin (n + 1), ‖fderiv ℝ (∇ hcl) x (b j)‖ ^ 2) := by
        simpa only [mul_assoc] using hsum
    _ ≤ (2 + θHi / 2) ^ 2 * (hessianEnergyDensity w hcl x / (2 * (1 - θLo))) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    _ = ((2 + θHi / 2) ^ 2 / (2 * (1 - θLo))) * hessianEnergyDensity w hcl x := by ring

/-- Scale-invariant norm lower bound from a half-maximum energy lower bound. -/
theorem norm_ge_of_two_energy_ge {E : Type*} [NormedAddCommGroup E]
    {θLo θHi : ℝ} (hθLo : θLo < 1)
    (w : RadialEllipticWeight) (hwLo : w.θLo ≤ θLo) (hwHi : w.θHi ≤ θHi)
    {M : ℝ} (hM : 0 < M) {ξ : E} (hξM : ‖ξ‖ ≤ M)
    (hE : w.energy M ≤ 2 * w.energy ξ) :
    ((1 - θLo) / (8 * (2 : ℝ) ^ (θHi / 2))) * M ≤ ‖ξ‖ := by
  have hEM_pos : 0 < w.energy M := by
    have hb := (w.energy_bounds M).1
    rw [Real.norm_of_nonneg hM.le] at hb
    have hclo := w.hc_lo
    nlinarith only [hb, hclo, sq_pos_of_pos hM]
  have hξ_pos : 0 < ‖ξ‖ := by
    by_contra h0
    have hnorm0 : ‖ξ‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg ξ)
    have hξ0 : ξ = 0 := norm_eq_zero.mp hnorm0
    rw [hξ0, w.energy_zero, mul_zero] at hE
    linarith only [hEM_pos, hE]
  have hsq_le : ‖ξ‖ ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith only [hξ_pos, hξM]) hξM
  have hrat := (w.μ_ratio_bounds (sq_pos_of_pos hξ_pos) hsq_le).1
  have hdiv_pow : (‖ξ‖ ^ 2 / M ^ 2) ^ (w.θLo / 2) = (‖ξ‖ / M) ^ w.θLo := by
    rw [← div_pow, ← Real.rpow_natCast (‖ξ‖ / M) 2, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [hdiv_pow] at hrat
  have hμ_le : w.μ (‖ξ‖ ^ 2) ≤ (‖ξ‖ / M) ^ (-w.θLo) * w.μ (M ^ 2) := by
    rw [Real.rpow_neg (by positivity)]
    exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mpr hrat
  have hE_up : w.energy ξ ≤
      (1 / (2 - w.θLo)) * ((‖ξ‖ / M) ^ (2 - w.θLo) * (w.μ (M ^ 2) * M ^ 2)) := by
    have h1 := w.energy_le_μ_mul_sq ξ
    have h2 : w.μ (‖ξ‖ ^ 2) * ‖ξ‖ ^ 2 ≤ (‖ξ‖ / M) ^ (2 - w.θLo) * (w.μ (M ^ 2) * M ^ 2) := by
      have hpow : (‖ξ‖ / M) ^ (-w.θLo) * (‖ξ‖ / M) ^ (2 : ℝ) = (‖ξ‖ / M) ^ (2 - w.θLo) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have hξeq : ‖ξ‖ ^ 2 = (‖ξ‖ / M) ^ (2 : ℝ) * M ^ 2 := by
        rw [Real.rpow_two, div_pow, div_mul_cancel₀ _ (sq_pos_of_pos hM).ne']
      calc w.μ (‖ξ‖ ^ 2) * ‖ξ‖ ^ 2
          ≤ ((‖ξ‖ / M) ^ (-w.θLo) * w.μ (M ^ 2)) * ((‖ξ‖ / M) ^ (2 : ℝ) * M ^ 2) := by
            rw [← hξeq]; exact mul_le_mul_of_nonneg_right hμ_le (sq_nonneg _)
        _ = ((‖ξ‖ / M) ^ (-w.θLo) * (‖ξ‖ / M) ^ (2 : ℝ)) * (w.μ (M ^ 2) * M ^ 2) := by ring
        _ = (‖ξ‖ / M) ^ (2 - w.θLo) * (w.μ (M ^ 2) * M ^ 2) := by rw [hpow]
    have hpos2 : 0 < 2 - w.θLo := by linarith only [w.hθ_lo_lt]
    exact h1.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
  have ht_le : (‖ξ‖ / M) ^ (2 - w.θLo) ≤ ‖ξ‖ / M := by
    have ht1 : ‖ξ‖ / M ≤ 1 := (div_le_one hM).mpr hξM
    have h12 : (1 : ℝ) ≤ 2 - w.θLo := by linarith only [w.hθ_lo_lt]
    calc (‖ξ‖ / M) ^ (2 - w.θLo) ≤ (‖ξ‖ / M) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) ht1 h12
      _ = ‖ξ‖ / M := Real.rpow_one _
  have hμM : w.μ (M ^ 2) * M ^ 2 ≤ 4 * (2 : ℝ) ^ (θHi / 2) * w.energy M := by
    have hv := w.norm_vMap_sq_le_energy M
    rw [w.norm_vMap_sq, Real.norm_of_nonneg hM.le] at hv
    refine hv.trans ?_
    have hpow : (2 : ℝ) ^ (w.θHi / 2) ≤ (2 : ℝ) ^ (θHi / 2) :=
      Real.rpow_le_rpow_left_iff one_lt_two |>.mpr (by linarith only [hwHi])
    have hEnn : 0 ≤ w.energy M := w.energy_nonneg M
    nlinarith only [hpow, hEnn]
  have hden : 1 - θLo ≤ 2 - w.θLo := by linarith only [hwLo]
  have hlam : 0 < 1 - θLo := by linarith only [hθLo]
  have hE_comb : w.energy M ≤
      (2 / (1 - θLo)) * (‖ξ‖ / M) * (4 * (2 : ℝ) ^ (θHi / 2) * w.energy M) := by
    have h1 : 1 / (2 - w.θLo) ≤ 1 / (1 - θLo) :=
      one_div_le_one_div_of_le hlam hden
    have hnn_μ : 0 ≤ (‖ξ‖ / M) ^ (2 - w.θLo) * (w.μ (M ^ 2) * M ^ 2) :=
      mul_nonneg (by positivity) (mul_nonneg (w.μ_nonneg (sq_nonneg _)) (sq_nonneg _))
    have hprod : (‖ξ‖ / M) ^ (2 - w.θLo) * (w.μ (M ^ 2) * M ^ 2) ≤
        (‖ξ‖ / M) * (4 * (2 : ℝ) ^ (θHi / 2) * w.energy M) :=
      mul_le_mul ht_le hμM (mul_nonneg (w.μ_nonneg (sq_nonneg _)) (sq_nonneg _)) (by positivity)
    have h2 : w.energy ξ ≤
        (1 / (1 - θLo)) * ((‖ξ‖ / M) * (4 * (2 : ℝ) ^ (θHi / 2) * w.energy M)) :=
      hE_up.trans (mul_le_mul h1 hprod hnn_μ (by positivity))
    have halg : 2 * ((1 / (1 - θLo)) * ((‖ξ‖ / M) * (4 * (2 : ℝ) ^ (θHi / 2) * w.energy M))) =
        (2 / (1 - θLo)) * (‖ξ‖ / M) * (4 * (2 : ℝ) ^ (θHi / 2) * w.energy M) := by ring
    linarith only [hE, h2, halg]
  have hfrac : 1 ≤ (8 * (2 : ℝ) ^ (θHi / 2) / (1 - θLo)) * (‖ξ‖ / M) := by
    have hrew : (2 / (1 - θLo)) * (‖ξ‖ / M) * (4 * (2 : ℝ) ^ (θHi / 2) * w.energy M) =
        ((8 * (2 : ℝ) ^ (θHi / 2) / (1 - θLo)) * (‖ξ‖ / M)) * w.energy M := by ring
    rw [hrew] at hE_comb
    exact le_of_mul_le_mul_right (by simpa only [one_mul] using hE_comb) hEM_pos
  have hdiv2 : (1 - θLo) / (8 * (2 : ℝ) ^ (θHi / 2)) ≤ ‖ξ‖ / M := by
    rw [div_le_iff₀ (by positivity)]
    have hpos8 : 0 < 8 * (2 : ℝ) ^ (θHi / 2) := by positivity
    have := mul_le_mul_of_nonneg_left hfrac hlam.le
    rw [mul_one, ← mul_assoc, mul_div_cancel₀ _ hlam.ne'] at this
    linarith only [this]
  rwa [le_div_iff₀ hM] at hdiv2

private lemma sqrt_mul_le_am_gm {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < s) :
    Real.sqrt (a * b) ≤ a / (2 * s) + (s / 2) * b := by
  have hsq : 0 ≤ (Real.sqrt a - s * Real.sqrt b) ^ 2 / (2 * s) := by positivity
  have hexp : (Real.sqrt a - s * Real.sqrt b) ^ 2 / (2 * s) =
      a / (2 * s) + (s / 2) * b - Real.sqrt (a * b) := by
    rw [sub_sq, Real.sq_sqrt ha, mul_pow, Real.sq_sqrt hb, Real.sqrt_mul ha]
    field_simp [hs.ne']
    ring
  linarith only [hsq, hexp]

private lemma am_gm_balance {A B r : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r) :
    A * r ^ (-2 : ℤ) / (2 * (Real.sqrt (A / (2 * B)) / r)) +
        (Real.sqrt (A / (2 * B)) / r) * B =
      Real.sqrt (2 * A * B) / r := by
  have hsq : Real.sqrt (A / (2 * B)) * Real.sqrt (2 * B) = Real.sqrt A := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ A / (2 * B)), div_mul_cancel₀ A (by positivity)]
  have hprod : Real.sqrt A * Real.sqrt (2 * B) = Real.sqrt (2 * A * B) := by
    rw [← Real.sqrt_mul hA.le]; congr 1; ring
  have ht1 : A * r ^ (-2 : ℤ) / (2 * (Real.sqrt (A / (2 * B)) / r)) =
      Real.sqrt (2 * A * B) / (2 * r) := by
    rw [zpow_neg, zpow_two, Real.sqrt_div hA.le]
    have hA_sq : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    rw [← hprod]
    have h2B_pos : 0 < 2 * B := by positivity
    field_simp [hr.ne', (Real.sqrt_pos.mpr hA).ne', (Real.sqrt_pos.mpr h2B_pos).ne']
    nlinarith only [hA_sq]
  have ht2 : (Real.sqrt (A / (2 * B)) / r) * B = Real.sqrt (2 * A * B) / (2 * r) := by
    rw [Real.sqrt_div hA.le, ← hprod]
    have h2B_pos : 0 < 2 * B := by positivity
    have h2B_sq : Real.sqrt (2 * B) * Real.sqrt (2 * B) = 2 * B := Real.mul_self_sqrt h2B_pos.le
    field_simp [hr.ne', (Real.sqrt_pos.mpr h2B_pos).ne']
    nlinarith only [h2B_sq]
  rw [ht1, ht2]; ring

private lemma exists_mem_le_of_setIntegral_le {S : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hS : MeasurableSet S) (hS_pos : 0 < volume.real S)
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hf : IntegrableOn f S volume)
    {c : ℝ} (hle : ∫ x in S, f x ≤ c * volume.real S) :
    ∃ x ∈ S, f x ≤ c := by
  by_contra h
  push Not at h
  have hS_lt : volume S < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp [Measure.real, htop] at hS_pos
  have hS_ne0 : volume S ≠ 0 := by
    intro h0; simp [Measure.real, h0] at hS_pos
  have hint_sub : IntegrableOn (fun x ↦ f x - c) S volume :=
    hf.sub (integrableOn_const (hs := hS_lt.ne))
  have hpos_int : 0 < ∫ x in S, (f x - c) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : S ⊆ Function.support (fun x ↦ f x - c) ∩ S := fun x hx ↦
        ⟨ne_of_gt (sub_pos.mpr (h x hx)), hx⟩
      exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hS_ne0) (measure_mono hsub)
    · filter_upwards [ae_restrict_mem hS] with x hx
      exact (sub_pos.mpr (h x hx)).le
    · exact hint_sub
  have heq : ∫ x in S, (f x - c) = (∫ x in S, f x) - c * volume.real S := by
    rw [integral_sub hf (integrableOn_const (hs := hS_lt.ne)), setIntegral_const, smul_eq_mul,
      mul_comm]
  linarith only [hpos_int, heq, hle]

/-- **Small `L²` gradient excess outside Case A.**
If the lower energy level set `{2 w.energy (∇ hcl x) ≤ (1 - δ) (2 w.energy M)}` occupies at most
a `θ`-fraction of `ball y (r/2)` (with `0 < δ, θ ≤ 1/2`), then there exists `ξ₀` with
`c₀ M ≤ ‖ξ₀‖ ≤ M` such that
`∫_{ball y (r/2)} ‖∇ hcl x - ξ₀‖² ≤ C (√δ + √θ) M² |ball y (r/2)|`,
with `c₀, C` depending only on `(n, θLo, θHi)`. -/
theorem exists_grad_excess_le_of_small_levelSet {θLo θHi : ℝ} (hθLo : θLo < 1) (hθHi : 0 ≤ θHi) :
    ∃ (c₀ C : ℝ), 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ 0 < C ∧
    ∀ (w : RadialEllipticWeight), w.θLo ≤ θLo → w.θHi ≤ θHi →
      ∀ {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))} {hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
        {y : EuclideanSpace ℝ (Fin (n + 1))} {r M δ θ : ℝ},
      ContDiffOn ℝ 2 hcl (Ω : Set _) →
      (∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set _), ⟪w.flux (∇ hcl x), ∇ (φ : _ → ℝ) x⟫_ℝ = 0) →
      0 < r → closedBall y r ⊆ (Ω : Set _) → 0 < M →
      (∀ x ∈ ball y r, ‖∇ hcl x‖ ≤ M) →
      0 < δ → δ ≤ 1 / 2 → 0 < θ → θ ≤ 1 / 2 →
      (volume.restrict (ball y (r / 2))).real
          {x | 2 * w.energy (∇ hcl x) ≤ (1 - δ) * (2 * w.energy M)} ≤
        θ * volume.real (ball y (r / 2)) →
      ∃ ξ₀ : EuclideanSpace ℝ (Fin (n + 1)),
        c₀ * M ≤ ‖ξ₀‖ ∧ ‖ξ₀‖ ≤ M ∧
        ∫ x in ball y (r / 2), ‖∇ hcl x - ξ₀‖ ^ 2 ≤
          C * (Real.sqrt δ + Real.sqrt θ) * M ^ 2 * volume.real (ball y (r / 2)) := by
  refine Exists.elim (exists_weighted_hessian_integral_le (n := n) hθLo hθHi) fun CH hCH ↦ ?_
  have hCH_pos := hCH.1
  have hH_est := hCH.2
  have hlam : 0 < 1 - θLo := by linarith only [hθLo]
  let c₀ : ℝ := min (1 / 2) ((1 - θLo) / (8 * (2 : ℝ) ^ (θHi / 2)))
  have hc₀_pos : 0 < c₀ := lt_min (by norm_num) (by positivity)
  have hc₀_le : c₀ ≤ 1 / 2 := min_le_left _ _
  let CV : ℝ := (2 + θHi / 2) ^ 2 / (2 * (1 - θLo))
  have hCV_pos : 0 < CV := by positivity
  let C₁ : ℝ := (2 : ℝ) ^ (n + 1) * Real.sqrt CV * Real.sqrt (2 * CH)
  let Kv : ℝ := Real.sqrt (2 * (2 : ℝ) ^ (θHi / 2))
  let cV : ℝ := (1 - θLo) / (4 * (2 : ℝ) ^ (θHi / 2))
  have hC₁_pos : 0 < C₁ := by positivity
  have hKv_pos : 0 < Kv := by positivity
  have hcV_pos : 0 < cV := by positivity
  let C : ℝ := (6 * Kv * C₁) * (2 / (1 - θLo)) / (cV ^ 2 * c₀ ^ θHi)
  refine ⟨c₀, C, hc₀_pos, hc₀_le, by positivity, ?_⟩
  intro w hwLo hwHi Ω hcl y r M δ θ hhcl hh hr hrΩ hM hMbound hδ hδ_half hθ hθ_half hfrac
  let B₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball y (r / 2)
  let W : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ 2 * w.energy (∇ hcl x)
  let WM : ℝ := 2 * w.energy M
  let v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ w.vMap (∇ hcl x)
  have hWM_pos : 0 < WM := by
    have hb := (w.energy_bounds M).1
    rw [Real.norm_of_nonneg hM.le] at hb
    have hclo := w.hc_lo
    dsimp only [WM]; nlinarith only [hb, hclo, sq_pos_of_pos hM]
  have hclB₀_sub_r : closedBall y (r / 2) ⊆ ball y r :=
    closedBall_subset_ball (by linarith only [hr])
  have hB₀_sub_r : B₀ ⊆ ball y r := ball_subset_closedBall.trans hclB₀_sub_r
  have hclB₀_sub_Ω : closedBall y (r / 2) ⊆ (Ω : Set _) :=
    hclB₀_sub_r.trans (ball_subset_closedBall.trans hrΩ)
  have hB₀_sub_Ω : B₀ ⊆ (Ω : Set _) := ball_subset_closedBall.trans hclB₀_sub_Ω
  have hB₀_vol_pos : 0 < volume.real B₀ :=
    ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨y, mem_ball_self (half_pos hr)⟩).ne'
      measure_ball_lt_top.ne
  have hgrad_c1 : ContDiffOn ℝ 1 (∇ hcl) (Ω : Set _) := contDiffOn_gradient_of_contDiffOn_two hhcl
  have hv_c1 : ContDiffOn ℝ 1 v (Ω : Set _) :=
    (w.contDiff_vMap.of_le (by simp)).contDiffOn.comp hgrad_c1 (mapsTo_univ _ _)
  have hW_cont : ContinuousOn W (closedBall y (r / 2)) :=
    (contDiffOn_two_energy w hhcl).continuousOn.mono hclB₀_sub_Ω
  have hH_cont : ContinuousOn (fun x ↦ hessianEnergyDensity w hcl x) (closedBall y (r / 2)) :=
    (continuousOn_hessianEnergyDensity w hhcl).mono hclB₀_sub_Ω
  have hW_le_WM : ∀ x ∈ closedBall y (r / 2), W x ≤ WM := fun x hx ↦
    mul_le_mul_of_nonneg_left (energy_mono_of_norm_le w hM.le (hMbound x (hclB₀_sub_r hx)))
      (by norm_num)
  let Bset : Set (EuclideanSpace ℝ (Fin (n + 1))) := B₀ ∩ {x | W x ≤ (1 - δ) * WM}
  let Gset : Set (EuclideanSpace ℝ (Fin (n + 1))) := B₀ ∩ {x | (1 - δ) * WM < W x}
  have hW_meas_B₀ : MeasurableSet Bset := by
    have hclosed : IsClosed (closedBall y (r / 2) ∩ {x | W x ≤ (1 - δ) * WM}) :=
      hW_cont.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_Iic
    have heq : Bset = B₀ ∩ (closedBall y (r / 2) ∩ {x | W x ≤ (1 - δ) * WM}) := by
      ext x; exact ⟨fun h ↦ ⟨h.1, ball_subset_closedBall h.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [heq]; exact isOpen_ball.measurableSet.inter hclosed.measurableSet
  have hG_meas : MeasurableSet Gset := by
    have heq : Gset = B₀ \ Bset := by
      ext x
      simp only [Gset, Bset, mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq, not_and, not_le]
      exact ⟨fun h ↦ ⟨h.1, fun _ ↦ h.2⟩, fun h ↦ ⟨h.1, h.2 h.1⟩⟩
    rw [heq]; exact isOpen_ball.measurableSet.diff hW_meas_B₀
  have hdisj : Disjoint Gset Bset := Set.disjoint_left.mpr fun x h1 h2 ↦ by
    have h1' : (1 - δ) * WM < W x := h1.2
    have h2' : W x ≤ (1 - δ) * WM := h2.2
    exact not_lt_of_ge h2' h1'
  have hunion : Gset ∪ Bset = B₀ := by
    ext x; simp only [Gset, Bset, mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ (lt_or_ge ((1 - δ) * WM) (W x)).imp
      (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hB_vol : volume.real Bset ≤ θ * volume.real B₀ := by
    have hmeas_eq : volume Bset = (volume.restrict B₀) {x | W x ≤ (1 - δ) * WM} := by
      rw [Measure.restrict_apply' isOpen_ball.measurableSet, inter_comm]
    simpa only [Measure.real, hmeas_eq] using hfrac
  have hG_vol_ge : (1 / 2 : ℝ) * volume.real B₀ ≤ volume.real Gset := by
    have hadd : volume.real B₀ = volume.real Gset + volume.real Bset := by
      rw [← hunion, measureReal_union hdisj hW_meas_B₀]
    nlinarith only [hadd, hB_vol, hθ_half, hB₀_vol_pos]
  have hG_vol_pos : 0 < volume.real Gset := by linarith only [hG_vol_ge, hB₀_vol_pos]
  have hsqrtH_int : IntegrableOn (fun x ↦ Real.sqrt (hessianEnergyDensity w hcl x)) B₀ volume :=
    ((hH_cont.sqrt.integrableOn_compact (isCompact_closedBall y (r / 2))).mono_set
      ball_subset_closedBall)
  have hHdiv_int : ∀ κ : ℝ, 0 < κ →
      IntegrableOn (fun x ↦ hessianEnergyDensity w hcl x / (κ + WM - W x)) B₀ volume := by
    intro κ hκ
    have hc : ContinuousOn (fun x ↦ hessianEnergyDensity w hcl x / (κ + WM - W x))
        (closedBall y (r / 2)) :=
      hH_cont.div (continuousOn_const.sub hW_cont) fun x hx ↦ by
        have hle := hW_le_WM x hx; linarith only [hκ, hle]
    exact (hc.integrableOn_compact (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
  have hG_int_le : ∫ x in Gset, Real.sqrt (hessianEnergyDensity w hcl x) ≤
      Real.sqrt (2 * CH * WM) * Real.sqrt δ / r * volume.real B₀ := by
    let sG : ℝ := Real.sqrt (CH / (2 * (δ * WM))) / r
    have hsG : 0 < sG := by positivity
    have hκG : 0 < δ * WM := mul_pos hδ hWM_pos
    have hpt : ∀ x ∈ Gset, Real.sqrt (hessianEnergyDensity w hcl x) ≤
        hessianEnergyDensity w hcl x / (δ * WM + WM - W x) / (2 * sG) + sG * (δ * WM) := by
      intro x hx
      have hD_pos : 0 < δ * WM + WM - W x := by
        have hle := hW_le_WM x (ball_subset_closedBall hx.1); linarith only [hκG, hle]
      have hD_le : δ * WM + WM - W x ≤ 2 * (δ * WM) := by
        have hgt : (1 - δ) * WM < W x := hx.2; nlinarith only [hgt]
      have hH0 : 0 ≤ hessianEnergyDensity w hcl x := hessianEnergyDensity_nonneg w hcl x
      have hmul : hessianEnergyDensity w hcl x =
          (hessianEnergyDensity w hcl x / (δ * WM + WM - W x)) * (δ * WM + WM - W x) :=
        (div_mul_cancel₀ _ hD_pos.ne').symm
      calc Real.sqrt (hessianEnergyDensity w hcl x)
          = Real.sqrt ((hessianEnergyDensity w hcl x / (δ * WM + WM - W x)) *
              (δ * WM + WM - W x)) := by rw [← hmul]
        _ ≤ hessianEnergyDensity w hcl x / (δ * WM + WM - W x) / (2 * sG) +
              (sG / 2) * (δ * WM + WM - W x) :=
            sqrt_mul_le_am_gm (div_nonneg hH0 hD_pos.le) hD_pos.le hsG
        _ ≤ hessianEnergyDensity w hcl x / (δ * WM + WM - W x) / (2 * sG) + sG * (δ * WM) := by
            nlinarith only [hsG, hD_le]
    have hG_lt : volume Gset < ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
    have hint_rhs : IntegrableOn
        (fun x ↦ hessianEnergyDensity w hcl x / (δ * WM + WM - W x) / (2 * sG) + sG * (δ * WM))
        Gset volume :=
      (((hHdiv_int (δ * WM) hκG).mono_set inter_subset_left).div_const _).add
        (integrableOn_const (hs := hG_lt.ne))
    have h1 := setIntegral_mono_on (hsqrtH_int.mono_set inter_subset_left) hint_rhs hG_meas hpt
    rw [integral_add (((hHdiv_int (δ * WM) hκG).mono_set inter_subset_left).div_const _)
        (integrableOn_const (hs := hG_lt.ne)), integral_div, setIntegral_const, smul_eq_mul] at h1
    have hsub_int : ∫ x in Gset, hessianEnergyDensity w hcl x / (δ * WM + WM - W x) ≤
        CH * r ^ (-2 : ℤ) * volume.real B₀ := by
      have hmono := setIntegral_mono_set (s := Gset) (hHdiv_int (δ * WM) hκG)
        (by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
          have hle := hW_le_WM x (ball_subset_closedBall hx)
          exact div_nonneg (hessianEnergyDensity_nonneg w hcl x) (by linarith only [hκG, hle]))
        (Eventually.of_forall inter_subset_left)
      exact hmono.trans (hH_est w hwLo hwHi hhcl hh hr hrΩ hM hMbound hκG)
    have hG_vol_le : volume.real Gset ≤ volume.real B₀ :=
      measureReal_mono inter_subset_left measure_ball_lt_top.ne
    have hcomb : ∫ x in Gset, Real.sqrt (hessianEnergyDensity w hcl x) ≤
        (CH * r ^ (-2 : ℤ) / (2 * sG) + sG * (δ * WM)) * volume.real B₀ := by
      have hterm1 : (∫ x in Gset, hessianEnergyDensity w hcl x / (δ * WM + WM - W x)) / (2 * sG) ≤
          (CH * r ^ (-2 : ℤ) / (2 * sG)) * volume.real B₀ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hsub_int (by positivity)
      have hterm2 : volume.real Gset * (sG * (δ * WM)) ≤ (sG * (δ * WM)) * volume.real B₀ := by
        rw [mul_comm (sG * (δ * WM))]
        exact mul_le_mul_of_nonneg_right hG_vol_le (by positivity)
      linarith only [h1, hterm1, hterm2]
    refine hcomb.trans_eq ?_
    congr 1
    dsimp only [sG]
    rw [am_gm_balance hCH_pos hκG hr]
    have hrw : 2 * CH * (δ * WM) = (2 * CH * WM) * δ := by ring
    rw [hrw, Real.sqrt_mul (by positivity)]
  have hB_int_le : ∫ x in Bset, Real.sqrt (hessianEnergyDensity w hcl x) ≤
      Real.sqrt (2 * CH * WM) * Real.sqrt θ / r * volume.real B₀ := by
    let sB : ℝ := Real.sqrt (CH / (2 * (θ * WM))) / r
    have hsB : 0 < sB := by positivity
    have hθWM : 0 < θ * WM := mul_pos hθ hWM_pos
    have hpt : ∀ x ∈ Bset, Real.sqrt (hessianEnergyDensity w hcl x) ≤
        hessianEnergyDensity w hcl x / (WM + WM - W x) / (2 * sB) + sB * WM := by
      intro x hx
      have hD_pos : 0 < WM + WM - W x := by
        have hle := hW_le_WM x (ball_subset_closedBall hx.1); linarith only [hWM_pos, hle]
      have hD_le : WM + WM - W x ≤ 2 * WM := by
        have hW0 : 0 ≤ W x := mul_nonneg (by norm_num) (w.energy_nonneg _)
        linarith only [hW0]
      have hH0 : 0 ≤ hessianEnergyDensity w hcl x := hessianEnergyDensity_nonneg w hcl x
      have hmul : hessianEnergyDensity w hcl x =
          (hessianEnergyDensity w hcl x / (WM + WM - W x)) * (WM + WM - W x) :=
        (div_mul_cancel₀ _ hD_pos.ne').symm
      calc Real.sqrt (hessianEnergyDensity w hcl x)
          = Real.sqrt ((hessianEnergyDensity w hcl x / (WM + WM - W x)) * (WM + WM - W x)) := by
            rw [← hmul]
        _ ≤ hessianEnergyDensity w hcl x / (WM + WM - W x) / (2 * sB) +
              (sB / 2) * (WM + WM - W x) :=
            sqrt_mul_le_am_gm (div_nonneg hH0 hD_pos.le) hD_pos.le hsB
        _ ≤ hessianEnergyDensity w hcl x / (WM + WM - W x) / (2 * sB) + sB * WM := by
            nlinarith only [hsB, hD_le]
    have hB_lt : volume Bset < ⊤ := (measure_mono inter_subset_left).trans_lt measure_ball_lt_top
    have hint_rhs : IntegrableOn
        (fun x ↦ hessianEnergyDensity w hcl x / (WM + WM - W x) / (2 * sB) + sB * WM)
        Bset volume :=
      (((hHdiv_int WM hWM_pos).mono_set inter_subset_left).div_const _).add
        (integrableOn_const (hs := hB_lt.ne))
    have h1 := setIntegral_mono_on (hsqrtH_int.mono_set inter_subset_left) hint_rhs hW_meas_B₀ hpt
    rw [integral_add (((hHdiv_int WM hWM_pos).mono_set inter_subset_left).div_const _)
        (integrableOn_const (hs := hB_lt.ne)), integral_div, setIntegral_const, smul_eq_mul] at h1
    have hsub_int : ∫ x in Bset, hessianEnergyDensity w hcl x / (WM + WM - W x) ≤
        CH * r ^ (-2 : ℤ) * volume.real B₀ := by
      have hmono := setIntegral_mono_set (s := Bset) (hHdiv_int WM hWM_pos)
        (by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
          have hle := hW_le_WM x (ball_subset_closedBall hx)
          exact div_nonneg (hessianEnergyDensity_nonneg w hcl x) (by linarith only [hWM_pos, hle]))
        (Eventually.of_forall inter_subset_left)
      exact hmono.trans (hH_est w hwLo hwHi hhcl hh hr hrΩ hM hMbound hWM_pos)
    have hcomb : ∫ x in Bset, Real.sqrt (hessianEnergyDensity w hcl x) ≤
        (CH * r ^ (-2 : ℤ) / (2 * sB) + sB * (θ * WM)) * volume.real B₀ := by
      have hterm1 : (∫ x in Bset, hessianEnergyDensity w hcl x / (WM + WM - W x)) / (2 * sB) ≤
          (CH * r ^ (-2 : ℤ) / (2 * sB)) * volume.real B₀ := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hsub_int (by positivity)
      have hterm2 : volume.real Bset * (sB * WM) ≤ (sB * (θ * WM)) * volume.real B₀ := by
        calc volume.real Bset * (sB * WM)
            ≤ (θ * volume.real B₀) * (sB * WM) :=
              mul_le_mul_of_nonneg_right hB_vol (by positivity)
          _ = (sB * (θ * WM)) * volume.real B₀ := by ring
      linarith only [h1, hterm1, hterm2]
    refine hcomb.trans_eq ?_
    congr 1
    dsimp only [sB]
    rw [am_gm_balance hCH_pos hθWM hr]
    have hrw : 2 * CH * (θ * WM) = (2 * CH * WM) * θ := by ring
    rw [hrw, Real.sqrt_mul (by positivity)]
  have hsqrtH_B₀ : ∫ x in B₀, Real.sqrt (hessianEnergyDensity w hcl x) ≤
      Real.sqrt (2 * CH * WM) * (Real.sqrt δ + Real.sqrt θ) / r * volume.real B₀ := by
    have hsplit : ∫ x in B₀, Real.sqrt (hessianEnergyDensity w hcl x) =
        (∫ x in Gset, Real.sqrt (hessianEnergyDensity w hcl x)) +
          ∫ x in Bset, Real.sqrt (hessianEnergyDensity w hcl x) := by
      rw [← hunion]
      exact setIntegral_union hdisj hW_meas_B₀ (hsqrtH_int.mono_set inter_subset_left)
        (hsqrtH_int.mono_set inter_subset_left)
    have hsum_eq : Real.sqrt (2 * CH * WM) * Real.sqrt δ / r * volume.real B₀ +
        Real.sqrt (2 * CH * WM) * Real.sqrt θ / r * volume.real B₀ =
        Real.sqrt (2 * CH * WM) * (Real.sqrt δ + Real.sqrt θ) / r * volume.real B₀ := by ring
    linarith only [hsplit, hG_int_le, hB_int_le, hsum_eq]
  have hfd_v_cont : ContinuousOn (fun x ↦ ‖fderiv ℝ v x‖) (closedBall y (r / 2)) :=
    ((hv_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono hclB₀_sub_Ω).norm
  have hfd_v_int : IntegrableOn (fun x ↦ ‖fderiv ℝ v x‖) B₀ volume :=
    (hfd_v_cont.integrableOn_compact (isCompact_closedBall y (r / 2))).mono_set
      ball_subset_closedBall
  have hfd_v_le : ∫ x in B₀, ‖fderiv ℝ v x‖ ≤
      Real.sqrt CV * Real.sqrt (2 * CH * WM) * (Real.sqrt δ + Real.sqrt θ) / r *
        volume.real B₀ := by
    have hpt : ∀ x ∈ B₀, ‖fderiv ℝ v x‖ ≤
        Real.sqrt CV * Real.sqrt (hessianEnergyDensity w hcl x) := fun x hx ↦ by
      have hsq := norm_fderiv_vMap_grad_sq_le hθLo hθHi w hwLo hwHi hhcl (hB₀_sub_Ω hx)
      have hH0 := hessianEnergyDensity_nonneg w hcl x
      have hprod : (Real.sqrt CV * Real.sqrt (hessianEnergyDensity w hcl x)) ^ 2 =
          CV * hessianEnergyDensity w hcl x := by
        rw [mul_pow, Real.sq_sqrt hCV_pos.le, Real.sq_sqrt hH0]
      exact le_of_sq_le_sq (hsq.trans_eq hprod.symm) (by positivity)
    calc ∫ x in B₀, ‖fderiv ℝ v x‖
        ≤ ∫ x in B₀, Real.sqrt CV * Real.sqrt (hessianEnergyDensity w hcl x) :=
          setIntegral_mono_on hfd_v_int (hsqrtH_int.const_mul _) isOpen_ball.measurableSet hpt
      _ = Real.sqrt CV * ∫ x in B₀, Real.sqrt (hessianEnergyDensity w hcl x) :=
          integral_const_mul _ _
      _ ≤ Real.sqrt CV * (Real.sqrt (2 * CH * WM) * (Real.sqrt δ + Real.sqrt θ) / r *
            volume.real B₀) := mul_le_mul_of_nonneg_left hsqrtH_B₀ (Real.sqrt_nonneg _)
      _ = _ := by ring
  let vBar : EuclideanSpace ℝ (Fin (n + 1)) := ⨍ z in B₀, v z
  have hv_sub_cont : ContinuousOn (fun x ↦ ‖v x - vBar‖) (closedBall y (r / 2)) :=
    ((hv_c1.continuousOn.mono hclB₀_sub_Ω).sub continuousOn_const).norm
  have hv_sub_int : IntegrableOn (fun x ↦ ‖v x - vBar‖) B₀ volume :=
    (hv_sub_cont.integrableOn_compact (isCompact_closedBall y (r / 2))).mono_set
      ball_subset_closedBall
  have hpoinc : ∫ x in B₀, ‖v x - vBar‖ ≤ C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ) *
      volume.real B₀ := by
    have hpw := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := volume)
      (u := v) (Ω := B₀) (S := B₀) (convex_ball y (r / 2)) isBounded_ball
      (hv_c1.mono hB₀_sub_Ω) subset_rfl
      (isOpen_ball.measure_pos volume ⟨y, mem_ball_self (half_pos hr)⟩).ne' (p := 1) le_rfl
    simp only [Real.rpow_one, ENNReal.rpow_one] at hpw
    have hconst_le : volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) *
        diam B₀ ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) + 1) / volume.real B₀ ≤
        (2 : ℝ) ^ (n + 1) * r := by
      have hdiam : diam B₀ ≤ r := by
        have hd := Metric.diam_ball (x := y) (r := r / 2) (by positivity)
        linarith only [hd]
      rw [finrank_euclideanSpace, Fintype.card_fin, volume_real_ball_eq y (half_pos hr)]
      have hv1 : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
        ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne'
          measure_ball_lt_top.ne
      have hpow : diam B₀ ^ (n + 1 + 1) ≤ r ^ (n + 1 + 1) :=
        pow_le_pow_left₀ diam_nonneg hdiam _
      have hden : 0 < (r / 2) ^ (n + 1) *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by positivity
      rw [div_le_iff₀ hden]
      have heq : (2 : ℝ) ^ (n + 1) * r * ((r / 2) ^ (n + 1) *
            volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
          volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) * r ^ (n + 1 + 1) := by
        have h2r : (2 : ℝ) ^ (n + 1) * (r / 2) ^ (n + 1) = r ^ (n + 1) := by
          rw [← mul_pow]; congr 1; ring
        rw [show r ^ (n + 1 + 1) = r ^ (n + 1) * r from pow_succ _ _, ← h2r]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpow hv1.le
    have hL1 : ENNReal.ofReal (∫ x in B₀, ‖v x - vBar‖) = ∫⁻ x in B₀, ‖v x - vBar‖ₑ := by
      have := ofReal_integral_norm_eq_lintegral_eNorm
        ((hv_c1.continuousOn.mono hclB₀_sub_Ω).sub (continuousOn_const (c := vBar))
          |>.integrableOn_compact (μ := volume) (isCompact_closedBall y (r / 2)) |>.mono_set
            ball_subset_closedBall)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using this
    have hR1 : ENNReal.ofReal (∫ x in B₀, ‖fderiv ℝ v x‖) = ∫⁻ x in B₀, ‖fderiv ℝ v x‖ₑ := by
      have := ofReal_integral_norm_eq_lintegral_eNorm
        ((hv_c1.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).mono hclB₀_sub_Ω
          |>.integrableOn_compact (μ := volume) (isCompact_closedBall y (r / 2)) |>.mono_set
            ball_subset_closedBall)
      simpa only [Real.norm_eq_abs] using this
    have hreal : ∫ x in B₀, ‖v x - vBar‖ ≤
        (2 : ℝ) ^ (n + 1) * r * ∫ x in B₀, ‖fderiv ℝ v x‖ := by
      have hpw' : ENNReal.ofReal (∫ x in B₀, ‖v x - vBar‖) ≤
          ENNReal.ofReal (((2 : ℝ) ^ (n + 1) * r) * ∫ x in B₀, ‖fderiv ℝ v x‖) := by
        rw [hL1, ENNReal.ofReal_mul (by positivity), hR1]
        exact hpw.trans (by gcongr)
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (integral_nonneg fun _ ↦ norm_nonneg _))).mp hpw'
    calc ∫ x in B₀, ‖v x - vBar‖
        ≤ (2 : ℝ) ^ (n + 1) * r * ∫ x in B₀, ‖fderiv ℝ v x‖ := hreal
      _ ≤ (2 : ℝ) ^ (n + 1) * r * (Real.sqrt CV * Real.sqrt (2 * CH * WM) *
            (Real.sqrt δ + Real.sqrt θ) / r * volume.real B₀) :=
          mul_le_mul_of_nonneg_left hfd_v_le (by positivity)
      _ = C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ) * volume.real B₀ := by
          dsimp only [C₁]
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * CH)]
          field_simp [hr.ne']
  have hG_avg : ∫ x in Gset, ‖v x - vBar‖ ≤
      (2 * C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ)) * volume.real Gset := by
    have hsub := setIntegral_mono_set (s := Gset) hv_sub_int
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall inter_subset_left)
    have h1 := hsub.trans hpoinc
    have h2 : C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ) * volume.real B₀ ≤
        (2 * C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ)) * volume.real Gset := by
      have hfac : 0 ≤ C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ) := by positivity
      nlinarith only [hG_vol_ge, hfac]
    exact h1.trans h2
  refine Exists.elim (exists_mem_le_of_setIntegral_le hG_meas hG_vol_pos
      (hv_sub_int.mono_set inter_subset_left) hG_avg) fun x₀ hx₀ ↦ ?_
  have hx₀G : x₀ ∈ Gset := hx₀.1
  have hx₀_le : ‖v x₀ - vBar‖ ≤ 2 * C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ) := hx₀.2
  let ξ₀ : EuclideanSpace ℝ (Fin (n + 1)) := ∇ hcl x₀
  have hξ₀_le_M : ‖ξ₀‖ ≤ M := hMbound x₀ (hB₀_sub_r hx₀G.1)
  have hξ₀_ge : c₀ * M ≤ ‖ξ₀‖ := by
    have hE0 : w.energy M ≤ 2 * w.energy ξ₀ := by
      have hgt : (1 - δ) * WM < W x₀ := hx₀G.2
      dsimp only [W, WM, ξ₀] at hgt ⊢
      nlinarith only [hgt, hδ_half, hWM_pos]
    have hge := norm_ge_of_two_energy_ge hθLo w hwLo hwHi hM hξ₀_le_M hE0
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans hge
  have hv_bound : ∀ x ∈ B₀, ‖v x‖ ≤ Kv * Real.sqrt WM := fun x hx ↦ by
    have h1 := w.norm_vMap_sq_le_energy (∇ hcl x)
    have h2 : w.energy (∇ hcl x) ≤ w.energy M :=
      energy_mono_of_norm_le w hM.le (hMbound x (hB₀_sub_r hx))
    have hpow : (2 : ℝ) ^ (w.θHi / 2) ≤ (2 : ℝ) ^ (θHi / 2) :=
      (Real.rpow_le_rpow_left_iff one_lt_two).mpr (by linarith only [hwHi])
    have hsq : ‖v x‖ ^ 2 ≤ (Kv * Real.sqrt WM) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hWM_pos.le]
      dsimp only [v, WM]
      have hEnn := w.energy_nonneg (∇ hcl x)
      calc ‖w.vMap (∇ hcl x)‖ ^ 2
          ≤ 4 * (2 : ℝ) ^ (w.θHi / 2) * w.energy (∇ hcl x) := h1
        _ ≤ 4 * (2 : ℝ) ^ (θHi / 2) * w.energy M := by gcongr
        _ = 2 * (2 : ℝ) ^ (θHi / 2) * (2 * w.energy M) := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hv_sq_int : IntegrableOn (fun x ↦ ‖v x - v x₀‖ ^ 2) B₀ volume := by
    have hc : ContinuousOn (fun x ↦ ‖v x - v x₀‖ ^ 2) (closedBall y (r / 2)) :=
      (((hv_c1.continuousOn.mono hclB₀_sub_Ω).sub continuousOn_const).norm).pow 2
    exact (hc.integrableOn_compact (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
  have hv_L2 : ∫ x in B₀, ‖v x - v x₀‖ ^ 2 ≤
      (6 * Kv * C₁) * WM * (Real.sqrt δ + Real.sqrt θ) * volume.real B₀ := by
    have hpt : ∀ x ∈ B₀, ‖v x - v x₀‖ ^ 2 ≤
        (2 * Kv * Real.sqrt WM) * (‖v x - vBar‖ + ‖v x₀ - vBar‖) := fun x hx ↦ by
      have htri : ‖v x - v x₀‖ ≤ ‖v x - vBar‖ + ‖v x₀ - vBar‖ := by
        calc ‖v x - v x₀‖ = ‖(v x - vBar) - (v x₀ - vBar)‖ := by abel_nf
          _ ≤ ‖v x - vBar‖ + ‖v x₀ - vBar‖ := norm_sub_le _ _
      have h2K : ‖v x - v x₀‖ ≤ 2 * Kv * Real.sqrt WM := by
        calc ‖v x - v x₀‖ ≤ ‖v x‖ + ‖v x₀‖ := norm_sub_le _ _
          _ ≤ Kv * Real.sqrt WM + Kv * Real.sqrt WM :=
              add_le_add (hv_bound x hx) (hv_bound x₀ hx₀G.1)
          _ = 2 * Kv * Real.sqrt WM := by ring
      rw [sq]
      exact mul_le_mul h2K htri (norm_nonneg _) (by positivity)
    have hrhs_int : IntegrableOn
        (fun x ↦ (2 * Kv * Real.sqrt WM) * (‖v x - vBar‖ + ‖v x₀ - vBar‖)) B₀ volume :=
      (hv_sub_int.add (integrableOn_const (hs := measure_ball_lt_top.ne))).const_mul _
    calc ∫ x in B₀, ‖v x - v x₀‖ ^ 2
        ≤ ∫ x in B₀, (2 * Kv * Real.sqrt WM) * (‖v x - vBar‖ + ‖v x₀ - vBar‖) :=
          setIntegral_mono_on hv_sq_int hrhs_int isOpen_ball.measurableSet hpt
      _ = (2 * Kv * Real.sqrt WM) * ((∫ x in B₀, ‖v x - vBar‖) +
            volume.real B₀ * ‖v x₀ - vBar‖) := by
          rw [integral_const_mul, integral_add hv_sub_int
            (integrableOn_const (hs := measure_ball_lt_top.ne)), setIntegral_const, smul_eq_mul]
      _ ≤ (2 * Kv * Real.sqrt WM) * (C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ) *
            volume.real B₀ + volume.real B₀ *
              (2 * C₁ * Real.sqrt WM * (Real.sqrt δ + Real.sqrt θ))) := by
          gcongr
      _ = (6 * Kv * C₁) * (Real.sqrt WM ^ 2) * (Real.sqrt δ + Real.sqrt θ) * volume.real B₀ := by
          ring
      _ = (6 * Kv * C₁) * WM * (Real.sqrt δ + Real.sqrt θ) * volume.real B₀ := by
          rw [Real.sq_sqrt hWM_pos.le]
  have hgrad_sq_int : IntegrableOn (fun x ↦ ‖∇ hcl x - ξ₀‖ ^ 2) B₀ volume := by
    have hc : ContinuousOn (fun x ↦ ‖∇ hcl x - ξ₀‖ ^ 2) (closedBall y (r / 2)) :=
      (((hgrad_c1.continuousOn.mono hclB₀_sub_Ω).sub continuousOn_const).norm).pow 2
    exact (hc.integrableOn_compact (isCompact_closedBall y (r / 2))).mono_set ball_subset_closedBall
  have hpt_v : ∀ x ∈ B₀, cV ^ 2 * c₀ ^ θHi * w.μ (M ^ 2) * ‖∇ hcl x - ξ₀‖ ^ 2 ≤
      ‖v x - v x₀‖ ^ 2 := fun x hx ↦ by
    let mx : ℝ := max ‖∇ hcl x‖ ‖ξ₀‖
    have hmx_ge : c₀ * M ≤ mx := hξ₀_ge.trans (le_max_right _ _)
    have hmx_le : mx ≤ M := max_le (hMbound x (hB₀_sub_r hx)) hξ₀_le_M
    have hmx_pos : 0 < mx := lt_of_lt_of_le (mul_pos hc₀_pos hM) hmx_ge
    have hsq_le : mx ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith only [hmx_pos, hmx_le]) hmx_le
    have hrat := (w.μ_ratio_bounds (sq_pos_of_pos hmx_pos) hsq_le).2
    have hdiv_le : M ^ 2 / mx ^ 2 ≤ (1 / c₀) ^ 2 := by
      rw [one_div, inv_pow, div_le_iff₀ (sq_pos_of_pos hmx_pos), inv_mul_eq_div,
        le_div_iff₀ (sq_pos_of_pos hc₀_pos)]
      have h1 : (c₀ * M) ^ 2 ≤ mx ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc₀_pos.le hM.le) hmx_ge 2
      nlinarith only [h1]
    have hpow_le : (M ^ 2 / mx ^ 2) ^ (w.θHi / 2) ≤ c₀ ^ (-θHi) := by
      have h1 : (M ^ 2 / mx ^ 2) ^ (w.θHi / 2) ≤ ((1 / c₀) ^ 2) ^ (w.θHi / 2) :=
        Real.rpow_le_rpow (by positivity) hdiv_le (by linarith only [w.hθ_hi_nonneg])
      have h2 : ((1 / c₀) ^ 2) ^ (w.θHi / 2) = (1 / c₀) ^ w.θHi := by
        rw [← Real.rpow_natCast (1 / c₀) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have h1c : 1 ≤ 1 / c₀ := by
        rw [one_div]; exact (one_le_inv₀ hc₀_pos).mpr (by linarith only [hc₀_le])
      have h3 : (1 / c₀) ^ w.θHi ≤ (1 / c₀) ^ θHi :=
        Real.rpow_le_rpow_of_exponent_le h1c hwHi
      have h4 : (1 / c₀) ^ θHi = c₀ ^ (-θHi) := by
        rw [one_div, Real.inv_rpow hc₀_pos.le, Real.rpow_neg hc₀_pos.le]
      exact (h1.trans_eq h2).trans (h3.trans_eq h4)
    have hμ_ge : c₀ ^ θHi * w.μ (M ^ 2) ≤ w.μ (mx ^ 2) := by
      have h1 : w.μ (M ^ 2) ≤ c₀ ^ (-θHi) * w.μ (mx ^ 2) :=
        hrat.trans (mul_le_mul_of_nonneg_right hpow_le (w.μ_nonneg (sq_nonneg _)))
      rw [Real.rpow_neg hc₀_pos.le] at h1
      have hpos : 0 < c₀ ^ θHi := Real.rpow_pos_of_pos hc₀_pos θHi
      have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
    have hvsub := w.norm_vMap_sub_ge (∇ hcl x) ξ₀
    have hcV_le : cV ≤ (1 - w.θLo / 2) / (4 * (2 : ℝ) ^ (w.θHi / 2)) := by
      have hnum : 1 - θLo ≤ 1 - w.θLo / 2 := by linarith only [hwLo, w.hθ_lo_nonneg]
      have hden : 4 * (2 : ℝ) ^ (w.θHi / 2) ≤ 4 * (2 : ℝ) ^ (θHi / 2) :=
        mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_left_iff one_lt_two).mpr
          (by linarith only [hwHi])) (by norm_num)
      exact div_le_div₀ (by linarith only [hlam, hnum]) hnum (by positivity) hden
    have hvsub2 : cV * Real.sqrt (w.μ (mx ^ 2)) * ‖∇ hcl x - ξ₀‖ ≤ ‖v x - v x₀‖ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcV_le (Real.sqrt_nonneg _))
        (norm_nonneg _)).trans hvsub
    calc cV ^ 2 * c₀ ^ θHi * w.μ (M ^ 2) * ‖∇ hcl x - ξ₀‖ ^ 2
        ≤ cV ^ 2 * w.μ (mx ^ 2) * ‖∇ hcl x - ξ₀‖ ^ 2 := by
          rw [mul_assoc (cV ^ 2) (c₀ ^ θHi)]
          gcongr
      _ = (cV * Real.sqrt (w.μ (mx ^ 2)) * ‖∇ hcl x - ξ₀‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (w.μ_nonneg (sq_nonneg _))]
      _ ≤ ‖v x - v x₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hvsub2 2
  have hWM_le : WM ≤ (2 / (1 - θLo)) * w.μ (M ^ 2) * M ^ 2 := by
    have he := w.energy_le_μ_mul_sq M
    rw [Real.norm_of_nonneg hM.le] at he
    have h1 : 1 / (2 - w.θLo) ≤ 1 / (1 - θLo) :=
      one_div_le_one_div_of_le hlam (by linarith only [hwLo])
    have hnn : 0 ≤ w.μ (M ^ 2) * M ^ 2 := mul_nonneg (w.μ_nonneg (sq_nonneg _)) (sq_nonneg _)
    dsimp only [WM]
    have h2 : w.energy M ≤ (1 / (1 - θLo)) * (w.μ (M ^ 2) * M ^ 2) :=
      he.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hnn)
    calc 2 * w.energy M
        ≤ 2 * ((1 / (1 - θLo)) * (w.μ (M ^ 2) * M ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (2 / (1 - θLo)) * w.μ (M ^ 2) * M ^ 2 := by ring
  have hint_comb : cV ^ 2 * c₀ ^ θHi * w.μ (M ^ 2) * ∫ x in B₀, ‖∇ hcl x - ξ₀‖ ^ 2 ≤
      (6 * Kv * C₁) * ((2 / (1 - θLo)) * w.μ (M ^ 2) * M ^ 2) *
        (Real.sqrt δ + Real.sqrt θ) * volume.real B₀ := by
    have hmono := setIntegral_mono_on (hgrad_sq_int.const_mul _) hv_sq_int
      isOpen_ball.measurableSet hpt_v
    rw [integral_const_mul] at hmono
    refine hmono.trans (hv_L2.trans ?_)
    gcongr
  have hμM_pos : 0 < w.μ (M ^ 2) := w.μ_pos (sq_nonneg M)
  refine ⟨ξ₀, hξ₀_ge, hξ₀_le_M, ?_⟩
  have hden_pos : 0 < cV ^ 2 * c₀ ^ θHi * w.μ (M ^ 2) := by positivity
  have hfinal : cV ^ 2 * c₀ ^ θHi * w.μ (M ^ 2) * ∫ x in B₀, ‖∇ hcl x - ξ₀‖ ^ 2 ≤
      (cV ^ 2 * c₀ ^ θHi * w.μ (M ^ 2)) *
        (C * (Real.sqrt δ + Real.sqrt θ) * M ^ 2 * volume.real B₀) := by
    refine hint_comb.trans_eq ?_
    dsimp only [C]
    have hne : cV ^ 2 * c₀ ^ θHi ≠ 0 := by positivity
    field_simp [hne, hlam.ne']
  exact le_of_mul_le_mul_left hfinal hden_pos

end NotCaseAExcess

end TauCeti.PDE

end
