/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.NonsmoothOptimization.DualNormMoments
public import PaperLib.Optimization.NonsmoothOptimization.VectorBallSmoothing
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Centered One-Point Ball Smoothing and Goldstein's Theorem

Centered one-point spherical gradient estimator, local Lipschitz smoothing regularity, second-moment
bounds, and Goldstein's smoothed-gradient membership theorem on finite-dimensional real inner
product spaces.

## Main declarations (`namespace NonsmoothOptimization`)

* **Centered one-point spherical estimator**: `onePointEstimator`, `onePointEstimator_def`,
  `onePointEstimator_zero_radius`, `onePointEstimator_zero_dir`, `onePointEstimator_const`,
  `onePointEstimator_neg_dir`, `onePointEstimator_neg_fun`, `onePointEstimator_smul_fun`,
  `onePointEstimator_add_fun`, `continuous_onePointEstimator`, `integrable_onePointEstimator`,
  `integral_sphere_coe_eq_zero`, `integral_onePointEstimator_eq_twoPointEstimator`,
  `integral_onePointEstimator_eq_grad_ballSmoothedFun` (named distinctly from
  `VectorBallSmoothing.integral_onePointEstimator_eq_integral_twoPointEstimator` and
  `DualNormMoments.integral_onePointEstimator_eq_gradient_ballSmoothedFun` on the uncentered
  integrand to prevent cross-module name collisions).
* **Local smoothing regularity**: `ballSmoothedFun_eq_of_eqOn_closedBall`,
  `ballSmoothedFun_eventuallyEq_of_eqOn_closedBall`,
  `hasGradientAt_ballSmoothedFun_iff_of_eqOn_closedBall`,
  `hasGradientAt_ballSmoothedFun_of_lipschitzOnWith`, `gradient_ballSmoothedFun_of_lipschitzOnWith`,
  `contDiffAt_ballSmoothedFun_of_lipschitzOnWith`.
* **Pointwise & second-moment bounds**: `norm_onePointEstimator_le_of_lipschitzOnWith`,
  `memLp_two_onePointEstimator`, `integral_norm_onePointEstimator_sq_le`,
  `integral_norm_onePointEstimator_sub_grad_sq_eq`,
  `integral_norm_onePointEstimator_sub_grad_sq_le`.
* **Goldstein's theorem**: `clarkeGradSet_eq_clarkeGradSubdiff`,
  `isLocallyLipschitzWithAt_of_lipschitzOnWith_closedBall`, `norm_le_of_mem_clarkeGradSet`,
  `gradient_mem_clarkeGradSet_of_hasGradientAt`, `gradient_mem_clarkeGradSet_of_differentiableAt`,
  `clarkeGradSet_congr_of_eventuallyEq`, `gradient_ballSmoothedFun_mem_goldsteinSubdiff`,
  `gradient_ballSmoothedFun_mem_goldsteinSubdiff_of_lipschitzWith`.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Module ProbabilityTheory Set TauCeti
  TauCeti.Probability Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace NonsmoothOptimization

/-! ### 1. Centered One-Point Spherical Gradient Estimator and Unbiasedness -/

section OnePointBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Centered one-point spherical zeroth-order gradient estimator
`((Module.finrank ℝ E : ℝ) / δ * (g (x + δ • v) - g x)) • v`. -/
def onePointEstimator (g : E → ℝ) (δ : ℝ) (x v : E) : E :=
  ((Module.finrank ℝ E : ℝ) / δ * (g (x + δ • v) - g x)) • v

/-- Definitional unfolding of `onePointEstimator`. -/
theorem onePointEstimator_def (g : E → ℝ) (δ : ℝ) (x v : E) :
    onePointEstimator g δ x v =
      ((Module.finrank ℝ E : ℝ) / δ * (g (x + δ • v) - g x)) • v := rfl

@[simp] theorem onePointEstimator_zero_radius (g : E → ℝ) (x v : E) :
    onePointEstimator g 0 x v = 0 := by
  simp [onePointEstimator_def]

@[simp] theorem onePointEstimator_zero_dir (g : E → ℝ) (δ : ℝ) (x : E) :
    onePointEstimator g δ x 0 = 0 := by
  simp [onePointEstimator_def]

@[simp] theorem onePointEstimator_const (δ c : ℝ) (x v : E) :
    onePointEstimator (fun _ ↦ c) δ x v = 0 := by
  simp [onePointEstimator_def]

@[simp] theorem onePointEstimator_neg_dir (g : E → ℝ) (δ : ℝ) (x v : E) :
    onePointEstimator g δ x (-v) = onePointEstimator g (-δ) x v := by
  simp only [onePointEstimator_def, smul_neg, neg_smul, div_neg, neg_mul]

@[simp] theorem onePointEstimator_neg_fun (g : E → ℝ) (δ : ℝ) (x v : E) :
    onePointEstimator (-g) δ x v = -onePointEstimator g δ x v := by
  simp only [onePointEstimator_def, Pi.neg_apply]
  rw [← neg_smul]
  congr 1
  ring

/-- Positive or arbitrary scalar homogeneity of `onePointEstimator` in the objective function. -/
theorem onePointEstimator_smul_fun (c : ℝ) (g : E → ℝ) (δ : ℝ) (x v : E) :
    onePointEstimator (c • g) δ x v = c • onePointEstimator g δ x v := by
  simp only [onePointEstimator_def, Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  ring

/-- Additivity of `onePointEstimator` in the objective function. -/
theorem onePointEstimator_add_fun (g₁ g₂ : E → ℝ) (δ : ℝ) (x v : E) :
    onePointEstimator (g₁ + g₂) δ x v =
      onePointEstimator g₁ δ x v + onePointEstimator g₂ δ x v := by
  simp only [onePointEstimator_def, Pi.add_apply, ← add_smul]
  congr 1
  ring

end OnePointBasic

section OnePointMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Continuity of `v ↦ onePointEstimator g δ x (v : E)` on the unit sphere when `g` is continuous.
-/
theorem continuous_onePointEstimator {g : E → ℝ} (hg : Continuous g) (δ : ℝ) (x : E) :
    Continuous (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E)) := by
  simp only [onePointEstimator_def]
  exact (continuous_const.mul ((hg.comp (continuous_const.add
    (continuous_const.smul continuous_subtype_val))).sub continuous_const)).smul
    continuous_subtype_val

/-- Integrability of `v ↦ onePointEstimator g δ x (v : E)` against `uniformSphereMeasure E` for
continuous `g`. -/
theorem integrable_onePointEstimator {g : E → ℝ} (hg : Continuous g) (δ : ℝ) (x : E) :
    Integrable (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E))
      (uniformSphereMeasure E) := by
  obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
    (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn
    (continuous_onePointEstimator hg δ x).continuousOn
  exact Integrable.of_bound (continuous_onePointEstimator hg δ x).aestronglyMeasurable C
    (Eventually.of_forall fun v ↦ hC v trivial)

/-- Vanishing mean of the canonical unit-sphere embedding under `uniformSphereMeasure E`. -/
theorem integral_sphere_coe_eq_zero :
    ∫ v : Metric.sphere (0 : E) 1, (v : E) ∂uniformSphereMeasure E = 0 := by
  let negE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hmem : ∀ x ∈ Metric.sphere (0 : E) 1, negE x ∈ Metric.sphere (0 : E) 1 :=
    fun x hx ↦ by simpa using hx
  have hmap := integral_map (μ := uniformSphereMeasure E)
    (negE.continuous.measurable.subtype_map hmem).aemeasurable
    continuous_subtype_val.aestronglyMeasurable
  rw [negE.map_uniformSphereMeasure,
    show (fun u : Metric.sphere (0 : E) 1 ↦
      ((Subtype.map negE hmem u : Metric.sphere (0 : E) 1) : E)) =
      (fun u : Metric.sphere (0 : E) 1 ↦ -(u : E)) from funext fun _ ↦ rfl,
    integral_neg] at hmap
  have h2 : (2 : ℝ) • ∫ v : Metric.sphere (0 : E) 1, (v : E) ∂uniformSphereMeasure E = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 hmap
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- Equality of expectations of the centered one-point and symmetric two-point spherical gradient
estimators for any continuous `g : E → ℝ` and radius `δ : ℝ`. -/
theorem integral_onePointEstimator_eq_twoPointEstimator {g : E → ℝ} (hg : Continuous g)
    (δ : ℝ) (x : E) :
    ∫ v : Metric.sphere (0 : E) 1, onePointEstimator g δ x (v : E) ∂uniformSphereMeasure E =
      ∫ v : Metric.sphere (0 : E) 1, twoPointEstimator g δ x (v : E) ∂uniformSphereMeasure E := by
  let f₁ : Metric.sphere (0 : E) 1 → E := fun v ↦ g (x + δ • (v : E)) • (v : E)
  let f₂ : Metric.sphere (0 : E) 1 → E := fun v ↦ (v : E)
  have hf₁_cont : Continuous f₁ :=
    (hg.comp (continuous_const.add (continuous_const.smul continuous_subtype_val))).smul
      continuous_subtype_val
  have hf₁_smul_int : Integrable (fun v ↦ ((Module.finrank ℝ E : ℝ) / δ) • f₁ v)
      (uniformSphereMeasure E) := by
    have hcont : Continuous (fun v ↦ ((Module.finrank ℝ E : ℝ) / δ) • f₁ v) :=
      (continuous_const (Y := ℝ)).smul hf₁_cont
    obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
      (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (Eventually.of_forall fun v ↦ hC v trivial)
  have hf₂_smul_int : Integrable (fun v ↦ ((Module.finrank ℝ E : ℝ) / δ * g x) • f₂ v)
      (uniformSphereMeasure E) := by
    have hcont : Continuous (fun v ↦ ((Module.finrank ℝ E : ℝ) / δ * g x) • f₂ v) :=
      (continuous_const (Y := ℝ)).smul continuous_subtype_val
    obtain ⟨C, hC⟩ := (isCompact_iff_isCompact_univ.1
      (isCompact_sphere (0 : E) 1)).exists_bound_of_continuousOn hcont.continuousOn
    exact Integrable.of_bound hcont.aestronglyMeasurable C
      (Eventually.of_forall fun v ↦ hC v trivial)
  have hsplit : (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E)) =
      fun v ↦ ((Module.finrank ℝ E : ℝ) / δ) • f₁ v -
        ((Module.finrank ℝ E : ℝ) / δ * g x) • f₂ v := by
    ext v
    simp only [onePointEstimator_def, f₁, f₂, mul_sub, sub_smul, smul_smul]
  rw [hsplit, integral_sub hf₁_smul_int hf₂_smul_int,
    integral_smul, integral_smul, integral_sphere_coe_eq_zero, smul_zero, sub_zero]
  exact integral_onePointEstimator_eq_integral_twoPointEstimator hg δ x

/-- Unbiasedness of `onePointEstimator` for `gradient (ballSmoothedFun δ g) x` for any continuous
`g : E → ℝ` and positive radius `0 < δ`. -/
theorem integral_onePointEstimator_eq_grad_ballSmoothedFun {g : E → ℝ} (hg : Continuous g)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    ∫ v : Metric.sphere (0 : E) 1, onePointEstimator g δ x (v : E) ∂uniformSphereMeasure E =
      gradient (ballSmoothedFun δ g) x :=
  (integral_onePointEstimator_eq_twoPointEstimator hg δ x).trans
    (gradient_ballSmoothedFun_of_continuous hg hδ x).symm

end OnePointMeasure

/-! ### 2. Local Lipschitz Continuity on Closed Balls and Local Smoothing Regularity -/

section LocalSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise agreement of `ballSmoothedFun δ` when two functions agree on `Metric.closedBall x δ`
(`0 ≤ δ`). -/
theorem ballSmoothedFun_eq_of_eqOn_closedBall {g₁ g₂ : E → ℝ} {x : E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hagree : Set.EqOn g₁ g₂ (Metric.closedBall x δ)) :
    ballSmoothedFun δ g₁ x = ballSmoothedFun δ g₂ x := by
  rw [ballSmoothedFun_def, ballSmoothedFun_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1] with u hu
  have hmem : x + δ • u ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ]
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    nlinarith
  exact hagree hmem

/-- Neighborhood agreement of `ballSmoothedFun δ` around `x` when two functions agree on
`Metric.closedBall x (δ + r)` (`0 ≤ δ`, `0 < r`). -/
theorem ballSmoothedFun_eventuallyEq_of_eqOn_closedBall {g₁ g₂ : E → ℝ} {x : E} {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hagree : Set.EqOn g₁ g₂ (Metric.closedBall x (δ + r))) :
    ballSmoothedFun δ g₁ =ᶠ[𝓝 x] ballSmoothedFun δ g₂ := by
  filter_upwards [Metric.ball_mem_nhds x hr] with z hz
  refine ballSmoothedFun_eq_of_eqOn_closedBall hδ fun y hy ↦ hagree ?_
  rw [Metric.mem_closedBall] at hy ⊢
  exact (dist_triangle y z x).trans (add_le_add hy (Metric.mem_ball.1 hz).le)

/-- Equivalence of `HasGradientAt (ballSmoothedFun δ ·) G x` under agreement on
`Metric.closedBall x (δ + r)` (`0 ≤ δ`, `0 < r`). -/
theorem hasGradientAt_ballSmoothedFun_iff_of_eqOn_closedBall {g₁ g₂ : E → ℝ} {x G : E} {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hagree : Set.EqOn g₁ g₂ (Metric.closedBall x (δ + r))) :
    HasGradientAt (ballSmoothedFun δ g₁) G x ↔ HasGradientAt (ballSmoothedFun δ g₂) G x := by
  have hev := ballSmoothedFun_eventuallyEq_of_eqOn_closedBall hδ hr hagree
  simp only [hasGradientAt_iff_hasFDerivAt]
  exact ⟨fun h ↦ h.congr_of_eventuallyEq hev.symm, fun h ↦ h.congr_of_eventuallyEq hev⟩

/-- Differentiability and centered one-point unbiasedness of `ballSmoothedFun δ g` at `x` under
local Lipschitz continuity on `Metric.closedBall x (δ + r)` (`0 < δ`, `0 < r`). -/
theorem hasGradientAt_ballSmoothedFun_of_lipschitzOnWith {g : E → ℝ} {M : ℝ≥0} {x : E} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hg : LipschitzOnWith M g (Metric.closedBall x (δ + r))) :
    HasGradientAt (ballSmoothedFun δ g)
      (∫ v : Metric.sphere (0 : E) 1,
        onePointEstimator g δ x (v : E) ∂uniformSphereMeasure E) x := by
  obtain ⟨gExt, hgExt, hagree⟩ := hg.extend_real
  have hgradExt := hasGradientAt_ballSmoothedFun_of_continuous hgExt.continuous hδ x
  have hgradG := (hasGradientAt_ballSmoothedFun_iff_of_eqOn_closedBall hδ.le hr hagree).2 hgradExt
  have htwo_eq :
      (∫ v : Metric.sphere (0 : E) 1, twoPointEstimator gExt δ x (v : E) ∂uniformSphereMeasure E) =
        ∫ v : Metric.sphere (0 : E) 1, twoPointEstimator g δ x (v : E) ∂uniformSphereMeasure E := by
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hv1 : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
    have hp : x + δ • (v : E) ∈ Metric.closedBall x (δ + r) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le, hv1, mul_one]
      linarith
    have hm : x - δ • (v : E) ∈ Metric.closedBall x (δ + r) := by
      rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ.le, hv1, mul_one]
      linarith
    simp only [twoPointEstimator_def, hagree hp, hagree hm]
  have hcont_ball : ContinuousOn g (Metric.closedBall x (δ + r)) := hg.continuousOn
  have hone_eq :
      (∫ v : Metric.sphere (0 : E) 1, onePointEstimator g δ x (v : E) ∂uniformSphereMeasure E) =
        ∫ v : Metric.sphere (0 : E) 1, twoPointEstimator g δ x (v : E) ∂uniformSphereMeasure E := by
    have h1 : (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E)) =
        fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator gExt δ x (v : E) := by
      ext v
      have hv1 : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
      have hp : x + δ • (v : E) ∈ Metric.closedBall x (δ + r) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le, hv1, mul_one]
        linarith
      have hx : x ∈ Metric.closedBall x (δ + r) := Metric.mem_closedBall_self (by positivity)
      simp only [onePointEstimator_def, hagree hp, hagree hx]
    rw [h1, integral_onePointEstimator_eq_twoPointEstimator hgExt.continuous δ x, htwo_eq]
  rwa [hone_eq, ← htwo_eq]

/-- Gradient identity for `ballSmoothedFun δ g` under local Lipschitz continuity on
`Metric.closedBall x (δ + r)` (`0 < δ`, `0 < r`). -/
theorem gradient_ballSmoothedFun_of_lipschitzOnWith {g : E → ℝ} {M : ℝ≥0} {x : E} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hg : LipschitzOnWith M g (Metric.closedBall x (δ + r))) :
    gradient (ballSmoothedFun δ g) x =
      ∫ v : Metric.sphere (0 : E) 1, onePointEstimator g δ x (v : E) ∂uniformSphereMeasure E :=
  (hasGradientAt_ballSmoothedFun_of_lipschitzOnWith hδ hr hg).gradient

/-- Continuous differentiability (`ContDiffAt ℝ 1`) of `ballSmoothedFun δ g` at `x` under local
Lipschitz continuity on `Metric.closedBall x (δ + r)` (`0 < δ`, `0 < r`). -/
theorem contDiffAt_ballSmoothedFun_of_lipschitzOnWith {g : E → ℝ} {M : ℝ≥0} {x : E} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hg : LipschitzOnWith M g (Metric.closedBall x (δ + r))) :
    ContDiffAt ℝ 1 (ballSmoothedFun δ g) x := by
  obtain ⟨gExt, hgExt, hagree⟩ := hg.extend_real
  have hcd : ContDiffAt ℝ 1 (ballSmoothedFun δ gExt) x :=
    (contDiff_ballSmoothedFun_of_continuous hgExt.continuous hδ).contDiffAt
  exact hcd.congr_of_eventuallyEq
    (ballSmoothedFun_eventuallyEq_of_eqOn_closedBall hδ.le hr hagree)

end LocalSmoothing

/-! ### 3. Pointwise and Second-Moment Bounds for the One-Point Estimator -/

section SecondMomentBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise norm bound `‖onePointEstimator g δ x v‖ ≤ (Module.finrank ℝ E : ℝ) * M` on the unit
sphere under `LipschitzOnWith M g (Metric.closedBall x δ)` (`0 < δ`). -/
theorem norm_onePointEstimator_le_of_lipschitzOnWith {g : E → ℝ} {M : ℝ≥0} {x v : E} {δ : ℝ}
    (hδ : 0 < δ) (hg : LipschitzOnWith M g (Metric.closedBall x δ))
    (hv : v ∈ Metric.sphere (0 : E) 1) :
    ‖onePointEstimator g δ x v‖ ≤ (Module.finrank ℝ E : ℝ) * (M : ℝ) := by
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
  have hmem : x + δ • v ∈ Metric.closedBall x δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le, hv1, mul_one]
  have hx : x ∈ Metric.closedBall x δ := Metric.mem_closedBall_self hδ.le
  have hlip : |g (x + δ • v) - g x| ≤ (M : ℝ) * δ := by
    have h0 := hg.dist_le_mul (x + δ • v) hmem x hx
    rwa [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le, hv1, mul_one] at h0
  rw [onePointEstimator_def, norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (Module.finrank ℝ E : ℝ) / δ)]
  calc ((Module.finrank ℝ E : ℝ) / δ) * |g (x + δ • v) - g x|
      ≤ ((Module.finrank ℝ E : ℝ) / δ) * ((M : ℝ) * δ) := by gcongr
    _ = (Module.finrank ℝ E : ℝ) * (M : ℝ) := by field_simp [hδ.ne']

/-- Second-order integrability (`MemLp · 2`) of `onePointEstimator g δ x` on the unit sphere under
`LipschitzOnWith M g (Metric.closedBall x δ)` (`0 < δ`). -/
theorem memLp_two_onePointEstimator {g : E → ℝ} {M : ℝ≥0} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hg : LipschitzOnWith M g (Metric.closedBall x δ)) :
    MemLp (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E))
      2 (uniformSphereMeasure E) := by
  have hmeas : AEStronglyMeasurable
      (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E))
      (uniformSphereMeasure E) := by
    obtain ⟨gExt, hgExt, hagree⟩ := hg.extend_real
    have heq : (fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator g δ x (v : E)) =
        fun v : Metric.sphere (0 : E) 1 ↦ onePointEstimator gExt δ x (v : E) := by
      ext v
      have hv1 : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
      have hp : x + δ • (v : E) ∈ Metric.closedBall x δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hδ.le, hv1, mul_one]
      simp only [onePointEstimator_def, hagree hp, hagree (Metric.mem_closedBall_self hδ.le)]
    rw [heq]
    exact (continuous_onePointEstimator hgExt.continuous δ x).aestronglyMeasurable
  exact MemLp.of_bound hmeas ((Module.finrank ℝ E : ℝ) * (M : ℝ))
    (Eventually.of_forall fun v ↦ norm_onePointEstimator_le_of_lipschitzOnWith hδ hg v.2)

/-- Second-moment bound `𝔼[‖onePointEstimator g δ x v‖^2] ≤ (Module.finrank ℝ E : ℝ)^2 * M^2`
under `LipschitzOnWith M g (Metric.closedBall x δ)` (`0 < δ`). -/
theorem integral_norm_onePointEstimator_sq_le {g : E → ℝ} {M : ℝ≥0} {x : E} {δ : ℝ}
    (hδ : 0 < δ) (hg : LipschitzOnWith M g (Metric.closedBall x δ)) :
    ∫ v : Metric.sphere (0 : E) 1, ‖onePointEstimator g δ x (v : E)‖ ^ 2
        ∂uniformSphereMeasure E ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    simp only [hzero, integral_zero_measure]
    positivity
  · have hLp := memLp_two_onePointEstimator hδ hg
    have hint : Integrable
        (fun v : Metric.sphere (0 : E) 1 ↦ ‖onePointEstimator g δ x (v : E)‖ ^ 2)
        (uniformSphereMeasure E) := hLp.integrable_norm_pow (by norm_num)
    calc ∫ v : Metric.sphere (0 : E) 1, ‖onePointEstimator g δ x (v : E)‖ ^ 2
            ∂uniformSphereMeasure E
        ≤ ∫ _ : Metric.sphere (0 : E) 1,
            ((Module.finrank ℝ E : ℝ) ^ 2 * (M : ℝ) ^ 2) ∂uniformSphereMeasure E := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (integrable_const _) (Eventually.of_forall fun v ↦ ?_)
          have hbd := norm_onePointEstimator_le_of_lipschitzOnWith hδ hg v.2
          have hsq : ‖onePointEstimator g δ x (v : E)‖ ^ 2 ≤
              ((Module.finrank ℝ E : ℝ) * (M : ℝ)) ^ 2 := by
            nlinarith [norm_nonneg (onePointEstimator g δ x (v : E))]
          linarith [show ((Module.finrank ℝ E : ℝ) * (M : ℝ)) ^ 2 =
            (Module.finrank ℝ E : ℝ) ^ 2 * (M : ℝ) ^ 2 by ring]
      _ = (Module.finrank ℝ E : ℝ) ^ 2 * (M : ℝ) ^ 2 := by simp

/-- Exact variance identity for `onePointEstimator g δ x` around `gradient (ballSmoothedFun δ g) x`
under local Lipschitz continuity on `Metric.closedBall x (δ + r)` (`0 < δ`, `0 < r`). -/
theorem integral_norm_onePointEstimator_sub_grad_sq_eq {g : E → ℝ} {M : ℝ≥0} {x : E} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hg : LipschitzOnWith M g (Metric.closedBall x (δ + r))) :
    ∫ v : Metric.sphere (0 : E) 1,
        ‖onePointEstimator g δ x (v : E) - gradient (ballSmoothedFun δ g) x‖ ^ 2
          ∂uniformSphereMeasure E =
      (∫ v : Metric.sphere (0 : E) 1,
        ‖onePointEstimator g δ x (v : E)‖ ^ 2 ∂uniformSphereMeasure E) -
        ‖gradient (ballSmoothedFun δ g) x‖ ^ 2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hzero : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
    have hgrad : gradient (ballSmoothedFun δ g) x = 0 := Subsingleton.elim _ 0
    simp [hzero, hgrad]
  · have hg_ball : LipschitzOnWith M g (Metric.closedBall x δ) :=
      hg.mono (Metric.closedBall_subset_closedBall (by linarith))
    have hgrad : gradient (ballSmoothedFun δ g) x =
        ∫ v : Metric.sphere (0 : E) 1, onePointEstimator g δ x (v : E) ∂uniformSphereMeasure E :=
      gradient_ballSmoothedFun_of_lipschitzOnWith hδ hr hg
    rw [hgrad]
    exact integral_norm_sub_mean_sq_eq (memLp_two_onePointEstimator hδ hg_ball)

/-- Variance bound `𝔼[‖onePointEstimator g δ x v - ∇g_δ(x)‖^2] ≤ (Module.finrank ℝ E : ℝ)^2 * M^2`
under local Lipschitz continuity on `Metric.closedBall x (δ + r)` (`0 < δ`, `0 < r`). -/
theorem integral_norm_onePointEstimator_sub_grad_sq_le {g : E → ℝ} {M : ℝ≥0} {x : E} {δ r : ℝ}
    (hδ : 0 < δ) (hr : 0 < r) (hg : LipschitzOnWith M g (Metric.closedBall x (δ + r))) :
    ∫ v : Metric.sphere (0 : E) 1,
        ‖onePointEstimator g δ x (v : E) - gradient (ballSmoothedFun δ g) x‖ ^ 2
          ∂uniformSphereMeasure E ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
  rw [integral_norm_onePointEstimator_sub_grad_sq_eq hδ hr hg]
  have hle := integral_norm_onePointEstimator_sq_le hδ
    (hg.mono (Metric.closedBall_subset_closedBall (by linarith)))
  linarith [sq_nonneg ‖gradient (ballSmoothedFun δ g) x‖]

end SecondMomentBounds

/-! ### 4. Goldstein's Theorem for Randomized Ball Smoothing -/

section GoldsteinTheorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Identification of `NonsmoothOptimization.clarkeGradSet` with
`VariationalAnalysis.clarkeGradSubdiff`. -/
theorem clarkeGradSet_eq_clarkeGradSubdiff (f : E → ℝ) (x : E) :
    clarkeGradSet f x = VariationalAnalysis.clarkeGradSubdiff f x := by
  ext v
  rw [mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeGradSubdiff_iff]
  rw [show InnerProductSpace.toDual ℝ E v = innerSL ℝ v by ext w; rfl]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Pointwise local `M`-Lipschitzness at every point `y ∈ Metric.closedBall x δ` when `f` is
`M`-Lipschitz on `Metric.closedBall x (δ + r)` (`0 < r`). -/
theorem isLocallyLipschitzWithAt_of_lipschitzOnWith_closedBall {f : E → ℝ} {M : ℝ≥0} {x y : E}
    {δ r : ℝ} (hr : 0 < r) (hy : y ∈ Metric.closedBall x δ)
    (hf : LipschitzOnWith M f (Metric.closedBall x (δ + r))) :
    VariationalAnalysis.IsLocallyLipschitzWithAt (M : ℝ) f y := by
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith]
  refine ⟨Metric.ball x (δ + r), Metric.isOpen_ball.mem_nhds ?_,
    hf.mono Metric.ball_subset_closedBall⟩
  rw [Metric.mem_ball]
  linarith [Metric.mem_closedBall.1 hy]

/-- Norm bound `‖w‖ ≤ K` for elements of `clarkeGradSet f y` under local `K`-Lipschitzness. -/
theorem norm_le_of_mem_clarkeGradSet {K : ℝ} {f : E → ℝ} {y w : E}
    (hf : VariationalAnalysis.IsLocallyLipschitzWithAt K f y) (hw : w ∈ clarkeGradSet f y) :
    ‖w‖ ≤ K := by
  rw [clarkeGradSet_eq_clarkeGradSubdiff] at hw
  exact hf.norm_le_of_mem_clarkeGradSubdiff hw

/-- If `HasGradientAt f w y`, then `w ∈ clarkeGradSet f y`. -/
theorem gradient_mem_clarkeGradSet_of_hasGradientAt {f : E → ℝ} {w y : E}
    (hf : HasGradientAt f w y) : w ∈ clarkeGradSet f y := by
  rw [mem_clarkeGradSet_iff]
  refine VariationalAnalysis.frechetSubdiff_coe_subset_clarkeSubdiff f y ?_
  rw [VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  intro ε hε
  filter_upwards [hf.hasFDerivAt.isLittleO.bound hε] with z hz
  rw [InnerProductSpace.toDual_apply_apply, Real.norm_eq_abs, abs_le] at hz
  rw [InnerProductSpace.toDual_apply_apply]
  linarith [hz.1]

/-- At any point of Fréchet differentiability `y`, `gradient f y ∈ clarkeGradSet f y`. -/
theorem gradient_mem_clarkeGradSet_of_differentiableAt {f : E → ℝ} {y : E}
    (hf : DifferentiableAt ℝ f y) : gradient f y ∈ clarkeGradSet f y :=
  gradient_mem_clarkeGradSet_of_hasGradientAt hf.hasGradientAt

/-- Neighborhood congruence for `clarkeGradSet`. -/
theorem clarkeGradSet_congr_of_eventuallyEq {f₁ f₂ : E → ℝ} {y : E} (h : f₁ =ᶠ[𝓝 y] f₂) :
    clarkeGradSet f₁ y = clarkeGradSet f₂ y := by
  have hdir : ∀ v : E,
      VariationalAnalysis.clarkeDirDeriv f₁ y v = VariationalAnalysis.clarkeDirDeriv f₂ y v := by
    intro v
    rw [VariationalAnalysis.clarkeDirDeriv_def, VariationalAnalysis.clarkeDirDeriv_def]
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 h
    refine Filter.limsup_congr ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds y (half_pos hη))
      (Ioo_mem_nhdsGT (div_pos hη (by positivity : 0 < 2 * (‖v‖ + 1))))] with p ⟨hp1, hp20, hp21⟩
    have h1 : p.1 ∈ Metric.ball y η := Metric.ball_subset_ball (half_le_self hη.le) hp1
    have h2 : p.1 + p.2 • v ∈ Metric.ball y η := by
      rw [Metric.mem_ball, dist_eq_norm, show p.1 + p.2 • v - y = p.2 • v + (p.1 - y) by abel]
      have hp1' : ‖p.1 - y‖ < η / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp1
      have hp2' : ‖p.2 • v‖ < η / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hp20.le]
        calc p.2 * ‖v‖ ≤ p.2 * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hp20.le
          _ < (η / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hp21 (by positivity)
          _ = η / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt ((add_lt_add hp2' hp1').trans_eq (add_halves η))
    rw [hball h1, hball h2]
  ext w
  simp only [mem_clarkeGradSet_iff, VariationalAnalysis.mem_clarkeSubdiff_iff, hdir]

/-- **Goldstein's theorem for randomized ball smoothing**: if `g` is `M`-Lipschitz on
`Metric.closedBall x (δ + r)` (`0 < δ`, `0 < r`), then `gradient (ballSmoothedFun δ g) x` belongs
to the Goldstein `δ`-subdifferential `goldsteinSubdiff g δ x`. -/
theorem gradient_ballSmoothedFun_mem_goldsteinSubdiff [MeasurableSpace E] [BorelSpace E]
    {g : E → ℝ} {M : ℝ≥0} {x : E} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hg : LipschitzOnWith M g (Metric.closedBall x (δ + r))) :
    gradient (ballSmoothedFun δ g) x ∈ goldsteinSubdiff g δ x := by
  obtain ⟨gExt, hgExt, hagree⟩ := hg.extend_real
  have hgrad_eq : gradient (ballSmoothedFun δ g) x = gradient (ballSmoothedFun δ gExt) x := by
    have h1 := hasGradientAt_ballSmoothedFun_of_continuous hgExt.continuous hδ x
    exact ((hasGradientAt_ballSmoothedFun_iff_of_eqOn_closedBall hδ.le hr hagree).2
      h1).gradient.trans h1.gradient.symm
  have hfderiv_int : fderiv ℝ (ballSmoothedFun δ gExt) x =
      ∫ u : E, fderiv ℝ gExt (x + δ • u) ∂uniformBallMeasure (0 : E) 1 := by
    rw [show ballSmoothedFun δ gExt = vecBallSmooth δ gExt from
      funext fun z ↦ (vecBallSmooth_eq_ballSmoothedFun δ gExt z).symm]
    exact fderiv_vecBallSmooth_eq_integral_fderiv hgExt hδ x
  let toDualSymm : (E →L[ℝ] ℝ) →L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap
  have hgrad_int : gradient (ballSmoothedFun δ gExt) x =
      ∫ u : E, gradient gExt (x + δ • u) ∂uniformBallMeasure (0 : E) 1 := by
    have hcomm := toDualSymm.integral_comp_comm (integrable_fderiv_comp_ball_shift hgExt δ x)
    have hlhs : toDualSymm (fderiv ℝ (ballSmoothedFun δ gExt) x) =
        gradient (ballSmoothedFun δ gExt) x := rfl
    have hrhs : (fun u : E ↦ toDualSymm (fderiv ℝ gExt (x + δ • u))) =
        fun u ↦ gradient gExt (x + δ • u) := rfl
    rw [← hlhs, hfderiv_int, ← hcomm, hrhs]
  have hint_grad : Integrable (fun u : E ↦ gradient gExt (x + δ • u))
      (uniformBallMeasure (0 : E) 1) :=
    toDualSymm.integrable_comp (integrable_fderiv_comp_ball_shift hgExt δ x)
  have hae_mem : ∀ᵐ u ∂uniformBallMeasure (0 : E) 1,
      gradient gExt (x + δ • u) ∈ goldsteinSubdiff g δ x := by
    filter_upwards [ae_mem_closedBall_uniformBallMeasure (0 : E) 1,
      ae_differentiableAt_ball_shift hgExt hδ x] with u hu hdiff
    set y : E := x + δ • u
    have hu1 : ‖u‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
    have hy_ball : y ∈ Metric.closedBall x δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hδ.le]
      nlinarith
    have hy_open : y ∈ Metric.ball x (δ + r) := by
      rw [Metric.mem_ball]
      linarith [Metric.mem_closedBall.1 hy_ball]
    have hev_y : g =ᶠ[𝓝 y] gExt := by
      filter_upwards [Metric.ball_mem_nhds y (show 0 < δ + r - dist y x by
        linarith [Metric.mem_ball.1 hy_open])] with z hz
      refine hagree (Metric.mem_closedBall.2 ?_)
      linarith [dist_triangle z y x, Metric.mem_ball.1 hz]
    have hmem_ext : gradient gExt y ∈ clarkeGradSet gExt y :=
      gradient_mem_clarkeGradSet_of_differentiableAt hdiff
    have hmem_g : gradient gExt y ∈ clarkeGradSet g y := by
      rwa [clarkeGradSet_congr_of_eventuallyEq hev_y]
    exact clarkeGradBall_subset_goldsteinSubdiff g δ x
      (mem_clarkeGradBall_iff.2 ⟨y, hy_ball, hmem_g⟩)
  have : IsProbabilityMeasure (uniformBallMeasure (0 : E) 1) :=
    isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hconv : Convex ℝ (goldsteinSubdiff g δ x) := by
    rw [goldsteinSubdiff_def]
    exact (convex_convexHull ℝ _).closure
  have hclosed : IsClosed (goldsteinSubdiff g δ x) := by
    rw [goldsteinSubdiff_def]
    exact isClosed_closure
  rw [hgrad_eq, hgrad_int]
  exact hconv.integral_mem hclosed hae_mem hint_grad

/-- Global `LipschitzWith M g` specialization of `gradient_ballSmoothedFun_mem_goldsteinSubdiff`. -/
theorem gradient_ballSmoothedFun_mem_goldsteinSubdiff_of_lipschitzWith
    [MeasurableSpace E] [BorelSpace E] {g : E → ℝ} {M : ℝ≥0} (hg : LipschitzWith M g)
    {δ : ℝ} (hδ : 0 < δ) (x : E) :
    gradient (ballSmoothedFun δ g) x ∈ goldsteinSubdiff g δ x :=
  gradient_ballSmoothedFun_mem_goldsteinSubdiff hδ zero_lt_one hg.lipschitzOnWith

end GoldsteinTheorem

end NonsmoothOptimization
