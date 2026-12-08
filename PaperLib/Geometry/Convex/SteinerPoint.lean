module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.MixedVolume.SupportCalculus
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Tomography.Diameter
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# The Steiner Point and Inscribed-Radius Regularity of Convex Bodies

This module develops the analytical and metric theory of the Steiner point and anchor-relative
inscribed ball radii for nonempty compact convex bodies (`ConvexBody E`) in real inner product
spaces, building on `PaperLib.Geometry.Convex.SupportFunction` and
`PaperLib.Geometry.Convex.Blaschke`:

- **Support-function gradient and almost-everywhere membership**: for `C : ConvexBody E` in a
  complete real inner product space `E`, the Riesz gradient `ConvexBody.supportGrad` of
  `ConvexBody.innerSupportFun` is bounded in norm by `sSup ((‖·‖) '' (C : Set E))`
  (`ConvexBody.norm_supportGrad_le`) and lies in `C` at every Fréchet differentiability point
  (`ConvexBody.supportGrad_mem_of_differentiableAt`). In finite dimensions, Rademacher's theorem
  yields almost-everywhere differentiability (`ConvexBody.ae_differentiableAt_innerSupportFun`),
  almost-everywhere membership (`ConvexBody.ae_supportGrad_mem`), Borel measurability
  (`ConvexBody.measurable_supportGrad`), and Bochner integrability on `Metric.ball 0 1` and
  `Metric.closedBall 0 1` (`ConvexBody.integrableOn_supportGrad_ball`,
  `ConvexBody.integrableOn_supportGrad_closedBall`).
- **The Steiner point and equivariance**: the Bochner average `ConvexBody.steinerPoint` over
  `Metric.ball 0 1` agrees with the average over `Metric.closedBall 0 1`
  (`ConvexBody.steinerPoint_eq_average_closedBall`), belongs to `C` (`ConvexBody.steinerPoint_mem`),
  evaluates to `u₀` on `{u₀}` (`ConvexBody.steinerPoint_singleton`), is additive under Minkowski
  addition (`ConvexBody.steinerPoint_add`), is equivariant under translations and nonnegative
  dilations (`ConvexBody.steinerPoint_singleton_add`, `ConvexBody.steinerPoint_smul_of_nonneg`),
  vanishes on origin-symmetric bodies (`ConvexBody.steinerPoint_eq_zero_of_symm`), and recovers the
  center of any closed ball (`ConvexBody.steinerPoint_closedBall`).
- **Dimensional Hausdorff Lipschitz regularity and selection**: orthogonal chord slicing, Fubini's
  theorem, the 1D Fundamental Theorem of Calculus for Lipschitz functions, and a double-cone volume
  bound yield `‖C₁.steinerPoint - C₂.steinerPoint‖ ≤ (Module.finrank ℝ E : ℝ) * dist C₁ C₂`
  (`ConvexBody.norm_steinerPoint_sub_le`, `ConvexBody.norm_steinerPoint_sub_le_euclidean`), giving
  Lipschitz selections (`ConvexBody.lipschitzWith_steinerPoint`,
  `ConvexBody.lipschitzWith_steinerPoint_comp`) and 1D midpoint and sharpness benchmarks on
  `EuclideanSpace ℝ (Fin 1)` (`ConvexBody.unitIntervalEuclideanFinOne`,
  `ConvexBody.steinerPoint_unitIntervalEuclideanFinOne`,
  `ConvexBody.norm_steinerPoint_unitIntervalEuclideanFinOne_sub_singleton_zero`,
  `ConvexBody.norm_steinerPoint_unitIntervalEuclideanFinOne_sub_neg`).
- **Anchor-relative inscribed radius**: `ConvexBody.inscribedRadiusAt C p` characterizes
  `Metric.closedBall p ρ ⊆ C ↔ ρ ≤ C.inscribedRadiusAt p` for `0 ≤ ρ` when `E` is nontrivial
  (`ConvexBody.closedBall_subset_iff_le_inscribedRadiusAt`), is nonnegative on `C`
  (`ConvexBody.inscribedRadiusAt_nonneg_of_mem`), equals `min_i (b_i - ⟪a_i, p⟫)` on unit-normal
  polyhedra (`ConvexBody.inscribedRadiusAt_eq_inf'_of_polyhedron`), and satisfies
  `|C₁.inscribedRadiusAt p₁ - C₂.inscribedRadiusAt p₂| ≤ dist C₁ C₂ + ‖p₁ - p₂‖`
  (`ConvexBody.abs_inscribedRadiusAt_sub_le`).

## Main declarations

- `ConvexBody.supportGrad`, `ConvexBody.norm_supportGrad_le`,
  `ConvexBody.supportGrad_mem_of_differentiableAt`,
  `ConvexBody.ae_differentiableAt_innerSupportFun`, `ConvexBody.ae_supportGrad_mem`,
  `ConvexBody.integrableOn_supportGrad_of_isBounded`,
  `ConvexBody.integrableOn_supportGrad_ball`, `ConvexBody.integrableOn_supportGrad_closedBall`.
- `ConvexBody.steinerPoint`, `ConvexBody.steinerPoint_eq_inv_volume_smul_integral`,
  `ConvexBody.steinerPoint_eq_average_closedBall`, `ConvexBody.steinerPoint_mem`,
  `ConvexBody.steinerPoint_singleton`, `ConvexBody.steinerPoint_add`,
  `ConvexBody.steinerPoint_singleton_add`, `ConvexBody.steinerPoint_smul_of_nonneg`,
  `ConvexBody.steinerPoint_eq_zero_of_symm`, `ConvexBody.steinerPoint_closedBall`.
- `ConvexBody.double_cone_volume_le`, `ConvexBody.norm_steinerPoint_sub_le`,
  `ConvexBody.norm_steinerPoint_sub_le_euclidean`, `ConvexBody.lipschitzWith_steinerPoint`,
  `ConvexBody.lipschitzWith_steinerPoint_comp`,
  `ConvexBody.unitIntervalEuclideanFinOne`, `ConvexBody.negUnitIntervalEuclideanFinOne`,
  `ConvexBody.steinerPoint_unitIntervalEuclideanFinOne`,
  `ConvexBody.norm_steinerPoint_unitIntervalEuclideanFinOne_sub_singleton_zero`,
  `ConvexBody.norm_steinerPoint_unitIntervalEuclideanFinOne_sub_neg`.
- `ConvexBody.inscribedRadiusAt`, `ConvexBody.closedBall_subset_iff_le_inscribedRadiusAt`,
  `ConvexBody.inscribedRadiusAt_nonneg_of_mem`,
  `ConvexBody.inscribedRadiusAt_eq_inf'_of_polyhedron`, `ConvexBody.abs_inscribedRadiusAt_sub_le`,
  `ConvexBody.abs_inscribedRadiusAt_steinerPoint_sub_le`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Pointwise RealInnerProductSpace Topology

namespace ConvexBody

/-! ### Inner support function regularity and Hausdorff bounds -/

section InnerSupportRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of the inner support function $\sigma_C \colon E \to \mathbb{R}$ on $E$. -/
theorem convexOn_innerSupportFun (C : ConvexBody E) : ConvexOn ℝ univ C.innerSupportFun :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (C.innerSupportFun_add_le (a • x) (b • y)).trans_eq
      (by rw [C.innerSupportFun_smul_of_nonneg x ha, C.innerSupportFun_smul_of_nonneg y hb,
        smul_eq_mul, smul_eq_mul])⟩

/-- Norm Lipschitz bound for the inner support function:
$|\sigma_C(x) - \sigma_C(y)| \le (\sup_{u \in C} \|u\|) \, \|x - y\|$. -/
theorem abs_innerSupportFun_sub_le (C : ConvexBody E) (x y : E) :
    |C.innerSupportFun x - C.innerSupportFun y| ≤
      sSup ((‖·‖) '' (C : Set E)) * ‖x - y‖ := by
  have hbdd : BddAbove ((‖·‖) '' (C : Set E)) := (C.isCompact.image continuous_norm).bddAbove
  have hdir : ∀ v w : E,
      C.innerSupportFun v - C.innerSupportFun w ≤ sSup ((‖·‖) '' (C : Set E)) * ‖v - w‖ := by
    intro v w
    rw [sub_le_iff_le_add']
    refine C.innerSupportFun_le_iff.mpr fun u hu ↦ ?_
    have hexp : ⟪u, v⟫ = ⟪u, w⟫ + ⟪u, v - w⟫ := by rw [← inner_add_right, add_sub_cancel]
    rw [hexp]
    exact add_le_add (C.inner_le_innerSupportFun w hu)
      ((real_inner_le_norm u (v - w)).trans
        (mul_le_mul_of_nonneg_right (le_csSup hbdd ⟨u, hu, rfl⟩) (norm_nonneg _)))
  rw [abs_sub_le_iff]
  exact ⟨hdir x y, by simpa [norm_sub_rev] using hdir y x⟩

/-- `ConvexBody.innerSupportFun` is globally Lipschitz with constant $\sup_{u \in C} \|u\|$. -/
theorem lipschitzWith_innerSupportFun (C : ConvexBody E) :
    LipschitzWith ⟨sSup ((‖·‖) '' (C : Set E)), C.sSup_norm_image_nonneg⟩ C.innerSupportFun :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    exact C.abs_innerSupportFun_sub_le x y

/-- Homogeneous Hausdorff comparison for inner support functions:
$|\sigma_{C_1}(y) - \sigma_{C_2}(y)| \le d_{\mathrm{H}}(C_1, C_2) \, \|y\|$. -/
theorem abs_innerSupportFun_sub_le_dist_mul_norm (C₁ C₂ : ConvexBody E) (y : E) :
    |C₁.innerSupportFun y - C₂.innerSupportFun y| ≤ dist C₁ C₂ * ‖y‖ := by
  have hdir : ∀ A B : ConvexBody E,
      A.innerSupportFun y - B.innerSupportFun y ≤ dist A B * ‖y‖ := by
    intro A B
    rw [sub_le_iff_le_add']
    refine A.innerSupportFun_le_iff.mpr fun u hu ↦ ?_
    obtain ⟨w, hw, hdist⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty u
    have huw : ‖u - w‖ ≤ dist A B := by
      rw [← dist_eq_norm, ← hdist, ← hausdorffDist_coe]
      exact Metric.infDist_le_hausdorffDist_of_mem hu hausdorffEDist_ne_top
    have hexp : ⟪u, y⟫ = ⟪w, y⟫ + ⟪u - w, y⟫ := by rw [← inner_add_left, add_sub_cancel]
    rw [hexp]
    exact add_le_add (B.inner_le_innerSupportFun y hw)
      ((real_inner_le_norm (u - w) y).trans (mul_le_mul_of_nonneg_right huw (norm_nonneg y)))
  rw [abs_sub_le_iff]
  exact ⟨hdir C₁ C₂, by simpa [dist_comm] using hdir C₂ C₁⟩

/-- On the closed unit ball $\|y\| \le 1$,
$|\sigma_{C_1}(y) - \sigma_{C_2}(y)| \le d_{\mathrm{H}}(C_1, C_2)$. -/
theorem abs_innerSupportFun_sub_le_dist (C₁ C₂ : ConvexBody E) {y : E} (hy : ‖y‖ ≤ 1) :
    |C₁.innerSupportFun y - C₂.innerSupportFun y| ≤ dist C₁ C₂ :=
  (abs_innerSupportFun_sub_le_dist_mul_norm C₁ C₂ y).trans
    (mul_le_of_le_one_right dist_nonneg hy)

/-- Nonnegative dilation homogeneity of the inner support function:
$\sigma_{c C}(y) = c \, \sigma_C(y)$ for $c \ge 0$. -/
theorem innerSupportFun_smul_eq_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (C : ConvexBody E) (y : E) :
    (c • C).innerSupportFun y = c * C.innerSupportFun y := by
  have himg : ((fun x : E ↦ ⟪x, y⟫) '' ((c • C : ConvexBody E) : Set E)) =
      (fun x : E ↦ ⟪x, c • y⟫) '' (C : Set E) := by
    ext r
    simp only [coe_smul, mem_image, mem_smul_set]
    exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦
        ⟨x, hx, by rw [inner_smul_right]; simpa [inner_smul_left] using h⟩,
      fun ⟨x, hx, h⟩ ↦
        ⟨c • x, ⟨x, hx, rfl⟩, by rw [inner_smul_left]; simpa [inner_smul_right] using h⟩⟩
  rw [innerSupportFun_def, himg, ← innerSupportFun_def, C.innerSupportFun_smul_of_nonneg y hc]

end InnerSupportRegularity

/-! ### Support-function gradient -/

section SupportGradComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The support-function gradient $\nabla \sigma_C(y) \in E$ of a convex body $C$ in a complete
real inner product space $E$, defined via Fréchet–Riesz duality as `gradient C.innerSupportFun y`
(taking value `0` where `C.innerSupportFun` is not Fréchet differentiable). -/
noncomputable def supportGrad (C : ConvexBody E) (y : E) : E :=
  gradient C.innerSupportFun y

/-- Definitional unfolding of `ConvexBody.supportGrad`. -/
theorem supportGrad_def (C : ConvexBody E) (y : E) :
    C.supportGrad y = gradient C.innerSupportFun y := (rfl)

/-- Explicit Fréchet–Riesz dual characterization of `ConvexBody.supportGrad`. -/
theorem supportGrad_eq_toDual_symm_fderiv (C : ConvexBody E) (y : E) :
    C.supportGrad y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ C.innerSupportFun y) := (rfl)

/-- Global norm bound for the support-function gradient:
$\|\nabla \sigma_C(y)\| \le \sup_{u \in C} \|u\|$ for every $y \in E$. -/
theorem norm_supportGrad_le (C : ConvexBody E) (y : E) :
    ‖C.supportGrad y‖ ≤ sSup ((‖·‖) '' (C : Set E)) := by
  rw [supportGrad_eq_toDual_symm_fderiv, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ C.lipschitzWith_innerSupportFun

/-- At every point $y \in E$ where $\sigma_C$ is Fréchet differentiable, the gradient
$\nabla \sigma_C(y)$ belongs to the convex body $C$. -/
theorem supportGrad_mem_of_differentiableAt {C : ConvexBody E} {y : E}
    (hd : DifferentiableAt ℝ C.innerSupportFun y) :
    C.supportGrad y ∈ (C : Set E) := by
  have hle_dir : ∀ d : E, ⟪C.supportGrad y, d⟫ ≤ C.innerSupportFun d := by
    intro d
    have hlin : HasDerivAt (fun t : ℝ ↦ y + t • d) d 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const d |>.const_add y
    have hd0 : HasFDerivAt C.innerSupportFun (fderiv ℝ C.innerSupportFun y) (y + (0 : ℝ) • d) := by
      simpa using hd.hasFDerivAt
    have hhas : HasDerivAt (fun t : ℝ ↦ C.innerSupportFun (y + t • d))
        (fderiv ℝ C.innerSupportFun y d) 0 := hd0.comp_hasDerivAt 0 hlin
    have hsub_nhds : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ ht ↦ ne_of_gt ht
    have hlim0 : Tendsto (slope (fun t : ℝ ↦ C.innerSupportFun (y + t • d)) 0)
        (𝓝[>] 0) (𝓝 (fderiv ℝ C.innerSupportFun y d)) :=
      (hasDerivAt_iff_tendsto_slope.mp hhas).mono_left (nhdsWithin_mono 0 hsub_nhds)
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (C.innerSupportFun (y + t • d) - C.innerSupportFun y))
        (𝓝[>] 0) (𝓝 (fderiv ℝ C.innerSupportFun y d)) :=
      hlim0.congr fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        t⁻¹ * (C.innerSupportFun (y + t • d) - C.innerSupportFun y) ≤ C.innerSupportFun d := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hsub := C.innerSupportFun_add_le y (t • d)
      rw [C.innerSupportFun_smul_of_nonneg d ht.le] at hsub
      rw [inv_mul_le_iff₀ ht]; linarith
    have hfderiv_le : fderiv ℝ C.innerSupportFun y d ≤ C.innerSupportFun d :=
      le_of_tendsto hlim hbound
    rwa [← toDual_gradient (𝕜 := ℝ) (f := C.innerSupportFun) (x := y),
      InnerProductSpace.toDual_apply_apply] at hfderiv_le
  have hsub : singleton (C.supportGrad y) ≤ C := by
    rw [le_iff_forall_supportFun_le]
    intro f
    let d : E := (InnerProductSpace.toDual ℝ E).symm f
    have hf : f = InnerProductSpace.toDual ℝ E d :=
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply f).symm
    rw [hf, ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual,
      innerSupportFun_singleton]
    exact hle_dir d
  exact hsub (mem_singleton.mpr rfl)

/-- The support-function gradient of a singleton convex body `{u₀}` is identically `u₀`. -/
@[simp, grind =]
theorem supportGrad_singleton (u₀ y : E) :
    (singleton u₀).supportGrad y = u₀ := by
  have hfun : (singleton u₀).innerSupportFun = InnerProductSpace.toDual ℝ E u₀ := by
    ext x; simp [InnerProductSpace.toDual_apply_apply]
  rw [supportGrad_eq_toDual_symm_fderiv, hfun, ContinuousLinearMap.fderiv,
    LinearIsometryEquiv.symm_apply_apply]

end SupportGradComplete

section SupportGradFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- By Rademacher's theorem, the inner support function $\sigma_C$ of a convex body $C$ in a
finite-dimensional real inner product space is Fréchet differentiable at Lebesgue-almost every
point. -/
theorem ae_differentiableAt_innerSupportFun (C : ConvexBody E) :
    ∀ᵐ y ∂MeasureTheory.volume, DifferentiableAt ℝ C.innerSupportFun y :=
  C.lipschitzWith_innerSupportFun.ae_differentiableAt

/-- In a finite-dimensional real inner product space, $\nabla \sigma_C(y) \in C$ for
Lebesgue-almost every $y \in E$. -/
theorem ae_supportGrad_mem (C : ConvexBody E) :
    ∀ᵐ y ∂MeasureTheory.volume, C.supportGrad y ∈ (C : Set E) :=
  C.ae_differentiableAt_innerSupportFun.mono fun _ hy ↦ C.supportGrad_mem_of_differentiableAt hy

/-- Borel measurability of the support-function gradient `ConvexBody.supportGrad`. -/
@[fun_prop]
theorem measurable_supportGrad (C : ConvexBody E) :
    Measurable C.supportGrad :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
    (measurable_fderiv ℝ C.innerSupportFun)

/-- Bochner integrability of `ConvexBody.supportGrad` on every bounded subset $s \subseteq E$. -/
theorem integrableOn_supportGrad_of_isBounded (C : ConvexBody E) {s : Set E}
    (hs : Bornology.IsBounded s) :
    IntegrableOn C.supportGrad s MeasureTheory.volume := by
  have hfin : MeasureTheory.volume s < ⊤ := hs.measure_lt_top
  have : IsFiniteMeasure (MeasureTheory.volume.restrict s) := ⟨by simp [hfin]⟩
  exact Integrable.of_bound C.measurable_supportGrad.aestronglyMeasurable
    (sSup ((‖·‖) '' (C : Set E))) (Eventually.of_forall fun y ↦ C.norm_supportGrad_le y)

/-- Bochner integrability of `ConvexBody.supportGrad` on the open unit ball `Metric.ball 0 1`. -/
theorem integrableOn_supportGrad_ball (C : ConvexBody E) :
    IntegrableOn C.supportGrad (Metric.ball (0 : E) 1) MeasureTheory.volume :=
  C.integrableOn_supportGrad_of_isBounded isBounded_ball

/-- Bochner integrability of `ConvexBody.supportGrad` on the closed unit ball
`Metric.closedBall 0 1`. -/
theorem integrableOn_supportGrad_closedBall (C : ConvexBody E) :
    IntegrableOn C.supportGrad (Metric.closedBall (0 : E) 1) MeasureTheory.volume :=
  C.integrableOn_supportGrad_of_isBounded isBounded_closedBall

/-! ### The Steiner point and equivariance properties -/

/-- The Steiner point $\mathrm{St}(C) = \mu(B(0, 1))^{-1} \int_{B(0, 1)} \nabla \sigma_C(y)\,d\mu$
of a convex body $C$ in a finite-dimensional real inner product space $E$. -/
noncomputable def steinerPoint (C : ConvexBody E) : E :=
  ⨍ y in Metric.ball (0 : E) 1, C.supportGrad y ∂MeasureTheory.volume

/-- Definitional unfolding of `ConvexBody.steinerPoint`. -/
theorem steinerPoint_def (C : ConvexBody E) :
    C.steinerPoint = ⨍ y in Metric.ball (0 : E) 1, C.supportGrad y ∂MeasureTheory.volume :=
  (rfl)

/-- Explicit inverse-volume Bochner integral formula for `ConvexBody.steinerPoint`. -/
theorem steinerPoint_eq_inv_volume_smul_integral (C : ConvexBody E) :
    C.steinerPoint =
      (MeasureTheory.volume.real (Metric.ball (0 : E) 1))⁻¹ •
        ∫ y in Metric.ball (0 : E) 1, C.supportGrad y ∂MeasureTheory.volume := by
  rw [steinerPoint_def, MeasureTheory.average_eq, MeasureTheory.measureReal_restrict_apply_univ]

/-- Because the boundary of the unit ball has Lebesgue measure zero, `ConvexBody.steinerPoint`
coincides with the integral average of `ConvexBody.supportGrad` over `Metric.closedBall 0 1`. -/
theorem steinerPoint_eq_average_closedBall (C : ConvexBody E) :
    C.steinerPoint =
      ⨍ y in Metric.closedBall (0 : E) 1, C.supportGrad y ∂MeasureTheory.volume := by
  have hae : (Metric.ball (0 : E) 1 : Set E) =ᶠ[ae MeasureTheory.volume]
      Metric.closedBall (0 : E) 1 := by
    rw [← closure_ball (0 : E) one_ne_zero]
    exact (closure_ae_eq_of_null_frontier
      ((convex_ball (0 : E) 1).addHaar_frontier MeasureTheory.volume)).symm
  rw [steinerPoint_def, MeasureTheory.Measure.restrict_congr_set hae]

/-- Selection property: the Steiner point of every convex body $C$ belongs to $C$. -/
theorem steinerPoint_mem (C : ConvexBody E) : C.steinerPoint ∈ (C : Set E) :=
  C.convex.set_average_mem C.isClosed
    (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.mpr zero_lt_one))
    (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne
    (ae_restrict_of_ae C.ae_supportGrad_mem)
    C.integrableOn_supportGrad_ball

/-- The Steiner point of a singleton convex body `{u₀}` equals `u₀`. -/
@[simp, grind =]
theorem steinerPoint_singleton (u₀ : E) :
    (ConvexBody.singleton u₀).steinerPoint = u₀ :=
  mem_singleton.mp (singleton u₀).steinerPoint_mem

/-- The Steiner point of the zero convex body `{0}` is `0`. -/
@[simp, grind =]
theorem steinerPoint_zero : (0 : ConvexBody E).steinerPoint = 0 := by
  rw [← singleton_zero, steinerPoint_singleton]

/-- Minkowski additivity of the Steiner point:
$\mathrm{St}(C_1 + C_2) = \mathrm{St}(C_1) + \mathrm{St}(C_2)$. -/
@[simp, grind =]
theorem steinerPoint_add (C₁ C₂ : ConvexBody E) :
    (C₁ + C₂).steinerPoint = C₁.steinerPoint + C₂.steinerPoint := by
  have hfun : (C₁ + C₂).innerSupportFun = C₁.innerSupportFun + C₂.innerSupportFun :=
    funext fun y ↦ innerSupportFun_add C₁ C₂ y
  have hae : (C₁ + C₂).supportGrad =ᵐ[MeasureTheory.volume.restrict (Metric.ball (0 : E) 1)]
      C₁.supportGrad + C₂.supportGrad := by
    refine ae_restrict_of_ae ?_
    filter_upwards [C₁.ae_differentiableAt_innerSupportFun,
      C₂.ae_differentiableAt_innerSupportFun] with y h₁ h₂
    simp only [Pi.add_apply, supportGrad_eq_toDual_symm_fderiv, hfun]
    rw [fderiv_add h₁ h₂, map_add]
  rw [steinerPoint_def, steinerPoint_def, steinerPoint_def, MeasureTheory.average_congr hae,
    MeasureTheory.setAverage_add C₁.integrableOn_supportGrad_ball
      C₂.integrableOn_supportGrad_ball]

/-- Translation equivariance of the Steiner point:
$\mathrm{St}(\{u_0\} + C) = u_0 + \mathrm{St}(C)$. -/
@[grind =]
theorem steinerPoint_singleton_add (u₀ : E) (C : ConvexBody E) :
    (ConvexBody.singleton u₀ + C).steinerPoint = u₀ + C.steinerPoint := by
  rw [steinerPoint_add, steinerPoint_singleton]

/-- Nonnegative dilation equivariance of the Steiner point:
$\mathrm{St}(c C) = c \, \mathrm{St}(C)$ for $c \ge 0$. -/
theorem steinerPoint_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (C : ConvexBody E) :
    (c • C).steinerPoint = c • C.steinerPoint := by
  have hfun : (c • C).innerSupportFun = fun y ↦ c * C.innerSupportFun y :=
    funext fun y ↦ innerSupportFun_smul_eq_mul_of_nonneg hc C y
  have hae : (c • C).supportGrad =ᵐ[MeasureTheory.volume.restrict (Metric.ball (0 : E) 1)]
      fun y ↦ c • C.supportGrad y := by
    refine ae_restrict_of_ae ?_
    filter_upwards [C.ae_differentiableAt_innerSupportFun] with y hy
    simp only [supportGrad_eq_toDual_symm_fderiv, hfun]
    rw [(hy.hasFDerivAt.const_mul c).fderiv, map_smul]
  rw [steinerPoint_def, steinerPoint_def, MeasureTheory.average_congr hae,
    MeasureTheory.average_const_smul]

/-- Origin-symmetry vanishing: if $-u \in C \iff u \in C$ for all $u \in E$, then
$\mathrm{St}(C) = 0$. -/
theorem steinerPoint_eq_zero_of_symm (C : ConvexBody E) (hsym : ∀ u, -u ∈ C ↔ u ∈ C) :
    C.steinerPoint = 0 := by
  have heven : ∀ y : E, C.innerSupportFun (-y) = C.innerSupportFun y := by
    intro y
    rw [innerSupportFun_def, innerSupportFun_def]
    congr 1; ext r
    simp only [mem_image, inner_neg_right, SetLike.mem_coe]
    exact ⟨fun ⟨u, hu, hru⟩ ↦ ⟨-u, (hsym u).mpr hu, by simpa [inner_neg_left] using hru⟩,
      fun ⟨u, hu, hru⟩ ↦ ⟨-u, (hsym u).mpr hu, by simpa [inner_neg_left] using hru⟩⟩
  let negLIE : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have hodd : ∀ y : E, C.supportGrad (-y) = -C.supportGrad y := by
    intro y
    have hcomp : C.innerSupportFun ∘ negLIE = C.innerSupportFun := funext heven
    have hfd : fderiv ℝ C.innerSupportFun y =
        (fderiv ℝ C.innerSupportFun (-y)).comp negLIE.toContinuousLinearMap := by
      conv_lhs => rw [← hcomp]
      change fderiv ℝ (C.innerSupportFun ∘ negLIE.toContinuousLinearEquiv) y = _
      rw [negLIE.toContinuousLinearEquiv.comp_right_fderiv]; rfl
    have hfd' : fderiv ℝ C.innerSupportFun y = -fderiv ℝ C.innerSupportFun (-y) := by
      ext d; simp [hfd, negLIE]
    rw [supportGrad_eq_toDual_symm_fderiv, supportGrad_eq_toDual_symm_fderiv, hfd', map_neg,
      neg_neg]
  have hmp : MeasurePreserving negLIE MeasureTheory.volume MeasureTheory.volume :=
    negLIE.measurePreserving
  have hpre : negLIE ⁻¹' Metric.ball (0 : E) 1 = Metric.ball (0 : E) 1 := by ext y; simp [negLIE]
  have hint_eq : ∫ y in Metric.ball (0 : E) 1, C.supportGrad y =
      -∫ y in Metric.ball (0 : E) 1, C.supportGrad y := by
    calc ∫ y in Metric.ball (0 : E) 1, C.supportGrad y
        = ∫ y in negLIE ⁻¹' Metric.ball (0 : E) 1, C.supportGrad (negLIE y) :=
          (hmp.setIntegral_preimage_emb negLIE.toHomeomorph.measurableEmbedding
            C.supportGrad (Metric.ball (0 : E) 1)).symm
      _ = ∫ y in Metric.ball (0 : E) 1, -C.supportGrad y := by
          rw [hpre]; exact integral_congr_ae (Eventually.of_forall fun y ↦ hodd y)
      _ = -∫ y in Metric.ball (0 : E) 1, C.supportGrad y := integral_neg _
  have hint_zero : ∫ y in Metric.ball (0 : E) 1, C.supportGrad y = 0 := by
    have h2 : (2 : ℝ) • ∫ y in Metric.ball (0 : E) 1, C.supportGrad y = 0 := by
      rw [two_smul]; conv_lhs => rhs; rw [hint_eq]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [steinerPoint_eq_inv_volume_smul_integral, hint_zero, smul_zero]

/-- The Steiner point of any closed ball $\overline{B}(c, r)$ ($r \ge 0$) is its center $c$. -/
@[simp, grind =]
theorem steinerPoint_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) :
    (ConvexBody.closedBall c _ hr).steinerPoint = c := by
  have hdecomp : ConvexBody.closedBall c _ hr =
      ConvexBody.singleton c + ConvexBody.closedBall (0 : E) _ hr := by
    apply ConvexBody.ext
    ext x
    rw [coe_closedBall, coe_add, coe_singleton, coe_closedBall, Set.mem_add]
    constructor
    · intro hx
      exact ⟨c, mem_singleton_iff.mpr rfl, x - c,
        by simpa [mem_closedBall_zero_iff, dist_eq_norm] using hx, add_sub_cancel c x⟩
    · rintro ⟨u, hu, z, hz, rfl⟩
      rw [mem_singleton_iff] at hu; subst hu
      simpa [mem_closedBall_zero_iff, dist_eq_norm] using hz
  have h0 : (ConvexBody.closedBall (0 : E) _ hr).steinerPoint = 0 :=
    steinerPoint_eq_zero_of_symm _ fun u ↦ by simp [mem_closedBall]
  rw [hdecomp, steinerPoint_singleton_add, h0, add_zero]

/-! ### Dimensional Hausdorff Lipschitz bound for the Steiner point -/

private lemma integral_one_sub_abs_pow (k : ℕ) :
    ∫ s in (-1 : ℝ)..1, (1 - |s|) ^ k = 2 / ((k : ℝ) + 1) := by
  have hcont : Continuous fun s : ℝ ↦ (1 - |s|) ^ k := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (-1) 0) (hcont.intervalIntegrable 0 1)]
  have hleft : ∫ s in (-1 : ℝ)..0, (1 - |s|) ^ k = 1 / ((k : ℝ) + 1) := by
    have hcongr : ∫ s in (-1 : ℝ)..0, (1 - |s|) ^ k =
        ∫ s in (-1 : ℝ)..0, (s + 1) ^ k := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hs
      rw [abs_of_nonpos hs.2]; ring
    rw [hcongr, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ k) 1, integral_pow]
    norm_num
  have hright : ∫ s in (0 : ℝ)..1, (1 - |s|) ^ k = 1 / ((k : ℝ) + 1) := by
    have hcongr : ∫ s in (0 : ℝ)..1, (1 - |s|) ^ k =
        ∫ s in (0 : ℝ)..1, (1 - s) ^ k := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [abs_of_nonneg hs.1]
    rw [hcongr, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ k) 1, integral_pow]
    norm_num
  rw [hleft, hright]; ring

/-- Double-cone volume lower bound for unit balls: for every unit vector $v \in E$ ($\|v\| = 1$),
$\frac{2}{\dim_{\mathbb{R}} E} \, \mu_{v^\perp}(B_{v^\perp}(0, 1)) \le \mu_E(B_E(0, 1))$. -/
theorem double_cone_volume_le {v : E} (hv : ‖v‖ = 1) :
    (2 / (Module.finrank ℝ E : ℝ)) *
        MeasureTheory.volume.real (Metric.ball (0 : (ℝ ∙ v)ᗮ) 1) ≤
      MeasureTheory.volume.real (Metric.ball (0 : E) 1) := by
  let H := (ℝ ∙ v)ᗮ
  set k := Module.finrank ℝ H
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hfinrank : Module.finrank ℝ E = k + 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
    rw [finrank_span_singleton hv_ne, add_comm] at hsum
    exact hsum.symm
  let Φ := TauCeti.orthogonalLineEquiv v hv
  have hmp : MeasurePreserving Φ (MeasureTheory.volume.prod MeasureTheory.volume)
      MeasureTheory.volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  let D : Set (H × ℝ) := {p : H × ℝ | |p.2| < 1 ∧ ‖p.1‖ < 1 - |p.2|}
  have hD_open : IsOpen D :=
    (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_fst)
        (continuous_const.sub (continuous_abs.comp continuous_snd)))
  have hD_sub : D ⊆ Φ ⁻¹' Metric.ball (0 : E) 1 := by
    rintro ⟨z, s⟩ ⟨hs, hz⟩
    dsimp only at hs hz
    rw [mem_preimage, mem_ball_zero_iff]
    change ‖TauCeti.orthogonalLineEquiv v hv (z, s)‖ < 1
    rw [TauCeti.orthogonalLineEquiv_apply, ← sq_lt_one_iff₀ (norm_nonneg _),
      TauCeti.norm_add_smul_sq v hv z s]
    have hz2 : ‖z‖ ^ 2 < (1 - |s|) ^ 2 := pow_lt_pow_left₀ hz (norm_nonneg z) two_ne_zero
    have hs2 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
    nlinarith [abs_nonneg s]
  have hvol_le : (MeasureTheory.volume.prod MeasureTheory.volume) D ≤
      MeasureTheory.volume (Metric.ball (0 : E) 1) := by
    rw [← hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
    exact measure_mono hD_sub
  have hD_eval : (MeasureTheory.volume.prod MeasureTheory.volume) D =
      ENNReal.ofReal (2 / ((k : ℝ) + 1)) * MeasureTheory.volume (Metric.ball (0 : H) 1) := by
    rw [Measure.prod_apply_symm hD_open.measurableSet]
    have hslice : (fun s : ℝ ↦ MeasureTheory.volume ((fun z : H ↦ (z, s)) ⁻¹' D)) =
        (Ioo (-1 : ℝ) 1).indicator fun s ↦
          ENNReal.ofReal ((1 - |s|) ^ k) * MeasureTheory.volume (Metric.ball (0 : H) 1) := by
      ext s
      by_cases hs : |s| < 1
      · have hs_mem : s ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp hs
        have hr_pos : 0 < 1 - |s| := by linarith
        have hset : (fun z : H ↦ (z, s)) ⁻¹' D = Metric.ball (0 : H) (1 - |s|) := by
          ext z; simp [D, hs]
        rw [indicator_of_mem hs_mem, hset]
        by_cases hH : Nontrivial H
        · exact MeasureTheory.Measure.addHaar_ball MeasureTheory.volume (0 : H) hr_pos.le
        · rw [not_nontrivial_iff_subsingleton] at hH
          have hk0 : k = 0 := Module.finrank_zero_iff.mpr hH
          have hball_eq : Metric.ball (0 : H) (1 - |s|) = Metric.ball (0 : H) 1 := by
            ext z
            have hz0 : z = 0 := Subsingleton.elim z 0
            simp [hz0, hr_pos]
          simp [hk0, hball_eq]
      · have hs_notMem : s ∉ Ioo (-1 : ℝ) 1 := fun h ↦ hs (abs_lt.mpr h)
        have hset : (fun z : H ↦ (z, s)) ⁻¹' D = ∅ := by ext z; simp [D, hs]
        rw [indicator_of_notMem hs_notMem, hset, measure_empty]
    rw [hslice, lintegral_indicator measurableSet_Ioo, lintegral_mul_const _
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - |s|) ^ k).measurable.ennreal_ofReal)]
    congr 1
    have hint : IntegrableOn (fun s : ℝ ↦ (1 - |s|) ^ k) (Ioo (-1 : ℝ) 1) :=
      ((by fun_prop : Continuous fun s : ℝ ↦ (1 - |s|) ^ k).integrableOn_Icc).mono_set
        Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ by
        have : |s| < 1 := abs_lt.mpr hs; positivity)]
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_one_sub_abs_pow k]
  rw [hD_eval] at hvol_le
  have htoReal := ENNReal.toReal_mono (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at htoReal
  simpa [MeasureTheory.measureReal_def, hfinrank, Nat.cast_add, Nat.cast_one] using htoReal

end SupportGradFiniteDim

section ChordSlice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma chord_integral_supportGrad_sub_le (C₁ C₂ : ConvexBody E) {v : E} (hv : ‖v‖ = 1)
    {z : (ℝ ∙ v)ᗮ} (hz_ball : z ∈ Metric.ball (0 : (ℝ ∙ v)ᗮ) 1)
    (hz_ae : ∀ᵐ s : ℝ ∂MeasureTheory.volume,
      DifferentiableAt ℝ C₁.innerSupportFun ((z : E) + s • v) ∧
        DifferentiableAt ℝ C₂.innerSupportFun ((z : E) + s • v)) :
    (∫ s : ℝ, ((TauCeti.orthogonalLineEquiv v hv ⁻¹' Metric.ball (0 : E) 1).indicator
      (fun p : (ℝ ∙ v)ᗮ × ℝ ↦
        ⟪v, C₁.supportGrad (TauCeti.orthogonalLineEquiv v hv p) -
            C₂.supportGrad (TauCeti.orthogonalLineEquiv v hv p)⟫)) (z, s)) ≤
      2 * dist C₁ C₂ := by
  let Φ := TauCeti.orthogonalLineEquiv v hv
  let g : E → ℝ := fun y ↦ ⟪v, C₁.supportGrad y - C₂.supportGrad y⟫
  let U : Set ((ℝ ∙ v)ᗮ × ℝ) := Φ ⁻¹' Metric.ball (0 : E) 1
  rw [mem_ball_zero_iff] at hz_ball
  set ℓ : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have h1_pos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hℓ_pos : 0 < ℓ := Real.sqrt_pos.mpr h1_pos
  have hℓ_sq : ℓ ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt h1_pos.le
  have hU_slice : (fun s : ℝ ↦ U.indicator (fun p ↦ g (Φ p)) (z, s)) =
      (Ioo (-ℓ) ℓ).indicator fun s ↦ g ((z : E) + s • v) := by
    ext s
    have hmem_iff : (z, s) ∈ U ↔ s ∈ Ioo (-ℓ) ℓ := by
      simp only [U, mem_preimage, mem_ball_zero_iff, Φ, TauCeti.orthogonalLineEquiv_apply,
        ← sq_lt_one_iff₀ (norm_nonneg _), TauCeti.norm_add_smul_sq v hv z s]
      refine ⟨fun hsq ↦ ?_, fun hs ↦ ?_⟩
      · have hs2 : s ^ 2 < ℓ ^ 2 := by linarith
        exact abs_lt.mp ((sq_lt_sq.mp hs2).trans_eq (abs_of_pos hℓ_pos))
      · have hs2 : s ^ 2 < ℓ ^ 2 := by rw [sq_lt_sq, abs_of_pos hℓ_pos]; exact abs_lt.mpr hs
        linarith
    by_cases hs : s ∈ Ioo (-ℓ) ℓ
    · rw [indicator_of_mem (hmem_iff.mpr hs), indicator_of_mem hs]
      simp [Φ, TauCeti.orthogonalLineEquiv_apply]
    · rw [indicator_of_notMem (mt hmem_iff.mp hs), indicator_of_notMem hs]
  let line : ℝ → E := fun s ↦ (z : E) + s • v
  let f : E → ℝ := fun y ↦ C₁.innerSupportFun y - C₂.innerSupportFun y
  let φ : ℝ → ℝ := f ∘ line
  have hline_lip : LipschitzWith 1 line :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by simp [line, dist_eq_norm, ← sub_smul, norm_smul, hv]
  have hφ_ac : AbsolutelyContinuousOnInterval φ (-ℓ) ℓ :=
    ((C₁.lipschitzWith_innerSupportFun.sub C₂.lipschitzWith_innerSupportFun).comp
      hline_lip).lipschitzOnWith.absolutelyContinuousOnInterval
  have hderiv_ae : ∀ᵐ s : ℝ ∂MeasureTheory.volume, g ((z : E) + s • v) = deriv φ s := by
    filter_upwards [hz_ae] with s ⟨hd₁, hd₂⟩
    have hlin : HasDerivAt line v s := by
      simpa [line] using (hasDerivAt_id s).smul_const v |>.const_add (z : E)
    have hcomp : HasDerivAt φ
        ((fderiv ℝ C₁.innerSupportFun (line s) - fderiv ℝ C₂.innerSupportFun (line s)) v) s :=
      (hd₁.hasFDerivAt.sub hd₂.hasFDerivAt).comp_hasDerivAt s hlin
    rw [hcomp.deriv, sub_apply,
      ← toDual_gradient (𝕜 := ℝ) (f := C₁.innerSupportFun),
      ← toDual_gradient (𝕜 := ℝ) (f := C₂.innerSupportFun),
      InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
    simp only [g, line, supportGrad_def, inner_sub_right, real_inner_comm]
  have hchord_eq : (∫ s : ℝ, U.indicator (fun p ↦ g (Φ p)) (z, s)) = φ ℓ - φ (-ℓ) := by
    rw [hU_slice, integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -ℓ ≤ ℓ),
      intervalIntegral.integral_congr_ae (hderiv_ae.mono fun s hs _ ↦ hs)]
    exact hφ_ac.integral_deriv_eq_sub
  have hnorm_pos : ‖(z : E) + ℓ • v‖ ≤ 1 := by
    have hsq : ‖(z : E) + ℓ • v‖ ^ 2 = 1 := by
      rw [TauCeti.norm_add_smul_sq v hv z ℓ, hℓ_sq]; ring
    nlinarith [norm_nonneg ((z : E) + ℓ • v)]
  have hnorm_neg : ‖(z : E) + (-ℓ) • v‖ ≤ 1 := by
    have hsq : ‖(z : E) + (-ℓ) • v‖ ^ 2 = 1 := by
      rw [TauCeti.norm_add_smul_sq v hv z (-ℓ), neg_sq, hℓ_sq]; ring
    nlinarith [norm_nonneg ((z : E) + (-ℓ) • v)]
  change (∫ s : ℝ, U.indicator (fun p ↦ g (Φ p)) (z, s)) ≤ 2 * dist C₁ C₂
  rw [hchord_eq]
  have hb₁ : |φ ℓ| ≤ dist C₁ C₂ := abs_innerSupportFun_sub_le_dist C₁ C₂ hnorm_pos
  have hb₂ : |φ (-ℓ)| ≤ dist C₁ C₂ := abs_innerSupportFun_sub_le_dist C₁ C₂ hnorm_neg
  linarith [le_abs_self (φ ℓ), neg_le_abs (φ (-ℓ))]

end ChordSlice

section SteinerLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma inner_steinerPoint_sub_le_of_norm_eq_one (C₁ C₂ : ConvexBody E) {v : E}
    (hv : ‖v‖ = 1) :
    ⟪v, C₁.steinerPoint - C₂.steinerPoint⟫ ≤ (Module.finrank ℝ E : ℝ) * dist C₁ C₂ := by
  let Φ := TauCeti.orthogonalLineEquiv v hv
  have hmp : MeasurePreserving Φ (MeasureTheory.volume.prod MeasureTheory.volume)
      MeasureTheory.volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv v hv
  let g : E → ℝ := fun y ↦ ⟪v, C₁.supportGrad y - C₂.supportGrad y⟫
  have hg_int : IntegrableOn g (Metric.ball (0 : E) 1) MeasureTheory.volume :=
    (innerSL ℝ v).integrable_comp
      (C₁.integrableOn_supportGrad_ball.sub C₂.integrableOn_supportGrad_ball)
  have hvol_E_pos : 0 < MeasureTheory.volume.real (Metric.ball (0 : E) 1) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_ne_zero MeasureTheory.volume (Metric.nonempty_ball.mpr zero_lt_one))
      (measure_ball_lt_top (x := (0 : E)) (r := 1)).ne
  have hpair : MeasureTheory.volume.real (Metric.ball (0 : E) 1) *
      ⟪v, C₁.steinerPoint - C₂.steinerPoint⟫ = ∫ y in Metric.ball (0 : E) 1, g y := by
    rw [steinerPoint_eq_inv_volume_smul_integral, steinerPoint_eq_inv_volume_smul_integral,
      ← smul_sub, inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hvol_E_pos.ne', one_mul,
      ← integral_sub C₁.integrableOn_supportGrad_ball C₂.integrableOn_supportGrad_ball]
    exact ((innerSL ℝ v).integral_comp_comm
      (C₁.integrableOn_supportGrad_ball.sub C₂.integrableOn_supportGrad_ball)).symm
  let U : Set ((ℝ ∙ v)ᗮ × ℝ) := Φ ⁻¹' Metric.ball (0 : E) 1
  have hU_meas : MeasurableSet U := measurableSet_ball.preimage Φ.continuous.measurable
  have hF_int : Integrable (U.indicator fun p : (ℝ ∙ v)ᗮ × ℝ ↦ g (Φ p))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [integrable_indicator_iff hU_meas]
    exact (hmp.integrableOn_comp_preimage Φ.toHomeomorph.measurableEmbedding).mpr hg_int
  have hfubini : ∫ y in Metric.ball (0 : E) 1, g y =
      ∫ z : (ℝ ∙ v)ᗮ, ∫ s : ℝ, U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ g (Φ p)) (z, s) := by
    rw [← hmp.setIntegral_preimage_emb Φ.toHomeomorph.measurableEmbedding g (Metric.ball (0 : E) 1),
      ← integral_indicator hU_meas, MeasureTheory.integral_prod _ hF_int]
  have houter_restrict :
      (∫ z : (ℝ ∙ v)ᗮ, ∫ s : ℝ, U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ g (Φ p)) (z, s)) =
        ∫ z in Metric.ball (0 : (ℝ ∙ v)ᗮ) 1,
          ∫ s : ℝ, U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ g (Φ p)) (z, s) := by
    rw [← integral_indicator measurableSet_ball]
    congr 1 with z
    by_cases hz : z ∈ Metric.ball (0 : (ℝ ∙ v)ᗮ) 1
    · simp [hz]
    · have hz1 : 1 ≤ ‖z‖ := by simpa [mem_ball_zero_iff] using hz
      have h0 : (fun s : ℝ ↦ U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ g (Φ p)) (z, s)) = 0 := by
        ext s
        have hnot : (z, s) ∉ U := by
          simp only [U, mem_preimage, mem_ball_zero_iff, Φ, TauCeti.orthogonalLineEquiv_apply,
            not_lt, ← one_le_sq_iff₀ (norm_nonneg _), TauCeti.norm_add_smul_sq v hv z s]
          have : 1 ≤ ‖z‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg s]
        simp [hnot]
      simp [hz, h0]
  have hae_diff_slice : ∀ᵐ z : (ℝ ∙ v)ᗮ ∂MeasureTheory.volume, ∀ᵐ s : ℝ ∂MeasureTheory.volume,
      DifferentiableAt ℝ C₁.innerSupportFun ((z : E) + s • v) ∧
        DifferentiableAt ℝ C₂.innerSupportFun ((z : E) + s • v) := by
    have hae_prod := hmp.quasiMeasurePreserving.ae
      (C₁.ae_differentiableAt_innerSupportFun.and C₂.ae_differentiableAt_innerSupportFun)
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with z hz
    filter_upwards [hz] with s hs
    simpa [Φ, TauCeti.orthogonalLineEquiv_apply] using hs
  have hchord_bound : ∀ᵐ z : (ℝ ∙ v)ᗮ ∂MeasureTheory.volume.restrict (Metric.ball (0 : (ℝ ∙ v)ᗮ) 1),
      (∫ s : ℝ, U.indicator (fun p : (ℝ ∙ v)ᗮ × ℝ ↦ g (Φ p)) (z, s)) ≤ 2 * dist C₁ C₂ := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hae_diff_slice] with z hz_ae hz_ball
    exact chord_integral_supportGrad_sub_le C₁ C₂ hv hz_ball hz_ae
  have hint_bound : (∫ y in Metric.ball (0 : E) 1, g y) ≤
      (2 * dist C₁ C₂) * MeasureTheory.volume.real (Metric.ball (0 : (ℝ ∙ v)ᗮ) 1) := by
    rw [hfubini, houter_restrict]
    refine (setIntegral_mono_ae_restrict hF_int.integral_prod_left.integrableOn
      (integrableOn_const (measure_ball_lt_top (x := (0 : (ℝ ∙ v)ᗮ)) (r := 1)).ne)
      hchord_bound).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hm_pos : 0 < (Module.finrank ℝ E : ℝ) := by
    have : 1 ≤ Module.finrank ℝ E := by
      rw [← finrank_span_singleton (K := ℝ) hv_ne]; exact Submodule.finrank_le _
    exact Nat.cast_pos.mpr (by omega)
  have hmul_le : MeasureTheory.volume.real (Metric.ball (0 : E) 1) *
      ⟪v, C₁.steinerPoint - C₂.steinerPoint⟫ ≤
      ((Module.finrank ℝ E : ℝ) * dist C₁ C₂) *
        MeasureTheory.volume.real (Metric.ball (0 : E) 1) := by
    rw [hpair]
    calc ∫ y in Metric.ball (0 : E) 1, g y
        ≤ (2 * dist C₁ C₂) * MeasureTheory.volume.real (Metric.ball (0 : (ℝ ∙ v)ᗮ) 1) :=
          hint_bound
      _ = ((Module.finrank ℝ E : ℝ) * dist C₁ C₂) *
            ((2 / (Module.finrank ℝ E : ℝ)) *
              MeasureTheory.volume.real (Metric.ball (0 : (ℝ ∙ v)ᗮ) 1)) := by
          field_simp [hm_pos.ne']
      _ ≤ ((Module.finrank ℝ E : ℝ) * dist C₁ C₂) *
            MeasureTheory.volume.real (Metric.ball (0 : E) 1) :=
          mul_le_mul_of_nonneg_left (double_cone_volume_le hv)
            (mul_nonneg hm_pos.le dist_nonneg)
  exact le_of_mul_le_mul_left (by simpa [mul_comm] using hmul_le) hvol_E_pos

/-- **Dimensional Hausdorff Lipschitz Bound for the Steiner Point**: for all convex bodies
$C_1, C_2 \subseteq E$ in a finite-dimensional real inner product space $E$,
$\|\mathrm{St}(C_1) - \mathrm{St}(C_2)\| \le (\dim_{\mathbb{R}} E) \, d_{\mathrm{H}}(C_1, C_2)$. -/
theorem norm_steinerPoint_sub_le (C₁ C₂ : ConvexBody E) :
    ‖C₁.steinerPoint - C₂.steinerPoint‖ ≤ (Module.finrank ℝ E : ℝ) * dist C₁ C₂ := by
  by_cases hrank : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hrank
    have h0 : C₁.steinerPoint - C₂.steinerPoint = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero, hrank, Nat.cast_zero, zero_mul]
  · by_cases hw : C₁.steinerPoint - C₂.steinerPoint = 0
    · rw [hw, norm_zero]; positivity
    · set w := C₁.steinerPoint - C₂.steinerPoint
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let v : E := ‖w‖⁻¹ • w
      have hv : ‖v‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
      have hinner : ⟪v, w⟫ = ‖w‖ := by
        rw [inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]; field_simp [hw_pos.ne']
      rw [← hinner]
      exact inner_steinerPoint_sub_le_of_norm_eq_one C₁ C₂ hv

/-- `ConvexBody.steinerPoint` is Lipschitz with constant `Module.finrank ℝ E` from `ConvexBody E`
(with the Hausdorff metric) to `E`. -/
theorem lipschitzWith_steinerPoint :
    LipschitzWith (Module.finrank ℝ E : ℝ≥0) (steinerPoint (E := E)) :=
  LipschitzWith.of_dist_le_mul fun C₁ C₂ ↦ by
    rw [dist_eq_norm, NNReal.coe_natCast]
    exact norm_steinerPoint_sub_le C₁ C₂

/-- **Lipschitz Selection Corollary**: composing a Hausdorff `L`-Lipschitz compact convex
set-valued map `F : X → ConvexBody E` with `ConvexBody.steinerPoint` yields a
`((Module.finrank ℝ E) * L)`-Lipschitz selection `x ↦ (F x).steinerPoint ∈ F x`. -/
theorem lipschitzWith_steinerPoint_comp {X : Type*} [PseudoMetricSpace X] {L : ℝ≥0}
    {F : X → ConvexBody E} (hF : LipschitzWith L F) :
    (∀ x : X, (F x).steinerPoint ∈ (F x : Set E)) ∧
      LipschitzWith ((Module.finrank ℝ E : ℝ≥0) * L) (fun x ↦ (F x).steinerPoint) :=
  ⟨fun x ↦ (F x).steinerPoint_mem, lipschitzWith_steinerPoint.comp hF⟩

end SteinerLipschitz

section EuclideanSteiner

/-- Euclidean specialization of `ConvexBody.norm_steinerPoint_sub_le`: for convex bodies
$C_1, C_2 \subseteq \mathbb{R}^m$,
$\|\mathrm{St}(C_1) - \mathrm{St}(C_2)\| \le m \, d_{\mathrm{H}}(C_1, C_2)$. -/
theorem norm_steinerPoint_sub_le_euclidean {m : ℕ}
    (C₁ C₂ : ConvexBody (EuclideanSpace ℝ (Fin m))) :
    ‖C₁.steinerPoint - C₂.steinerPoint‖ ≤
      (m : ℝ) *
        Metric.hausdorffDist (C₁ : Set (EuclideanSpace ℝ (Fin m)))
          (C₂ : Set (EuclideanSpace ℝ (Fin m))) := by
  simpa [finrank_euclideanSpace_fin, hausdorffDist_coe] using norm_steinerPoint_sub_le C₁ C₂

end EuclideanSteiner

/-! ### Anchor-relative inscribed radius -/

section InscribedRadiusDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The anchor-relative inscribed radius
$\rho_C(p) = \inf_{\|v\| = 1} (\sigma_C(v) - \langle v, p \rangle)$ of a convex body $C$ at a
point $p \in E$. -/
noncomputable def inscribedRadiusAt (C : ConvexBody E) (p : E) : ℝ :=
  sInf ((fun v : Metric.sphere (0 : E) 1 ↦ C.innerSupportFun v - inner ℝ (v : E) p) '' Set.univ)

/-- Definitional unfolding of `ConvexBody.inscribedRadiusAt`. -/
theorem inscribedRadiusAt_def (C : ConvexBody E) (p : E) :
    C.inscribedRadiusAt p =
      sInf ((fun v : Metric.sphere (0 : E) 1 ↦
        C.innerSupportFun v - inner ℝ (v : E) p) '' Set.univ) :=
  (rfl)

private lemma bddBelow_inscribedRadiusAt_image (C : ConvexBody E) (p : E) :
    BddBelow ((fun v : Metric.sphere (0 : E) 1 ↦
      C.innerSupportFun v - inner ℝ (v : E) p) '' Set.univ) := by
  obtain ⟨u₀, hu₀⟩ := C.nonempty
  refine ⟨-‖u₀ - p‖, ?_⟩
  rintro _ ⟨v, -, rfl⟩
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have h1 : ⟪u₀, (v : E)⟫ ≤ C.innerSupportFun v := C.inner_le_innerSupportFun v hu₀
  have h2 : -‖u₀ - p‖ ≤ ⟪u₀ - p, (v : E)⟫ := by
    have := abs_real_inner_le_norm (u₀ - p) (v : E)
    rw [hv, mul_one] at this
    linarith [(abs_le.mp this).1]
  have h3 : ⟪u₀ - p, (v : E)⟫ = ⟪u₀, (v : E)⟫ - ⟪(v : E), p⟫ := by
    rw [inner_sub_left, real_inner_comm p (v : E)]
  linarith

private lemma le_inscribedRadiusAt_of_closedBall_subset [Nontrivial E] {C : ConvexBody E}
    {p : E} {ρ : ℝ} (hρ : 0 ≤ ρ) (hsub : Metric.closedBall p ρ ⊆ (C : Set E)) :
    ρ ≤ C.inscribedRadiusAt p := by
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  have himg_ne : ((fun v : Metric.sphere (0 : E) 1 ↦
      C.innerSupportFun v - inner ℝ (v : E) p) '' Set.univ).Nonempty :=
    ⟨_, ⟨⟨v₀, hv₀⟩, mem_univ _, rfl⟩⟩
  rw [inscribedRadiusAt_def]
  refine le_csInf himg_ne ?_
  rintro _ ⟨v, -, rfl⟩
  have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hx_mem : p + ρ • (v : E) ∈ Metric.closedBall p ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hρ, hv, mul_one]
  have hin : ⟪p + ρ • (v : E), (v : E)⟫ ≤ C.innerSupportFun v :=
    C.inner_le_innerSupportFun v (hsub hx_mem)
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv,
    real_inner_comm (v : E) p] at hin
  simp only [conj_trivial, one_pow, mul_one] at hin
  linarith

/-- Nonnegativity of `ConvexBody.inscribedRadiusAt` at any point $p \in C$. -/
theorem inscribedRadiusAt_nonneg_of_mem {C : ConvexBody E} {p : E} (hp : p ∈ C) :
    0 ≤ C.inscribedRadiusAt p := by
  rw [inscribedRadiusAt_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨v, -, rfl⟩
  have hle : ⟪p, (v : E)⟫ ≤ C.innerSupportFun v := C.inner_le_innerSupportFun v hp
  rw [real_inner_comm (v : E) p] at hle
  linarith

/-- Joint Hausdorff-plus-anchor Lipschitz continuity of `ConvexBody.inscribedRadiusAt`:
$|\rho_{C_1}(p_1) - \rho_{C_2}(p_2)| \le d_{\mathrm{H}}(C_1, C_2) + \|p_1 - p_2\|$. -/
theorem abs_inscribedRadiusAt_sub_le (C₁ C₂ : ConvexBody E) (p₁ p₂ : E) :
    |C₁.inscribedRadiusAt p₁ - C₂.inscribedRadiusAt p₂| ≤ dist C₁ C₂ + ‖p₁ - p₂‖ := by
  by_cases hE : Nontrivial E
  · obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
    have hdir : ∀ (A B : ConvexBody E) (q₁ q₂ : E),
        A.inscribedRadiusAt q₁ - B.inscribedRadiusAt q₂ ≤ dist A B + ‖q₁ - q₂‖ := by
      intro A B q₁ q₂
      have himg_ne : ((fun v : Metric.sphere (0 : E) 1 ↦
          B.innerSupportFun v - inner ℝ (v : E) q₂) '' Set.univ).Nonempty :=
        ⟨_, ⟨⟨v₀, hv₀⟩, mem_univ _, rfl⟩⟩
      have hle : A.inscribedRadiusAt q₁ - (dist A B + ‖q₁ - q₂‖) ≤ B.inscribedRadiusAt q₂ := by
        rw [B.inscribedRadiusAt_def]
        refine le_csInf himg_ne ?_
        rintro _ ⟨v, -, rfl⟩
        have hv : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        have hA_le : A.inscribedRadiusAt q₁ ≤ A.innerSupportFun v - ⟪(v : E), q₁⟫ := by
          rw [A.inscribedRadiusAt_def]
          exact csInf_le (bddBelow_inscribedRadiusAt_image A q₁) ⟨v, mem_univ _, rfl⟩
        have hH : A.innerSupportFun v - B.innerSupportFun v ≤ dist A B :=
          (le_abs_self _).trans (abs_innerSupportFun_sub_le_dist A B hv.le)
        have hp : ⟪(v : E), q₂⟫ - ⟪(v : E), q₁⟫ ≤ ‖q₁ - q₂‖ := by
          rw [← inner_sub_right, norm_sub_rev]
          exact (real_inner_le_norm (v : E) (q₂ - q₁)).trans (by rw [hv, one_mul])
        linarith
      linarith
    rw [abs_sub_le_iff]
    exact ⟨hdir C₁ C₂ p₁ p₂, by simpa [dist_comm, norm_sub_rev] using hdir C₂ C₁ p₂ p₁⟩
  · rw [not_nontrivial_iff_subsingleton] at hE
    have : IsEmpty (Metric.sphere (0 : E) 1) :=
      ⟨fun v ↦ by
        have h1 : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
        have h0 : (v : E) = 0 := Subsingleton.elim _ _
        simp [h0] at h1⟩
    have h1 : C₁.inscribedRadiusAt p₁ = 0 := by
      rw [inscribedRadiusAt_def, image_univ, range_eq_empty, Real.sInf_empty]
    have h2 : C₂.inscribedRadiusAt p₂ = 0 := by
      rw [inscribedRadiusAt_def, image_univ, range_eq_empty, Real.sInf_empty]
    rw [h1, h2, sub_self, abs_zero]
    positivity

/-- **Polyhedral Unit-Normal Formula for `ConvexBody.inscribedRadiusAt`**: if
$C = \{u \in E \mid \forall i,\, \langle a_i, u \rangle \le b_i\}$ for a finite nonempty family of
unit normals $\|a_i\| = 1$, then for every $p \in C$,
$\rho_C(p) = \min_{i} (b_i - \langle a_i, p \rangle)$. -/
theorem inscribedRadiusAt_eq_inf'_of_polyhedron {ι : Type*} [Fintype ι] [Nonempty ι]
    {C : ConvexBody E} {a : ι → E} {b : ι → ℝ}
    (hC : (C : Set E) = {u : E | ∀ i, inner ℝ (a i) u ≤ b i})
    (ha : ∀ i, ‖a i‖ = 1) {p : E} (hp : p ∈ C) :
    C.inscribedRadiusAt p =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ b i - inner ℝ (a i) p) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial E := ⟨⟨a i₀, 0, fun h ↦ by simpa [h] using ha i₀⟩⟩
  set m := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ b i - inner ℝ (a i) p)
  refine le_antisymm (Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
  · let v : Metric.sphere (0 : E) 1 := ⟨a i, by simp [ha i]⟩
    have hle : C.inscribedRadiusAt p ≤ C.innerSupportFun v - ⟪(v : E), p⟫ := by
      rw [inscribedRadiusAt_def]
      exact csInf_le (bddBelow_inscribedRadiusAt_image C p) ⟨v, mem_univ _, rfl⟩
    have hsup : C.innerSupportFun v ≤ b i := by
      refine C.innerSupportFun_le_iff.mpr fun u hu ↦ ?_
      have hu' : u ∈ (C : Set E) := hu
      rw [hC, Set.mem_ofPred_eq] at hu'
      simpa [v, real_inner_comm] using hu' i
    linarith
  · have hp' : ∀ i, ⟪a i, p⟫ ≤ b i := by
      have hpC : p ∈ (C : Set E) := hp
      rwa [hC, Set.mem_ofPred_eq] at hpC
    have hm_nonneg : 0 ≤ m :=
      Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ sub_nonneg.mpr (hp' i)
    refine le_inscribedRadiusAt_of_closedBall_subset hm_nonneg fun u hu ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    rw [hC, Set.mem_ofPred_eq]
    intro i
    have hm_le : m ≤ b i - ⟪a i, p⟫ := Finset.inf'_le _ (Finset.mem_univ i)
    have hexp : ⟪a i, u⟫ = ⟪a i, p⟫ + ⟪a i, u - p⟫ := by rw [← inner_add_right, add_sub_cancel]
    have hcs : ⟪a i, u - p⟫ ≤ m :=
      (real_inner_le_norm (a i) (u - p)).trans (by rw [ha i, one_mul]; exact hu)
    linarith

end InscribedRadiusDefs

section InscribedRadiusCompleteNontrivial

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [Nontrivial E]

/-- In a complete nontrivial real inner product space, for every $p \in E$ and $\rho \ge 0$, the
closed ball $\overline{B}(p, \rho)$ is contained in $C$ if and only if
$\rho \le \rho_C(p)$. -/
theorem closedBall_subset_iff_le_inscribedRadiusAt {C : ConvexBody E} {p : E} {ρ : ℝ}
    (hρ : 0 ≤ ρ) :
    Metric.closedBall p ρ ⊆ (C : Set E) ↔ ρ ≤ C.inscribedRadiusAt p := by
  refine ⟨le_inscribedRadiusAt_of_closedBall_subset hρ, fun hle x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  by_contra hxC
  obtain ⟨f, α, hfC, hfx⟩ := geometric_hahn_banach_closed_point C.convex C.isClosed hxC
  let w : E := (InnerProductSpace.toDual ℝ E).symm f
  have hfw : ∀ z : E, f z = ⟪w, z⟫ := fun z ↦ by
    rw [← (InnerProductSpace.toDual ℝ E).apply_symm_apply f]; rfl
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨u₀, hu₀⟩ := C.nonempty
    have h1 : (0 : ℝ) < α := by simpa [hfw, hw0] using hfC u₀ hu₀
    have h2 : α < 0 := by simpa [hfw, hw0] using hfx
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let v : Metric.sphere (0 : E) 1 :=
    ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ hw_pos.ne']⟩
  obtain ⟨u₀, hu₀, hsup_eq⟩ := C.exists_mem_inner_eq_innerSupportFun v
  have hlt : C.innerSupportFun v < ⟪(v : E), x⟫ := by
    have h1 : ⟪w, u₀⟫ < α := by simpa [hfw] using hfC u₀ hu₀
    have h2 : α < ⟪w, x⟫ := by simpa [hfw] using hfx
    have h3 : ‖w‖⁻¹ * ⟪w, u₀⟫ < ‖w‖⁻¹ * ⟪w, x⟫ :=
      mul_lt_mul_of_pos_left (h1.trans h2) (inv_pos.mpr hw_pos)
    simpa [v, ← hsup_eq, inner_smul_left, inner_smul_right, real_inner_comm] using h3
  have hv_norm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hrho_le : ρ ≤ C.innerSupportFun v - ⟪(v : E), p⟫ := by
    refine hle.trans ?_
    rw [inscribedRadiusAt_def]
    exact csInf_le (bddBelow_inscribedRadiusAt_image C p) ⟨v, mem_univ _, rfl⟩
  have hxp : ⟪(v : E), x⟫ - ⟪(v : E), p⟫ ≤ ρ := by
    rw [← inner_sub_right]
    exact (real_inner_le_norm (v : E) (x - p)).trans (by rw [hv_norm, one_mul]; exact hx)
  linarith

/-- For every point $p \in C$, the closed ball $\overline{B}(p, \rho_C(p))$ is contained in $C$. -/
theorem closedBall_inscribedRadiusAt_subset_of_mem {C : ConvexBody E} {p : E} (hp : p ∈ C) :
    Metric.closedBall p (C.inscribedRadiusAt p) ⊆ (C : Set E) :=
  (closedBall_subset_iff_le_inscribedRadiusAt (inscribedRadiusAt_nonneg_of_mem hp)).mpr le_rfl

end InscribedRadiusCompleteNontrivial

section InscribedRadiusFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section BallEvaluation

variable [Nontrivial E]

/-- At the center $c$ of a closed ball $\overline{B}(c, r)$ ($r \ge 0$), the anchor-relative
inscribed radius equals $r$. -/
@[simp, grind =]
theorem inscribedRadiusAt_closedBall (c : E) {r : ℝ} (hr : 0 ≤ r) :
    (ConvexBody.closedBall c _ hr).inscribedRadiusAt c = r := by
  have hsub : Metric.closedBall c r ⊆ (ConvexBody.closedBall c _ hr : Set E) := by
    rw [coe_closedBall]
  refine le_antisymm ?_ ((closedBall_subset_iff_le_inscribedRadiusAt hr).mp hsub)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
  let v : Metric.sphere (0 : E) 1 := ⟨v₀, hv₀⟩
  have hle : (ConvexBody.closedBall c _ hr).inscribedRadiusAt c ≤
      (ConvexBody.closedBall c _ hr).innerSupportFun v - ⟪(v : E), c⟫ := by
    rw [inscribedRadiusAt_def]
    exact csInf_le (bddBelow_inscribedRadiusAt_image (ConvexBody.closedBall c _ hr) c)
      ⟨v, mem_univ _, rfl⟩
  have hv_norm : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hsup : (ConvexBody.closedBall c _ hr).innerSupportFun v = ⟪(v : E), c⟫ + r := by
    rw [innerSupportFun_eq_supportFun_toDual, supportFun_closedBall,
      InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.norm_map, hv_norm, mul_one]
  linarith

end BallEvaluation

section SteinerComposite

variable [MeasurableSpace E] [BorelSpace E]

/-- The closed ball centered at `C.steinerPoint` of radius `C.inscribedRadiusAt C.steinerPoint` is
contained in `C` when `E` is nontrivial. -/
theorem closedBall_steinerPoint_inscribedRadiusAt_subset [Nontrivial E] (C : ConvexBody E) :
    Metric.closedBall C.steinerPoint (C.inscribedRadiusAt C.steinerPoint) ⊆ (C : Set E) :=
  closedBall_inscribedRadiusAt_subset_of_mem C.steinerPoint_mem

/-- Composite Hausdorff Lipschitz bound for the inscribed radius at the Steiner point:
$|\rho_{C_1}(\mathrm{St}(C_1)) - \rho_{C_2}(\mathrm{St}(C_2))| \le
(1 + \dim_{\mathbb{R}} E) \, d_{\mathrm{H}}(C_1, C_2)$. -/
theorem abs_inscribedRadiusAt_steinerPoint_sub_le (C₁ C₂ : ConvexBody E) :
    |C₁.inscribedRadiusAt C₁.steinerPoint - C₂.inscribedRadiusAt C₂.steinerPoint| ≤
      (1 + (Module.finrank ℝ E : ℝ)) * dist C₁ C₂ := by
  calc |C₁.inscribedRadiusAt C₁.steinerPoint - C₂.inscribedRadiusAt C₂.steinerPoint|
      ≤ dist C₁ C₂ + ‖C₁.steinerPoint - C₂.steinerPoint‖ :=
        abs_inscribedRadiusAt_sub_le C₁ C₂ C₁.steinerPoint C₂.steinerPoint
    _ ≤ dist C₁ C₂ + (Module.finrank ℝ E : ℝ) * dist C₁ C₂ :=
        add_le_add_right (norm_steinerPoint_sub_le C₁ C₂) _
    _ = (1 + (Module.finrank ℝ E : ℝ)) * dist C₁ C₂ := by ring

end SteinerComposite

end InscribedRadiusFiniteDim

/-! ### Concrete 1D Euclidean benchmark (`[0, 1]` and `[-1, 0]` in `EuclideanSpace ℝ (Fin 1)`) -/

section EuclideanOneBenchmark

private lemma single_zero_eval (a : ℝ) :
    (EuclideanSpace.single (0 : Fin 1) a) 0 = a := by
  simp

private lemma unitIntervalEuclideanFinOne_eq_metricClosedBall :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} =
      Metric.closedBall (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)) (1 / 2) := by
  ext x
  rw [Set.mem_ofPred_eq, Metric.mem_closedBall, EuclideanSpace.dist_eq, Fin.sum_univ_one,
    Real.sqrt_sq dist_nonneg, single_zero_eval, Real.dist_eq, abs_le]
  constructor <;> intro hx <;> constructor <;> linarith [hx.1, hx.2]

/-- The closed unit interval $[0, 1]$ inside one-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 1)`, bundled as a convex body. -/
def unitIntervalEuclideanFinOne : ConvexBody (EuclideanSpace ℝ (Fin 1)) where
  carrier := {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1}
  convex' := unitIntervalEuclideanFinOne_eq_metricClosedBall ▸ convex_closedBall _ _
  isCompact' := unitIntervalEuclideanFinOne_eq_metricClosedBall ▸ isCompact_closedBall _ _
  nonempty' := ⟨0, ⟨le_rfl, zero_le_one⟩⟩

/-- Underlying carrier of `ConvexBody.unitIntervalEuclideanFinOne`. -/
@[simp, grind =]
theorem coe_unitIntervalEuclideanFinOne :
    (unitIntervalEuclideanFinOne : Set (EuclideanSpace ℝ (Fin 1))) =
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} :=
  (rfl)

/-- Membership criterion for `ConvexBody.unitIntervalEuclideanFinOne`. -/
@[simp, grind =]
theorem mem_unitIntervalEuclideanFinOne {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitIntervalEuclideanFinOne ↔ x 0 ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Identification of `unitIntervalEuclideanFinOne` as the closed ball centered at `(1/2) • e₀`
with radius `1/2`. -/
theorem unitIntervalEuclideanFinOne_eq_closedBall :
    unitIntervalEuclideanFinOne =
      ConvexBody.closedBall (EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ))
        _ (by norm_num : (0 : ℝ) ≤ 1 / 2) :=
  ConvexBody.ext <| by
    rw [coe_unitIntervalEuclideanFinOne, coe_closedBall,
      unitIntervalEuclideanFinOne_eq_metricClosedBall]

/-- In `EuclideanSpace ℝ (Fin 1)`, the convex body `[0, 1]` has Steiner point `(1/2) • e₀`. -/
@[simp, grind =]
theorem steinerPoint_unitIntervalEuclideanFinOne :
    unitIntervalEuclideanFinOne.steinerPoint =
      EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) := by
  rw [unitIntervalEuclideanFinOne_eq_closedBall, steinerPoint_closedBall]

/-- Coordinate form of `ConvexBody.steinerPoint_unitIntervalEuclideanFinOne`: the unique coordinate
of `unitIntervalEuclideanFinOne.steinerPoint` is `1 / 2`. -/
@[grind =]
theorem steinerPoint_unitIntervalEuclideanFinOne_apply :
    unitIntervalEuclideanFinOne.steinerPoint 0 = (1 / 2 : ℝ) := by
  rw [steinerPoint_unitIntervalEuclideanFinOne, single_zero_eval]

/-- Concrete 1D benchmark: the distance between the Steiner points of `[0, 1]` and `{0}` in
`EuclideanSpace ℝ (Fin 1)` equals `1 / 2`. -/
theorem norm_steinerPoint_unitIntervalEuclideanFinOne_sub_singleton_zero :
    ‖unitIntervalEuclideanFinOne.steinerPoint -
        (ConvexBody.singleton (0 : EuclideanSpace ℝ (Fin 1))).steinerPoint‖ = (1 / 2 : ℝ) := by
  rw [steinerPoint_unitIntervalEuclideanFinOne, steinerPoint_singleton, sub_zero,
    PiLp.norm_single, Real.norm_eq_abs]
  norm_num

/-- The Hausdorff distance between `[0, 1]` and `{0}` in `EuclideanSpace ℝ (Fin 1)` equals `1`. -/
theorem dist_unitIntervalEuclideanFinOne_singleton_zero :
    dist unitIntervalEuclideanFinOne (ConvexBody.singleton (0 : EuclideanSpace ℝ (Fin 1))) = 1 := by
  rw [← hausdorffDist_coe, coe_unitIntervalEuclideanFinOne, coe_singleton]
  refine le_antisymm ?_ ?_
  · refine Metric.hausdorffDist_le_of_mem_dist zero_le_one ?_ ?_
    · intro x hx
      refine ⟨0, rfl, ?_⟩
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg, PiLp.zero_apply,
        Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      exact hx.2
    · intro y hy
      rw [mem_singleton_iff] at hy; subst hy
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · have he₁_mem : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∈
        {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1} := by simp
    have hinf : Metric.infDist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
        ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) = 1 := by
      rw [Metric.infDist_singleton, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
      norm_num
    have hne_top :
        Metric.hausdorffEDist ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Icc (0 : ℝ) 1})
          ({(0 : EuclideanSpace ℝ (Fin 1))} : Set (EuclideanSpace ℝ (Fin 1))) ≠ ⊤ :=
      @hausdorffEDist_ne_top _ _ _ unitIntervalEuclideanFinOne
        (ConvexBody.singleton (0 : EuclideanSpace ℝ (Fin 1)))
    exact le_trans (le_of_eq hinf.symm)
      (Metric.infDist_le_hausdorffDist_of_mem he₁_mem hne_top)

/-- The reflected interval `[-1, 0]` inside `EuclideanSpace ℝ (Fin 1)`, defined as the translate
`{-e₀} + [0, 1]`. -/
noncomputable def negUnitIntervalEuclideanFinOne : ConvexBody (EuclideanSpace ℝ (Fin 1)) :=
  ConvexBody.singleton (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) + unitIntervalEuclideanFinOne

/-- Definitional unfolding of `ConvexBody.negUnitIntervalEuclideanFinOne`. -/
theorem negUnitIntervalEuclideanFinOne_def :
    negUnitIntervalEuclideanFinOne =
      ConvexBody.singleton (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) +
        unitIntervalEuclideanFinOne :=
  (rfl)

/-- The Steiner point of `[-1, 0]` in `EuclideanSpace ℝ (Fin 1)` is `(-1/2) • e₀`. -/
@[simp, grind =]
theorem steinerPoint_negUnitIntervalEuclideanFinOne :
    negUnitIntervalEuclideanFinOne.steinerPoint =
      EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ) := by
  rw [negUnitIntervalEuclideanFinOne_def, steinerPoint_singleton_add,
    steinerPoint_unitIntervalEuclideanFinOne]
  ext i; fin_cases i; simp; norm_num

/-- The Hausdorff distance between `[0, 1]` and `[-1, 0]` in `EuclideanSpace ℝ (Fin 1)`
equals `1`. -/
theorem dist_unitIntervalEuclideanFinOne_negUnitIntervalEuclideanFinOne :
    dist unitIntervalEuclideanFinOne negUnitIntervalEuclideanFinOne = 1 := by
  refine le_antisymm ?_ ?_
  · have hadd : unitIntervalEuclideanFinOne =
        ConvexBody.singleton (0 : EuclideanSpace ℝ (Fin 1)) + unitIntervalEuclideanFinOne := by
      rw [singleton_zero, zero_add]
    rw [negUnitIntervalEuclideanFinOne_def]
    conv_lhs => lhs; rw [hadd]
    calc dist (singleton (0 : EuclideanSpace ℝ (Fin 1)) + unitIntervalEuclideanFinOne)
          (singleton (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) + unitIntervalEuclideanFinOne)
        ≤ dist (singleton (0 : EuclideanSpace ℝ (Fin 1)))
            (singleton (-EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) +
          dist unitIntervalEuclideanFinOne unitIntervalEuclideanFinOne := dist_add_add_le _ _ _ _
      _ = 1 := by
          rw [dist_self, add_zero, isometry_singleton.dist_eq, dist_zero_left, norm_neg,
            PiLp.norm_single, Real.norm_eq_abs]
          norm_num
  · have hlip := norm_steinerPoint_sub_le_euclidean (m := 1) unitIntervalEuclideanFinOne
      negUnitIntervalEuclideanFinOne
    rw [hausdorffDist_coe, Nat.cast_one, one_mul, steinerPoint_unitIntervalEuclideanFinOne,
      steinerPoint_negUnitIntervalEuclideanFinOne] at hlip
    have hnorm : ‖EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) -
        EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ)‖ = 1 := by
      have hsub : EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) -
          EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ) =
          EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
        ext i; fin_cases i; simp; norm_num
      rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
      norm_num
    linarith

/-- Sharpness of `ConvexBody.norm_steinerPoint_sub_le` in dimension `1`: on `[0, 1]` and `[-1, 0]`
in `EuclideanSpace ℝ (Fin 1)`, both sides equal `1`. -/
theorem norm_steinerPoint_unitIntervalEuclideanFinOne_sub_neg :
    ‖unitIntervalEuclideanFinOne.steinerPoint - negUnitIntervalEuclideanFinOne.steinerPoint‖ =
      (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) *
        dist unitIntervalEuclideanFinOne negUnitIntervalEuclideanFinOne := by
  rw [finrank_euclideanSpace_fin, Nat.cast_one, one_mul,
    dist_unitIntervalEuclideanFinOne_negUnitIntervalEuclideanFinOne,
    steinerPoint_unitIntervalEuclideanFinOne, steinerPoint_negUnitIntervalEuclideanFinOne]
  have hsub : EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ) -
      EuclideanSpace.single (0 : Fin 1) (-1 / 2 : ℝ) =
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext i; fin_cases i; simp; norm_num
  rw [hsub, PiLp.norm_single, Real.norm_eq_abs]
  norm_num

end EuclideanOneBenchmark

end ConvexBody

end
