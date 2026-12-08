/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.SharpSobolev.SphereVolume
public import TauCeti.Analysis.PDE.Yamabe.SphereConstant
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1

import PaperLib.Analysis.Sobolev.SharpSobolev.Bliss
import PaperLib.Analysis.Sobolev.SharpSobolev.PolyaSzego
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Sharp Sobolev Inequality on the Unit Round Sphere

Let `E` be a real inner product space of dimension `n + 1` with `n > 2`, and let
`S = Metric.sphere (0 : E) 1` carry the unit round metric (`TauCeti.sphereRoundMetric`), with
Riemannian volume measure `dV = riemannianVolume (𝓡 n) S` and normalized probability measure
`sphereProbMeasure n E = ENNReal.ofReal (riemannianTotalVolume (𝓡 n) S)⁻¹ • dV`.

Writing `p = TauCeti.Yamabe.criticalExponent n = 2n / (n - 2)` and
`Y(Sⁿ) = TauCeti.Yamabe.sphereYamabeConstant n = n (n - 1) |Sⁿ| ^ (2 / n)`, this module combines
Euclidean Pólya–Szegő symmetrization (`PolyaSzego`), the 1D Bliss–Talenti inequality
(`Bliss`), and stereographic conformal energy pullback (`SphereVolume`) to establish:

1. **Classical sharp Sobolev inequality on `Sⁿ` (`C¹` and `C^∞`)**:
   `((∫ |u| ^ p dμ) ^ (1 / p)) ^ 2 ≤ ∫ u² dμ + (4 / (n (n - 2))) ∫ ‖∇u‖² dμ`,
   together with its unnormalized Riemannian volume form and the Euclidean sharp Sobolev
   inequality for compactly supported Lipschitz functions.
2. **Extension to `SobolevH1 (𝓡 n) S`**: every `u ∈ H¹(Sⁿ)` belongs to `L^{p}(dV)` and
   `L^{p}(μ)`, satisfies the sharp Sobolev inequality with `SobolevH1.dirichletForm u u`,
   and embeds continuously into `L^{p}(Sⁿ)`.
3. **Continuity of critical `L^p` functionals on `H¹(Sⁿ)`**: continuity of
   `u ↦ eLpNorm (toLp u) (ENNReal.ofReal p) dV`, `u ↦ ∫ |toLp u| ^ p dV`, and
   `u ↦ ∫ g x * |toLp u x| ^ p dV` (and their probability-measure counterparts) for every
   continuous `g : Sⁿ → ℝ`.
4. **Constant-function equality witness**: every constant smooth function attains equality in the
   spherical sharp Sobolev inequality. (The antipodal two-bubble optimality witness for
   `c < 2 ^ (-2 / n)` lives in `PaperLib.Analysis.Sobolev.SharpSobolev.SphereOptimality`.)

## Main declarations

* `TauCeti.sphereProbMeasure`, `TauCeti.sphereProbMeasure_def`,
  `TauCeti.isProbabilityMeasure_sphereProbMeasure`, `TauCeti.integral_sphereProbMeasure`
* `TauCeti.Yamabe.sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral_fderiv_sq`
* `TauCeti.Yamabe.sharpSobolev_sphere_contMDiff_volume`,
  `TauCeti.Yamabe.sharpSobolev_sphere_contMDiff_prob`,
  `TauCeti.Yamabe.sharpSobolev_sphere_smooth_prob`,
  `TauCeti.Yamabe.sharpSobolev_sphere_const_eq`
* `TauCeti.Yamabe.memLp_criticalExponent_toLp_sphere`,
  `TauCeti.Yamabe.memLp_criticalExponent_toLp_sphereProb`,
  `TauCeti.Yamabe.sharpSobolev_sphere_H1_volume`,
  `TauCeti.Yamabe.sharpSobolev_sphere_H1_prob`
* `TauCeti.Yamabe.continuous_eLpNorm_criticalExponent_sphere`,
  `TauCeti.Yamabe.continuous_integral_abs_rpow_criticalExponent_sphere`,
  `TauCeti.Yamabe.continuous_integral_mul_abs_rpow_criticalExponent_sphere`,
  `TauCeti.Yamabe.continuous_integral_mul_abs_rpow_criticalExponent_sphereProb`
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal

namespace TauCeti

/-! ### Normalized probability measure on the unit round sphere -/

section ProbMeasure

/-- Every `(n + 1)`-dimensional real inner product space has a nonempty unit sphere. -/
theorem nonempty_unitSphere (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (finrank ℝ E = n + 1)] : Nonempty (sphere (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Fact.out (p := finrank ℝ E = n + 1)]; omega)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  exact ⟨⟨‖v₀‖⁻¹ • v₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]⟩⟩

variable (n : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (finrank ℝ E = n + 1)]

/-- The **normalized uniform probability measure** on the unit round sphere `Sⁿ ⊆ E`,
rescaling `riemannianVolume (𝓡 n) (sphere (0 : E) 1)` by the reciprocal of its total volume. -/
def sphereProbMeasure : Measure (sphere (0 : E) 1) :=
  ENNReal.ofReal (riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1))⁻¹ •
    riemannianVolume (𝓡 n) (sphere (0 : E) 1)

/-- Unfolding lemma for `TauCeti.sphereProbMeasure`. -/
theorem sphereProbMeasure_def :
    sphereProbMeasure n E =
      ENNReal.ofReal (riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1))⁻¹ •
        riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
  (rfl)

/-- `sphereProbMeasure n E` is a probability measure on `sphere (0 : E) 1`. -/
instance isProbabilityMeasure_sphereProbMeasure :
    IsProbabilityMeasure (sphereProbMeasure n E) := by
  have : Nonempty (sphere (0 : E) 1) := nonempty_unitSphere n E
  have hpos : 0 < riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) := riemannianTotalVolume_pos
  refine ⟨?_⟩
  rw [sphereProbMeasure_def, smul_apply, smul_eq_mul, ← ofReal_riemannianTotalVolume,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Integrating against `sphereProbMeasure n E` divides the Riemannian volume integral by
`riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1)`. -/
theorem integral_sphereProbMeasure (f : sphere (0 : E) 1 → ℝ) :
    ∫ x, f x ∂sphereProbMeasure n E =
      (riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1))⁻¹ *
        ∫ x, f x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  have : Nonempty (sphere (0 : E) 1) := nonempty_unitSphere n E
  have hpos : 0 < riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1) := riemannianTotalVolume_pos
  rw [sphereProbMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le),
    smul_eq_mul]

/-- The integral of `f` against `sphereProbMeasure n E` equals its volume integral divided by
`roundSphereVolume n` for `n > 0`. -/
theorem integral_sphereProbMeasure_eq_div_roundSphereVolume (hn : 0 < n)
    (f : sphere (0 : E) 1 → ℝ) :
    ∫ x, f x ∂sphereProbMeasure n E =
      (roundSphereVolume n)⁻¹ * ∫ x, f x ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  rw [integral_sphereProbMeasure, riemannianTotalVolume_sphere hn]

end ProbMeasure

namespace Yamabe

/-! ### Euclidean sharp Sobolev inequality for compactly supported Lipschitz functions -/

/-- **Sharp Euclidean Sobolev inequality for compactly supported Lipschitz functions.**
In dimension `n > 2`, every compactly supported `K`-Lipschitz function `u : F → ℝ` satisfies
`Y(Sⁿ) (∫ |u| ^ pₙ) ^ (2 / pₙ) ≤ aₙ ∫ ‖fderiv ℝ u‖²`. -/
theorem sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral_fderiv_sq
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (hn : 2 < finrank ℝ F) {K : ℝ≥0} {u : F → ℝ}
    (hu : LipschitzWith K u) (huc : HasCompactSupport u) :
    sphereYamabeConstant (finrank ℝ F) *
        (∫ x, |u x| ^ criticalExponent (finrank ℝ F)) ^
          (2 / criticalExponent (finrank ℝ F)) ≤
      conformalCoefficient (finrank ℝ F) * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  set n := finrank ℝ F
  have hn1 : 1 ≤ n := by omega
  have hp : 0 < criticalExponent n := criticalExponent_pos hn
  have ha : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) hn1
  obtain ⟨e₀, he₀⟩ := exists_norm_eq F zero_le_one
  let v : F → ℝ := fun x ↦ |u x|
  have hv_lip : LipschitzWith K v := by
    have habs : LipschitzWith 1 (abs : ℝ → ℝ) :=
      LipschitzWith.of_dist_le_mul fun a b ↦ by
        simpa [Real.dist_eq] using abs_abs_sub_abs_le a b
    simpa only [one_mul, Function.comp_def] using habs.comp hu
  have hv_cs : HasCompactSupport v := huc.comp_left abs_zero
  have hv_nn : ∀ x, 0 ≤ v x := fun x ↦ abs_nonneg (u x)
  obtain ⟨R, _, hR⟩ := exists_radialProfile_eq_zero_of_le he₀ hv_cs
  have hbliss := sphereYamabeConstant_mul_radial_rpow_le hn
    (lipschitzWith_radialProfile he₀ hv_lip) (fun r _ ↦ radialProfile_nonneg e₀ v r) hR
  have hlhs : roundSphereVolume (n - 1) *
        ∫ r in Ioi (0 : ℝ), radialProfile e₀ v r ^ criticalExponent n * r ^ (n - 1) =
      ∫ x, |u x| ^ criticalExponent n := by
    rw [← integral_toReal_schwarzRearrangement_rpow_eq_roundSphereVolume_mul hn1 he₀ v,
      integral_toReal_schwarzRearrangement_rpow hv_lip.continuous hv_nn hv_cs hp]
  have hps := roundSphereVolume_mul_integral_deriv_radialProfile_sq_le hn1 he₀ hv_lip hv_cs
  have hgrad_le : ∫ x, ‖fderiv ℝ v x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
    have hint_fderiv (w : F → ℝ) (hw : LipschitzWith K w) (hwc : HasCompactSupport w) :
        Integrable (fun x ↦ ‖fderiv ℝ w x‖ ^ 2) volume := by
      obtain ⟨R₀, hR₀⟩ := hwc.isCompact.isBounded.subset_closedBall (0 : F)
      have hdom : Integrable ((closedBall (0 : F) (max R₀ 0 + 1)).indicator
          (fun _ ↦ ((K : ℝ) ^ 2))) volume :=
        (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
          measurableSet_closedBall
      refine hdom.mono' ((measurable_fderiv ℝ w).norm.pow_const 2).aestronglyMeasurable
        (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hx : x ∈ closedBall (0 : F) (max R₀ 0 + 1)
      · rw [indicator_of_mem hx]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hw) 2
      · rw [indicator_of_notMem hx]
        have hloc : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
          exact image_eq_zero_of_notMem_tsupport fun hmem ↦ by
            have hle := mem_closedBall_zero_iff.mp (hR₀ hmem)
            linarith [le_max_left R₀ 0]
        rw [hloc.fderiv_eq, fderiv_const_apply, norm_zero, zero_pow two_ne_zero]
    refine integral_mono (hint_fderiv v hv_lip hv_cs) (hint_fderiv u hu huc) fun x ↦ ?_
    by_cases hdu : DifferentiableAt ℝ u x
    · rcases lt_trichotomy (u x) 0 with hlt | heq | hgt
      · have hloc : v =ᶠ[𝓝 x] -u := by
          filter_upwards [(hu.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hlt] with y hy
          exact abs_of_neg hy
        rw [hloc.fderiv_eq, fderiv_neg, norm_neg]
      · have hmin : IsLocalMin v x := Filter.Eventually.of_forall fun y ↦ by
          change |u x| ≤ |u y|; rw [heq, abs_zero]; exact abs_nonneg _
        rw [hmin.fderiv_eq_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · have hloc : v =ᶠ[𝓝 x] u := by
          filter_upwards [(hu.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt] with y hy
          exact abs_of_pos hy
        rw [hloc.fderiv_eq]
    · by_cases hdv : DifferentiableAt ℝ v x
      · have hux0 : u x = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hloc : u =ᶠ[𝓝 x] -v := by
              filter_upwards [(hu.continuous.isOpen_preimage _ isOpen_Iio).mem_nhds hlt] with y hy
              simp [v, abs_of_neg hy]
            exact hdu (hdv.neg.congr_of_eventuallyEq hloc)
          · have hloc : u =ᶠ[𝓝 x] v := by
              filter_upwards [(hu.continuous.isOpen_preimage _ isOpen_Ioi).mem_nhds hgt] with y hy
              simp [v, abs_of_pos hy]
            exact hdu (hdv.congr_of_eventuallyEq hloc)
        have hmin : IsLocalMin v x := Filter.Eventually.of_forall fun y ↦ by
          change |u x| ≤ |u y|; rw [hux0, abs_zero]; exact abs_nonneg _
        rw [hmin.fderiv_eq_zero, norm_zero, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [fderiv_zero_of_not_differentiableAt hdv, norm_zero, zero_pow two_ne_zero]
        exact sq_nonneg _
  rw [hlhs] at hbliss
  calc sphereYamabeConstant n * (∫ x, |u x| ^ criticalExponent n) ^ (2 / criticalExponent n)
      ≤ conformalCoefficient n * (roundSphereVolume (n - 1) *
          ∫ r in Ioi (0 : ℝ), deriv (radialProfile e₀ v) r ^ 2 * r ^ (n - 1)) := by
        simpa only [mul_assoc] using hbliss
    _ ≤ conformalCoefficient n * ∫ x, ‖fderiv ℝ v x‖ ^ 2 := by gcongr
    _ ≤ conformalCoefficient n * ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by gcongr

/-! ### Classical sharp Sobolev inequality on the unit round sphere (`C¹` and `C^∞`) -/

section SphereClassical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private theorem sphereYamabeConstant_div_conformalCoefficient (hn : 2 < n) :
    sphereYamabeConstant n / conformalCoefficient n =
      ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) := by
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
  rw [sphereYamabeConstant_def, conformalCoefficient_def]; field_simp

private theorem exists_lipschitzWith_of_contDiff_hasCompactSupport
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  obtain ⟨C, hC⟩ := (hf.continuous_fderiv one_ne_zero).norm.bounded_above_of_compact_support
    (hfc.fderiv ℝ).norm
  refine ⟨C.toNNReal,
    lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero) fun x ↦ ?_⟩
  exact Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans (hC 0)) |>.mpr
    (by simpa only [coe_nnNorm, Real.norm_of_nonneg (norm_nonneg _)] using hC x)

/-- Algebra converting the unnormalized spherical Sobolev bound into the normalized probability
measure bound. -/
private theorem sharpSobolev_prob_of_volume (hn : 2 < n) {Ip I2 Ig : ℝ} (hIp : 0 ≤ Ip)
    (hvol : ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) *
        Ip ^ (2 / criticalExponent n) ≤ Ig + ((n : ℝ) * (n - 2) / 4) * I2) :
    (((roundSphereVolume n)⁻¹ * Ip) ^ (1 / criticalExponent n)) ^ 2 ≤
      (roundSphereVolume n)⁻¹ * I2 +
        (4 / ((n : ℝ) * ((n : ℝ) - 2))) * ((roundSphereVolume n)⁻¹ * Ig) := by
  set p := criticalExponent n
  set V := roundSphereVolume n
  have hV : 0 < V := roundSphereVolume_pos n
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hcoeff : 0 < (n : ℝ) * (n - 2) / 4 := by positivity
  have hpow_lhs : ((V⁻¹ * Ip) ^ (1 / p)) ^ 2 = V⁻¹ * V ^ (2 / (n : ℝ)) * Ip ^ (2 / p) := by
    rw [← Real.rpow_natCast (_ ^ (1 / p)) 2,
      ← Real.rpow_mul (mul_nonneg (inv_nonneg.mpr hV.le) hIp),
      show (1 / p) * (2 : ℕ) = 2 / p by push_cast; ring,
      Real.mul_rpow (inv_nonneg.mpr hV.le) hIp, Real.inv_rpow hV.le, ← Real.rpow_neg hV.le,
      ← Real.rpow_neg_one, ← Real.rpow_add hV]
    congr 2; rw [two_div_criticalExponent]
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring
  rw [hpow_lhs]
  have hmul : V⁻¹ * V ^ (2 / (n : ℝ)) * Ip ^ (2 / p) =
      (V⁻¹ * ((n : ℝ) * (n - 2) / 4)⁻¹) *
        (((n : ℝ) * (n - 2) / 4) * V ^ (2 / (n : ℝ)) * Ip ^ (2 / p)) := by
    field_simp [hcoeff.ne', hV.ne']
  rw [hmul]
  calc (V⁻¹ * ((n : ℝ) * (n - 2) / 4)⁻¹) *
        (((n : ℝ) * (n - 2) / 4) * V ^ (2 / (n : ℝ)) * Ip ^ (2 / p))
      ≤ (V⁻¹ * ((n : ℝ) * (n - 2) / 4)⁻¹) * (Ig + ((n : ℝ) * (n - 2) / 4) * I2) :=
        mul_le_mul_of_nonneg_left hvol (by positivity)
    _ = V⁻¹ * I2 + (4 / ((n : ℝ) * ((n : ℝ) - 2))) * (V⁻¹ * Ig) := by
        have h1 : (n : ℝ) ≠ 0 := by linarith
        have h2 : (n : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hV.ne']; ring

/-- **Sharp Sobolev inequality on the unit round sphere (Riemannian volume form, `C¹`).**
For `n > 2` and every `C¹` function `u : Sⁿ → ℝ`,
`((n (n - 2) / 4) * |Sⁿ| ^ (2 / n)) * (∫ |u| ^ pₙ dV) ^ (2 / pₙ) ≤
  ∫ ‖∇u‖² dV + (n (n - 2) / 4) * ∫ u² dV`. -/
theorem sharpSobolev_sphere_contMDiff_volume (hn : 2 < n) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) *
        (∫ x, |u x| ^ criticalExponent n ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^
          (2 / criticalExponent n) ≤
      ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) +
        ((n : ℝ) * (n - 2) / 4) *
          ∫ x, u x ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  obtain ⟨v⟩ := nonempty_unitSphere n E
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, one_pos, one_lt_two⟩
  set p := criticalExponent n
  have ha : 0 < conformalCoefficient n := conformalCoefficient_pos hn
  have hYdiv := sphereYamabeConstant_div_conformalCoefficient hn
  have hstep : ∀ᶠ R : ℝ in atTop,
      ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) *
          (∫ y, |χ (R⁻¹ • y) * bubble 1 0 y *
            u (equatorialStereoInv n v y)| ^ p) ^ (2 / p) ≤
        ∫ y, ‖fderiv ℝ (fun z ↦ χ (R⁻¹ • z) * bubble 1 0 z *
          u (equatorialStereoInv n v z)) y‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le one_pos hR
    let w : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ χ (R⁻¹ • z) * bubble 1 0 z * u (equatorialStereoInv n v z)
    have hw_c1 : ContDiff ℝ 1 w :=
      ((((χ.contDiff : ContDiff ℝ ∞ χ).of_le (by simp)).comp (contDiff_const_smul R⁻¹)).mul
        (contDiff_bubble 1 0)).mul
        (hu.comp ((contMDiff_equatorialStereoInv n v).of_le le_top)).contDiff
    have hw_cs : HasCompactSupport w :=
      ((χ.hasCompactSupport.comp_smul (inv_ne_zero hR0.ne')).mul_right).mul_right
    obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiff_hasCompactSupport hw_c1 hw_cs
    have hsob := sphereYamabeConstant_mul_rpow_le_conformalCoefficient_mul_integral_fderiv_sq
      (F := EuclideanSpace ℝ (Fin n)) (by rw [finrank_euclideanSpace_fin]; exact hn) hK hw_cs
    rw [finrank_euclideanSpace_fin] at hsob
    rw [← hYdiv, div_mul_eq_mul_div, div_le_iff₀ ha, mul_comm _ (conformalCoefficient n)]
    exact hsob
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) *
        (∫ y, |χ (R⁻¹ • y) * bubble 1 0 y * u (equatorialStereoInv n v y)| ^ p) ^ (2 / p))
      atTop (𝓝 (((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) *
        (∫ x, |u x| ^ p ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / p))) :=
    (((Real.continuous_rpow_const (div_nonneg zero_le_two (criticalExponent_pos hn).le)).tendsto
      _).comp (tendsto_integral_abs_rpow_cutoff_bubble_mul hn v χ hu.continuous)).const_mul _
  have hlim_rhs := tendsto_integral_norm_fderiv_cutoff_bubble_mul_sq hn v χ hu
  have hle := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs hstep
  have hint1 : Integrable (fun x ↦ ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
    (Manifold.continuous_norm_sq_mgradient hu).integrable_of_compactSpace
  have hint2 : Integrable (fun x ↦ ((n : ℝ) * (n - 2) / 4) * u x ^ 2)
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
    (continuous_const.mul (hu.continuous.pow 2)).integrable_of_compactSpace
  rwa [integral_add hint1 hint2, integral_const_mul] at hle

/-- **Classical sharp Sobolev inequality on the unit round sphere (probability measure, `C¹`).**
For `n > 2` and every `C¹` function `u : Sⁿ → ℝ`, with `μ = sphereProbMeasure n E`:
`((∫ |u| ^ pₙ dμ) ^ (1 / pₙ)) ^ 2 ≤ ∫ u² dμ + (4 / (n (n - 2))) * ∫ ‖∇u‖² dμ`. -/
theorem sharpSobolev_sphere_contMDiff_prob (hn : 2 < n) {u : sphere (0 : E) 1 → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ) 1 u) :
    ((∫ x, |u x| ^ criticalExponent n ∂sphereProbMeasure n E) ^
        (1 / criticalExponent n)) ^ 2 ≤
      ∫ x, u x ^ 2 ∂sphereProbMeasure n E +
        (4 / ((n : ℝ) * ((n : ℝ) - 2))) *
          ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂sphereProbMeasure n E := by
  rw [integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
    integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
    integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega)]
  exact sharpSobolev_prob_of_volume hn
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (sharpSobolev_sphere_contMDiff_volume hn hu)

/-- **Classical sharp Sobolev inequality on the unit round sphere (smooth functions, `C^∞`).** -/
theorem sharpSobolev_sphere_smooth_prob (hn : 2 < n)
    (u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯) :
    ((∫ x, |u x| ^ criticalExponent n ∂sphereProbMeasure n E) ^
        (1 / criticalExponent n)) ^ 2 ≤
      ∫ x, u x ^ 2 ∂sphereProbMeasure n E +
        (4 / ((n : ℝ) * ((n : ℝ) - 2))) *
          ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂sphereProbMeasure n E :=
  sharpSobolev_sphere_contMDiff_prob hn (u.contMDiff.of_le (by simp))

/-- **Constant-function equality witness**: any constant smooth function `u ≡ c` attains equality
in the classical sharp Sobolev inequality on the unit round sphere. -/
theorem sharpSobolev_sphere_const_eq (hn : 2 < n) (c : ℝ) :
    let u : C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯ := ContMDiffMap.const c
    ((∫ x, |u x| ^ criticalExponent n ∂sphereProbMeasure n E) ^
        (1 / criticalExponent n)) ^ 2 =
      ∫ x, u x ^ 2 ∂sphereProbMeasure n E +
        (4 / ((n : ℝ) * ((n : ℝ) - 2))) *
          ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂sphereProbMeasure n E := by
  intro u
  have hp : 0 < criticalExponent n := criticalExponent_pos hn
  have hu_val : ∀ x, u x = c := fun _ ↦ rfl
  have hgrad : ∫ x, ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂sphereProbMeasure n E = 0 := by
    have h0 :
        (fun x : sphere (0 : E) 1 ↦ ‖Manifold.mgradient (𝓡 n) u x‖ ^ 2) = fun _ ↦ 0 :=
      funext fun x ↦ by
        change ‖Manifold.mgradient (𝓡 n) (fun _ ↦ c) x‖ ^ 2 = 0
        rw [Manifold.mgradient_const]; simp
    rw [h0, integral_zero]
  simp_rw [hu_val]
  rw [hgrad, mul_zero, add_zero, integral_const, integral_const, probReal_univ, one_smul, one_smul,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one, sq_abs]

end SphereClassical

/-! ### Extension to `SobolevH1 (𝓡 n) S` and Continuity of Critical `L^p` Functionals -/

section SphereH1

open TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]

private theorem exists_seq_ofSmooth_tendsto_sphere (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    ∃ s : ℕ → C^∞⟮𝓡 n, sphere (0 : E) 1; ℝ⟯,
      Tendsto (fun k ↦ SobolevH1.ofSmooth (s k)) atTop (𝓝 u) := by
  have hmem : u ∈ closure (range (SobolevH1.ofSmooth (I := 𝓡 n) (M := sphere (0 : E) 1))) := by
    rw [SobolevH1.denseRange_ofSmooth.closure_eq]; exact mem_univ u
  obtain ⟨f, hf, hlim⟩ := mem_closure_iff_seq_limit.1 hmem
  choose s hs using hf
  exact ⟨s, by simpa only [hs] using hlim⟩

/-- Sharp `eLpNorm` bound for `SobolevH1.toLp u` in `L^{pₙ}(dV)` on the round sphere. -/
private theorem eLpNorm_criticalExponent_toLp_le_aux (hn : 2 < n)
    (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal (criticalExponent n))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ≤
      ENNReal.ofReal (Real.sqrt
        ((((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)))⁻¹ *
          (SobolevH1.dirichletForm u u +
            ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp u‖ ^ 2))) := by
  set p := criticalExponent n
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  set α : ℝ := ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ))
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := criticalExponent_pos hn
  have hα : 0 < α := by have := roundSphereVolume_pos n; positivity
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  obtain ⟨s, hs⟩ := exists_seq_ofSmooth_tendsto_sphere u
  have hL2 : Tendsto (fun k ↦ SobolevH1.toLp (SobolevH1.ofSmooth (s k))) atTop
      (𝓝 (SobolevH1.toLp u)) := (SobolevH1.toLp.continuous.tendsto u).comp hs
  obtain ⟨φ, hφ, hae_sub⟩ := (tendstoInMeasure_of_tendsto_Lp hL2).exists_seq_tendsto_ae
  have hae_s :
      ∀ᵐ x ∂μ, Tendsto (fun k ↦ s (φ k) x) atTop (𝓝 (SobolevH1.toLp u x)) := by
    have hall :
        ∀ᵐ x ∂μ, ∀ k, SobolevH1.toLp (SobolevH1.ofSmooth (s (φ k))) x = s (φ k) x :=
      ae_all_iff.2 fun k ↦ SobolevH1.toLp_ofSmooth_ae_eq (s (φ k))
    filter_upwards [hae_sub, hall] with x hx hk
    exact hx.congr hk
  have hfatou : eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ ≤
      atTop.liminf (fun k ↦
        eLpNorm (s (φ k) : sphere (0 : E) 1 → ℝ) (ENNReal.ofReal p) μ) :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ (map_continuous (s (φ k))).aestronglyMeasurable)
      (SobolevH1.toLp u) (Lp.aestronglyMeasurable _) hae_s
  let E_H1 (w : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) : ℝ :=
    α⁻¹ * (SobolevH1.dirichletForm w w + ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp w‖ ^ 2)
  have hterm (k : ℕ) :
      eLpNorm (s (φ k) : sphere (0 : E) 1 → ℝ) (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (Real.sqrt (E_H1 (SobolevH1.ofSmooth (s (φ k))))) := by
    have hmem : MemLp (s (φ k) : sphere (0 : E) 1 → ℝ) (ENNReal.ofReal p) μ :=
      (map_continuous (s (φ k))).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hptop, ENNReal.toReal_ofReal hp.le]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have hsob : α * (∫ x, |s (φ k) x| ^ p ∂μ) ^ (2 / p) ≤
        ∫ x, ‖Manifold.mgradient (𝓡 n) (s (φ k)) x‖ ^ 2 ∂μ +
          ((n : ℝ) * (n - 2) / 4) * ∫ x, (s (φ k) x) ^ 2 ∂μ :=
      sharpSobolev_sphere_contMDiff_volume hn ((s (φ k)).contMDiff.of_le (by simp))
    have hD : SobolevH1.dirichletForm (SobolevH1.ofSmooth (s (φ k)))
        (SobolevH1.ofSmooth (s (φ k))) =
        ∫ x, ‖Manifold.mgradient (𝓡 n) (s (φ k)) x‖ ^ 2 ∂μ := by
      rw [SobolevH1.dirichletForm_ofSmooth]; simp only [real_inner_self_eq_norm_sq]; rfl
    have hL : ‖SobolevH1.toLp (SobolevH1.ofSmooth (s (φ k)))‖ ^ 2 =
        ∫ x, (s (φ k) x) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, SobolevH1.inner_toLp_ofSmooth]; simp only [sq]; rfl
    dsimp only [E_H1]; rw [hD, hL]
    have hnn : 0 ≤ ∫ x, |s (φ k) x| ^ p ∂μ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
    have hsq : ((∫ x, ‖s (φ k) x‖ ^ p ∂μ) ^ p⁻¹) ^ 2 =
        (∫ x, |s (φ k) x| ^ p ∂μ) ^ (2 / p) := by
      simp only [Real.norm_eq_abs]
      rw [← Real.rpow_natCast (_ ^ p⁻¹) 2, ← Real.rpow_mul hnn,
        show p⁻¹ * (2 : ℕ) = 2 / p by push_cast; ring]
    rw [hsq, inv_mul_eq_div, le_div_iff₀' hα]
    exact hsob
  have hDlim : Tendsto (fun k ↦ SobolevH1.dirichletForm (SobolevH1.ofSmooth (s (φ k)))
      (SobolevH1.ofSmooth (s (φ k)))) atTop (𝓝 (SobolevH1.dirichletForm u u)) :=
    ((SobolevH1.dirichletForm.continuous₂.comp
      (continuous_id.prodMk continuous_id)).tendsto u).comp (hs.comp hφ.tendsto_atTop)
  have hLlim : Tendsto (fun k ↦ ‖SobolevH1.toLp (SobolevH1.ofSmooth (s (φ k)))‖ ^ 2) atTop
      (𝓝 (‖SobolevH1.toLp u‖ ^ 2)) :=
    ((hL2.comp hφ.tendsto_atTop).norm).pow 2
  have hRHS_lim : Tendsto (fun k ↦ ENNReal.ofReal (Real.sqrt (E_H1
        (SobolevH1.ofSmooth (s (φ k)))))) atTop (𝓝 (ENNReal.ofReal (Real.sqrt (E_H1 u)))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_sqrt.tendsto _).comp ((hDlim.add (hLlim.const_mul _)).const_mul _))
  refine hfatou.trans ?_
  calc atTop.liminf (fun k ↦ eLpNorm (s (φ k) : sphere (0 : E) 1 → ℝ) (ENNReal.ofReal p) μ)
      ≤ atTop.liminf (fun k ↦
          ENNReal.ofReal (Real.sqrt (E_H1 (SobolevH1.ofSmooth (s (φ k)))))) :=
        liminf_le_liminf (.of_forall hterm)
    _ = ENNReal.ofReal (Real.sqrt (E_H1 u)) := hRHS_lim.liminf_eq

/-- Every `u ∈ H¹(Sⁿ)` (`n > 2`) belongs to `L^{pₙ}(dV)` on the unit round sphere. -/
theorem memLp_criticalExponent_toLp_sphere (hn : 2 < n)
    (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    MemLp (SobolevH1.toLp u) (ENNReal.ofReal (criticalExponent n))
      (riemannianVolume (𝓡 n) (sphere (0 : E) 1)) :=
  memLp_iff.mpr ((eLpNorm_criticalExponent_toLp_le_aux hn u).trans_lt ENNReal.ofReal_lt_top)

/-- Every `u ∈ H¹(Sⁿ)` (`n > 2`) belongs to `L^{pₙ}(sphereProbMeasure n E)`. -/
theorem memLp_criticalExponent_toLp_sphereProb (hn : 2 < n)
    (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    MemLp (SobolevH1.toLp u) (ENNReal.ofReal (criticalExponent n)) (sphereProbMeasure n E) :=
  (memLp_criticalExponent_toLp_sphere hn u).smul_measure ENNReal.ofReal_ne_top

/-- **Sharp Sobolev inequality on `H¹(Sⁿ)` (Riemannian volume form).**
For `n > 2` and every `u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)`,
`((n (n - 2) / 4) * |Sⁿ| ^ (2 / n)) * (∫ |toLp u| ^ pₙ dV) ^ (2 / pₙ) ≤
  dirichletForm u u + (n (n - 2) / 4) * ∫ (toLp u)² dV`. -/
theorem sharpSobolev_sphere_H1_volume (hn : 2 < n)
    (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)) *
        (∫ x, |SobolevH1.toLp u x| ^ criticalExponent n
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) ^ (2 / criticalExponent n) ≤
      SobolevH1.dirichletForm u u +
        ((n : ℝ) * (n - 2) / 4) *
          ∫ x, (SobolevH1.toLp u x) ^ 2 ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) := by
  set p := criticalExponent n
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  set α : ℝ := ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ))
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < p := criticalExponent_pos hn
  have hα : 0 < α := by have := roundSphereVolume_pos n; positivity
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hle : eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (Real.sqrt (α⁻¹ * (SobolevH1.dirichletForm u u +
        ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp u‖ ^ 2))) :=
    eLpNorm_criticalExponent_toLp_le_aux hn u
  have hmem : MemLp (SobolevH1.toLp u) (ENNReal.ofReal p) μ :=
    memLp_criticalExponent_toLp_sphere hn u
  rw [hmem.eLpNorm_eq_integral_rpow_norm hp0 hptop, ENNReal.toReal_ofReal hp.le] at hle
  have hreal : (∫ x, ‖SobolevH1.toLp u x‖ ^ p ∂μ) ^ p⁻¹ ≤
      Real.sqrt (α⁻¹ * (SobolevH1.dirichletForm u u +
        ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp u‖ ^ 2)) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).1 hle
  have hnn : 0 ≤ ∫ x, |SobolevH1.toLp u x| ^ p ∂μ :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrhs_nn : 0 ≤ α⁻¹ * (SobolevH1.dirichletForm u u +
      ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp u‖ ^ 2) :=
    mul_nonneg (inv_nonneg.mpr hα.le)
      (add_nonneg (SobolevH1.dirichletForm_self_nonneg u) (by positivity))
  have hsq : ((∫ x, |SobolevH1.toLp u x| ^ p ∂μ) ^ p⁻¹) ^ 2 ≤
      α⁻¹ * (SobolevH1.dirichletForm u u +
        ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp u‖ ^ 2) := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hnn _)
      (by simpa only [Real.norm_eq_abs] using hreal) 2
    rwa [Real.sq_sqrt hrhs_nn] at h1
  have hpow : ((∫ x, |SobolevH1.toLp u x| ^ p ∂μ) ^ p⁻¹) ^ 2 =
      (∫ x, |SobolevH1.toLp u x| ^ p ∂μ) ^ (2 / p) := by
    rw [← Real.rpow_natCast (_ ^ p⁻¹) 2, ← Real.rpow_mul hnn,
      show p⁻¹ * (2 : ℕ) = 2 / p by push_cast; ring]
  have hL2 : ‖SobolevH1.toLp u‖ ^ 2 = ∫ x, (SobolevH1.toLp u x) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [RCLike.inner_apply, conj_trivial, sq]; rfl
  rw [hpow, hL2, inv_mul_eq_div, le_div_iff₀' hα] at hsq
  exact hsq

/-- **Sharp Sobolev inequality on `H¹(Sⁿ)` (normalized probability measure).**
For `n > 2`, `u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)`, and `μ = sphereProbMeasure n E`:
`((∫ |toLp u| ^ pₙ dμ) ^ (1 / pₙ)) ^ 2 ≤ ∫ (toLp u)² dμ +
  (4 / (n (n - 2))) * (dirichletForm u u / riemannianTotalVolume (𝓡 n) S)`. -/
theorem sharpSobolev_sphere_H1_prob (hn : 2 < n)
    (u : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    ((∫ x, |SobolevH1.toLp u x| ^ criticalExponent n ∂sphereProbMeasure n E) ^
        (1 / criticalExponent n)) ^ 2 ≤
      ∫ x, (SobolevH1.toLp u x) ^ 2 ∂sphereProbMeasure n E +
        (4 / ((n : ℝ) * ((n : ℝ) - 2))) *
          (SobolevH1.dirichletForm u u / riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1)) := by
  rw [integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
    integral_sphereProbMeasure_eq_div_roundSphereVolume n E (by omega),
    riemannianTotalVolume_sphere (by omega),
    show SobolevH1.dirichletForm u u / roundSphereVolume n =
      (roundSphereVolume n)⁻¹ * SobolevH1.dirichletForm u u by rw [div_eq_inv_mul]]
  exact sharpSobolev_prob_of_volume hn
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (sharpSobolev_sphere_H1_volume hn u)

/-- Quantitative Lipschitz bound for the critical embedding `H¹(Sⁿ) → L^{pₙ}(Sⁿ)`. -/
theorem eLpNorm_criticalExponent_toLp_sub_le (hn : 2 < n)
    (u v : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
    (eLpNorm (fun x ↦ SobolevH1.toLp u x - SobolevH1.toLp v x)
        (ENNReal.ofReal (criticalExponent n))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1))).toReal ≤
      Real.sqrt ((((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)))⁻¹ *
        max 1 ((n : ℝ) * (n - 2) / 4)) * ‖u - v‖ := by
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  set α : ℝ := ((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ))
  have hn' : (2 : ℝ) < n := by exact_mod_cast hn
  have hα : 0 < α := by have := roundSphereVolume_pos n; positivity
  have hsub : (fun x ↦ SobolevH1.toLp u x - SobolevH1.toLp v x) =ᵐ[μ]
      SobolevH1.toLp (u - v) := by
    rw [map_sub]; exact (Lp.coeFn_sub (SobolevH1.toLp u) (SobolevH1.toLp v)).symm
  rw [eLpNorm_congr_ae hsub]
  have hle := eLpNorm_criticalExponent_toLp_le_aux hn (u - v)
  have hsq_le : SobolevH1.dirichletForm (u - v) (u - v) +
        ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp (u - v)‖ ^ 2 ≤
      max 1 ((n : ℝ) * (n - 2) / 4) * ‖u - v‖ ^ 2 := by
    rw [SobolevH1.norm_sq_eq_dirichletForm_add, mul_add]
    exact add_le_add
      (le_mul_of_one_le_left (SobolevH1.dirichletForm_self_nonneg _) (le_max_left _ _))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans ?_
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  calc Real.sqrt (α⁻¹ * (SobolevH1.dirichletForm (u - v) (u - v) +
          ((n : ℝ) * (n - 2) / 4) * ‖SobolevH1.toLp (u - v)‖ ^ 2))
      ≤ Real.sqrt (α⁻¹ * (max 1 ((n : ℝ) * (n - 2) / 4) * ‖u - v‖ ^ 2)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr hα.le))
    _ = Real.sqrt (α⁻¹ * max 1 ((n : ℝ) * (n - 2) / 4)) * ‖u - v‖ := by
        rw [← mul_assoc, Real.sqrt_mul (mul_nonneg (inv_nonneg.mpr hα.le) (by positivity)),
          Real.sqrt_sq (norm_nonneg _)]

/-- **Continuity of the critical `L^{pₙ}` seminorm on `H¹(Sⁿ)`.** -/
theorem continuous_eLpNorm_criticalExponent_sphere (hn : 2 < n) :
    Continuous (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal (criticalExponent n))
        (riemannianVolume (𝓡 n) (sphere (0 : E) 1))) := by
  set p := criticalExponent n
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hp : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [two_lt_criticalExponent hn])
  set C := Real.sqrt ((((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)))⁻¹ *
    max 1 ((n : ℝ) * (n - 2) / 4))
  have hreal_cont : Continuous (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal) := by
    refine Metric.continuous_iff.2 fun u ε hε ↦ ?_
    refine ⟨ε / (C + 1), by positivity, fun v hv ↦ ?_⟩
    have htri (a b : SobolevH1 (𝓡 n) (sphere (0 : E) 1)) :
        (eLpNorm (SobolevH1.toLp a) (ENNReal.ofReal p) μ).toReal -
          (eLpNorm (SobolevH1.toLp b) (ENNReal.ofReal p) μ).toReal ≤ C * ‖a - b‖ := by
      have h1 : eLpNorm (SobolevH1.toLp a) (ENNReal.ofReal p) μ ≤
          eLpNorm (SobolevH1.toLp b) (ENNReal.ofReal p) μ +
            eLpNorm (fun x ↦ SobolevH1.toLp a x - SobolevH1.toLp b x) (ENNReal.ofReal p) μ := by
        have heq : (SobolevH1.toLp a : sphere (0 : E) 1 → ℝ) =
            (SobolevH1.toLp b : sphere (0 : E) 1 → ℝ) +
              fun x ↦ SobolevH1.toLp a x - SobolevH1.toLp b x := by
          ext x; simp
        conv_lhs => rw [heq]
        exact eLpNorm_add_le hp
      have hfin1 : eLpNorm (SobolevH1.toLp b) (ENNReal.ofReal p) μ ≠ (∞ : ℝ≥0∞) :=
        (memLp_criticalExponent_toLp_sphere hn b).eLpNorm_ne_top
      have hfin2 : eLpNorm (fun x ↦ SobolevH1.toLp a x - SobolevH1.toLp b x)
          (ENNReal.ofReal p) μ ≠ (∞ : ℝ≥0∞) :=
        ((memLp_criticalExponent_toLp_sphere hn a).sub
          (memLp_criticalExponent_toLp_sphere hn b)).eLpNorm_ne_top
      have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) h1
      rw [ENNReal.toReal_add hfin1 hfin2] at h2
      linarith [eLpNorm_criticalExponent_toLp_sub_le hn a b]
    have hdist : |(eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal p) μ).toReal -
        (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal| ≤ C * ‖v - u‖ := by
      have h1 := htri v u; have h2 := htri u v; rw [norm_sub_rev] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hv
    have hC0 : 0 ≤ C := Real.sqrt_nonneg _
    calc |(eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal p) μ).toReal -
          (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal|
        ≤ C * ‖v - u‖ := hdist
      _ ≤ (C + 1) * ‖v - u‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have heq : (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
        eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ) =
      fun u ↦ ENNReal.ofReal ((eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal) :=
    funext fun u ↦ (ENNReal.ofReal_toReal
      (memLp_criticalExponent_toLp_sphere hn u).eLpNorm_ne_top).symm
  rw [heq]
  exact ENNReal.continuous_ofReal.comp hreal_cont

/-- Elementary bound `|(|a|^p - |b|^p)| ≤ p * (|a| + |b|)^(p - 1) * |a - b|` for `p ≥ 1`. -/
private theorem abs_rpow_sub_abs_rpow_le {p : ℝ} (hp : 1 ≤ p) (a b : ℝ) :
    |(|a| ^ p) - (|b| ^ p)| ≤ p * (|a| + |b|) ^ (p - 1) * |a - b| := by
  wlog hab : |a| ≤ |b| generalizing a b
  · rw [abs_sub_comm, add_comm |a| |b|, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  rcases hab.eq_or_lt with heq | hlt
  · rw [heq, sub_self, abs_zero]; positivity
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc |a| |b|) :=
    (Real.continuous_rpow_const (by linarith)).continuousOn
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ t ^ p) (Ioo |a| |b|) := fun t ht ↦
    (Real.hasDerivAt_rpow_const
      (Or.inl ((abs_nonneg a).trans_lt ht.1).ne')).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hmv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ p) hlt hcont hdiff
  have hξpos : 0 < ξ := (abs_nonneg a).trans_lt hξ.1
  have hderiv : deriv (fun t : ℝ ↦ t ^ p) ξ = p * ξ ^ (p - 1) :=
    (Real.hasDerivAt_rpow_const (Or.inl hξpos.ne')).deriv
  rw [hderiv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
  have h1 : |(|a| ^ p) - (|b| ^ p)| = p * ξ ^ (p - 1) * (|b| - |a|) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (abs_nonneg a) hab
      (by linarith))), ← hmv]
  rw [h1]
  have hξle : ξ ≤ |a| + |b| := hξ.2.le.trans (le_add_of_nonneg_left (abs_nonneg a))
  have hba : |b| - |a| ≤ |a - b| := by
    rw [abs_sub_comm]; exact (le_abs_self _).trans (abs_abs_sub_abs_le b a)
  gcongr

/-- Abstract Hölder difference estimate for weighted `L^p` integrals (`p > 1`). -/
private theorem abs_integral_mul_abs_rpow_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p M : ℝ} (hp1 : 1 < p) (hM0 : 0 ≤ M) {g f₁ f₂ : α → ℝ}
    (hg : AEStronglyMeasurable g μ) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hf₁ : MemLp f₁ (ENNReal.ofReal p) μ) (hf₂ : MemLp f₂ (ENNReal.ofReal p) μ) :
    |∫ x, g x * |f₁ x| ^ p ∂μ - ∫ x, g x * |f₂ x| ^ p ∂μ| ≤
      M * p * ((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
          (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
        (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal := by
  have hp : 0 < p := by linarith
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hptop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hq : 0 < p / (p - 1) := div_pos hp (by linarith)
  have hconj : p.HolderConjugate (p / (p - 1)) :=
    Real.holderConjugate_iff.mpr ⟨hp1, by
      have hp1' : p - 1 ≠ 0 := by linarith
      field_simp [hp.ne', hp1']; ring⟩
  have hint_g (f : α → ℝ) (hf : MemLp f (ENNReal.ofReal p) μ) :
      Integrable (fun x ↦ g x * |f x| ^ p) μ := by
    have h1 : Integrable (fun x ↦ |f x| ^ p) μ := by
      have hi := hf.integrable_norm_rpow hp0 hptop
      rwa [ENNReal.toReal_ofReal hp.le] at hi
    exact h1.bdd_mul hg (.of_forall hgM)
  rw [← integral_sub (hint_g f₁ hf₁) (hint_g f₂ hf₂)]
  let F1 : α → ℝ := fun x ↦ (|f₁ x| + |f₂ x|) ^ (p - 1)
  let F2 : α → ℝ := fun x ↦ |f₁ x - f₂ x|
  have hsum_mem : MemLp (fun x ↦ |f₁ x| + |f₂ x|) (ENNReal.ofReal p) μ :=
    hf₁.abs.add hf₂.abs
  have hF1_mem : MemLp F1 (ENNReal.ofReal (p / (p - 1))) μ := by
    rw [← integrable_norm_rpow_iff
      ((hsum_mem.aestronglyMeasurable.aemeasurable.pow_const (p - 1)).aestronglyMeasurable)
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq.le]
    have h1 : Integrable (fun x ↦ (|f₁ x| + |f₂ x|) ^ p) μ := by
      have hi := hsum_mem.integrable_norm_rpow hp0 hptop
      rw [ENNReal.toReal_ofReal hp.le] at hi
      refine hi.congr (.of_forall fun x ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    refine h1.congr (.of_forall fun x ↦ ?_)
    dsimp only [F1]
    have hnn : 0 ≤ |f₁ x| + |f₂ x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn,
      mul_div_cancel₀ _ (by linarith : p - 1 ≠ 0)]
  have hF2_mem : MemLp F2 (ENNReal.ofReal p) μ := (hf₁.sub hf₂).abs
  have htriple : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 1))) (ENNReal.ofReal p) 1 := by
    refine ⟨?_⟩
    have hp1' : p - 1 ≠ 0 := by linarith
    rw [inv_one, ← ENNReal.ofReal_inv_of_pos hq, ← ENNReal.ofReal_inv_of_pos hp,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hq.le) (inv_nonneg.mpr hp.le),
      show (p / (p - 1))⁻¹ + p⁻¹ = 1 by field_simp [hp.ne', hp1']; ring,
      ENNReal.ofReal_one]
  have hprod_int : Integrable (fun x ↦ F1 x * F2 x) μ := hF1_mem.integrable_mul hF2_mem
  have hpt (x : α) : |g x * |f₁ x| ^ p - g x * |f₂ x| ^ p| ≤ M * p * (F1 x * F2 x) := by
    rw [← mul_sub, abs_mul]
    have hg' : |g x| ≤ M := by simpa only [Real.norm_eq_abs] using hgM x
    calc |g x| * |(|f₁ x| ^ p) - (|f₂ x| ^ p)|
        ≤ M * (p * F1 x * F2 x) :=
          mul_le_mul hg' (abs_rpow_sub_abs_rpow_le hp1.le _ _) (abs_nonneg _) hM0
      _ = M * p * (F1 x * F2 x) := by ring
  have hhold := integral_mul_le_Lp_mul_Lq_of_nonneg hconj.symm
    (.of_forall fun x ↦ Real.rpow_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) _)
    (.of_forall fun x ↦ abs_nonneg _) hF1_mem hF2_mem
  have hF1_norm : (∫ x, F1 x ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) ≤
      ((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
        (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) := by
    have hpow_eq : (fun x ↦ F1 x ^ (p / (p - 1))) = fun x ↦ (|f₁ x| + |f₂ x|) ^ p :=
      funext fun x ↦ by
        have hnn : 0 ≤ |f₁ x| + |f₂ x| := add_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [← Real.rpow_mul hnn, mul_div_cancel₀ _ (by linarith)]
    rw [hpow_eq]
    have heLp := hsum_mem.eLpNorm_eq_integral_rpow_norm hp0 hptop
    rw [ENNReal.toReal_ofReal hp.le] at heLp
    have htoReal : (eLpNorm (fun x ↦ |f₁ x| + |f₂ x|) (ENNReal.ofReal p) μ).toReal =
        (∫ x, (|f₁ x| + |f₂ x|) ^ p ∂μ) ^ p⁻¹ := by
      rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) _)]
      congr 2; ext x; rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    have hexp : 1 / (p / (p - 1)) = p⁻¹ * (p - 1) := by
      have hp1' : p - 1 ≠ 0 := by linarith
      field_simp [hp.ne', hp1']
    rw [hexp, Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg
      (add_nonneg (abs_nonneg _) (abs_nonneg _)) _), ← htoReal]
    refine Real.rpow_le_rpow ENNReal.toReal_nonneg ?_ (by linarith)
    have hp_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
    have hadd : eLpNorm (fun x ↦ |f₁ x| + |f₂ x|) (ENNReal.ofReal p) μ ≤
        eLpNorm (fun x ↦ |f₁ x|) (ENNReal.ofReal p) μ +
          eLpNorm (fun x ↦ |f₂ x|) (ENNReal.ofReal p) μ := eLpNorm_add_le hp_ge1
    have hfin1 : eLpNorm (fun x ↦ |f₁ x|) (ENNReal.ofReal p) μ ≠ (∞ : ℝ≥0∞) :=
      hf₁.abs.eLpNorm_ne_top
    have hfin2 : eLpNorm (fun x ↦ |f₂ x|) (ENNReal.ofReal p) μ ≠ (∞ : ℝ≥0∞) :=
      hf₂.abs.eLpNorm_ne_top
    have hmono := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) hadd
    have habs1 : eLpNorm (fun x ↦ |f₁ x|) (ENNReal.ofReal p) μ =
        eLpNorm f₁ (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm f₁ hf₁.aestronglyMeasurable
    have habs2 : eLpNorm (fun x ↦ |f₂ x|) (ENNReal.ofReal p) μ =
        eLpNorm f₂ (ENNReal.ofReal p) μ := by
      simpa only [Real.norm_eq_abs] using eLpNorm_norm f₂ hf₂.aestronglyMeasurable
    rw [ENNReal.toReal_add hfin1 hfin2, habs1, habs2] at hmono
    exact hmono
  have hF2_norm : (∫ x, F2 x ^ p ∂μ) ^ (1 / p) =
      (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal := by
    have heLp := (hf₁.sub hf₂).eLpNorm_eq_integral_rpow_norm hp0 hptop
    rw [ENNReal.toReal_ofReal hp.le] at heLp
    change _ = (eLpNorm (f₁ - f₂) (ENNReal.ofReal p) μ).toReal
    rw [heLp, ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _) _), one_div]
    rfl
  calc |∫ x, (g x * |f₁ x| ^ p - g x * |f₂ x| ^ p) ∂μ|
      ≤ ∫ x, |g x * |f₁ x| ^ p - g x * |f₂ x| ^ p| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, M * p * (F1 x * F2 x) ∂μ :=
        integral_mono ((hint_g f₁ hf₁).sub (hint_g f₂ hf₂)).abs (hprod_int.const_mul _) hpt
    _ = M * p * ∫ x, F1 x * F2 x ∂μ := integral_const_mul _ _
    _ ≤ M * p * ((∫ x, F1 x ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1))) *
          (∫ x, F2 x ^ p ∂μ) ^ (1 / p)) := mul_le_mul_of_nonneg_left hhold (by positivity)
    _ ≤ M * p * (((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
          (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
          (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal) := by
        rw [hF2_norm]; gcongr
    _ = M * p * ((eLpNorm f₁ (ENNReal.ofReal p) μ).toReal +
          (eLpNorm f₂ (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
          (eLpNorm (fun x ↦ f₁ x - f₂ x) (ENNReal.ofReal p) μ).toReal := by ring

/-- **Continuity of the weighted critical `L^{pₙ}` integral on `H¹(Sⁿ)` (Riemannian volume).**
For any continuous `g : Sⁿ → ℝ`, `u ↦ ∫ g * |toLp u| ^ pₙ dV` is continuous on `H¹(Sⁿ)`. -/
theorem continuous_integral_mul_abs_rpow_criticalExponent_sphere (hn : 2 < n)
    {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    Continuous (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      ∫ x, g x * |SobolevH1.toLp u x| ^ criticalExponent n
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  set p := criticalExponent n
  set μ := riemannianVolume (𝓡 n) (sphere (0 : E) 1)
  have hp1 : 1 < p := by linarith [two_lt_criticalExponent hn]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := by
    obtain ⟨x₀⟩ := nonempty_unitSphere n E
    exact (norm_nonneg _).trans (hM x₀ (mem_univ x₀))
  set C := Real.sqrt ((((n : ℝ) * (n - 2) / 4) * roundSphereVolume n ^ (2 / (n : ℝ)))⁻¹ *
    max 1 ((n : ℝ) * (n - 2) / 4))
  rw [continuous_iff_continuousAt]; intro u
  have hnorm_lim : Tendsto
      (fun v : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦ ‖v - u‖) (𝓝 u) (𝓝 0) := by
    have hc : Continuous (fun v : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦ ‖v - u‖) :=
      (continuous_id.sub continuous_const).norm
    simpa only [sub_self, norm_zero] using hc.tendsto u
  have heLp_lim : Tendsto (fun v : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      (eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal p) μ).toReal) (𝓝 u)
      (𝓝 ((eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal)) :=
    (ENNReal.continuousAt_toReal
      (memLp_criticalExponent_toLp_sphere hn u).eLpNorm_ne_top).tendsto.comp
      ((continuous_eLpNorm_criticalExponent_sphere (n := n) (E := E) hn).tendsto u)
  have hRHS0 : Tendsto (fun v : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      M * p * ((eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal p) μ).toReal +
          (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal) ^ (p - 1) *
        (C * ‖v - u‖)) (𝓝 u) (𝓝 0) := by
    have h1 := ((heLp_lim.add (tendsto_const_nhds (x :=
      (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal))).rpow_const
      (p := p - 1) (Or.inr (by linarith))).const_mul (M * p)
    simpa only [mul_zero] using h1.mul (hnorm_lim.const_mul C)
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_) hRHS0
  rw [Real.norm_eq_abs]
  refine (abs_integral_mul_abs_rpow_sub_le hp1 hM0 hg.aestronglyMeasurable
    (fun x ↦ hM x (mem_univ x)) (memLp_criticalExponent_toLp_sphere hn v)
    (memLp_criticalExponent_toLp_sphere hn u)).trans ?_
  have hsub := eLpNorm_criticalExponent_toLp_sub_le hn v u
  have hnn : 0 ≤ M * p * ((eLpNorm (SobolevH1.toLp v) (ENNReal.ofReal p) μ).toReal +
      (eLpNorm (SobolevH1.toLp u) (ENNReal.ofReal p) μ).toReal) ^ (p - 1) := by positivity
  exact mul_le_mul_of_nonneg_left hsub hnn

/-- **Continuity of `u ↦ ∫ |toLp u| ^ pₙ dV` on `H¹(Sⁿ)` (Riemannian volume).** -/
theorem continuous_integral_abs_rpow_criticalExponent_sphere (hn : 2 < n) :
    Continuous (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      ∫ x, |SobolevH1.toLp u x| ^ criticalExponent n
        ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1)) := by
  simpa only [one_mul] using
    continuous_integral_mul_abs_rpow_criticalExponent_sphere (n := n) (E := E) hn
      (g := fun _ ↦ (1 : ℝ)) continuous_const

/-- **Continuity of weighted critical `L^{pₙ}` integrals on `H¹(Sⁿ)` (probability).** -/
theorem continuous_integral_mul_abs_rpow_criticalExponent_sphereProb (hn : 2 < n)
    {g : sphere (0 : E) 1 → ℝ} (hg : Continuous g) :
    Continuous (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      ∫ x, g x * |SobolevH1.toLp u x| ^ criticalExponent n ∂sphereProbMeasure n E) := by
  have heq : (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
        ∫ x, g x * |SobolevH1.toLp u x| ^ criticalExponent n ∂sphereProbMeasure n E) =
      fun u ↦ (riemannianTotalVolume (𝓡 n) (sphere (0 : E) 1))⁻¹ *
        ∫ x, g x * |SobolevH1.toLp u x| ^ criticalExponent n
          ∂riemannianVolume (𝓡 n) (sphere (0 : E) 1) :=
    funext fun u ↦ integral_sphereProbMeasure n E _
  rw [heq]
  exact continuous_const.mul (continuous_integral_mul_abs_rpow_criticalExponent_sphere hn hg)

/-- **Continuity of `u ↦ ∫ |toLp u| ^ pₙ dμ` on `H¹(Sⁿ)` (probability measure).** -/
theorem continuous_integral_abs_rpow_criticalExponent_sphereProb (hn : 2 < n) :
    Continuous (fun u : SobolevH1 (𝓡 n) (sphere (0 : E) 1) ↦
      ∫ x, |SobolevH1.toLp u x| ^ criticalExponent n ∂sphereProbMeasure n E) := by
  simpa only [one_mul] using
    continuous_integral_mul_abs_rpow_criticalExponent_sphereProb (n := n) (E := E) hn
      (g := fun _ ↦ (1 : ℝ)) continuous_const

end SphereH1

end Yamabe

end TauCeti
