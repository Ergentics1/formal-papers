module

public import PaperLib.Geometry.Sphere.GreatSubsphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Spherical Cap Measures, Zonal Integration, and Distance Integrals

In a finite-dimensional real inner product space `E` of dimension `d + 1 ≥ 2` equipped with the
normalized uniform sphere probability measure `TauCeti.Probability.uniformSphereMeasure E`, this
module develops exact formulas, dimension-uniform estimates, and distance/moment evaluations on
`Metric.sphere (0 : E) 1`:

1. **Zonal integration and Stolarsky constants**: the zonal normalizing factor
   `Metric.sphericalZonalDensityConst d = Γ((d + 1) / 2) / (√π * Γ(d / 2))`, the Stolarsky
   constant `Metric.stolarskyChordConst d = sphericalZonalDensityConst d / d` with strict Gautschi
   bounds, the general height-coordinate zonal integration formula on `Metric.sphere (0 : E) 1`,
   and the exact first absolute moment `∫ y, |⟪v, (y : E)⟫| dσ = 2 * C_d * ‖v‖`.
2. **Spherical cap measure**: `Metric.sphericalCapMeasure d t` via the symmetric regularized
   incomplete Beta function, equality with `uniformSphereMeasure E` on both
   `Metric.closedSphericalCap` and `Metric.openSphericalCap` (for every `t : ℝ`), exact
   height-integral and low-dimensional (`d = 1`, `d = 2`) formulas, reflection symmetry, strict
   antitonicity, derivative, and the non-asymptotic two-sided cap-measure estimates via
   integration by parts.
3. **Distance and moment integrals**: the closed-form Gamma formula for the expected chordal
   distance `Metric.sphericalChordIntegral d`, the exact expectation `1 / 2` for the normalized
   geodesic distance `PaperLib.Geometry.Sphere.sphericalDist 1 x y / π` (for all `Nontrivial E`),
   and even/odd inner-product moment integrals.

## Main declarations

* `Metric.sphericalZonalDensityConst`, `Metric.stolarskyChordConst`,
  `Metric.stolarskyChordConst_bounds`, `Metric.integral_zonal_uniformSphereMeasure_height`,
  `Metric.integral_abs_inner_uniformSphereMeasure`.
* `Metric.sphericalCapMeasure`, `Metric.uniformSphereMeasure_real_closedSphericalCap`,
  `Metric.uniformSphereMeasure_real_openSphericalCap`, `Metric.sphericalCapMeasure_eq_integral`,
  `Metric.sphericalCapMeasure_neg`, `Metric.sphericalCapMeasure_zero`,
  `Metric.sphericalCapMeasure_strictAntiOn`, `Metric.hasDerivAt_sphericalCapMeasure`,
  `Metric.sphericalCapMeasure_one_dim`, `Metric.sphericalCapMeasure_two_dim`,
  `Metric.sphericalCapMeasure_bounds_stolarskyChordConst`, `Metric.sphericalCapMeasure_bounds`.
* `Metric.sphericalChordIntegral`, `Metric.integral_dist_uniformSphereMeasure`,
  `Metric.integral_integral_dist_uniformSphereMeasure`,
  `Metric.integral_sphericalDist_div_pi_uniformSphereMeasure`,
  `Metric.integral_integral_sphericalDist_div_pi_uniformSphereMeasure`,
  `Metric.integral_inner_pow_two_mul_uniformSphereMeasure`,
  `Metric.integral_inner_pow_two_mul_add_one_uniformSphereMeasure`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter PaperLib.Geometry.Sphere
open scoped ENNReal RealInnerProductSpace Topology

namespace Metric

/-! ### 1. Zonal Density Constant, Stolarsky Constant, and Zonal Integration -/

section ZonalConstants

/-- The zonal normalizing constant `Γ((d + 1) / 2) / (√π * Γ(d / 2))` (the surface-area ratio
`ω_{d - 1} / ω_d`) for the `d`-dimensional unit sphere `S^d ⊆ ℝ^{d + 1}`. -/
def sphericalZonalDensityConst (d : ℕ) : ℝ :=
  Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2))

/-- Definitional unfolding of `Metric.sphericalZonalDensityConst`. -/
theorem sphericalZonalDensityConst_def (d : ℕ) :
    sphericalZonalDensityConst d =
      Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2)) := rfl

/-- Positivity of `Metric.sphericalZonalDensityConst d` for all `d ≥ 1`. -/
theorem sphericalZonalDensityConst_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < sphericalZonalDensityConst d := by
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  exact div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))

/-- Nonvanishing of `Metric.sphericalZonalDensityConst d` for all `d ≥ 1`. -/
theorem sphericalZonalDensityConst_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    sphericalZonalDensityConst d ≠ 0 :=
  (sphericalZonalDensityConst_pos hd).ne'

/-- Expression of `Metric.sphericalZonalDensityConst d` as the reciprocal of `Β(1 / 2, d / 2)`. -/
theorem sphericalZonalDensityConst_eq_inv_beta (d : ℕ) :
    sphericalZonalDensityConst d = (ProbabilityTheory.beta (1 / 2) ((d : ℝ) / 2))⁻¹ := by
  have hsum : (1 / 2 : ℝ) + (d : ℝ) / 2 = ((d : ℝ) + 1) / 2 := by ring
  rw [ProbabilityTheory.beta, Real.Gamma_one_half_eq, hsum, inv_div, sphericalZonalDensityConst_def]

/-- Expression of `Metric.sphericalZonalDensityConst d` via the symmetric Beta value
`Β(d / 2, d / 2)`. -/
theorem sphericalZonalDensityConst_eq_inv_two_rpow_mul_beta (d : ℕ) :
    sphericalZonalDensityConst d =
      ((2 : ℝ) ^ ((d : ℝ) - 1) * ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2))⁻¹ := by
  rw [sphericalZonalDensityConst_eq_inv_beta d,
    ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self ((d : ℝ) / 2),
    show 2 * ((d : ℝ) / 2) - 1 = (d : ℝ) - 1 by ring]

/-- On the unit circle `S¹` (`d = 1`), `sphericalZonalDensityConst 1 = 1 / π`. -/
@[simp, grind =]
theorem sphericalZonalDensityConst_one : sphericalZonalDensityConst 1 = 1 / Real.pi := by
  rw [sphericalZonalDensityConst_def]
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
  rw [← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]

/-- On the two-sphere `S²` (`d = 2`), `sphericalZonalDensityConst 2 = 1 / 2`. -/
@[simp, grind =]
theorem sphericalZonalDensityConst_two : sphericalZonalDensityConst 2 = 1 / 2 := by
  rw [sphericalZonalDensityConst_def]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  norm_num [Real.Gamma_one]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The Stolarsky chordal constant `C_d = (1 / d) * (Γ((d + 1) / 2) / (√π * Γ(d / 2)))`
associated with the `d`-dimensional unit sphere `S^d ⊆ ℝ^{d + 1}`. -/
def stolarskyChordConst (d : ℕ) : ℝ :=
  (d : ℝ)⁻¹ * sphericalZonalDensityConst d

/-- Definitional unfolding of `Metric.stolarskyChordConst`. -/
theorem stolarskyChordConst_def (d : ℕ) :
    stolarskyChordConst d = (d : ℝ)⁻¹ * sphericalZonalDensityConst d := rfl

/-- Explicit Gamma-function formula for `Metric.stolarskyChordConst`. -/
theorem stolarskyChordConst_eq (d : ℕ) :
    stolarskyChordConst d = (d : ℝ)⁻¹ *
      (Real.Gamma (((d : ℝ) + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) / 2))) :=
  rfl

/-- Positivity of `Metric.stolarskyChordConst d` for all `d ≥ 1`. -/
theorem stolarskyChordConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < stolarskyChordConst d :=
  mul_pos (inv_pos.mpr (by exact_mod_cast hd)) (sphericalZonalDensityConst_pos hd)

/-- Recovering `Metric.sphericalZonalDensityConst d` as `d * stolarskyChordConst d`. -/
theorem mul_stolarskyChordConst {d : ℕ} (hd : 1 ≤ d) :
    (d : ℝ) * stolarskyChordConst d = sphericalZonalDensityConst d := by
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  rw [stolarskyChordConst_def, mul_inv_cancel_left₀ hd0]

/-- On `S¹` (`d = 1`), `stolarskyChordConst 1 = 1 / π`. -/
@[simp, grind =]
theorem stolarskyChordConst_one : stolarskyChordConst 1 = 1 / Real.pi := by
  simp [stolarskyChordConst_def]

/-- On `S²` (`d = 2`), `stolarskyChordConst 2 = 1 / 4`. -/
@[simp, grind =]
theorem stolarskyChordConst_two : stolarskyChordConst 2 = 1 / 4 := by
  rw [stolarskyChordConst_def, sphericalZonalDensityConst_two]; norm_num

/-- Strict upper Gautschi inequality `Γ(x + 1 / 2) / Γ(x) < √x` for `x > 0`. -/
private lemma gamma_add_half_div_gamma_lt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + 1 / 2) / Real.Gamma x < Real.sqrt x := by
  have hlt := Real.strictMonoOn_shiftedGammaRatio (a := (1 / 2 : ℝ)) (b := 0) (by norm_num)
    (show 0 < (0 : ℝ) + x by linarith) (show 0 < (0 : ℝ) + (x + 1 / 2) by linarith)
    (by linarith)
  rw [Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def, zero_add, zero_add,
    show (1 / 2 : ℝ) + x = x + 1 / 2 by ring,
    show (1 / 2 : ℝ) + (x + 1 / 2) = x + 1 by ring, Real.Gamma_add_one hx.ne'] at hlt
  have hpos : 0 < Real.Gamma (x + 1 / 2) / Real.Gamma x :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hx)
  have hG1 : Real.Gamma (x + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hsq : (Real.Gamma (x + 1 / 2) / Real.Gamma x) ^ 2 < x := by
    calc (Real.Gamma (x + 1 / 2) / Real.Gamma x) ^ 2
        = (Real.Gamma (x + 1 / 2) / Real.Gamma x) * (Real.Gamma (x + 1 / 2) / Real.Gamma x) :=
          sq _
      _ < (Real.Gamma (x + 1 / 2) / Real.Gamma x) *
            ((x * Real.Gamma x) / Real.Gamma (x + 1 / 2)) :=
          mul_lt_mul_of_pos_left hlt hpos
      _ = x := by field_simp
  exact Real.lt_sqrt_of_sq_lt hsq

/-- Strict lower Gautschi inequality `√(x - 1 / 2) < Γ(x + 1 / 2) / Γ(x)` for `x > 1 / 2`. -/
private lemma sqrt_sub_half_lt_gamma_add_half_div_gamma {x : ℝ} (hx : 1 / 2 < x) :
    Real.sqrt (x - 1 / 2) < Real.Gamma (x + 1 / 2) / Real.Gamma x := by
  have hxm : 0 < x - 1 / 2 := by linarith
  have hlt := Real.strictMonoOn_shiftedGammaRatio (a := (1 / 2 : ℝ)) (b := 0) (by norm_num)
    (show 0 < (0 : ℝ) + (x - 1 / 2) by linarith) (show 0 < (0 : ℝ) + x by linarith)
    (by linarith)
  rw [Real.shiftedGammaRatio_def, Real.shiftedGammaRatio_def, zero_add, zero_add,
    show 1 / 2 + (x - 1 / 2) = x by ring, add_comm (1 / 2) x] at hlt
  have hpos : 0 < Real.Gamma (x + 1 / 2) / Real.Gamma x :=
    div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))
  have hG1 : Real.Gamma x ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2 : Real.Gamma (x - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos hxm).ne'
  have hmul := mul_lt_mul_of_pos_right hlt hpos
  have hid : Real.Gamma x / Real.Gamma (x - 1 / 2) * (Real.Gamma (x + 1 / 2) / Real.Gamma x) =
      x - 1 / 2 := by
    calc Real.Gamma x / Real.Gamma (x - 1 / 2) * (Real.Gamma (x + 1 / 2) / Real.Gamma x)
        = Real.Gamma (x + 1 / 2) / Real.Gamma (x - 1 / 2) := by
          rw [mul_comm (Real.Gamma x / _), div_mul_div_cancel₀ hG1]
      _ = ((x - 1 / 2) * Real.Gamma (x - 1 / 2)) / Real.Gamma (x - 1 / 2) := by
          rw [show x + 1 / 2 = (x - 1 / 2) + 1 by ring, Real.Gamma_add_one hxm.ne']
      _ = x - 1 / 2 := mul_div_cancel_right₀ _ hG2
  rw [hid, ← sq] at hmul
  exact (Real.sqrt_lt' hpos).2 hmul

/-- Two-sided strict Gautschi bounds for `Metric.stolarskyChordConst d` valid for all `d ≥ 1`:
`√(1 - 1 / d) / √(2π d) < C_d < 1 / √(2π d)`. -/
theorem stolarskyChordConst_bounds {d : ℕ} (hd : 1 ≤ d) :
    Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d) < stolarskyChordConst d ∧
      stolarskyChordConst d < 1 / Real.sqrt (2 * Real.pi * d) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hup_ratio := gamma_add_half_div_gamma_lt_sqrt (x := (d : ℝ) / 2) (by positivity)
  rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring] at hup_ratio
  have hden_pos : 0 < (d : ℝ) * Real.sqrt Real.pi := mul_pos hd_pos (Real.sqrt_pos.mpr Real.pi_pos)
  have hC_eq : stolarskyChordConst d = (Real.Gamma (((d : ℝ) + 1) / 2) /
      Real.Gamma ((d : ℝ) / 2)) / ((d : ℝ) * Real.sqrt Real.pi) := by
    rw [stolarskyChordConst_eq]; ring
  have hsqd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hsqrt_eq : Real.sqrt ((d : ℝ) / 2) / ((d : ℝ) * Real.sqrt Real.pi) =
      1 / Real.sqrt (2 * Real.pi * d) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_div (Nat.cast_nonneg d) 2]
    field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      (Real.sqrt_pos.mpr two_pos).ne']
    nlinarith [hsqd, hsq2]
  refine ⟨?_, by rw [hC_eq, ← hsqrt_eq]; exact div_lt_div_of_pos_right hup_ratio hden_pos⟩
  rcases eq_or_lt_of_le hd with rfl | hd2
  · simp only [Nat.cast_one, div_one, sub_self, Real.sqrt_zero, zero_div]
    exact stolarskyChordConst_pos le_rfl
  · have hd2_real : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hlow_ratio := sqrt_sub_half_lt_gamma_add_half_div_gamma (x := (d : ℝ) / 2) (by linarith)
    rw [show (d : ℝ) / 2 + 1 / 2 = ((d : ℝ) + 1) / 2 by ring,
      show (d : ℝ) / 2 - 1 / 2 = ((d : ℝ) - 1) / 2 by ring] at hlow_ratio
    have hlow_eq : Real.sqrt (((d : ℝ) - 1) / 2) / ((d : ℝ) * Real.sqrt Real.pi) =
        Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d) := by
      rw [show 1 - 1 / (d : ℝ) = ((d : ℝ) - 1) / d by field_simp,
        Real.sqrt_div (by linarith), Real.sqrt_div (by linarith),
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      field_simp [(Real.sqrt_pos.mpr hd_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
        (Real.sqrt_pos.mpr two_pos).ne']
      rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring
    rw [← hlow_eq, hC_eq]
    exact div_lt_div_of_pos_right hlow_ratio hden_pos

end ZonalConstants

section ZonalIntegration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma one_add_div_two_rpow_mul_one_sub {a τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 1) :
    ((1 + τ) / 2) ^ (a - 1) * (1 - (1 + τ) / 2) ^ (a - 1) =
      (2 : ℝ) ^ (2 - 2 * a) * (1 - τ ^ 2) ^ (a - 1) := by
  have h1p : 0 < 1 + τ := by linarith [hτ.1]
  have h1m : 0 < 1 - τ := by linarith [hτ.2]
  have h2pow : ((2 : ℝ) ^ (a - 1))⁻¹ * ((2 : ℝ) ^ (a - 1))⁻¹ = (2 : ℝ) ^ (2 - 2 * a) := by
    rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]; congr 1; ring
  rw [show 1 - (1 + τ) / 2 = (1 - τ) / 2 by ring, Real.div_rpow h1p.le zero_le_two,
    Real.div_rpow h1m.le zero_le_two, show 1 - τ ^ 2 = (1 + τ) * (1 - τ) by ring,
    Real.mul_rpow h1p.le h1m.le]
  calc (1 + τ) ^ (a - 1) / (2 : ℝ) ^ (a - 1) * ((1 - τ) ^ (a - 1) / (2 : ℝ) ^ (a - 1))
      = ((2 : ℝ) ^ (a - 1))⁻¹ * ((2 : ℝ) ^ (a - 1))⁻¹ *
          ((1 + τ) ^ (a - 1) * (1 - τ) ^ (a - 1)) := by ring
    _ = (2 : ℝ) ^ (2 - 2 * a) * ((1 + τ) ^ (a - 1) * (1 - τ) ^ (a - 1)) := by rw [h2pow]

/-- **Spherical zonal integration in height coordinates** (Banach-space form): for any
finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E` and any unit vector
`x : sphere (0 : E) 1`, integrating `y ↦ g ⟪(x : E), (y : E)⟫` against
`TauCeti.Probability.uniformSphereMeasure E` reduces to a one-dimensional height integral over
`[-1, 1]`. -/
theorem integral_zonal_uniformSphereMeasure_height (hd : 2 ≤ Module.finrank ℝ E)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : sphere (0 : E) 1) {g : ℝ → F}
    (hg : AEStronglyMeasurable g ((uniformSphereMeasure E).map
      (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫))) :
    ∫ y : sphere (0 : E) 1, g ⟪(x : E), (y : E)⟫ ∂uniformSphereMeasure E =
      sphericalZonalDensityConst (Module.finrank ℝ E - 1) •
        ∫ τ in (-1 : ℝ)..1,
          (1 - τ ^ 2) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 - 1) • g τ := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hd1 : 1 ≤ d := by omega
  let a : ℝ := (d : ℝ) / 2
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hd1) two_pos
  have hcast_d : ((Module.finrank ℝ E : ℝ) - 1) / 2 = a := by
    dsimp [a, d]; rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]
  have hmap := map_inner_uniformSphereMeasure (E := E) hd (x : E)
  rw [norm_eq_of_mem_sphere x] at hmap
  simp only [one_mul, hcast_d] at hmap
  rw [← integral_map (Continuous.measurable (by fun_prop)).aemeasurable hg, hmap,
    integral_map (Continuous.measurable (by fun_prop)).aemeasurable (hmap ▸ hg),
    integral_betaMeasure_eq_one_div_beta_smul ha ha]
  let φ : ℝ → ℝ := fun τ ↦ (1 + τ) / 2
  have hφ_im : φ '' Ioo (-1 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
    ext u; simp only [mem_image, mem_Ioo, φ]
    refine ⟨?_, fun ⟨h1, h2⟩ ↦ ⟨2 * u - 1, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨τ, ⟨h1, h2⟩, hτ⟩; subst hτ; exact ⟨by linarith, by linarith⟩
  have hφ_deriv : ∀ τ ∈ Ioo (-1 : ℝ) 1, HasDerivWithinAt φ (1 / 2) (Ioo (-1) 1) τ := fun τ _ ↦
    (((hasDerivAt_id τ).const_add 1).div_const 2 |>.congr_deriv (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (-1 : ℝ) 1) := fun τ₁ _ τ₂ _ h ↦ by dsimp [φ] at h; linarith
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
    (fun u : ℝ ↦ (u ^ (a - 1) * (1 - u) ^ (a - 1)) • g (-1 + 2 * u))
  rw [hφ_im] at hcov
  have hcongr : ∫ τ in Ioo (-1 : ℝ) 1,
        |(1 / 2 : ℝ)| • ((φ τ ^ (a - 1) * (1 - φ τ) ^ (a - 1)) • g (-1 + 2 * φ τ)) =
      (2 : ℝ) ^ (1 - (d : ℝ)) • ∫ τ in Ioo (-1 : ℝ) 1, (1 - τ ^ 2) ^ (a - 1) • g τ := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [show -1 + 2 * φ τ = τ by dsimp [φ]; ring, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      smul_smul, smul_smul]
    congr 1; dsimp [φ]; rw [one_add_div_two_rpow_mul_one_sub hτ]
    have hpow_simp : (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 - 2 * a)) = (2 : ℝ) ^ (1 - (d : ℝ)) := by
      rw [show 2 * a = (d : ℝ) by dsimp [a]; ring, one_div, ← Real.rpow_neg_one,
        ← Real.rpow_add two_pos]; congr 1; ring
    rw [← mul_assoc, hpow_simp]
  rw [hcov, hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
    smul_smul]
  congr 1
  rw [sphericalZonalDensityConst_eq_inv_two_rpow_mul_beta d, mul_inv, one_div,
    ← Real.rpow_neg zero_le_two, neg_sub, mul_comm ((ProbabilityTheory.beta a a)⁻¹)]

/-- Real-valued specialization of `Metric.integral_zonal_uniformSphereMeasure_height`. -/
theorem integral_zonal_uniformSphereMeasure_height_real (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g ((uniformSphereMeasure E).map
      (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫))) :
    ∫ y : sphere (0 : E) 1, g ⟪(x : E), (y : E)⟫ ∂uniformSphereMeasure E =
      sphericalZonalDensityConst (Module.finrank ℝ E - 1) *
        ∫ τ in (-1 : ℝ)..1,
          (1 - τ ^ 2) ^ (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 - 1) * g τ := by
  simpa only [smul_eq_mul] using integral_zonal_uniformSphereMeasure_height hd x hg

/-- **First absolute inner-product moment on `Metric.sphere (0 : E) 1`**: for `2 ≤ finrank ℝ E` and
any `v : E`, `∫ y, |⟪v, (y : E)⟫| dσ = 2 * C_d * ‖v‖` where `d = finrank ℝ E - 1`. -/
theorem integral_abs_inner_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) (v : E) :
    ∫ y : sphere (0 : E) 1, |⟪v, (y : E)⟫| ∂uniformSphereMeasure E =
      2 * stolarskyChordConst (Module.finrank ℝ E - 1) * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  let d : ℕ := Module.finrank ℝ E - 1
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  let x : sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  have hinner (y : sphere (0 : E) 1) : |⟪v, (y : E)⟫| = ‖v‖ * |⟪(x : E), (y : E)⟫| := by
    have hv_eq : v = ‖v‖ • (x : E) := by
      dsimp [x]; rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
    conv_lhs => rw [hv_eq, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg v)]
  simp_rw [hinner, integral_const_mul]
  rw [integral_zonal_uniformSphereMeasure_height_real hd x (by fun_prop)]
  have heven : ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * |τ| =
      2 * ∫ τ in (0 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * τ := by
    let f : ℝ → ℝ := fun τ ↦ (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * |τ|
    have hsym : ∫ τ in (-1 : ℝ)..0, f τ = ∫ τ in (0 : ℝ)..1, f τ := by
      simpa [f, neg_sq, abs_neg] using
        (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f).symm
    have h01 : ∫ τ in (0 : ℝ)..1, f τ =
        ∫ τ in (0 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * τ :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ; dsimp [f]; rw [abs_of_pos hτ.1])
    have hIf : IntervalIntegrable f volume (-1) 1 :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
        (TauCeti.integrableOn_Ioo_one_sub_sq_rpow
          (a := (d : ℝ) / 2) (by positivity))).mul_continuousOn continuous_abs.continuousOn
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hIf.mono_set (by
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_right (by norm_num)))
      (hIf.mono_set (by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact Icc_subset_Icc_left (by norm_num)))
    change ∫ τ in (-1 : ℝ)..1, f τ = _; rw [← hsplit, hsym, h01]; ring
  have hval : ∫ τ in (0 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * τ = 1 / (d : ℝ) := by
    let F : ℝ → ℝ := fun τ ↦ -((1 - τ ^ 2) ^ ((d : ℝ) / 2) / (d : ℝ))
    have hcont : ContinuousOn F (Icc 0 1) :=
      (((continuousOn_const.sub (continuousOn_pow 2)).rpow_const fun _ _ ↦
        Or.inr (by positivity)).div_const _).neg
    have hderiv : ∀ τ ∈ Ioo (0 : ℝ) 1,
        HasDerivAt F ((1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * τ) τ := fun τ hτ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * τ)) τ := by
        simpa using ((hasDerivAt_id τ).pow 2).const_sub 1
      have h1τ : 1 - τ ^ 2 ≠ 0 := by nlinarith [hτ.1, hτ.2]
      refine (((Real.hasDerivAt_rpow_const (p := (d : ℝ) / 2) (Or.inl h1τ)).comp τ
        hd1).div_const (d : ℝ)).neg.congr_deriv ?_
      field_simp [hd_pos.ne']
    have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * τ)
        volume 0 1 :=
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
        (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := (d : ℝ) / 2) (by positivity))).mono_set
        (by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact Icc_subset_Icc_left (by norm_num))).mul_continuousOn continuousOn_id
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
    simp [F, Real.zero_rpow (by positivity : (d : ℝ) / 2 ≠ 0)]
  change ‖v‖ * (sphericalZonalDensityConst d *
    ∫ τ in (-1 : ℝ)..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) * |τ|) = 2 * stolarskyChordConst d * ‖v‖
  rw [heven, hval, ← mul_stolarskyChordConst hd1]
  have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
  field_simp [hd0]

end ZonalIntegration

/-! ### 2. Spherical Cap Measure, Properties, and Asymptotic Bounds -/

section CapMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The normalized uniform measure `σ_d(C(x; t))` of a spherical cap of height threshold `t` on
the `d`-dimensional unit sphere `S^d ⊆ ℝ^{d + 1}`, defined via the symmetric regularized
incomplete Beta function `I_{(1 - t) / 2}(d / 2, d / 2)`. -/
def sphericalCapMeasure (d : ℕ) (t : ℝ) : ℝ :=
  TauCeti.regularizedIncompleteBeta ((d : ℝ) / 2) ((d : ℝ) / 2) ((1 - t) / 2)

/-- Definitional unfolding of `Metric.sphericalCapMeasure`. -/
theorem sphericalCapMeasure_def (d : ℕ) (t : ℝ) :
    sphericalCapMeasure d t =
      TauCeti.regularizedIncompleteBeta ((d : ℝ) / 2) ((d : ℝ) / 2) ((1 - t) / 2) := rfl

/-- In any finite-dimensional real inner product space `E` with `2 ≤ Module.finrank ℝ E`, the
uniform sphere probability of a closed spherical cap equals `Metric.sphericalCapMeasure`
evaluated at `Module.finrank ℝ E - 1`, for every threshold `t : ℝ`. -/
theorem uniformSphereMeasure_real_closedSphericalCap (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (t : ℝ) :
    (uniformSphereMeasure E).real (closedSphericalCap (x : E) t) =
      sphericalCapMeasure (Module.finrank ℝ E - 1) t := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hcast : ((Module.finrank ℝ E : ℝ) - 1) / 2 = (d : ℝ) / 2 := by
    dsimp [d]; rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]
  have hpre : closedSphericalCap (x : E) t =
      (fun y : sphere (0 : E) 1 ↦ ⟪-(x : E), (y : E)⟫) ⁻¹' Iic (-t) := by
    ext y
    simp only [mem_closedSphericalCap, mem_preimage, mem_Iic, inner_neg_left, neg_le_neg_iff,
      real_inner_comm (y : E) (x : E)]
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by linarith)
  have : IsProbabilityMeasure
      ((uniformSphereMeasure E).map (fun y : sphere (0 : E) 1 ↦ ⟪-(x : E), (y : E)⟫)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have hcdf := TauCeti.Probability.cdf_map_inner_uniformSphereMeasure (E := E) hd (v := -(x : E))
    (neg_ne_zero.mpr (ne_zero_of_mem_sphere one_ne_zero x)) (-t)
  rw [hpre, Measure.real_def, ← Measure.map_apply (by fun_prop) measurableSet_Iic,
    ← Measure.real_def, ← ProbabilityTheory.cdf_eq_real, hcdf, norm_neg,
    norm_eq_of_mem_sphere x, hcast, sphericalCapMeasure_def]
  congr 1; ring

/-- `ENNReal` companion to `Metric.uniformSphereMeasure_real_closedSphericalCap`. -/
theorem uniformSphereMeasure_closedSphericalCap (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (t : ℝ) :
    uniformSphereMeasure E (closedSphericalCap (x : E) t) =
      ENNReal.ofReal (sphericalCapMeasure (Module.finrank ℝ E - 1) t) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← Measure.real_def,
    uniformSphereMeasure_real_closedSphericalCap hd x t]

/-- Every sphere slice `{y : sphere (0 : E) 1 | ⟪(x : E), (y : E)⟫ = t}` has zero uniform sphere
measure whenever `2 ≤ Module.finrank ℝ E`. -/
theorem uniformSphereMeasure_inner_eq_zero (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (t : ℝ) :
    uniformSphereMeasure E {y : sphere (0 : E) 1 | ⟪(x : E), (y : E)⟫ = t} = 0 := by
  let f : sphere (0 : E) 1 → ℝ := fun y ↦ ⟪(x : E), (y : E)⟫
  have hpre : {y : sphere (0 : E) 1 | ⟪(x : E), (y : E)⟫ = t} = f ⁻¹' {t} := rfl
  rw [hpre, ← Measure.map_apply (by fun_prop) (measurableSet_singleton t),
    TauCeti.Probability.map_inner_uniformSphereMeasure hd (x : E), norm_eq_of_mem_sphere x]
  have hmap_pre : (fun u : ℝ ↦ 1 * (-1 + 2 * u)) ⁻¹' {t} = {(t + 1) / 2} := by
    ext u; simp only [mem_preimage, mem_singleton_iff, one_mul]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [Measure.map_apply (by fun_prop) (measurableSet_singleton t), hmap_pre,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal,
    withDensity_apply _ (measurableSet_singleton _)]
  simp

/-- In dimension `finrank ℝ E ≥ 2`, the uniform sphere measure of an open spherical cap equals that
of the corresponding closed spherical cap. -/
theorem uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (t : ℝ) :
    uniformSphereMeasure E (openSphericalCap (x : E) t) =
      uniformSphereMeasure E (closedSphericalCap (x : E) t) := by
  have hdiff : closedSphericalCap (x : E) t \ openSphericalCap (x : E) t =
      {y : sphere (0 : E) 1 | ⟪(x : E), (y : E)⟫ = t} := by
    ext y; simp only [Set.mem_sdiff, mem_closedSphericalCap, mem_openSphericalCap,
      Set.mem_ofPred_eq, not_lt, real_inner_comm (x : E) (y : E)]
    exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩
  refine le_antisymm (measure_mono (openSphericalCap_subset_closedSphericalCap (x : E) t)) ?_
  calc uniformSphereMeasure E (closedSphericalCap (x : E) t)
      ≤ uniformSphereMeasure E (openSphericalCap (x : E) t ∪
          (closedSphericalCap (x : E) t \ openSphericalCap (x : E) t)) :=
        measure_mono fun y hy ↦ by
          by_cases h : y ∈ openSphericalCap (x : E) t
          · exact Or.inl h
          · exact Or.inr ⟨hy, h⟩
    _ ≤ uniformSphereMeasure E (openSphericalCap (x : E) t) +
          uniformSphereMeasure E (closedSphericalCap (x : E) t \ openSphericalCap (x : E) t) :=
        measure_union_le _ _
    _ = uniformSphereMeasure E (openSphericalCap (x : E) t) := by
        rw [hdiff, uniformSphereMeasure_inner_eq_zero hd x t, add_zero]

/-- Real-valued measure of `Metric.openSphericalCap` under `uniformSphereMeasure E`. -/
theorem uniformSphereMeasure_real_openSphericalCap (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (t : ℝ) :
    (uniformSphereMeasure E).real (openSphericalCap (x : E) t) =
      sphericalCapMeasure (Module.finrank ℝ E - 1) t := by
  rw [Measure.real_def, uniformSphereMeasure_openSphericalCap_eq_closedSphericalCap hd x t,
    ← Measure.real_def, uniformSphereMeasure_real_closedSphericalCap hd x t]

/-- Spherical cap measure is invariant under changing the center on `Metric.sphere (0 : E) 1`. -/
theorem uniformSphereMeasure_real_closedSphericalCap_invariant (hd : 2 ≤ Module.finrank ℝ E)
    (x y : sphere (0 : E) 1) (t : ℝ) :
    (uniformSphereMeasure E).real (closedSphericalCap (x : E) t) =
      (uniformSphereMeasure E).real (closedSphericalCap (y : E) t) := by
  rw [uniformSphereMeasure_real_closedSphericalCap hd x t,
    uniformSphereMeasure_real_closedSphericalCap hd y t]

/-- Nonnegativity of `Metric.sphericalCapMeasure`. -/
theorem sphericalCapMeasure_nonneg (d : ℕ) (t : ℝ) : 0 ≤ sphericalCapMeasure d t :=
  TauCeti.regularizedIncompleteBeta_nonneg _ _ _

/-- Upper bound `sphericalCapMeasure d t ≤ 1`. -/
theorem sphericalCapMeasure_le_one (d : ℕ) (t : ℝ) : sphericalCapMeasure d t ≤ 1 :=
  TauCeti.regularizedIncompleteBeta_le_one _ _ _

/-- Range `[0, 1]` of `Metric.sphericalCapMeasure`. -/
theorem sphericalCapMeasure_mem_Icc (d : ℕ) (t : ℝ) : sphericalCapMeasure d t ∈ Icc (0 : ℝ) 1 :=
  ⟨sphericalCapMeasure_nonneg d t, sphericalCapMeasure_le_one d t⟩

/-- For `d ≥ 1` and `t ≤ -1`, `Metric.sphericalCapMeasure d t = 1`. -/
theorem sphericalCapMeasure_eq_one_of_le_neg_one {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ≤ -1) :
    sphericalCapMeasure d t = 1 :=
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  TauCeti.regularizedIncompleteBeta_eq_one_of_one_le ha.le ha (by linarith)

/-- For `d ≥ 1` and `1 ≤ t`, `Metric.sphericalCapMeasure d t = 0`. -/
theorem sphericalCapMeasure_eq_zero_of_one_le {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : 1 ≤ t) :
    sphericalCapMeasure d t = 0 :=
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  TauCeti.regularizedIncompleteBeta_eq_zero_of_nonpos ha.ne' _ (by linarith)

/-- At `t = -1`, `sphericalCapMeasure d (-1) = 1` for `d ≥ 1`. -/
@[simp, grind =]
theorem sphericalCapMeasure_neg_one {d : ℕ} (hd : 1 ≤ d) : sphericalCapMeasure d (-1) = 1 :=
  sphericalCapMeasure_eq_one_of_le_neg_one hd le_rfl

/-- At `t = 1`, `sphericalCapMeasure d 1 = 0` for `d ≥ 1`. -/
@[simp, grind =]
theorem sphericalCapMeasure_one {d : ℕ} (hd : 1 ≤ d) : sphericalCapMeasure d 1 = 0 :=
  sphericalCapMeasure_eq_zero_of_one_le hd le_rfl

/-- Reflection symmetry `σ_d(C(x; -t)) = 1 - σ_d(C(x; t))` for all `d ≥ 1` and `t : ℝ`. -/
theorem sphericalCapMeasure_neg {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    sphericalCapMeasure d (-t) = 1 - sphericalCapMeasure d t := by
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  rw [sphericalCapMeasure_def, sphericalCapMeasure_def,
    TauCeti.regularizedIncompleteBeta_symm ha ha]
  congr 2; ring

/-- A hemisphere has normalized surface measure `1 / 2` in every dimension `d ≥ 1`. -/
@[simp, grind =]
theorem sphericalCapMeasure_zero {d : ℕ} (hd : 1 ≤ d) : sphericalCapMeasure d 0 = 1 / 2 := by
  have h := sphericalCapMeasure_neg hd 0; rw [neg_zero] at h; linarith

/-- Antitonicity of `Metric.sphericalCapMeasure d` on `ℝ`. -/
theorem sphericalCapMeasure_antitone (d : ℕ) : Antitone (sphericalCapMeasure d) := fun _ _ hst ↦
  TauCeti.regularizedIncompleteBeta_monotone ((d : ℝ) / 2) ((d : ℝ) / 2) (by linarith)

/-- Strict antitonicity of `Metric.sphericalCapMeasure d` on `[-1, 1]` for `d ≥ 1`. -/
theorem sphericalCapMeasure_strictAntiOn {d : ℕ} (hd : 1 ≤ d) :
    StrictAntiOn (sphericalCapMeasure d) (Icc (-1) 1) := by
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  intro s hs t ht hst
  exact TauCeti.strictMonoOn_regularizedIncompleteBeta ha ha
    ⟨by linarith [ht.2], by linarith [ht.1]⟩ ⟨by linarith [hs.2], by linarith [hs.1]⟩ (by linarith)

/-- Strict positivity of `sphericalCapMeasure d t` for `d ≥ 1` and `t < 1`. -/
theorem sphericalCapMeasure_pos_of_lt_one {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t < 1) :
    0 < sphericalCapMeasure d t := by
  rcases le_or_gt (-1) t with h1 | h1
  · rw [← sphericalCapMeasure_one hd]
    exact sphericalCapMeasure_strictAntiOn hd ⟨h1, ht.le⟩ ⟨by norm_num, le_rfl⟩ ht
  · rw [sphericalCapMeasure_eq_one_of_le_neg_one hd h1.le]; exact zero_lt_one

/-- Continuity of `Metric.sphericalCapMeasure d` on all of `ℝ` for `d ≥ 1`. -/
theorem continuous_sphericalCapMeasure {d : ℕ} (hd : 1 ≤ d) :
    Continuous (sphericalCapMeasure d) := by
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  exact (TauCeti.continuous_regularizedIncompleteBeta ha.ne' ((d : ℝ) / 2)).comp
    ((continuous_const.sub continuous_id).div_const 2)

/-- Derivative of `Metric.sphericalCapMeasure d` on `(-1, 1)` for `d ≥ 1`:
`(d/dt) σ_d(C(x; t)) = -sphericalZonalDensityConst d * (1 - t ^ 2) ^ (d / 2 - 1)`. -/
theorem hasDerivAt_sphericalCapMeasure {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (sphericalCapMeasure d)
      (-sphericalZonalDensityConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1)) t := by
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  have hx0 : 0 < (1 - t) / 2 := by linarith [ht.2]
  have hx1 : (1 - t) / 2 < 1 := by linarith [ht.1]
  have hinner : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-1 / 2) t :=
    (((hasDerivAt_id t).const_sub 1).div_const 2).congr_deriv (by ring)
  have hcomp := (TauCeti.hasDerivAt_regularizedIncompleteBeta ha ha hx0 hx1).comp t hinner
  refine hcomp.congr_deriv ?_
  have h1p : 0 < 1 + t := by linarith [ht.1]
  have h1m : 0 < 1 - t := by linarith [ht.2]
  rw [show 1 - (1 - t) / 2 = (1 + t) / 2 by ring, Real.div_rpow h1m.le zero_le_two,
    Real.div_rpow h1p.le zero_le_two, show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.mul_rpow h1m.le h1p.le, sphericalZonalDensityConst_eq_inv_two_rpow_mul_beta d]
  have h2pow : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * 2 =
      (2 : ℝ) ^ ((d : ℝ) - 1) := by
    calc (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * (2 : ℝ) ^ ((d : ℝ) / 2 - 1) * 2
        = (2 : ℝ) ^ (((d : ℝ) / 2 - 1) + ((d : ℝ) / 2 - 1)) * (2 : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_add two_pos, Real.rpow_one]
      _ = (2 : ℝ) ^ ((((d : ℝ) / 2 - 1) + ((d : ℝ) / 2 - 1)) + 1) := by
          rw [← Real.rpow_add two_pos]
      _ = (2 : ℝ) ^ ((d : ℝ) - 1) := by congr 1; ring
  have hβne : ProbabilityTheory.beta ((d : ℝ) / 2) ((d : ℝ) / 2) ≠ 0 :=
    (ProbabilityTheory.beta_pos ha ha).ne'
  have h2ne : (2 : ℝ) ^ ((d : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  rw [mul_inv, ← h2pow]; field_simp [hβne, h2ne]

/-- **Exact height-integral formula for spherical cap measure**: for all `d ≥ 1` and `t ∈ [-1, 1]`,
`sphericalCapMeasure d t = sphericalZonalDensityConst d * ∫ τ in t..1, (1 - τ ^ 2) ^ (d / 2 - 1)`.
-/
theorem sphericalCapMeasure_eq_integral {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    sphericalCapMeasure d t =
      sphericalZonalDensityConst d * ∫ τ in t..1, (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1) := by
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd) two_pos
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1)) volume t 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow ha)).mono_set
      (uIcc_subset_uIcc (by simpa [uIcc_of_le] using ht) right_mem_uIcc)
  have hderiv : ∀ τ ∈ Ioo t 1, HasDerivAt (-sphericalCapMeasure d)
      (sphericalZonalDensityConst d * (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1)) τ := fun τ hτ ↦ by
    simpa only [neg_neg, neg_mul] using
      (hasDerivAt_sphericalCapMeasure hd ⟨lt_of_le_of_lt ht.1 hτ.1, hτ.2⟩).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    (continuous_sphericalCapMeasure hd).neg.continuousOn hderiv (hint.const_mul _)
  rw [intervalIntegral.integral_const_mul, Pi.neg_apply, Pi.neg_apply, sphericalCapMeasure_one hd,
    neg_zero, zero_sub, neg_neg] at hftc
  exact hftc.symm

/-- Exact cap measure on `S¹` (`d = 1`): `sphericalCapMeasure 1 t = arccos t / π` on `[-1, 1]`. -/
theorem sphericalCapMeasure_one_dim {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    sphericalCapMeasure 1 t = Real.arccos t / Real.pi := by
  rw [sphericalCapMeasure_eq_integral le_rfl ht, sphericalZonalDensityConst_one]
  have hint : IntervalIntegrable (fun τ : ℝ ↦ (1 - τ ^ 2) ^ ((1 : ℝ) / 2 - 1)) volume t 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).2
      (TauCeti.integrableOn_Ioo_one_sub_sq_rpow (a := (1 : ℝ) / 2) (by norm_num))).mono_set
      (uIcc_subset_uIcc (by simpa [uIcc_of_le] using ht) right_mem_uIcc)
  have hderiv : ∀ τ ∈ Ioo t 1,
      HasDerivAt (-Real.arccos) ((1 - τ ^ 2) ^ ((1 : ℝ) / 2 - 1)) τ := fun τ hτ ↦ by
    have h1τ : 0 < 1 - τ ^ 2 := by nlinarith [lt_of_le_of_lt ht.1 hτ.1, hτ.2]
    refine (Real.hasDerivAt_arccos (lt_of_le_of_lt ht.1 hτ.1).ne' hτ.2.ne).neg.congr_deriv ?_
    rw [neg_neg, one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg h1τ.le]; congr 1; norm_num
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    Real.continuous_arccos.neg.continuousOn hderiv hint
  simp only [Nat.cast_one] at *
  rw [hftc, Pi.neg_apply, Pi.neg_apply, Real.arccos_one, neg_zero, zero_sub, neg_neg]; ring

/-- Exact cap measure on `S²` (`d = 2`): `sphericalCapMeasure 2 t = (1 - t) / 2` on `[-1, 1]`. -/
theorem sphericalCapMeasure_two_dim {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    sphericalCapMeasure 2 t = (1 - t) / 2 := by
  rw [sphericalCapMeasure_eq_integral (by norm_num : 1 ≤ 2) ht, sphericalZonalDensityConst_two]
  have hcon : ∫ τ in t..1, (1 - τ ^ 2) ^ (((2 : ℕ) : ℝ) / 2 - 1) = ∫ _ in t..1, (1 : ℝ) :=
    intervalIntegral.integral_congr fun _ _ ↦ by norm_num
  rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring

/-- Average of `sphericalCapMeasure d (α * t)` over `t ∈ [-1, 1]` equals `1` for every `d ≥ 1`
and `α : ℝ`. -/
theorem integral_sphericalCapMeasure_mul_Icc {d : ℕ} (hd : 1 ≤ d) (α : ℝ) :
    ∫ t in (-1 : ℝ)..1, sphericalCapMeasure d (α * t) = 1 := by
  have hI : IntervalIntegrable (fun t : ℝ ↦ sphericalCapMeasure d (α * t)) volume (-1) 1 :=
    ((continuous_sphericalCapMeasure hd).comp
      (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hIneg : IntervalIntegrable (fun t : ℝ ↦ sphericalCapMeasure d (-(α * t))) volume (-1) 1 :=
    ((continuous_sphericalCapMeasure hd).comp
      (continuous_const.mul continuous_id).neg).intervalIntegrable _ _
  have hsym : ∫ t in (-1 : ℝ)..1, sphericalCapMeasure d (-(α * t)) =
      ∫ t in (-1 : ℝ)..1, sphericalCapMeasure d (α * t) := by
    simpa [neg_neg, mul_neg] using intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun t : ℝ ↦ sphericalCapMeasure d (α * t))
  have hsum : (∫ t in (-1 : ℝ)..1, sphericalCapMeasure d (α * t)) +
      ∫ t in (-1 : ℝ)..1, sphericalCapMeasure d (-(α * t)) = 2 := by
    rw [← intervalIntegral.integral_add hI hIneg]
    have hconst : ∫ t in (-1 : ℝ)..1, (sphericalCapMeasure d (α * t) +
        sphericalCapMeasure d (-(α * t))) = ∫ _ in (-1 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [sphericalCapMeasure_neg hd]; ring
    rw [hconst, intervalIntegral.integral_const, smul_eq_mul]; norm_num
  linarith

/-! ### Non-Asymptotic Two-Sided Spherical Cap-Measure Estimates -/

/-- Substitution `(1 - t ^ 2) * u = 1 - τ ^ 2` for `t ∈ (0, 1)` and `d ≥ 1`. -/
theorem sphericalCapMeasure_eq_change_of_var {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sphericalCapMeasure d t =
      ((d : ℝ) / 2) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) *
        ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ)) := by
  rw [sphericalCapMeasure_eq_integral hd ⟨by linarith [ht.1], ht.2.le⟩]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
  let φ : ℝ → ℝ := fun u ↦ Real.sqrt (1 - (1 - t ^ 2) * u)
  have harg_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - (1 - t ^ 2) * u := fun u hu ↦ by
    nlinarith [hu.1, hu.2, h1t2, ht2_pos]
  have hφ_im : φ '' Ioo (0 : ℝ) 1 = Ioo t 1 := by
    ext τ; simp only [mem_image, mem_Ioo, φ]
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      have ht_sq : t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht.1.le).symm
      refine ⟨?_, ?_⟩
      · calc t = Real.sqrt (t ^ 2) := ht_sq
          _ < Real.sqrt (1 - (1 - t ^ 2) * u) := Real.sqrt_lt_sqrt ht2_pos.le (by nlinarith)
      · calc Real.sqrt (1 - (1 - t ^ 2) * u) < Real.sqrt 1 :=
            Real.sqrt_lt_sqrt (harg_pos u ⟨hu0.le, hu1.le⟩).le (by nlinarith)
          _ = 1 := Real.sqrt_one
    · rintro ⟨hτt, hτ1⟩
      have h1τ2 : 0 < 1 - τ ^ 2 := by nlinarith [ht.1.trans hτt, hτ1]
      refine ⟨(1 - τ ^ 2) / (1 - t ^ 2),
        ⟨div_pos h1τ2 h1t2, (div_lt_one h1t2).2 (by nlinarith [ht.1, hτt])⟩, ?_⟩
      rw [show 1 - (1 - t ^ 2) * ((1 - τ ^ 2) / (1 - t ^ 2)) = τ ^ 2 by field_simp [h1t2.ne']; ring,
        Real.sqrt_sq (ht.1.le.trans hτt.le)]
  have hφ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt φ (-(1 - t ^ 2) / (2 * φ u)) (Ioo 0 1) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (1 - t ^ 2) * s) (-(1 - t ^ 2)) u :=
      (((hasDerivAt_id u).const_mul (1 - t ^ 2)).const_sub 1).congr_deriv (by ring)
    exact ((hlin.sqrt (harg_pos u ⟨hu.1.le, hu.2.le⟩).ne').congr_deriv
      (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioo (0 : ℝ) 1) := fun u₁ hu₁ u₂ hu₂ h ↦ by
    have h1 := congrArg (· ^ 2) h
    rw [Real.sq_sqrt (harg_pos u₁ ⟨hu₁.1.le, hu₁.2.le⟩).le,
      Real.sq_sqrt (harg_pos u₂ ⟨hu₂.1.le, hu₂.2.le⟩).le] at h1
    nlinarith [h1t2]
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hφ_deriv hφ_inj
    (fun τ : ℝ ↦ (1 - τ ^ 2) ^ ((d : ℝ) / 2 - 1))
  rw [hφ_im, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le] at hcov
  simp only [smul_eq_mul] at hcov
  rw [hcov]
  have hcongr :
      ∫ u in Ioo (0 : ℝ) 1, |-(1 - t ^ 2) / (2 * φ u)| * (1 - φ u ^ 2) ^ ((d : ℝ) / 2 - 1) =
        ((1 / 2 : ℝ) * (1 - t ^ 2) ^ ((d : ℝ) / 2)) *
          ∫ u in Ioo (0 : ℝ) 1, u ^ ((d : ℝ) / 2 - 1) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hpos := harg_pos u ⟨hu.1.le, hu.2.le⟩
    have habs : |-(1 - t ^ 2) / (2 * φ u)| =
        (1 / 2 : ℝ) * (1 - t ^ 2) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ)) := by
      rw [abs_div, abs_neg, abs_of_pos h1t2, abs_of_pos (mul_pos two_pos (Real.sqrt_pos.2 hpos))]
      rw [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hpos.le]; ring
    rw [habs, show 1 - φ u ^ 2 = (1 - t ^ 2) * u by rw [Real.sq_sqrt hpos.le]; ring,
      Real.mul_rpow h1t2.le hu.1.le]
    have hpow : (1 - t ^ 2) * (1 - t ^ 2) ^ ((d : ℝ) / 2 - 1) = (1 - t ^ 2) ^ ((d : ℝ) / 2) := by
      conv_lhs => lhs; rw [← Real.rpow_one (1 - t ^ 2)]
      rw [← Real.rpow_add h1t2]; congr 1; ring
    linear_combination
      u ^ ((d : ℝ) / 2 - 1) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ)) * (1 / 2 : ℝ) * hpow
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← mul_stolarskyChordConst hd]
  ring

/-- Integration-by-parts identity for spherical cap measures (`d ≥ 1`, `t ∈ (0, 1)`). -/
theorem sphericalCapMeasure_eq_ibp {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sphericalCapMeasure d t =
      stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) -
        (1 / 2 : ℝ) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) *
          ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2) * (1 - (1 - t ^ 2) * u) ^ (-(3 / 2 : ℝ)) := by
  rw [sphericalCapMeasure_eq_change_of_var hd ht]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
  have harg_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - (1 - t ^ 2) * u := fun u hu ↦ by
    nlinarith [hu.1, hu.2, h1t2, ht2_pos]
  let u_fn : ℝ → ℝ := fun u ↦ u ^ ((d : ℝ) / 2)
  let u'_fn : ℝ → ℝ := fun u ↦ ((d : ℝ) / 2) * u ^ ((d : ℝ) / 2 - 1)
  let v_fn : ℝ → ℝ := fun u ↦ (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ))
  let v'_fn : ℝ → ℝ := fun u ↦ ((1 - t ^ 2) / 2) * (1 - (1 - t ^ 2) * u) ^ (-(3 / 2 : ℝ))
  have hu_cont : ContinuousOn u_fn (uIcc 0 1) :=
    (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn
  have hv_cont : ContinuousOn v_fn (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const fun u hu ↦
      Or.inl (harg_pos u hu).ne'
  have hu_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt u_fn (u'_fn u) u := fun _ hu ↦
    Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')
  have hv_deriv : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt v_fn (v'_fn u) u := fun u hu ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - (1 - t ^ 2) * s) (-(1 - t ^ 2)) u :=
      (((hasDerivAt_id u).const_mul (1 - t ^ 2)).const_sub 1).congr_deriv (by ring)
    refine ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (harg_pos u ⟨hu.1.le, hu.2.le⟩).ne')).comp u hlin).congr_deriv ?_
    dsimp [v'_fn]; norm_num [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
  have hu'_int : IntervalIntegrable u'_fn volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by linarith : (-1 : ℝ) < (d : ℝ) / 2 - 1)).const_mul _
  have hv'_int : IntervalIntegrable v'_fn volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.const_mul ((continuousOn_const.sub (continuousOn_const.mul
      continuousOn_id)).rpow_const fun u hu ↦ Or.inl (harg_pos u hu).ne') _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hu_deriv)
    (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using hv_deriv) hu'_int hv'_int
  have hv1 : v_fn 1 = t⁻¹ := by
    dsimp [v_fn]; rw [mul_one, show (1 : ℝ) - (1 - t ^ 2) = t ^ 2 by ring,
      Real.rpow_neg ht2_pos.le, ← Real.sqrt_eq_rpow, Real.sqrt_sq ht.1.le]
  have hu0 : u_fn 0 = 0 := Real.zero_rpow (by positivity)
  have hu1 : u_fn 1 = 1 := Real.one_rpow _
  have hlhs_eq : ∫ u in (0 : ℝ)..1, u_fn u * v'_fn u = ((1 - t ^ 2) / 2) *
      ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2) * (1 - (1 - t ^ 2) * u) ^ (-(3 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [u_fn, v'_fn]; ring
  have hrhs_eq : ∫ u in (0 : ℝ)..1, u'_fn u * v_fn u = ((d : ℝ) / 2) *
      ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [u'_fn, v_fn]; ring
  rw [hlhs_eq, hrhs_eq, hu1, hv1, hu0, zero_mul, sub_zero, one_mul] at hibp
  have hkey : ((d : ℝ) / 2) * ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) *
        (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ)) =
      t⁻¹ - ((1 - t ^ 2) / 2) * ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2) *
        (1 - (1 - t ^ 2) * u) ^ (-(3 / 2 : ℝ)) := by linarith
  have hmul_pow : (1 - t ^ 2) ^ ((d : ℝ) / 2) * (1 - t ^ 2) = (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) := by
    conv_lhs => rhs; rw [← Real.rpow_one (1 - t ^ 2)]
    rw [← Real.rpow_add h1t2]
  let I : ℝ := ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2) * (1 - (1 - t ^ 2) * u) ^ (-(3 / 2 : ℝ))
  have hmul_sub : stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) *
        (((1 - t ^ 2) / 2) * I) =
      (1 / 2 : ℝ) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) * I := by
    calc stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) * (((1 - t ^ 2) / 2) * I)
        = (1 / 2 : ℝ) * stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) * (1 - t ^ 2)) * I :=
          by ring
      _ = (1 / 2 : ℝ) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) * I := by
          rw [hmul_pow]
  calc ((d : ℝ) / 2) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) *
        ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ))
      = stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) * (((d : ℝ) / 2) *
          ∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2 - 1) * (1 - (1 - t ^ 2) * u) ^ (-(1 / 2 : ℝ))) := by
        ring
    _ = stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) * (t⁻¹ - ((1 - t ^ 2) / 2) * I) := by
        rw [hkey]
    _ = stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) -
          (1 / 2 : ℝ) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) * I := by
        rw [mul_sub, ← hmul_sub, div_eq_mul_inv]; ring

/-- Sharp non-asymptotic two-sided bounds for `Metric.sphericalCapMeasure d t` in terms of
`Metric.stolarskyChordConst d` (`d ≥ 1`, `t ∈ (0, 1)`). -/
theorem sphericalCapMeasure_bounds_stolarskyChordConst {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) *
        (1 - 1 / (((d : ℝ) + 2) * t ^ 2)) < sphericalCapMeasure d t ∧
      sphericalCapMeasure d t < stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht.1
  have harg_pos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < 1 - (1 - t ^ 2) * u := fun u hu ↦ by
    nlinarith [hu.1, hu.2, h1t2, ht2_pos]
  let f : ℝ → ℝ := fun u ↦ u ^ ((d : ℝ) / 2) * (1 - (1 - t ^ 2) * u) ^ (-(3 / 2 : ℝ))
  let g : ℝ → ℝ := fun u ↦ u ^ ((d : ℝ) / 2) * t ^ (-3 : ℝ)
  have hf_cont : ContinuousOn f (Icc 0 1) := ContinuousOn.mul
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn)
    ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).rpow_const fun u hu ↦
      Or.inl (harg_pos u hu).ne')
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).continuousOn).mul continuousOn_const
  have hf_nonneg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f u := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg hu.1 _) (Real.rpow_nonneg (harg_pos u hu).le _)
  have hf_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < f u := fun u hu ↦
    mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos (harg_pos u ⟨hu.1.le, hu.2.le⟩) _)
  have ht3_eq : (t ^ 2) ^ (-(3 / 2 : ℝ)) = t ^ (-3 : ℝ) := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.1.le]; norm_num
  have hf_le_g : ∀ u ∈ Icc (0 : ℝ) 1, f u ≤ g u := fun u hu ↦ by
    have hle : t ^ 2 ≤ 1 - (1 - t ^ 2) * u := by nlinarith [hu.2, h1t2]
    have hpow := Real.rpow_le_rpow_of_nonpos ht2_pos hle (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [ht3_eq] at hpow
    exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hu.1 _)
  have hf_lt_g : ∀ u ∈ Ioo (0 : ℝ) 1, f u < g u := fun u hu ↦ by
    have hgt : t ^ 2 < 1 - (1 - t ^ 2) * u := by nlinarith [hu.2, h1t2]
    have hpow := Real.rpow_lt_rpow_of_neg ht2_pos hgt (by norm_num : -(3 / 2 : ℝ) < 0)
    rw [ht3_eq] at hpow
    exact mul_lt_mul_of_pos_left hpow (Real.rpow_pos_of_pos hu.1 _)
  have hint_pos : 0 < ∫ u in (0 : ℝ)..1, f u := intervalIntegral.integral_pos zero_lt_one hf_cont
    (fun u hu ↦ hf_nonneg u (Ioc_subset_Icc_self hu)) ⟨1 / 2, by norm_num, hf_pos _ (by norm_num)⟩
  have hint_lt : ∫ u in (0 : ℝ)..1, f u < ∫ u in (0 : ℝ)..1, g u := by
    have hdiff_pos : 0 < ∫ u in (0 : ℝ)..1, (g u - f u) :=
      intervalIntegral.integral_pos zero_lt_one (hg_cont.sub hf_cont)
        (fun u hu ↦ sub_nonneg.mpr (hf_le_g u (Ioc_subset_Icc_self hu)))
        ⟨1 / 2, by norm_num, sub_pos.mpr (hf_lt_g _ (by norm_num))⟩
    rw [intervalIntegral.integral_sub (hg_cont.intervalIntegrable_of_Icc zero_le_one)
      (hf_cont.intervalIntegrable_of_Icc zero_le_one)] at hdiff_pos
    linarith
  have hg_val : ∫ u in (0 : ℝ)..1, g u = (1 / ((d : ℝ) / 2 + 1)) * t ^ (-3 : ℝ) := by
    rw [show (∫ u in (0 : ℝ)..1, g u) = (∫ u in (0 : ℝ)..1, u ^ ((d : ℝ) / 2)) * t ^ (-3 : ℝ) by
        simp [g, intervalIntegral.integral_mul_const],
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith),
      sub_zero]
  have hibp := sphericalCapMeasure_eq_ibp hd ht
  have hCpos : 0 < stolarskyChordConst d := stolarskyChordConst_pos hd
  have hpref_pos : 0 < (1 / 2 : ℝ) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) :=
    mul_pos (mul_pos (by norm_num) hCpos) (Real.rpow_pos_of_pos h1t2 _)
  refine ⟨?_, by rw [hibp]; linarith [mul_pos hpref_pos hint_pos]⟩
  have hrem : (1 / 2 : ℝ) * stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) *
      (∫ u in (0 : ℝ)..1, f u) <
      stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) *
        (1 / (((d : ℝ) + 2) * t ^ 2)) := by
    refine (mul_lt_mul_of_pos_left (hint_lt.trans_eq hg_val) hpref_pos).trans_le ?_
    rw [show (1 - t ^ 2) ^ ((d : ℝ) / 2 + 1) = (1 - t ^ 2) ^ ((d : ℝ) / 2) * (1 - t ^ 2) by
        rw [Real.rpow_add h1t2, Real.rpow_one],
      show t ^ (-3 : ℝ) = (t ^ 3)⁻¹ by
        rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg ht.1.le, Real.rpow_natCast]]
    have hCpow : 0 ≤ stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) :=
      mul_nonneg hCpos.le (Real.rpow_nonneg h1t2.le _)
    have hle1 : 1 - t ^ 2 ≤ 1 := by linarith [ht2_pos]
    calc (1 / 2 : ℝ) * stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) * (1 - t ^ 2)) *
          ((1 / ((d : ℝ) / 2 + 1)) * (t ^ 3)⁻¹)
        = stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) * (1 - t ^ 2) *
            (1 / (((d : ℝ) + 2) * t ^ 3)) := by
          field_simp [ht.1.ne', show (d : ℝ) + 2 ≠ 0 by positivity]
      _ ≤ stolarskyChordConst d * (1 - t ^ 2) ^ ((d : ℝ) / 2) * 1 *
            (1 / (((d : ℝ) + 2) * t ^ 3)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 hCpow)
            (by have ht_pos : 0 < t := ht.1; positivity)
      _ = stolarskyChordConst d * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) *
            (1 / (((d : ℝ) + 2) * t ^ 2)) := by
          field_simp [ht.1.ne', show (d : ℝ) + 2 ≠ 0 by positivity]
  rw [hibp]; linarith

/-- **Non-asymptotic two-sided spherical cap-measure estimates** (`d ≥ 1`, `t ∈ (0, 1)`):
`√(1 - 1 / d) / √(2π d) * ((1 - t^2)^(d/2) / t) * (1 - 1 / ((d + 2) * t^2)) < σ_d(C(x; t))`
and `σ_d(C(x; t)) < 1 / √(2π d) * ((1 - t^2)^(d/2) / t)`. -/
theorem sphericalCapMeasure_bounds {d : ℕ} (hd : 1 ≤ d) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d)) *
        ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) * (1 - 1 / (((d : ℝ) + 2) * t ^ 2)) <
      sphericalCapMeasure d t ∧
      sphericalCapMeasure d t <
        (1 / Real.sqrt (2 * Real.pi * d)) * ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) := by
  obtain ⟨hClow, hChigh⟩ := stolarskyChordConst_bounds hd
  obtain ⟨hlow, hhigh⟩ := sphericalCapMeasure_bounds_stolarskyChordConst hd ht
  have hfac_pos : 0 < (1 - t ^ 2) ^ ((d : ℝ) / 2) / t :=
    div_pos (Real.rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _) ht.1
  refine ⟨?_, hhigh.trans (mul_lt_mul_of_pos_right hChigh hfac_pos)⟩
  by_cases hpos : 0 < 1 - 1 / (((d : ℝ) + 2) * t ^ 2)
  · exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hClow hfac_pos) hpos).trans hlow
  · have hcoeff_nn : 0 ≤ (Real.sqrt (1 - 1 / (d : ℝ)) / Real.sqrt (2 * Real.pi * d)) *
        ((1 - t ^ 2) ^ ((d : ℝ) / 2) / t) := by positivity
    exact (mul_nonpos_of_nonneg_of_nonpos hcoeff_nn (not_lt.mp hpos)).trans_lt
      (sphericalCapMeasure_pos_of_lt_one hd ht.2)

/-- Exponential concentration upper bound for spherical cap measures (`d ≥ 1`, `t ∈ (0, 1)`). -/
theorem sphericalCapMeasure_lt_exp_of_mem_Ioo {d : ℕ} (hd : 1 ≤ d)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    sphericalCapMeasure d t <
      (1 / Real.sqrt (2 * Real.pi * d)) * (Real.exp (-((d : ℝ) * t ^ 2) / 2) / t) := by
  refine (sphericalCapMeasure_bounds hd ht).2.trans_le ?_
  have h1t2 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hrpow : (1 - t ^ 2) ^ ((d : ℝ) / 2) ≤ Real.exp (-((d : ℝ) * t ^ 2) / 2) := by
    calc (1 - t ^ 2) ^ ((d : ℝ) / 2)
        ≤ (Real.exp (-(t ^ 2))) ^ ((d : ℝ) / 2) :=
          Real.rpow_le_rpow h1t2 (by linarith [Real.add_one_le_exp (-(t ^ 2))]) (by positivity)
      _ = Real.exp (-((d : ℝ) * t ^ 2) / 2) := by rw [← Real.exp_mul]; congr 1; ring
  have hdiv : (1 - t ^ 2) ^ ((d : ℝ) / 2) / t ≤ Real.exp (-((d : ℝ) * t ^ 2) / 2) / t :=
    div_le_div_of_nonneg_right hrpow ht.1.le
  exact mul_le_mul_of_nonneg_left hdiv (by positivity)

end CapMeasure

/-! ### 3. Distance Integrals and Inner-Product Moments -/

section DistanceAndMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Closed-form Gamma expression for the expected Euclidean chordal distance
`I_d = 2 ^ d * Γ((d + 1) / 2) ^ 2 / (√π * Γ(d + 1 / 2))` on `S^d`. -/
def sphericalChordIntegral (d : ℕ) : ℝ :=
  (2 : ℝ) ^ d * (Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 /
    (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) + 1 / 2)))

/-- Definitional unfolding of `Metric.sphericalChordIntegral`. -/
theorem sphericalChordIntegral_def (d : ℕ) :
    sphericalChordIntegral d =
      (2 : ℝ) ^ d * (Real.Gamma (((d : ℝ) + 1) / 2) ^ 2 /
        (Real.sqrt Real.pi * Real.Gamma ((d : ℝ) + 1 / 2))) := rfl

/-- Positivity of `Metric.sphericalChordIntegral d` for all `d ≥ 1`. -/
theorem sphericalChordIntegral_pos {d : ℕ} (hd : 1 ≤ d) : 0 < sphericalChordIntegral d := by
  have hd_cast : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [sphericalChordIntegral_def]
  positivity

/-- On `S¹` (`d = 1`), `sphericalChordIntegral 1 = 4 / π`. -/
@[simp, grind =]
theorem sphericalChordIntegral_one : sphericalChordIntegral 1 = 4 / Real.pi := by
  rw [sphericalChordIntegral_def]
  norm_num [Real.Gamma_one]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]; ring

/-- On `S²` (`d = 2`), `sphericalChordIntegral 2 = 4 / 3`. -/
@[simp, grind =]
theorem sphericalChordIntegral_two : sphericalChordIntegral 2 = 4 / 3 := by
  rw [sphericalChordIntegral_def]
  norm_num only [Nat.cast_ofNat]
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0),
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]; ring

/-- **Expected chordal distance from a fixed point on `Metric.sphere (0 : E) 1`**:
for `2 ≤ finrank ℝ E` and `x : sphere (0 : E) 1`,
`∫ y, dist x y ∂uniformSphereMeasure E = sphericalChordIntegral (finrank ℝ E - 1)`. -/
theorem integral_dist_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) (x : sphere (0 : E) 1) :
    ∫ y : sphere (0 : E) 1, dist x y ∂uniformSphereMeasure E =
      sphericalChordIntegral (Module.finrank ℝ E - 1) := by
  let d : ℕ := Module.finrank ℝ E - 1
  have hd1 : 1 ≤ d := by omega
  let a : ℝ := (d : ℝ) / 2
  have ha : 0 < a := div_pos (Nat.cast_pos.mpr hd1) two_pos
  have hcast : ((Module.finrank ℝ E : ℝ) - 1) / 2 = a := by
    dsimp [a, d]; rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]
  have hdist : (fun y : sphere (0 : E) 1 ↦ dist x y) =
      fun y : sphere (0 : E) 1 ↦ Real.sqrt (2 * (1 - ⟪(x : E), (y : E)⟫)) := by
    ext y; rw [← dist_sq_unitSphere_eq x y, Real.sqrt_sq dist_nonneg]
  have hmap := map_inner_uniformSphereMeasure (E := E) hd (x : E)
  rw [norm_eq_of_mem_sphere x] at hmap
  simp only [one_mul, hcast] at hmap
  have hm1 : ∫ y : sphere (0 : E) 1, Real.sqrt (2 * (1 - ⟪(x : E), (y : E)⟫))
        ∂uniformSphereMeasure E =
      ∫ τ : ℝ, Real.sqrt (2 * (1 - τ))
        ∂(uniformSphereMeasure E).map (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫) :=
    (integral_map (μ := uniformSphereMeasure E)
      (φ := fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫)
      (Continuous.measurable (by fun_prop)).aemeasurable
      (f := fun τ : ℝ ↦ Real.sqrt (2 * (1 - τ))) (by fun_prop)).symm
  rw [hdist, hm1, hmap,
    integral_map (Continuous.measurable (by fun_prop)).aemeasurable (by fun_prop)]
  have hae : (fun u : ℝ ↦ Real.sqrt (2 * (1 - (-1 + 2 * u)))) =ᵐ[betaMeasure a a]
      fun u : ℝ ↦ 2 * (u ^ (0 : ℝ) * (1 - u) ^ (1 / 2 : ℝ)) := by
    filter_upwards [ae_mem_Ioo_betaMeasure a a] with u hu
    have h1u : 0 ≤ 1 - u := by linarith [hu.2]
    rw [Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow,
      show 2 * (1 - (-1 + 2 * u)) = 2 ^ 2 * (1 - u) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [integral_congr_ae hae, integral_const_mul,
    integral_rpow_mul_one_sub_rpow_betaMeasure ha ha (by linarith) (by linarith)]
  have hdup : Real.sqrt Real.pi * Real.Gamma (2 * a) =
      (2 : ℝ) ^ (2 * a - 1) * (Real.Gamma a * Real.Gamma (a + 1 / 2)) := by
    have h := Real.Gamma_mul_Gamma_add_half a
    have hpow : (2 : ℝ) ^ (2 * a - 1) * (2 : ℝ) ^ (1 - 2 * a) = 1 := by
      rw [← Real.rpow_add two_pos]; simp
    calc Real.sqrt Real.pi * Real.Gamma (2 * a)
        = ((2 : ℝ) ^ (2 * a - 1) * (2 : ℝ) ^ (1 - 2 * a)) *
            (Real.sqrt Real.pi * Real.Gamma (2 * a)) := by rw [hpow, one_mul]
      _ = (2 : ℝ) ^ (2 * a - 1) * (Real.Gamma a * Real.Gamma (a + 1 / 2)) := by rw [h]; ring
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  have hGah : Real.Gamma (a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2a : Real.Gamma (2 * a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hG2ah : Real.Gamma (2 * a + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have h2_eq : (2 : ℝ) * (2 : ℝ) ^ (2 * a - 1) = (2 : ℝ) ^ d := by
    rw [show 2 * a = (d : ℝ) by dsimp [a]; ring, ← Real.rpow_natCast 2 d]
    conv_lhs => lhs; rw [← Real.rpow_one 2]
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have harg1 : (((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) / 2 = a + 1 / 2 := by
    change ((d : ℝ) + 1) / 2 = a + 1 / 2; dsimp [a]; ring
  have harg2 : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1 / 2 = 2 * a + 1 / 2 := by
    change (d : ℝ) + 1 / 2 = 2 * a + 1 / 2; dsimp [a]; ring
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta, add_zero,
    show a + (a + 1 / 2) = 2 * a + 1 / 2 by ring, show a + a = 2 * a by ring,
    sphericalChordIntegral_def, harg1, harg2]
  calc 2 * ((Real.Gamma a * Real.Gamma (a + 1 / 2) / Real.Gamma (2 * a + 1 / 2)) /
        (Real.Gamma a * Real.Gamma a / Real.Gamma (2 * a)))
      = 2 * (Real.Gamma (a + 1 / 2) * Real.Gamma (2 * a) /
          (Real.Gamma a * Real.Gamma (2 * a + 1 / 2))) := by
        field_simp [hGa, hGah, hG2a, hG2ah]
    _ = 2 * (Real.Gamma (a + 1 / 2) * (Real.sqrt Real.pi * Real.Gamma (2 * a)) /
          (Real.sqrt Real.pi * Real.Gamma a * Real.Gamma (2 * a + 1 / 2))) := by
        field_simp [hGa, hG2ah, hpi]
    _ = 2 * (Real.Gamma (a + 1 / 2) *
          ((2 : ℝ) ^ (2 * a - 1) * (Real.Gamma a * Real.Gamma (a + 1 / 2))) /
          (Real.sqrt Real.pi * Real.Gamma a * Real.Gamma (2 * a + 1 / 2))) := by
        rw [hdup]
    _ = (2 : ℝ) ^ d * (Real.Gamma (a + 1 / 2) ^ 2 /
          (Real.sqrt Real.pi * Real.Gamma (2 * a + 1 / 2))) := by
        rw [← h2_eq]; field_simp [hGa, hG2ah, hpi]

/-- Norm-difference formulation of `Metric.integral_dist_uniformSphereMeasure`. -/
theorem integral_norm_sub_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) :
    ∫ y : sphere (0 : E) 1, ‖(x : E) - (y : E)‖ ∂uniformSphereMeasure E =
      sphericalChordIntegral (Module.finrank ℝ E - 1) := by
  simpa only [← dist_eq_norm, ← Subtype.dist_eq] using integral_dist_uniformSphereMeasure hd x

/-- **Double chordal distance integral** `I_d = ∬ ‖x - y‖ dσ(y) dσ(x)` on
`Metric.sphere (0 : E) 1`. -/
theorem integral_integral_dist_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E) :
    ∫ x : sphere (0 : E) 1, ∫ y : sphere (0 : E) 1, dist x y ∂uniformSphereMeasure E
        ∂uniformSphereMeasure E =
      sphericalChordIntegral (Module.finrank ℝ E - 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by linarith)
  simp_rw [integral_dist_uniformSphereMeasure hd]
  simp

/-- **Expected normalized geodesic distance from a fixed point**: for every nontrivial
finite-dimensional real inner product space `E`, `∫ y, sphericalDist 1 x y / π dσ = 1 / 2`. -/
theorem integral_sphericalDist_div_pi_uniformSphereMeasure [Nontrivial E]
    (x : sphere (0 : E) 1) :
    ∫ y : sphere (0 : E) 1, sphericalDist 1 x y / Real.pi ∂uniformSphereMeasure E = 1 / 2 := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun y hy ↦ by simpa using hy
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hangle : (fun y : sphere (0 : E) 1 ↦ sphericalDist 1 x y / Real.pi) =
      fun y : sphere (0 : E) 1 ↦ Real.arccos ⟪(x : E), (y : E)⟫ / Real.pi := by
    ext y
    have hcos : Real.cos (InnerProductGeometry.angle (x : E) (y : E)) = ⟪(x : E), (y : E)⟫ := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (x : E) (y : E)
      rwa [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, mul_one] at h
    rw [sphericalDist_apply, one_mul, ← hcos,
      Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)]
  have hcont : Continuous (fun y : sphere (0 : E) 1 ↦ sphericalDist 1 x y / Real.pi) := by
    rw [hangle]; exact (Real.continuous_arccos.comp (by fun_prop)).div_const Real.pi
  have hint : Integrable (fun y : sphere (0 : E) 1 ↦ sphericalDist 1 x y / Real.pi)
      (uniformSphereMeasure E) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hswap : ∫ y : sphere (0 : E) 1, sphericalDist 1 x y / Real.pi ∂uniformSphereMeasure E =
      ∫ y : sphere (0 : E) 1, sphericalDist 1 x (g y) / Real.pi ∂uniformSphereMeasure E := by
    have hm := integral_map (μ := uniformSphereMeasure E) hg_meas.aemeasurable
      hcont.aestronglyMeasurable
    rw [f.map_uniformSphereMeasure] at hm
    exact hm
  have hneg_eq : (fun y : sphere (0 : E) 1 ↦ sphericalDist 1 x (g y) / Real.pi) =
      fun y : sphere (0 : E) 1 ↦ 1 - sphericalDist 1 x y / Real.pi := by
    ext y
    have hgy : (g y : E) = -(y : E) := by
      dsimp only [g]; rw [Subtype.map_coe]; simp [f]
    rw [sphericalDist_apply, sphericalDist_apply, hgy, one_mul, one_mul,
      InnerProductGeometry.angle_neg_right, sub_div, div_self Real.pi_pos.ne']
  rw [hneg_eq, integral_sub (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at hswap
  linarith

/-- **Double normalized geodesic distance integral**:
`∬ (sphericalDist 1 x y / π) dσ(y) dσ(x) = 1 / 2`. -/
theorem integral_integral_sphericalDist_div_pi_uniformSphereMeasure [Nontrivial E] :
    ∫ x : sphere (0 : E) 1,
        ∫ y : sphere (0 : E) 1, sphericalDist 1 x y / Real.pi ∂uniformSphereMeasure E
        ∂uniformSphereMeasure E = 1 / 2 := by
  simp_rw [integral_sphericalDist_div_pi_uniformSphereMeasure]
  simp

/-- **Even inner-product moments on `Metric.sphere (0 : E) 1`**: for `2 ≤ finrank ℝ E`,
`x : sphere (0 : E) 1`, and `r : ℕ`,
`∫ y, ⟪(x : E), (y : E)⟫ ^ (2 * r) dσ = Γ((d+1)/2) * Γ(r+1/2) / (Γ(1/2) * Γ(r+(d+1)/2))`
where `d = finrank ℝ E - 1`. -/
theorem integral_inner_pow_two_mul_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (r : ℕ) :
    ∫ y : sphere (0 : E) 1, ⟪(x : E), (y : E)⟫ ^ (2 * r) ∂uniformSphereMeasure E =
      Real.Gamma (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1 / 2) * Real.Gamma (1 / 2 + (r : ℝ)) /
        (Real.Gamma (1 / 2) *
          Real.Gamma (1 / 2 + ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 + (r : ℝ))) := by
  let d : ℕ := Module.finrank ℝ E - 1
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (by omega)) two_pos
  have hcast : ((Module.finrank ℝ E : ℝ) - 1) / 2 = (d : ℝ) / 2 := by
    dsimp [d]; rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]
  have hpow : (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫ ^ (2 * r)) =
      fun y : sphere (0 : E) 1 ↦ (⟪(x : E), (y : E)⟫ ^ 2) ^ r := by
    ext y; rw [← pow_mul, mul_comm 2 r]
  have hmap := map_sq_inner_uniformSphereMeasure (E := E) hd (x : E)
  rw [norm_eq_of_mem_sphere x, one_pow, hcast] at hmap
  simp only [one_mul] at hmap
  have hm1 : ∫ y : sphere (0 : E) 1, (⟪(x : E), (y : E)⟫ ^ 2) ^ r ∂uniformSphereMeasure E =
      ∫ u : ℝ, u ^ r
        ∂(uniformSphereMeasure E).map (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫ ^ 2) :=
    (integral_map (μ := uniformSphereMeasure E)
      (φ := fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫ ^ 2)
      (Continuous.measurable (by fun_prop)).aemeasurable
      (f := fun u : ℝ ↦ u ^ r) (by fun_prop)).symm
  rw [hpow, hm1, hmap,
    integral_map (Continuous.measurable (by fun_prop)).aemeasurable (by fun_prop)]
  have hm := integral_pow_betaMeasure (by norm_num : (0 : ℝ) < 1 / 2) ha r
  rw [hm, mul_comm (Real.Gamma (1 / 2 + (r : ℝ)))]
  have h1 : (1 / 2 : ℝ) + (d : ℝ) / 2 = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 + 1 / 2 := by
    dsimp [d]; ring
  rw [h1]

/-- Finite-product Pochhammer form of `Metric.integral_inner_pow_two_mul_uniformSphereMeasure`. -/
theorem integral_inner_pow_two_mul_uniformSphereMeasure_eq_prod (hd : 2 ≤ Module.finrank ℝ E)
    (x : sphere (0 : E) 1) (r : ℕ) :
    ∫ y : sphere (0 : E) 1, ⟪(x : E), (y : E)⟫ ^ (2 * r) ∂uniformSphereMeasure E =
      ∏ i ∈ Finset.range r,
        ((1 / 2 : ℝ) + i) / (((((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) / 2) + i) := by
  rw [integral_inner_pow_two_mul_uniformSphereMeasure hd x r]
  let d : ℕ := Module.finrank ℝ E - 1
  have hd1 : 1 ≤ d := by omega
  have ha : 0 < (d : ℝ) / 2 := div_pos (Nat.cast_pos.mpr hd1) two_pos
  rw [← Real.prod_range_add_mul_Gamma (by norm_num : (0 : ℝ) < 1 / 2) r,
    ← Real.prod_range_add_mul_Gamma (by positivity : 0 < 1 / 2 + (d : ℝ) / 2) r,
    Finset.prod_div_distrib]
  have hG1 : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG2 : Real.Gamma (1 / 2 + (d : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : (∏ i ∈ Finset.range r, (1 / 2 + (d : ℝ) / 2 + i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ by positivity
  rw [show (d : ℝ) / 2 + 1 / 2 = 1 / 2 + (d : ℝ) / 2 by ring]
  have hprod_eq : (∏ i ∈ Finset.range r, (1 / 2 + (d : ℝ) / 2 + (i : ℝ))) =
      ∏ i ∈ Finset.range r, (((d : ℝ) + 1) / 2 + (i : ℝ)) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [← hprod_eq]
  field_simp [hG1, hG2, hp]

/-- Double integral of even inner-product powers on `Metric.sphere (0 : E) 1`. -/
theorem integral_integral_inner_pow_two_mul_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    (r : ℕ) :
    ∫ x : sphere (0 : E) 1,
        ∫ y : sphere (0 : E) 1, ⟪(x : E), (y : E)⟫ ^ (2 * r) ∂uniformSphereMeasure E
        ∂uniformSphereMeasure E =
      ∏ i ∈ Finset.range r,
        ((1 / 2 : ℝ) + i) / (((((Module.finrank ℝ E - 1 : ℕ) : ℝ) + 1) / 2) + i) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by linarith)
  simp_rw [integral_inner_pow_two_mul_uniformSphereMeasure_eq_prod hd]
  simp

/-- **Vanishing of odd inner-product moments on `Metric.sphere (0 : E) 1`**:
for every finite-dimensional real inner product space `E`, `x : sphere (0 : E) 1`, and `r : ℕ`,
`∫ y, ⟪(x : E), (y : E)⟫ ^ (2 * r + 1) dσ = 0`. -/
theorem integral_inner_pow_two_mul_add_one_uniformSphereMeasure (x : sphere (0 : E) 1) (r : ℕ) :
    ∫ y : sphere (0 : E) 1, ⟪(x : E), (y : E)⟫ ^ (2 * r + 1) ∂uniformSphereMeasure E = 0 := by
  let f : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map f fun y hy ↦ by simpa using hy
  have hg_meas : Measurable g := f.continuous.measurable.subtype_map _
  have hcont : Continuous (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫ ^ (2 * r + 1)) := by
    fun_prop
  have hswap : ∫ y : sphere (0 : E) 1, ⟪(x : E), (y : E)⟫ ^ (2 * r + 1) ∂uniformSphereMeasure E =
      ∫ y : sphere (0 : E) 1, ⟪(x : E), (g y : E)⟫ ^ (2 * r + 1) ∂uniformSphereMeasure E := by
    have hm := integral_map (μ := uniformSphereMeasure E) hg_meas.aemeasurable
      hcont.aestronglyMeasurable
    rw [f.map_uniformSphereMeasure] at hm
    exact hm
  have hneg : (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (g y : E)⟫ ^ (2 * r + 1)) =
      fun y : sphere (0 : E) 1 ↦ -(⟪(x : E), (y : E)⟫ ^ (2 * r + 1)) := by
    ext y
    have hgy : (g y : E) = -(y : E) := by
      dsimp only [g]; rw [Subtype.map_coe]; simp [f]
    rw [hgy, inner_neg_right, Odd.neg_pow ⟨r, rfl⟩]
  rw [hneg, integral_neg] at hswap
  linarith

/-- Double integral of odd inner-product powers on `Metric.sphere (0 : E) 1` vanishes. -/
theorem integral_integral_inner_pow_two_mul_add_one_uniformSphereMeasure (r : ℕ) :
    ∫ x : sphere (0 : E) 1,
        ∫ y : sphere (0 : E) 1, ⟪(x : E), (y : E)⟫ ^ (2 * r + 1) ∂uniformSphereMeasure E
        ∂uniformSphereMeasure E = 0 := by
  simp_rw [integral_inner_pow_two_mul_add_one_uniformSphereMeasure, integral_zero]

end DistanceAndMoments

/-! ### 4. Concrete Low-Dimensional Sanity Witnesses -/

section Witnesses

/-- On `S¹` (`d = 1`), the cap of height `1 / 2` has normalized measure `1 / 3`. -/
theorem sphericalCapMeasure_one_half : sphericalCapMeasure 1 (1 / 2) = 1 / 3 := by
  rw [sphericalCapMeasure_one_dim (by norm_num), ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  field_simp [Real.pi_pos.ne']

/-- On `S²` (`d = 2`), the cap of height `1 / 2` has normalized measure `1 / 4`. -/
theorem sphericalCapMeasure_two_half : sphericalCapMeasure 2 (1 / 2) = 1 / 4 := by
  rw [sphericalCapMeasure_two_dim (by norm_num)]; norm_num

/-- Non-vacuous cap-measure witness on the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)`:
the closed spherical cap around `(1, 0)` at threshold `1 / 2` has `uniformSphereMeasure` equal
to `1 / 3`. -/
theorem uniformSphereMeasure_real_closedSphericalCap_euclideanFinTwo_half :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))).real (closedSphericalCap (e₀ : _) (1 / 2)) =
      1 / 3 := by
  intro e₀
  rw [uniformSphereMeasure_real_closedSphericalCap (by simp), finrank_euclideanSpace_fin]
  simpa using sphericalCapMeasure_one_half

/-- Expected chordal distance on the unit circle `S¹ ⊆ EuclideanSpace ℝ (Fin 2)` equals `4 / π`. -/
theorem integral_dist_euclideanFinTwo :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, dist e₀ y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) = 4 / Real.pi := by
  intro e₀
  rw [integral_dist_uniformSphereMeasure (by simp), finrank_euclideanSpace_fin]
  simp

/-- Expected chordal distance on `S² ⊆ EuclideanSpace ℝ (Fin 3)` equals `4 / 3`. -/
theorem integral_dist_euclideanFinThree :
    let e₀ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, dist e₀ y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 4 / 3 := by
  intro e₀
  rw [integral_dist_uniformSphereMeasure (by simp), finrank_euclideanSpace_fin]
  simp

end Witnesses

end Metric
