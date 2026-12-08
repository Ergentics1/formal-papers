module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ImaginaryModulus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.SpecialFunctions.Trigonometric.LevelSet

/-!
# Parameter-Form Legendre Elliptic Integrals and Jacobi Elliptic Functions

This module extends `TauCeti.Real`'s elliptic integrals (`legendreF`, `legendreE`, `legendreK`,
`legendreEc`) and Jacobi elliptic functions (`jacobiAm`, `jacobiSn`, `jacobiCn`, `jacobiDn`) from
the squared real modulus `k ^ 2 ≥ 0` to the arbitrary real parameter `m < 1`, including the
negative-parameter (imaginary-modulus) regime `m < 0`.

## Main declarations

* `Real.legendreFParam`, `Real.legendreEParam`, `Real.legendreKParam`,
  `Real.legendreEcParam`: incomplete and complete parameter-form Legendre elliptic
  integrals of the first and second kinds, with `_def` unfolding lemmas, `@[simp]` zero-amplitude
  and zero-parameter evaluations, oddness in the amplitude, positivity, parameter monotonicity, and
  bridge identities `legendreFParam_sq`, `legendreEParam_sq`, `legendreKParam_sq`,
  `legendreEcParam_sq`, and `legendreKParam_of_nonpos`.
* `Real.one_sub_mul_sin_sq_pos_of_lt_one`,
  `Real.hasDerivAt_legendreFParam`, `Real.hasDerivAt_legendreEParam`,
  `Real.hasDerivAt_legendreEParam_sqrt`, `Real.strictMono_legendreFParam`,
  `Real.tendsto_legendreFParam_atTop`, `Real.tendsto_legendreFParam_atBot`,
  `Real.legendreFParamOrderIso`: integrand positivity for `m < 1`, fundamental theorem
  derivatives, two-sided linear growth bounds across `m ≤ 0` and `0 < m < 1`, quasi-periodicity,
  and the order isomorphism `ℝ ≃o ℝ` of `φ ↦ legendreFParam φ m`.
* `Real.jacobiAmParam`, `Real.jacobiSnParam`, `Real.jacobiCnParam`,
  `Real.jacobiDnParam`: parameter-form Jacobi amplitude and elliptic functions `sn`, `cn`,
  `dn`, with `_def` lemmas, bridges `jacobiAmParam_sq`, `jacobiSnParam_sq`, `jacobiCnParam_sq`,
  `jacobiDnParam_sq_param`, zero-argument and zero-parameter evaluations, parity, quarter-period
  evaluations, antiperiodicity/periodicity, and least positive period `4 K(m)` of `sn(·, m)`.
* `Real.jacobiSnParam_sq_add_jacobiCnParam_sq`, `Real.jacobiDnParam_pos`,
  `Real.jacobiDnParam_sq`, `Real.jacobiDnParam_sq_add_mul_jacobiSnParam_sq`:
  quadratic identities, strict positivity, and regime-dependent range bounds for `dn`.
* `Real.hasDerivAt_jacobiAmParam`, `Real.hasDerivAt_jacobiSnParam`,
  `Real.hasDerivAt_jacobiCnParam`, `Real.hasDerivAt_jacobiDnParam`,
  `Real.hasDerivAt_legendreEParam_jacobiAmParam`, `Real.contDiff_jacobiSnParam`,
  `Real.contDiff_jacobiCnParam`, `Real.contDiff_jacobiDnParam`,
  `Real.contDiff_jacobiAmParam`, `Real.contDiff_legendreEParam_jacobiAmParam`:
  first- and second-order derivatives, first-order differential equations, and global
  $C^\infty$-smoothness on `ℝ` for `m < 1`.
* `Real.jacobiDnParam_neg_one_legendreKParam`,
  `Real.one_lt_jacobiDnParam_neg_one_legendreKParam`,
  `Real.legendreKParam_neg_one_lt_pi_div_two`,
  `Real.pi_div_two_lt_legendreEcParam_neg_one`,
  `Real.one_sub_one_mul_sin_pi_div_two_sq`,
  `Real.legendreFParam_one`, `Real.legendreFParam_arcsin_tanh_one`,
  `Real.legendreEParam_one`, `Real.legendreEcParam_one`,
  `Real.tendsto_legendreFParam_one_nhdsLT_pi_div_two`,
  `Real.not_continuousAt_legendreFParam_one_pi_div_two`,
  `Real.not_intervalIntegrable_legendreFParam_integrand_one`,
  `Real.tendsto_legendreKParam_nhdsLT_one`,
  `Real.tendsto_legendreFParam_nhdsLT_one`,
  `Real.tendsto_jacobiAmParam_nhdsLT_one`, `Real.tendsto_jacobiSnParam_nhdsLT_one`,
  `Real.tendsto_jacobiCnParam_nhdsLT_one`, `Real.tendsto_jacobiDnParam_nhdsLT_one`:
  negative-parameter (`m = -1`), critical-threshold (`m = 1`) sharpness, and hyperbolic
  degeneration (`m → 1⁻`) witnesses.
-/

@[expose] public section

noncomputable section

namespace Real

open TauCeti.Real Filter MeasureTheory intervalIntegral Set
open scoped Topology ContDiff

/-! ### Definitions of Parameter-Form Elliptic Integrals -/

/-- Parameter-form incomplete elliptic integral of the first kind,
`F(φ | m) = ∫ θ in 0..φ, (1 - m sin² θ)^(-1/2)`, meaningful for every real parameter `m < 1`. -/
def legendreFParam (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ)

/-- Parameter-form incomplete elliptic integral of the second kind,
`E(φ | m) = ∫ θ in 0..φ, (1 - m sin² θ)^(1/2)`, meaningful for `m ≤ 1` (and total on `ℝ × ℝ`). -/
def legendreEParam (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ)

/-- Parameter-form complete elliptic integral of the first kind, `K(m) = F(π / 2 | m)`. -/
def legendreKParam (m : ℝ) : ℝ := legendreFParam (π / 2) m

/-- Parameter-form complete elliptic integral of the second kind, `E(m) = E(π / 2 | m)`. -/
def legendreEcParam (m : ℝ) : ℝ := legendreEParam (π / 2) m

/-- Unfolding identity for `Real.legendreFParam`. -/
theorem legendreFParam_def (φ m : ℝ) :
    legendreFParam φ m = ∫ θ in (0 : ℝ)..φ, (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) := rfl

/-- Unfolding identity for `Real.legendreEParam`. -/
theorem legendreEParam_def (φ m : ℝ) :
    legendreEParam φ m = ∫ θ in (0 : ℝ)..φ, (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) := rfl

/-- Unfolding identity for `Real.legendreKParam`. -/
theorem legendreKParam_def (m : ℝ) : legendreKParam m = legendreFParam (π / 2) m := rfl

/-- Unfolding identity for `Real.legendreEcParam`. -/
theorem legendreEcParam_def (m : ℝ) : legendreEcParam m = legendreEParam (π / 2) m := rfl

/-! ### Bridges to Modulus-Form Elliptic Integrals -/

/-- Bridge between the parameter-form and modulus-form first-kind integrals:
`F(φ | k²) = F(φ, k)`. -/
theorem legendreFParam_sq (φ k : ℝ) : legendreFParam φ (k ^ 2) = legendreF φ k := by
  rw [legendreFParam_def, legendreF_def]

/-- Bridge between the parameter-form and modulus-form second-kind integrals:
`E(φ | k²) = E(φ, k)`. -/
theorem legendreEParam_sq (φ k : ℝ) : legendreEParam φ (k ^ 2) = legendreE φ k := by
  rw [legendreEParam_def, legendreE_def]

/-- Bridge between the parameter-form and modulus-form complete first-kind integrals:
`K(k²) = K(k)`. -/
theorem legendreKParam_sq (k : ℝ) : legendreKParam (k ^ 2) = legendreK k := by
  rw [legendreKParam_def, legendreK_def, legendreFParam_sq]

/-- Bridge between the parameter-form and modulus-form complete second-kind integrals:
`E(k²) = E(k)`. -/
theorem legendreEcParam_sq (k : ℝ) : legendreEcParam (k ^ 2) = legendreEc k := by
  rw [legendreEcParam_def, legendreEc_def, legendreEParam_sq]

/-- Imaginary-modulus transformation for negative parameters `m = -c²`:
`K(-c²) = K(c / √(1 + c²)) / √(1 + c²)`. -/
theorem legendreKParam_neg_sq (c : ℝ) :
    legendreKParam (-(c ^ 2)) = legendreK (c / √(1 + c ^ 2)) / √(1 + c ^ 2) := by
  rw [legendreKParam_def, legendreFParam_def,
    ← integral_one_add_mul_sin_sq_rpow_neg_half_eq_legendreK_div_sqrt c]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  ring_nf

/-- Imaginary-modulus evaluation for every nonpositive parameter `m ≤ 0`:
`K(m) = K(√(-m) / √(1 - m)) / √(1 - m)`. -/
theorem legendreKParam_of_nonpos {m : ℝ} (hm : m ≤ 0) :
    legendreKParam m = legendreK (√(-m) / √(1 - m)) / √(1 - m) := by
  have h0 : 0 ≤ -m := neg_nonneg.2 hm
  have hsq : √(-m) ^ 2 = -m := sq_sqrt h0
  have h := legendreKParam_neg_sq √(-m)
  rwa [hsq, neg_neg, ← sub_eq_add_neg] at h

/-! ### Integrand Positivity, Continuity, and Two-Sided Bounds -/

/-- For every parameter `m < 1`, `1 - m sin² θ > 0` everywhere on `ℝ`. -/
theorem one_sub_mul_sin_sq_pos_of_lt_one {m : ℝ} (hm : m < 1) (θ : ℝ) :
    0 < 1 - m * sin θ ^ 2 :=
  TauCeti.one_sub_mul_sin_sq_pos hm θ

private lemma one_sub_le_one_sub_mul_sin_sq_of_nonneg {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) :
    1 - m ≤ 1 - m * sin θ ^ 2 :=
  sub_le_sub_left (mul_le_of_le_one_right hm (sin_sq_le_one θ)) 1

private lemma one_sub_mul_sin_sq_le_one_of_nonneg {m : ℝ} (hm : 0 ≤ m) (θ : ℝ) :
    1 - m * sin θ ^ 2 ≤ 1 :=
  sub_le_self 1 (mul_nonneg hm (sq_nonneg _))

private lemma one_le_one_sub_mul_sin_sq_of_nonpos {m : ℝ} (hm : m ≤ 0) (θ : ℝ) :
    1 ≤ 1 - m * sin θ ^ 2 := by
  nlinarith [sq_nonneg (sin θ)]

private lemma one_sub_mul_sin_sq_le_one_sub_of_nonpos {m : ℝ} (hm : m ≤ 0) (θ : ℝ) :
    1 - m * sin θ ^ 2 ≤ 1 - m := by
  nlinarith [sin_sq_le_one θ]

/-- For `m < 1`, the first-kind integrand `θ ↦ (1 - m sin² θ)^(-1/2)` is continuous on `ℝ`. -/
theorem continuous_legendreFParam_integrand {m : ℝ} (hm : m < 1) :
    Continuous fun θ ↦ (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).rpow_const fun θ ↦
    Or.inl (one_sub_mul_sin_sq_pos_of_lt_one hm θ).ne'

/-- Equivalence between `(1 - m sin² θ)^(-1/2)` and `(√(1 - m sin² θ))⁻¹` for all `m, θ : ℝ`. -/
theorem legendreFParam_integrand_eq_inv_sqrt (m θ : ℝ) :
    (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) = (√(1 - m * sin θ ^ 2))⁻¹ := by
  rw [inv_sqrt_eq_rpow]

/-- For `m < 1`, the first-kind integrand is interval integrable on every bounded interval. -/
theorem intervalIntegrable_legendreFParam_integrand {m : ℝ} (hm : m < 1) (a b : ℝ) :
    IntervalIntegrable (fun θ ↦ (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume a b :=
  (continuous_legendreFParam_integrand hm).intervalIntegrable a b

/-- For `0 ≤ m < 1`, the first-kind integrand is at least `1`. -/
theorem one_le_legendreFParam_integrand {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    1 ≤ (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  one_le_rpow_of_pos_of_le_one_of_nonpos (one_sub_mul_sin_sq_pos_of_lt_one hm1 θ)
    (one_sub_mul_sin_sq_le_one_of_nonneg hm0 θ) (by norm_num)

/-- For `0 ≤ m < 1`, the first-kind integrand is at most `(1 - m)^(-1/2)`. -/
theorem legendreFParam_integrand_le_of_nonneg {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (θ : ℝ) :
    (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) ≤ (1 - m) ^ (-1 / 2 : ℝ) :=
  rpow_le_rpow_of_nonpos (sub_pos.2 hm1) (one_sub_le_one_sub_mul_sin_sq_of_nonneg hm0 θ)
    (by norm_num)

/-- For `m ≤ 0`, the first-kind integrand is at least `(1 - m)^(-1/2)`. -/
theorem rpow_le_legendreFParam_integrand_of_nonpos {m : ℝ} (hm : m ≤ 0) (θ : ℝ) :
    (1 - m) ^ (-1 / 2 : ℝ) ≤ (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  rpow_le_rpow_of_nonpos (one_le_one_sub_mul_sin_sq_of_nonpos hm θ |>.trans_lt' zero_lt_one)
    (one_sub_mul_sin_sq_le_one_sub_of_nonpos hm θ) (by norm_num)

/-- For `m ≤ 0`, the first-kind integrand is at most `1`. -/
theorem legendreFParam_integrand_le_one_of_nonpos {m : ℝ} (hm : m ≤ 0) (θ : ℝ) :
    (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) ≤ 1 := by
  have h := rpow_le_rpow_of_nonpos zero_lt_one (one_le_one_sub_mul_sin_sq_of_nonpos hm θ)
    (by norm_num : (-1 / 2 : ℝ) ≤ 0)
  simpa using h

/-- For `m < 1`, the uniform positive lower bound `min 1 ((1 - m)^(-1/2))` is strictly positive. -/
theorem min_one_rpow_pos_of_lt_one {m : ℝ} (hm : m < 1) :
    0 < min 1 ((1 - m) ^ (-1 / 2 : ℝ)) :=
  lt_min one_pos (rpow_pos_of_pos (sub_pos.2 hm) _)

/-- For every `m < 1`, the first-kind integrand is bounded below by `min 1 ((1 - m)^(-1/2))`. -/
theorem min_one_rpow_le_legendreFParam_integrand {m : ℝ} (hm : m < 1) (θ : ℝ) :
    min 1 ((1 - m) ^ (-1 / 2 : ℝ)) ≤ (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) := by
  rcases le_or_gt m 0 with hm0 | hm0
  · exact (min_le_right _ _).trans (rpow_le_legendreFParam_integrand_of_nonpos hm0 θ)
  · exact (min_le_left _ _).trans (one_le_legendreFParam_integrand hm0.le hm θ)

/-- For every `m < 1`, the first-kind integrand is bounded above by `max 1 ((1 - m)^(-1/2))`. -/
theorem legendreFParam_integrand_le_max_one_rpow {m : ℝ} (hm : m < 1) (θ : ℝ) :
    (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) ≤ max 1 ((1 - m) ^ (-1 / 2 : ℝ)) := by
  rcases le_or_gt m 0 with hm0 | hm0
  · exact (legendreFParam_integrand_le_one_of_nonpos hm0 θ).trans (le_max_left _ _)
  · exact (legendreFParam_integrand_le_of_nonneg hm0.le hm θ).trans (le_max_right _ _)

/-- For `m < 1`, the first-kind integrand is everywhere positive. -/
theorem legendreFParam_integrand_pos {m : ℝ} (hm : m < 1) (θ : ℝ) :
    0 < (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
  (min_one_rpow_pos_of_lt_one hm).trans_le (min_one_rpow_le_legendreFParam_integrand hm θ)

/-- For every real `m`, the second-kind integrand `θ ↦ (1 - m sin² θ)^(1/2)` is continuous. -/
theorem continuous_legendreEParam_integrand (m : ℝ) :
    Continuous fun θ ↦ (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) :=
  (continuous_const.sub (continuous_const.mul (continuous_sin.pow 2))).rpow_const fun _ ↦
    Or.inr (by norm_num)

/-- For every real `m` and `θ`, the second-kind integrand is nonnegative. -/
theorem legendreEParam_integrand_nonneg (m θ : ℝ) : 0 ≤ (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← sqrt_eq_rpow]
  exact sqrt_nonneg _

/-- For `m < 1`, the second-kind integrand is everywhere positive. -/
theorem legendreEParam_integrand_pos {m : ℝ} (hm : m < 1) (θ : ℝ) :
    0 < (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) :=
  rpow_pos_of_pos (one_sub_mul_sin_sq_pos_of_lt_one hm θ) _

/-- For every real `m`, the second-kind integrand is interval integrable on every interval. -/
theorem intervalIntegrable_legendreEParam_integrand (m a b : ℝ) :
    IntervalIntegrable (fun θ ↦ (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ)) volume a b :=
  (continuous_legendreEParam_integrand m).intervalIntegrable a b

/-! ### Special Values, Parity, Calculus, and Order Isomorphism of Elliptic Integrals -/

@[simp]
theorem legendreFParam_zero (m : ℝ) : legendreFParam 0 m = 0 := integral_same

@[simp]
theorem legendreFParam_zero_param (φ : ℝ) : legendreFParam φ 0 = φ := by
  simp [legendreFParam_def]

@[simp]
theorem legendreKParam_zero : legendreKParam 0 = π / 2 := legendreFParam_zero_param _

@[simp]
theorem legendreFParam_neg (φ m : ℝ) : legendreFParam (-φ) m = -legendreFParam φ m :=
  TauCeti.integral_comp_sin_sq_neg (fun s ↦ (1 - m * s) ^ (-1 / 2 : ℝ)) φ

@[simp]
theorem legendreEParam_zero (m : ℝ) : legendreEParam 0 m = 0 := integral_same

@[simp]
theorem legendreEParam_zero_param (φ : ℝ) : legendreEParam φ 0 = φ := by
  simp [legendreEParam_def]

@[simp]
theorem legendreEcParam_zero : legendreEcParam 0 = π / 2 := legendreEParam_zero_param _

@[simp]
theorem legendreEParam_neg (φ m : ℝ) : legendreEParam (-φ) m = -legendreEParam φ m :=
  TauCeti.integral_comp_sin_sq_neg (fun s ↦ (1 - m * s) ^ (1 / 2 : ℝ)) φ

/-- Fundamental theorem of calculus for `legendreFParam` at parameter `m < 1`. -/
theorem hasDerivAt_legendreFParam {m : ℝ} (hm : m < 1) (φ : ℝ) :
    HasDerivAt (legendreFParam · m) ((1 - m * sin φ ^ 2) ^ (-1 / 2 : ℝ)) φ :=
  integral_hasDerivAt_right (intervalIntegrable_legendreFParam_integrand hm 0 φ)
    ((continuous_legendreFParam_integrand hm).stronglyMeasurableAtFilter _ _)
    (continuous_legendreFParam_integrand hm).continuousAt

/-- For `m < 1`, `φ ↦ F(φ | m)` is continuous on `ℝ`. -/
theorem continuous_legendreFParam {m : ℝ} (hm : m < 1) : Continuous (legendreFParam · m) :=
  continuous_iff_continuousAt.2 fun φ ↦ (hasDerivAt_legendreFParam hm φ).continuousAt

/-- For `m < 1`, `φ ↦ F(φ | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_legendreFParam {m : ℝ} (hm : m < 1) : ContDiff ℝ ∞ (legendreFParam · m) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun φ ↦ (hasDerivAt_legendreFParam hm φ).differentiableAt, ?_⟩
  have hderiv : deriv (legendreFParam · m) = fun θ ↦ (1 - m * sin θ ^ 2) ^ (-1 / 2 : ℝ) :=
    funext fun θ ↦ (hasDerivAt_legendreFParam hm θ).deriv
  rw [hderiv]
  have hinner : ContDiff ℝ ∞ (fun θ : ℝ ↦ 1 - m * sin θ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_sin.pow 2))
  exact hinner.rpow_const_of_ne fun θ ↦ (one_sub_mul_sin_sq_pos_of_lt_one hm θ).ne'

/-- Fundamental theorem of calculus for `legendreEParam` for every real parameter `m`. -/
theorem hasDerivAt_legendreEParam (m φ : ℝ) :
    HasDerivAt (legendreEParam · m) ((1 - m * sin φ ^ 2) ^ (1 / 2 : ℝ)) φ :=
  integral_hasDerivAt_right (intervalIntegrable_legendreEParam_integrand m 0 φ)
    ((continuous_legendreEParam_integrand m).stronglyMeasurableAtFilter _ _)
    (continuous_legendreEParam_integrand m).continuousAt

/-- Square-root derivative form for `legendreEParam`: `∂E/∂φ = √(1 - m sin² φ)`. -/
theorem hasDerivAt_legendreEParam_sqrt (m φ : ℝ) :
    HasDerivAt (legendreEParam · m) √(1 - m * sin φ ^ 2) φ := by
  simpa only [sqrt_eq_rpow] using hasDerivAt_legendreEParam m φ

/-- For every real `m`, `φ ↦ E(φ | m)` is continuous on `ℝ`. -/
theorem continuous_legendreEParam (m : ℝ) : Continuous (legendreEParam · m) :=
  continuous_iff_continuousAt.2 fun φ ↦ (hasDerivAt_legendreEParam m φ).continuousAt

/-- For `m < 1`, `φ ↦ E(φ | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_legendreEParam {m : ℝ} (hm : m < 1) : ContDiff ℝ ∞ (legendreEParam · m) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun φ ↦ (hasDerivAt_legendreEParam m φ).differentiableAt, ?_⟩
  have hderiv : deriv (legendreEParam · m) = fun θ ↦ (1 - m * sin θ ^ 2) ^ (1 / 2 : ℝ) :=
    funext fun θ ↦ (hasDerivAt_legendreEParam m θ).deriv
  rw [hderiv]
  have hinner : ContDiff ℝ ∞ (fun θ : ℝ ↦ 1 - m * sin θ ^ 2) :=
    contDiff_const.sub (contDiff_const.mul (contDiff_sin.pow 2))
  exact hinner.rpow_const_of_ne fun θ ↦ (one_sub_mul_sin_sq_pos_of_lt_one hm θ).ne'

/-- For `m < 1`, `φ ↦ F(φ | m)` is strictly increasing on `ℝ`. -/
theorem strictMono_legendreFParam {m : ℝ} (hm : m < 1) : StrictMono (legendreFParam · m) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_legendreFParam hm) (legendreFParam_integrand_pos hm)

/-- For `m < 1` and `φ > 0`, `F(φ | m) > 0`. -/
theorem legendreFParam_pos {φ m : ℝ} (hm : m < 1) (hφ : 0 < φ) : 0 < legendreFParam φ m := by
  simpa using strictMono_legendreFParam hm hφ

/-- For `m < 1`, the complete integral of the first kind `K(m)` is strictly positive. -/
theorem legendreKParam_pos {m : ℝ} (hm : m < 1) : 0 < legendreKParam m :=
  legendreFParam_pos hm pi_div_two_pos

/-- For `m ≤ 1`, `φ ↦ E(φ | m)` is strictly increasing on `ℝ`. -/
theorem strictMono_legendreEParam {m : ℝ} (hm : m ≤ 1) : StrictMono (legendreEParam · m) := by
  intro a b hab
  have hZ := countable_setOf_cos_eq 0
  have hne : volume (Ioo a b \ {θ : ℝ | cos θ = 0}) ≠ 0 := by
    rw [measure_sdiff_null (hZ.measure_zero volume)]
    exact ((Measure.measure_Ioo_pos _).2 hab).ne'
  obtain ⟨c, hc, hcos⟩ := nonempty_of_measure_ne_zero hne
  have hc_pos : 0 < (1 - m * sin c ^ 2) ^ (1 / 2 : ℝ) := by
    have hcos2 : 0 < cos c ^ 2 := (sq_nonneg _).lt_of_ne (pow_ne_zero 2 hcos).symm
    exact rpow_pos_of_pos (by nlinarith [sin_sq_add_cos_sq c, sq_nonneg (sin c)]) _
  have hint := intervalIntegrable_legendreEParam_integrand m
  rw [← sub_pos]
  simp only [legendreEParam_def]
  rw [integral_interval_sub_left (hint 0 b) (hint 0 a)]
  exact intervalIntegral.integral_pos hab (continuous_legendreEParam_integrand m).continuousOn
    (fun θ _ ↦ legendreEParam_integrand_nonneg m θ) ⟨c, Ioo_subset_Icc_self hc, hc_pos⟩

/-- For every real `m` and positive amplitude `φ > 0`, `E(φ | m) > 0`. -/
theorem legendreEParam_pos {φ : ℝ} (m : ℝ) (hφ : 0 < φ) : 0 < legendreEParam φ m :=
  intervalIntegral.integral_pos hφ (continuous_legendreEParam_integrand m).continuousOn
    (fun θ _ ↦ legendreEParam_integrand_nonneg m θ) ⟨0, left_mem_Icc.2 hφ.le, by simp⟩

/-- For every real `m`, the complete integral of the second kind `E(m)` is strictly positive. -/
theorem legendreEcParam_pos (m : ℝ) : 0 < legendreEcParam m :=
  legendreEParam_pos m pi_div_two_pos

/-- For `0 ≤ m < 1` and `0 ≤ φ`, `φ ≤ F(φ | m)`. -/
theorem self_le_legendreFParam {φ m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) (hφ : 0 ≤ φ) :
    φ ≤ legendreFParam φ m := by
  have h := integral_mono_on hφ intervalIntegrable_const
    (intervalIntegrable_legendreFParam_integrand hm1 0 φ)
    fun θ _ ↦ one_le_legendreFParam_integrand hm0 hm1 θ
  simpa [legendreFParam_def] using h

/-- For `m ≤ 0` and `0 ≤ φ`, `φ (1 - m)^(-1/2) ≤ F(φ | m)`. -/
theorem mul_rpow_le_legendreFParam {φ m : ℝ} (hm : m ≤ 0) (hφ : 0 ≤ φ) :
    φ * (1 - m) ^ (-1 / 2 : ℝ) ≤ legendreFParam φ m := by
  have hm1 : m < 1 := hm.trans_lt zero_lt_one
  have h := integral_mono_on hφ intervalIntegrable_const
    (intervalIntegrable_legendreFParam_integrand hm1 0 φ)
    fun θ _ ↦ rpow_le_legendreFParam_integrand_of_nonpos hm θ
  simpa [legendreFParam_def, smul_eq_mul] using h

/-- Uniform linear lower bound for `m < 1` and `0 ≤ φ`:
`min 1 ((1 - m)^(-1/2)) * φ ≤ F(φ | m)`. -/
theorem min_mul_le_legendreFParam {φ m : ℝ} (hm : m < 1) (hφ : 0 ≤ φ) :
    min 1 ((1 - m) ^ (-1 / 2 : ℝ)) * φ ≤ legendreFParam φ m := by
  have h := integral_mono_on hφ intervalIntegrable_const
    (intervalIntegrable_legendreFParam_integrand hm 0 φ)
    fun θ _ ↦ min_one_rpow_le_legendreFParam_integrand hm θ
  simpa [legendreFParam_def, smul_eq_mul, mul_comm] using h

/-- Uniform linear upper bound for `m < 1` and `φ ≤ 0`:
`F(φ | m) ≤ min 1 ((1 - m)^(-1/2)) * φ`. -/
theorem legendreFParam_le_mul_min {φ m : ℝ} (hm : m < 1) (hφ : φ ≤ 0) :
    legendreFParam φ m ≤ min 1 ((1 - m) ^ (-1 / 2 : ℝ)) * φ := by
  have h := min_mul_le_legendreFParam hm (neg_nonneg.2 hφ)
  rw [legendreFParam_neg] at h
  linarith

/-- Uniform linear upper bound for `m < 1` and `0 ≤ φ`:
`F(φ | m) ≤ max 1 ((1 - m)^(-1/2)) * φ`. -/
theorem legendreFParam_le_max_mul {φ m : ℝ} (hm : m < 1) (hφ : 0 ≤ φ) :
    legendreFParam φ m ≤ max 1 ((1 - m) ^ (-1 / 2 : ℝ)) * φ := by
  have h := integral_mono_on hφ (intervalIntegrable_legendreFParam_integrand hm 0 φ)
    intervalIntegrable_const fun θ _ ↦ legendreFParam_integrand_le_max_one_rpow hm θ
  simpa [legendreFParam_def, smul_eq_mul, mul_comm] using h

/-- For `m ≤ 0` and `0 ≤ φ`, `F(φ | m) ≤ φ`. -/
theorem legendreFParam_le_self_of_nonpos {φ m : ℝ} (hm : m ≤ 0) (hφ : 0 ≤ φ) :
    legendreFParam φ m ≤ φ := by
  have hm1 : m < 1 := hm.trans_lt zero_lt_one
  have h := integral_mono_on hφ (intervalIntegrable_legendreFParam_integrand hm1 0 φ)
    intervalIntegrable_const fun θ _ ↦ legendreFParam_integrand_le_one_of_nonpos hm θ
  simpa [legendreFParam_def] using h

/-- For `m ≤ 0`, `K(m) ≤ π / 2`. -/
theorem legendreKParam_le_pi_div_two {m : ℝ} (hm : m ≤ 0) : legendreKParam m ≤ π / 2 :=
  legendreFParam_le_self_of_nonpos hm pi_div_two_pos.le

/-- For `0 ≤ m < 1`, `π / 2 ≤ K(m)`. -/
theorem pi_div_two_le_legendreKParam {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m < 1) :
    π / 2 ≤ legendreKParam m :=
  self_le_legendreFParam hm0 hm1 pi_div_two_pos.le

/-- For `m < 1`, `F(φ | m) → +∞` as `φ → +∞`. -/
theorem tendsto_legendreFParam_atTop {m : ℝ} (hm : m < 1) :
    Tendsto (legendreFParam · m) atTop atTop := by
  have hc : 0 < min 1 ((1 - m) ^ (-1 / 2 : ℝ)) := min_one_rpow_pos_of_lt_one hm
  refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono fun _ hφ ↦ ?_)
    (tendsto_id.const_mul_atTop hc)
  exact min_mul_le_legendreFParam hm hφ

/-- For `m < 1`, `F(φ | m) → -∞` as `φ → -∞`. -/
theorem tendsto_legendreFParam_atBot {m : ℝ} (hm : m < 1) :
    Tendsto (legendreFParam · m) atBot atBot := by
  have hc : 0 < min 1 ((1 - m) ^ (-1 / 2 : ℝ)) := min_one_rpow_pos_of_lt_one hm
  refine tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono fun _ hφ ↦ ?_)
    (tendsto_id.const_mul_atBot hc)
  exact legendreFParam_le_mul_min hm hφ

/-- For `m < 1`, the parameter-form first-kind integral `φ ↦ F(φ | m)` as an order isomorphism
of `ℝ`. Its inverse is `jacobiAmParam m`. -/
def legendreFParamOrderIso {m : ℝ} (hm : m < 1) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (legendreFParam · m) (strictMono_legendreFParam hm)
    ((continuous_legendreFParam hm).surjective (tendsto_legendreFParam_atTop hm)
      (tendsto_legendreFParam_atBot hm))

@[simp]
theorem coe_legendreFParamOrderIso {m : ℝ} (hm : m < 1) :
    ⇑(legendreFParamOrderIso hm) = (legendreFParam · m) := rfl

/-- Quasi-periodicity of `F(φ | m)`: `F(φ + n π | m) = F(φ | m) + 2 n K(m)` for `n ∈ ℤ`. -/
theorem legendreFParam_add_int_mul_pi {m : ℝ} (hm : m < 1) (φ : ℝ) (n : ℤ) :
    legendreFParam (φ + n * π) m = legendreFParam φ m + 2 * n * legendreKParam m :=
  TauCeti.integral_comp_sin_sq_add_int_mul_pi (fun s ↦ (1 - m * s) ^ (-1 / 2 : ℝ))
    (continuous_legendreFParam_integrand hm) φ n

/-- Half-turn quasi-periodicity of `F`: `F(φ + π | m) = F(φ | m) + 2 K(m)` for `m < 1`. -/
theorem legendreFParam_add_pi {m : ℝ} (hm : m < 1) (φ : ℝ) :
    legendreFParam (φ + π) m = legendreFParam φ m + 2 * legendreKParam m := by
  simpa using legendreFParam_add_int_mul_pi hm φ 1

/-- Integer multiple evaluation `F(n π | m) = 2 n K(m)` for `m < 1`. -/
theorem legendreFParam_int_mul_pi {m : ℝ} (hm : m < 1) (n : ℤ) :
    legendreFParam (n * π) m = 2 * n * legendreKParam m := by
  simpa using legendreFParam_add_int_mul_pi hm 0 n

/-- Quasi-periodicity of `E(φ | m)`: `E(φ + n π | m) = E(φ | m) + 2 n E(m)` for every real `m`
and `n ∈ ℤ`. -/
theorem legendreEParam_add_int_mul_pi (φ m : ℝ) (n : ℤ) :
    legendreEParam (φ + n * π) m = legendreEParam φ m + 2 * n * legendreEcParam m :=
  TauCeti.integral_comp_sin_sq_add_int_mul_pi (fun s ↦ (1 - m * s) ^ (1 / 2 : ℝ))
    (continuous_legendreEParam_integrand m) φ n

/-- Half-turn quasi-periodicity of `E`: `E(φ + π | m) = E(φ | m) + 2 E(m)`. -/
theorem legendreEParam_add_pi (φ m : ℝ) :
    legendreEParam (φ + π) m = legendreEParam φ m + 2 * legendreEcParam m := by
  simpa using legendreEParam_add_int_mul_pi φ m 1

/-- Integer multiple evaluation `E(n π | m) = 2 n E(m)`. -/
theorem legendreEParam_int_mul_pi (m : ℝ) (n : ℤ) :
    legendreEParam (n * π) m = 2 * n * legendreEcParam m := by
  simpa using legendreEParam_add_int_mul_pi 0 m n

/-- Parameter monotonicity for `F(φ | m)`: for `0 ≤ φ` and `m₁ ≤ m₂ < 1`,
`F(φ | m₁) ≤ F(φ | m₂)`. -/
theorem legendreFParam_le_of_le {φ m₁ m₂ : ℝ} (hφ : 0 ≤ φ) (hm : m₁ ≤ m₂) (hm₂ : m₂ < 1) :
    legendreFParam φ m₁ ≤ legendreFParam φ m₂ := by
  rw [legendreFParam_def, legendreFParam_def]
  refine integral_mono_on hφ (intervalIntegrable_legendreFParam_integrand (hm.trans_lt hm₂) 0 φ)
    (intervalIntegrable_legendreFParam_integrand hm₂ 0 φ) fun θ _ ↦ ?_
  exact rpow_le_rpow_of_nonpos (one_sub_mul_sin_sq_pos_of_lt_one hm₂ θ)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) 1) (by norm_num)

/-- Parameter antitonicity for `E(φ | m)`: for `0 ≤ φ` and `m₁ ≤ m₂`,
`E(φ | m₂) ≤ E(φ | m₁)`. -/
theorem legendreEParam_le_of_le {φ m₁ m₂ : ℝ} (hφ : 0 ≤ φ) (hm : m₁ ≤ m₂) :
    legendreEParam φ m₂ ≤ legendreEParam φ m₁ := by
  rw [legendreEParam_def, legendreEParam_def]
  refine integral_mono_on hφ (intervalIntegrable_legendreEParam_integrand m₂ 0 φ)
    (intervalIntegrable_legendreEParam_integrand m₁ 0 φ) fun θ _ ↦ ?_
  rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
  exact sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) 1)

/-- For `m₁ ≤ m₂ < 1`, `K(m₁) ≤ K(m₂)`. -/
theorem legendreKParam_le_of_le {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (hm₂ : m₂ < 1) :
    legendreKParam m₁ ≤ legendreKParam m₂ :=
  legendreFParam_le_of_le pi_div_two_pos.le hm hm₂

/-- For `m₁ ≤ m₂`, `E(m₂) ≤ E(m₁)`. -/
theorem legendreEcParam_le_of_le {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) :
    legendreEcParam m₂ ≤ legendreEcParam m₁ :=
  legendreEParam_le_of_le pi_div_two_pos.le hm

/-- Strict parameter monotonicity for `F(φ | m)`: for `0 < φ` and `m₁ < m₂ < 1`,
`F(φ | m₁) < F(φ | m₂)`. -/
theorem legendreFParam_lt_of_lt {φ m₁ m₂ : ℝ} (hφ : 0 < φ) (hm : m₁ < m₂) (hm₂ : m₂ < 1) :
    legendreFParam φ m₁ < legendreFParam φ m₂ := by
  rw [legendreFParam_def, legendreFParam_def]
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hφ
    (continuous_legendreFParam_integrand (hm.trans hm₂)).continuousOn
    (continuous_legendreFParam_integrand hm₂).continuousOn ?_ ?_
  · intro θ _
    exact rpow_le_rpow_of_nonpos (one_sub_mul_sin_sq_pos_of_lt_one hm₂ θ)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _)) 1) (by norm_num)
  · obtain ⟨θ, hθpos, hθlt⟩ := exists_between (lt_min hφ pi_div_two_pos)
    have hsin : 0 < sin θ :=
      sin_pos_of_pos_of_lt_pi hθpos (by linarith [(lt_min_iff.mp hθlt).2, pi_pos])
    refine ⟨θ, ⟨hθpos.le, (lt_min_iff.mp hθlt).1.le⟩, ?_⟩
    exact rpow_lt_rpow_of_neg (one_sub_mul_sin_sq_pos_of_lt_one hm₂ θ)
      (sub_lt_sub_left (mul_lt_mul_of_pos_right hm (sq_pos_of_pos hsin)) 1) (by norm_num)

/-- Strict parameter antitonicity for `E(φ | m)`: for `0 < φ` and `m₁ < m₂`,
`E(φ | m₂) < E(φ | m₁)`. -/
theorem legendreEParam_lt_of_lt {φ m₁ m₂ : ℝ} (hφ : 0 < φ) (hm : m₁ < m₂) :
    legendreEParam φ m₂ < legendreEParam φ m₁ := by
  rw [legendreEParam_def, legendreEParam_def]
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt hφ
    (continuous_legendreEParam_integrand m₂).continuousOn
    (continuous_legendreEParam_integrand m₁).continuousOn ?_ ?_
  · intro θ _
    rw [← sqrt_eq_rpow, ← sqrt_eq_rpow]
    exact sqrt_le_sqrt (sub_le_sub_left (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _)) 1)
  · have hcont : ContinuousAt (fun θ : ℝ ↦ 1 - m₂ * sin θ ^ 2) 0 := by fun_prop
    obtain ⟨δ, hδ, hδpos⟩ := Metric.eventually_nhds_iff.mp
      (continuousAt_const.eventually_lt hcont (by norm_num : (0 : ℝ) < 1 - m₂ * sin 0 ^ 2))
    obtain ⟨θ, hθpos, hθlt⟩ := exists_between (lt_min hδ (lt_min hφ pi_div_two_pos))
    have hpos : 0 < 1 - m₂ * sin θ ^ 2 :=
      hδpos (by simpa [Real.dist_eq, abs_of_pos hθpos] using (lt_min_iff.mp hθlt).1)
    have hsin : 0 < sin θ :=
      sin_pos_of_pos_of_lt_pi hθpos (by linarith [(lt_min_iff.mp (lt_min_iff.mp hθlt).2).2, pi_pos])
    refine ⟨θ, ⟨hθpos.le, (lt_min_iff.mp (lt_min_iff.mp hθlt).2).1.le⟩, ?_⟩
    exact rpow_lt_rpow hpos.le
      (sub_lt_sub_left (mul_lt_mul_of_pos_right hm (sq_pos_of_pos hsin)) 1) (by norm_num)

/-- For `m₁ < m₂ < 1`, `K(m₁) < K(m₂)`. -/
theorem legendreKParam_lt_of_lt {m₁ m₂ : ℝ} (hm : m₁ < m₂) (hm₂ : m₂ < 1) :
    legendreKParam m₁ < legendreKParam m₂ :=
  legendreFParam_lt_of_lt pi_div_two_pos hm hm₂

/-- For `m₁ < m₂`, `E(m₂) < E(m₁)`. -/
theorem legendreEcParam_lt_of_lt {m₁ m₂ : ℝ} (hm : m₁ < m₂) :
    legendreEcParam m₂ < legendreEcParam m₁ :=
  legendreEParam_lt_of_lt pi_div_two_pos hm

/-! ### Parameter-Form Jacobi Elliptic Functions -/

/-- Parameter-form Jacobi amplitude `am(u | m)`: for `m < 1`, the inverse of
`φ ↦ F(φ | m)`, and the junk value `id` for `1 ≤ m`. -/
def jacobiAmParam (m : ℝ) : ℝ → ℝ :=
  if hm : m < 1 then ⇑(legendreFParamOrderIso hm).symm else id

/-- Parameter-form Jacobi elliptic function `sn(u | m) = sin (am(u | m))`. -/
def jacobiSnParam (m u : ℝ) : ℝ := sin (jacobiAmParam m u)

/-- Parameter-form Jacobi elliptic function `cn(u | m) = cos (am(u | m))`. -/
def jacobiCnParam (m u : ℝ) : ℝ := cos (jacobiAmParam m u)

/-- Parameter-form Jacobi elliptic function `dn(u | m) = √(1 - m sn²(u | m))`. -/
def jacobiDnParam (m u : ℝ) : ℝ := √(1 - m * jacobiSnParam m u ^ 2)

/-- Unfolding identity for `Real.jacobiAmParam`. -/
theorem jacobiAmParam_def (m : ℝ) :
    jacobiAmParam m = if hm : m < 1 then ⇑(legendreFParamOrderIso hm).symm else id := rfl

/-- For `1 ≤ m`, the parameter-form Jacobi amplitude is the junk value `id`. -/
theorem jacobiAmParam_of_one_le {m : ℝ} (hm : 1 ≤ m) : jacobiAmParam m = id := by
  simp only [jacobiAmParam_def, hm.not_gt, ↓reduceDIte]

/-- Unfolding identity for `Real.jacobiSnParam`. -/
theorem jacobiSnParam_def (m u : ℝ) : jacobiSnParam m u = sin (jacobiAmParam m u) := rfl

/-- Unfolding identity for `Real.jacobiCnParam`. -/
theorem jacobiCnParam_def (m u : ℝ) : jacobiCnParam m u = cos (jacobiAmParam m u) := rfl

/-- Unfolding identity for `Real.jacobiDnParam`. -/
theorem jacobiDnParam_def (m u : ℝ) :
    jacobiDnParam m u = √(1 - m * jacobiSnParam m u ^ 2) := rfl

/-! ### Inverse Relations and Bridges for Jacobi Functions -/

@[simp]
theorem coe_legendreFParamOrderIso_symm {m : ℝ} (hm : m < 1) :
    ⇑(legendreFParamOrderIso hm).symm = jacobiAmParam m := by
  simp only [jacobiAmParam_def, hm, ↓reduceDIte]

@[simp]
theorem legendreFParam_jacobiAmParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    legendreFParam (jacobiAmParam m u) m = u := by
  simpa using (legendreFParamOrderIso hm).apply_symm_apply u

@[simp]
theorem jacobiAmParam_legendreFParam {m : ℝ} (hm : m < 1) (φ : ℝ) :
    jacobiAmParam m (legendreFParam φ m) = φ := by
  simpa using (legendreFParamOrderIso hm).symm_apply_apply φ

/-- For `m < 1`, `am(u | m) = φ` if and only if `F(φ | m) = u`. -/
theorem jacobiAmParam_eq_iff {m : ℝ} (hm : m < 1) {u φ : ℝ} :
    jacobiAmParam m u = φ ↔ legendreFParam φ m = u := by
  have h := (legendreFParamOrderIso hm).symm_apply_eq (x := φ) (y := u)
  simp only [coe_legendreFParamOrderIso_symm, coe_legendreFParamOrderIso] at h
  rw [h, eq_comm]

/-- Bridge between parameter-form and modulus-form Jacobi amplitudes:
`am(u | k²) = am(u, k)`. -/
theorem jacobiAmParam_sq (k u : ℝ) : jacobiAmParam (k ^ 2) u = jacobiAm k u := by
  by_cases hk : k ^ 2 < 1
  · rw [jacobiAmParam_eq_iff hk, legendreFParam_sq, legendreF_jacobiAm hk]
  · have hle : 1 ≤ k ^ 2 := not_lt.1 hk
    rw [jacobiAmParam_of_one_le hle, jacobiAm_of_one_le_sq hle]

/-- Bridge between parameter-form and modulus-form `sn`: `sn(u | k²) = sn(u, k)`. -/
theorem jacobiSnParam_sq (k u : ℝ) : jacobiSnParam (k ^ 2) u = jacobiSn k u := by
  rw [jacobiSnParam_def, jacobiSn_def, jacobiAmParam_sq]

/-- Bridge between parameter-form and modulus-form `cn`: `cn(u | k²) = cn(u, k)`. -/
theorem jacobiCnParam_sq (k u : ℝ) : jacobiCnParam (k ^ 2) u = jacobiCn k u := by
  rw [jacobiCnParam_def, jacobiCn_def, jacobiAmParam_sq]

/-- Bridge between parameter-form and modulus-form `dn`: `dn(u | k²) = dn(u, k)`. -/
theorem jacobiDnParam_sq_param (k u : ℝ) : jacobiDnParam (k ^ 2) u = jacobiDn k u := by
  rw [jacobiDnParam_def, jacobiDn_def, jacobiSnParam_sq]

/-! ### Continuity, Parity, Algebraic Identities, and Periods -/

/-- For every real `m`, `u ↦ am(u | m)` is strictly increasing. -/
theorem strictMono_jacobiAmParam (m : ℝ) : StrictMono (jacobiAmParam m) := by
  by_cases hm : m < 1
  · rw [← coe_legendreFParamOrderIso_symm hm]
    exact (legendreFParamOrderIso hm).symm.strictMono
  · rw [jacobiAmParam_of_one_le (not_lt.1 hm)]
    exact strictMono_id

/-- For every real `m`, `u ↦ am(u | m)` is continuous. -/
theorem continuous_jacobiAmParam (m : ℝ) : Continuous (jacobiAmParam m) := by
  by_cases hm : m < 1
  · rw [← coe_legendreFParamOrderIso_symm hm]
    exact (legendreFParamOrderIso hm).symm.continuous
  · rw [jacobiAmParam_of_one_le (not_lt.1 hm)]
    exact continuous_id

/-- For every real `m`, `u ↦ sn(u | m)` is continuous. -/
theorem continuous_jacobiSnParam (m : ℝ) : Continuous (jacobiSnParam m) :=
  continuous_sin.comp (continuous_jacobiAmParam m)

/-- For every real `m`, `u ↦ cn(u | m)` is continuous. -/
theorem continuous_jacobiCnParam (m : ℝ) : Continuous (jacobiCnParam m) :=
  continuous_cos.comp (continuous_jacobiAmParam m)

/-- For every real `m`, `u ↦ dn(u | m)` is continuous. -/
theorem continuous_jacobiDnParam (m : ℝ) : Continuous (jacobiDnParam m) :=
  (continuous_const.sub (continuous_const.mul ((continuous_jacobiSnParam m).pow 2))).sqrt

@[simp]
theorem jacobiAmParam_zero (m : ℝ) : jacobiAmParam m 0 = 0 := by
  by_cases hm : m < 1
  · rw [jacobiAmParam_eq_iff hm, legendreFParam_zero]
  · rw [jacobiAmParam_of_one_le (not_lt.1 hm), id]

@[simp]
theorem jacobiSnParam_zero (m : ℝ) : jacobiSnParam m 0 = 0 := by simp [jacobiSnParam_def]

@[simp]
theorem jacobiCnParam_zero (m : ℝ) : jacobiCnParam m 0 = 1 := by simp [jacobiCnParam_def]

@[simp]
theorem jacobiDnParam_zero (m : ℝ) : jacobiDnParam m 0 = 1 := by simp [jacobiDnParam_def]

@[simp]
theorem jacobiAmParam_zero_param : jacobiAmParam 0 = id := by
  ext u
  rw [jacobiAmParam_eq_iff (by norm_num), id, legendreFParam_zero_param]

@[simp]
theorem jacobiSnParam_zero_param : jacobiSnParam 0 = sin := by
  ext u
  simp [jacobiSnParam_def]

@[simp]
theorem jacobiCnParam_zero_param : jacobiCnParam 0 = cos := by
  ext u
  simp [jacobiCnParam_def]

@[simp]
theorem jacobiDnParam_zero_param : jacobiDnParam 0 = 1 := by
  ext u
  simp [jacobiDnParam_def]

@[simp]
theorem jacobiAmParam_neg (m u : ℝ) : jacobiAmParam m (-u) = -jacobiAmParam m u := by
  by_cases hm : m < 1
  · rw [jacobiAmParam_eq_iff hm, legendreFParam_neg, legendreFParam_jacobiAmParam hm]
  · simp [jacobiAmParam_of_one_le (not_lt.1 hm)]

@[simp]
theorem jacobiSnParam_neg (m u : ℝ) : jacobiSnParam m (-u) = -jacobiSnParam m u := by
  simp [jacobiSnParam_def]

@[simp]
theorem jacobiCnParam_neg (m u : ℝ) : jacobiCnParam m (-u) = jacobiCnParam m u := by
  simp [jacobiCnParam_def]

@[simp]
theorem jacobiDnParam_neg (m u : ℝ) : jacobiDnParam m (-u) = jacobiDnParam m u := by
  simp [jacobiDnParam_def]

@[simp]
theorem jacobiSnParam_sq_add_jacobiCnParam_sq (m u : ℝ) :
    jacobiSnParam m u ^ 2 + jacobiCnParam m u ^ 2 = 1 := by
  rw [jacobiSnParam_def, jacobiCnParam_def, sin_sq_add_cos_sq]

/-- For `m ≤ 1`, the radicand `1 - m sn²(u | m)` is nonnegative. -/
theorem one_sub_mul_jacobiSnParam_sq_nonneg {m : ℝ} (hm : m ≤ 1) (u : ℝ) :
    0 ≤ 1 - m * jacobiSnParam m u ^ 2 := by
  rcases le_or_gt m 0 with hm0 | hm0
  · rw [jacobiSnParam_def]
    exact zero_le_one.trans (one_le_one_sub_mul_sin_sq_of_nonpos hm0 _)
  · rw [jacobiSnParam_def]
    exact (sub_nonneg.2 hm).trans (one_sub_le_one_sub_mul_sin_sq_of_nonneg hm0.le _)

/-- For `m < 1`, the radicand `1 - m sn²(u | m)` is strictly positive. -/
theorem one_sub_mul_jacobiSnParam_sq_pos {m : ℝ} (hm : m < 1) (u : ℝ) :
    0 < 1 - m * jacobiSnParam m u ^ 2 := by
  rw [jacobiSnParam_def]
  exact one_sub_mul_sin_sq_pos_of_lt_one hm _

/-- For `m ≤ 1`, `dn²(u | m) = 1 - m sn²(u | m)`. -/
theorem jacobiDnParam_sq {m : ℝ} (hm : m ≤ 1) (u : ℝ) :
    jacobiDnParam m u ^ 2 = 1 - m * jacobiSnParam m u ^ 2 := by
  rw [jacobiDnParam_def, sq_sqrt (one_sub_mul_jacobiSnParam_sq_nonneg hm u)]

/-- For `m ≤ 1`, `dn²(u | m) + m sn²(u | m) = 1`. -/
theorem jacobiDnParam_sq_add_mul_jacobiSnParam_sq {m : ℝ} (hm : m ≤ 1) (u : ℝ) :
    jacobiDnParam m u ^ 2 + m * jacobiSnParam m u ^ 2 = 1 := by
  rw [jacobiDnParam_sq hm]
  ring

/-- For every real `m` and `u`, `0 ≤ dn(u | m)`. -/
theorem jacobiDnParam_nonneg (m u : ℝ) : 0 ≤ jacobiDnParam m u := by
  rw [jacobiDnParam_def]
  exact sqrt_nonneg _

/-- For `m < 1`, `dn(u | m) > 0` everywhere on `ℝ`. -/
theorem jacobiDnParam_pos {m : ℝ} (hm : m < 1) (u : ℝ) : 0 < jacobiDnParam m u := by
  rw [jacobiDnParam_def]
  exact sqrt_pos.2 (one_sub_mul_jacobiSnParam_sq_pos hm u)

/-- For `0 ≤ m`, `dn(u | m) ≤ 1`. -/
theorem jacobiDnParam_le_one {m : ℝ} (hm : 0 ≤ m) (u : ℝ) : jacobiDnParam m u ≤ 1 := by
  rw [jacobiDnParam_def, jacobiSnParam_def]
  exact sqrt_le_one.2 (one_sub_mul_sin_sq_le_one_of_nonneg hm _)

/-- For `m ≤ 0`, `1 ≤ dn(u | m)`. -/
theorem one_le_jacobiDnParam {m : ℝ} (hm : m ≤ 0) (u : ℝ) : 1 ≤ jacobiDnParam m u := by
  rw [jacobiDnParam_def, jacobiSnParam_def]
  exact one_le_sqrt.2 (one_le_one_sub_mul_sin_sq_of_nonpos hm _)

/-- For `m ≤ 0`, `dn(u | m) ≤ √(1 - m)`. -/
theorem jacobiDnParam_le_sqrt_one_sub {m : ℝ} (hm : m ≤ 0) (u : ℝ) :
    jacobiDnParam m u ≤ √(1 - m) := by
  rw [jacobiDnParam_def, jacobiSnParam_def]
  exact sqrt_le_sqrt (one_sub_mul_sin_sq_le_one_sub_of_nonpos hm _)

/-- For `0 ≤ m`, `√(1 - m) ≤ dn(u | m)`. -/
theorem sqrt_one_sub_le_jacobiDnParam {m : ℝ} (hm : 0 ≤ m) (u : ℝ) :
    √(1 - m) ≤ jacobiDnParam m u := by
  rw [jacobiDnParam_def, jacobiSnParam_def]
  exact sqrt_le_sqrt (one_sub_le_one_sub_mul_sin_sq_of_nonneg hm _)

/-- Quasi-periodicity of `am(u | m)`: `am(u + 2 n K(m) | m) = am(u | m) + n π` for `m < 1` and
`n ∈ ℤ`. -/
theorem jacobiAmParam_add_two_mul_int_mul_legendreKParam {m : ℝ} (hm : m < 1) (u : ℝ) (n : ℤ) :
    jacobiAmParam m (u + 2 * n * legendreKParam m) = jacobiAmParam m u + n * π := by
  rw [jacobiAmParam_eq_iff hm, legendreFParam_add_int_mul_pi hm, legendreFParam_jacobiAmParam hm]

/-- Half-period quasi-periodicity of `am`: `am(u + 2 K(m) | m) = am(u | m) + π` for `m < 1`. -/
theorem jacobiAmParam_add_two_mul_legendreKParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    jacobiAmParam m (u + 2 * legendreKParam m) = jacobiAmParam m u + π := by
  simpa using jacobiAmParam_add_two_mul_int_mul_legendreKParam hm u 1

@[simp]
theorem jacobiAmParam_legendreKParam {m : ℝ} (hm : m < 1) :
    jacobiAmParam m (legendreKParam m) = π / 2 := by
  rw [jacobiAmParam_eq_iff hm, legendreKParam_def]

@[simp]
theorem jacobiSnParam_legendreKParam {m : ℝ} (hm : m < 1) :
    jacobiSnParam m (legendreKParam m) = 1 := by
  rw [jacobiSnParam_def, jacobiAmParam_legendreKParam hm, sin_pi_div_two]

@[simp]
theorem jacobiCnParam_legendreKParam {m : ℝ} (hm : m < 1) :
    jacobiCnParam m (legendreKParam m) = 0 := by
  rw [jacobiCnParam_def, jacobiAmParam_legendreKParam hm, cos_pi_div_two]

@[simp]
theorem jacobiDnParam_legendreKParam {m : ℝ} (hm : m < 1) :
    jacobiDnParam m (legendreKParam m) = √(1 - m) := by
  rw [jacobiDnParam_def, jacobiSnParam_legendreKParam hm, one_pow, mul_one]

/-- Antiperiodicity of `sn(· | m)` with antiperiod `2 K(m)`. -/
theorem jacobiSnParam_antiperiodic {m : ℝ} (hm : m < 1) :
    Function.Antiperiodic (jacobiSnParam m) (2 * legendreKParam m) := fun u ↦ by
  rw [jacobiSnParam_def, jacobiAmParam_add_two_mul_legendreKParam hm, sin_add_pi,
    jacobiSnParam_def]

/-- Antiperiodicity of `cn(· | m)` with antiperiod `2 K(m)`. -/
theorem jacobiCnParam_antiperiodic {m : ℝ} (hm : m < 1) :
    Function.Antiperiodic (jacobiCnParam m) (2 * legendreKParam m) := fun u ↦ by
  rw [jacobiCnParam_def, jacobiAmParam_add_two_mul_legendreKParam hm, cos_add_pi,
    jacobiCnParam_def]

/-- Periodicity of `sn(· | m)` with period `4 K(m)`. -/
theorem jacobiSnParam_periodic {m : ℝ} (hm : m < 1) :
    Function.Periodic (jacobiSnParam m) (4 * legendreKParam m) := by
  have h := (jacobiSnParam_antiperiodic hm).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- Periodicity of `cn(· | m)` with period `4 K(m)`. -/
theorem jacobiCnParam_periodic {m : ℝ} (hm : m < 1) :
    Function.Periodic (jacobiCnParam m) (4 * legendreKParam m) := by
  have h := (jacobiCnParam_antiperiodic hm).periodic_two_mul
  rwa [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num] at h

/-- Periodicity of `dn(· | m)` with period `2 K(m)`. -/
theorem jacobiDnParam_periodic {m : ℝ} (hm : m < 1) :
    Function.Periodic (jacobiDnParam m) (2 * legendreKParam m) := fun u ↦ by
  rw [jacobiDnParam_def, jacobiSnParam_antiperiodic hm, neg_sq, jacobiDnParam_def]

/-- Characterization of points where `sn(u | m) = 1`: `u = K(m) + 4 n K(m)` with `n ∈ ℤ`. -/
theorem jacobiSnParam_eq_one_iff {m : ℝ} (hm : m < 1) {u : ℝ} :
    jacobiSnParam m u = 1 ↔ ∃ n : ℤ, legendreKParam m + n * (4 * legendreKParam m) = u := by
  rw [jacobiSnParam_def, sin_eq_one_iff]
  refine exists_congr fun n ↦ ?_
  have h := legendreFParam_add_int_mul_pi hm (π / 2) (2 * n)
  push_cast at h
  have hn : π / 2 + n * (2 * π) = π / 2 + 2 * n * π := by ring
  rw [eq_comm, jacobiAmParam_eq_iff hm, hn, h, ← legendreKParam_def]
  constructor <;> rintro rfl <;> ring

/-- For every `m < 1`, `4 K(m)` is the least positive period of `sn(· | m)`. -/
theorem isLeast_jacobiSnParam_period {m : ℝ} (hm : m < 1) :
    IsLeast {p | 0 < p ∧ Function.Periodic (jacobiSnParam m) p} (4 * legendreKParam m) := by
  have hK := legendreKParam_pos hm
  refine ⟨⟨by positivity, jacobiSnParam_periodic hm⟩, fun p ⟨hp, hper⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := (jacobiSnParam_eq_one_iff hm).1
    ((hper _).trans (jacobiSnParam_legendreKParam hm))
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (1 : ℝ) ≤ n := by
    have := Int.cast_pos.1 hn0
    exact_mod_cast (by omega : (1 : ℤ) ≤ n)
  nlinarith

/-! ### Derivatives, Differential Equations, and Global Smoothness -/

/-- Derivative of the parameter-form Jacobi amplitude: `am′(u | m) = dn(u | m)` for `m < 1`. -/
theorem hasDerivAt_jacobiAmParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (jacobiAmParam m) (jacobiDnParam m u) u := by
  have hF := hasDerivAt_legendreFParam hm (jacobiAmParam m u)
  rw [legendreFParam_integrand_eq_inv_sqrt, ← jacobiSnParam_def, ← jacobiDnParam_def] at hF
  have h := hF.of_local_left_inverse (continuous_jacobiAmParam m).continuousAt
    (inv_ne_zero (jacobiDnParam_pos hm u).ne')
    (Eventually.of_forall (legendreFParam_jacobiAmParam hm))
  rwa [inv_inv] at h

/-- Derivative of `sn`: `sn′(u | m) = cn(u | m) dn(u | m)` for `m < 1`. -/
theorem hasDerivAt_jacobiSnParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (jacobiSnParam m) (jacobiCnParam m u * jacobiDnParam m u) u := by
  rw [show jacobiSnParam m = fun v ↦ sin (jacobiAmParam m v) from funext (jacobiSnParam_def m),
    jacobiCnParam_def]
  exact (hasDerivAt_jacobiAmParam hm u).sin

/-- Derivative of `cn`: `cn′(u | m) = -sn(u | m) dn(u | m)` for `m < 1`. -/
theorem hasDerivAt_jacobiCnParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (jacobiCnParam m) (-jacobiSnParam m u * jacobiDnParam m u) u := by
  rw [show jacobiCnParam m = fun v ↦ cos (jacobiAmParam m v) from funext (jacobiCnParam_def m),
    jacobiSnParam_def]
  exact (hasDerivAt_jacobiAmParam hm u).cos

/-- Derivative of `dn`: `dn′(u | m) = -m sn(u | m) cn(u | m)` for `m < 1`. -/
theorem hasDerivAt_jacobiDnParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (jacobiDnParam m) (-m * jacobiSnParam m u * jacobiCnParam m u) u := by
  have h := (((hasDerivAt_jacobiSnParam hm u).pow 2).const_mul m).const_sub 1 |>.sqrt
    (one_sub_mul_jacobiSnParam_sq_pos hm u).ne'
  convert h using 1
  · exact funext fun v ↦ by rw [jacobiDnParam_def, Pi.pow_apply]
  · rw [Pi.pow_apply, ← jacobiDnParam_def,
      eq_div_iff (mul_ne_zero two_ne_zero (jacobiDnParam_pos hm u).ne')]
    ring

/-- Derivative of Jacobi's epsilon function `u ↦ E(am(u | m) | m)`: its derivative is
`dn²(u | m)` for `m < 1`. -/
theorem hasDerivAt_legendreEParam_jacobiAmParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (fun t ↦ legendreEParam (jacobiAmParam m t) m) (jacobiDnParam m u ^ 2) u := by
  have hE := (hasDerivAt_legendreEParam_sqrt m (jacobiAmParam m u)).comp u
    (hasDerivAt_jacobiAmParam hm u)
  rw [← jacobiSnParam_def, ← jacobiDnParam_def, ← sq] at hE
  exact hE

/-- Function-level derivative of `am(· | m)` for `m < 1`. -/
theorem deriv_jacobiAmParam {m : ℝ} (hm : m < 1) :
    deriv (jacobiAmParam m) = jacobiDnParam m :=
  funext fun u ↦ (hasDerivAt_jacobiAmParam hm u).deriv

/-- Function-level derivative of `sn(· | m)` for `m < 1`. -/
theorem deriv_jacobiSnParam {m : ℝ} (hm : m < 1) :
    deriv (jacobiSnParam m) = fun u ↦ jacobiCnParam m u * jacobiDnParam m u :=
  funext fun u ↦ (hasDerivAt_jacobiSnParam hm u).deriv

/-- Function-level derivative of `cn(· | m)` for `m < 1`. -/
theorem deriv_jacobiCnParam {m : ℝ} (hm : m < 1) :
    deriv (jacobiCnParam m) = fun u ↦ -jacobiSnParam m u * jacobiDnParam m u :=
  funext fun u ↦ (hasDerivAt_jacobiCnParam hm u).deriv

/-- Function-level derivative of `dn(· | m)` for `m < 1`. -/
theorem deriv_jacobiDnParam {m : ℝ} (hm : m < 1) :
    deriv (jacobiDnParam m) = fun u ↦ -m * jacobiSnParam m u * jacobiCnParam m u :=
  funext fun u ↦ (hasDerivAt_jacobiDnParam hm u).deriv

/-- Function-level derivative of `t ↦ E(am(t | m) | m)` for `m < 1`. -/
theorem deriv_legendreEParam_jacobiAmParam {m : ℝ} (hm : m < 1) :
    deriv (fun t ↦ legendreEParam (jacobiAmParam m t) m) = fun u ↦ jacobiDnParam m u ^ 2 :=
  funext fun u ↦ (hasDerivAt_legendreEParam_jacobiAmParam hm u).deriv

/-- First-order ODE for `sn`: `(sn′)² = (1 - sn²)(1 - m sn²)` for `m < 1`. -/
theorem deriv_jacobiSnParam_sq {m : ℝ} (hm : m < 1) (u : ℝ) :
    deriv (jacobiSnParam m) u ^ 2 =
      (1 - jacobiSnParam m u ^ 2) * (1 - m * jacobiSnParam m u ^ 2) := by
  rw [(hasDerivAt_jacobiSnParam hm u).deriv, mul_pow, jacobiDnParam_sq hm.le,
    ← jacobiSnParam_sq_add_jacobiCnParam_sq m u]
  ring

/-- First-order ODE for `cn`: `(cn′)² = (1 - cn²)(1 - m + m cn²)` for `m < 1`. -/
theorem deriv_jacobiCnParam_sq {m : ℝ} (hm : m < 1) (u : ℝ) :
    deriv (jacobiCnParam m) u ^ 2 =
      (1 - jacobiCnParam m u ^ 2) * (1 - m + m * jacobiCnParam m u ^ 2) := by
  have h1 : 1 - jacobiCnParam m u ^ 2 = jacobiSnParam m u ^ 2 := by
    linarith [jacobiSnParam_sq_add_jacobiCnParam_sq m u]
  have h2 : 1 - m + m * jacobiCnParam m u ^ 2 = 1 - m * jacobiSnParam m u ^ 2 := by
    linear_combination -m * h1
  rw [(hasDerivAt_jacobiCnParam hm u).deriv, mul_pow, neg_sq, jacobiDnParam_sq hm.le, h1, h2]

/-- First-order ODE for `dn`: `(dn′)² = (1 - dn²)(dn² - (1 - m))` for `m < 1`. -/
theorem deriv_jacobiDnParam_sq {m : ℝ} (hm : m < 1) (u : ℝ) :
    deriv (jacobiDnParam m) u ^ 2 =
      (1 - jacobiDnParam m u ^ 2) * (jacobiDnParam m u ^ 2 - (1 - m)) := by
  have hsn : m * jacobiSnParam m u ^ 2 = 1 - jacobiDnParam m u ^ 2 := by
    linarith [jacobiDnParam_sq_add_mul_jacobiSnParam_sq hm.le u]
  have hcn : m * jacobiCnParam m u ^ 2 = jacobiDnParam m u ^ 2 - (1 - m) := by
    linear_combination m * (jacobiSnParam_sq_add_jacobiCnParam_sq m u) - hsn
  rw [(hasDerivAt_jacobiDnParam hm u).deriv]
  calc (-m * jacobiSnParam m u * jacobiCnParam m u) ^ 2
      = (m * jacobiSnParam m u ^ 2) * (m * jacobiCnParam m u ^ 2) := by ring
    _ = (1 - jacobiDnParam m u ^ 2) * (jacobiDnParam m u ^ 2 - (1 - m)) := by rw [hsn, hcn]

/-- Second derivative of `am`: `am′′ = -m sn cn` for `m < 1`. -/
theorem hasDerivAt_deriv_jacobiAmParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiAmParam m)) (-m * jacobiSnParam m u * jacobiCnParam m u) u := by
  rw [deriv_jacobiAmParam hm]
  exact hasDerivAt_jacobiDnParam hm u

/-- Second-order ODE for `sn`: `sn′′ = -(1 + m) sn + 2 m sn³` for `m < 1`. -/
theorem hasDerivAt_deriv_jacobiSnParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiSnParam m))
      (-(1 + m) * jacobiSnParam m u + 2 * m * jacobiSnParam m u ^ 3) u := by
  rw [deriv_jacobiSnParam hm]
  refine ((hasDerivAt_jacobiCnParam hm u).mul (hasDerivAt_jacobiDnParam hm u)).congr_deriv ?_
  have hcn := jacobiSnParam_sq_add_jacobiCnParam_sq m u
  have hdn := jacobiDnParam_sq hm.le u
  linear_combination -m * jacobiSnParam m u * hcn - jacobiSnParam m u * hdn

/-- Second-order ODE for `cn`: `cn′′ = -(1 - 2 m) cn - 2 m cn³` for `m < 1`. -/
theorem hasDerivAt_deriv_jacobiCnParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiCnParam m))
      (-(1 - 2 * m) * jacobiCnParam m u - 2 * m * jacobiCnParam m u ^ 3) u := by
  rw [deriv_jacobiCnParam hm]
  have hneg : HasDerivAt (fun v ↦ -jacobiSnParam m v)
      (-(jacobiCnParam m u * jacobiDnParam m u)) u := (hasDerivAt_jacobiSnParam hm u).neg
  refine (hneg.mul (hasDerivAt_jacobiDnParam hm u)).congr_deriv ?_
  have hcn := jacobiSnParam_sq_add_jacobiCnParam_sq m u
  have hdn := jacobiDnParam_sq hm.le u
  linear_combination 2 * m * jacobiCnParam m u * hcn - jacobiCnParam m u * hdn

/-- Second-order ODE for `dn`: `dn′′ = (2 - m) dn - 2 dn³` for `m < 1`. -/
theorem hasDerivAt_deriv_jacobiDnParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (deriv (jacobiDnParam m))
      ((2 - m) * jacobiDnParam m u - 2 * jacobiDnParam m u ^ 3) u := by
  rw [deriv_jacobiDnParam hm]
  have hmul : HasDerivAt (fun v ↦ -m * jacobiSnParam m v)
      (-m * (jacobiCnParam m u * jacobiDnParam m u)) u :=
    (hasDerivAt_jacobiSnParam hm u).const_mul (-m)
  refine (hmul.mul (hasDerivAt_jacobiCnParam hm u)).congr_deriv ?_
  have hcn := jacobiSnParam_sq_add_jacobiCnParam_sq m u
  have hdn := jacobiDnParam_sq hm.le u
  linear_combination -m * jacobiDnParam m u * hcn + 2 * jacobiDnParam m u * hdn

/-- Second derivative of Jacobi's epsilon function:
`(E(am(· | m) | m))′′ = -2 m sn cn dn` for `m < 1`. -/
theorem hasDerivAt_deriv_legendreEParam_jacobiAmParam {m : ℝ} (hm : m < 1) (u : ℝ) :
    HasDerivAt (deriv (fun t ↦ legendreEParam (jacobiAmParam m t) m))
      (-2 * m * jacobiSnParam m u * jacobiCnParam m u * jacobiDnParam m u) u := by
  rw [deriv_legendreEParam_jacobiAmParam hm]
  refine ((hasDerivAt_jacobiDnParam hm u).pow 2).congr_deriv ?_
  ring

private lemma contDiff_succ_of_deriv {n : ℕ} {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hd : deriv f = g) (hg : ContDiff ℝ n g) :
    ContDiff ℝ (n + 1 : ℕ) f := by
  rw [Nat.cast_succ, contDiff_succ_iff_deriv]
  exact ⟨hf, by simp, hd ▸ hg⟩

private lemma contDiff_jacobiParam_nat {m : ℝ} (hm : m < 1) (n : ℕ) :
    ContDiff ℝ n (jacobiSnParam m) ∧
      ContDiff ℝ n (jacobiCnParam m) ∧
      ContDiff ℝ n (jacobiDnParam m) := by
  induction n with
  | zero =>
    exact ⟨contDiff_zero.2 (continuous_jacobiSnParam m),
      contDiff_zero.2 (continuous_jacobiCnParam m),
      contDiff_zero.2 (continuous_jacobiDnParam m)⟩
  | succ n ih =>
    refine ⟨contDiff_succ_of_deriv (fun u ↦ (hasDerivAt_jacobiSnParam hm u).differentiableAt)
        (deriv_jacobiSnParam hm) (ih.2.1.mul ih.2.2),
      contDiff_succ_of_deriv (fun u ↦ (hasDerivAt_jacobiCnParam hm u).differentiableAt)
        (deriv_jacobiCnParam hm) (ih.1.neg.mul ih.2.2),
      contDiff_succ_of_deriv (fun u ↦ (hasDerivAt_jacobiDnParam hm u).differentiableAt)
        (deriv_jacobiDnParam hm) ((contDiff_const.mul ih.1).mul ih.2.1)⟩

/-- For `m < 1`, `sn(· | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_jacobiSnParam {m : ℝ} (hm : m < 1) : ContDiff ℝ ∞ (jacobiSnParam m) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiParam_nat hm n).1

/-- For `m < 1`, `cn(· | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_jacobiCnParam {m : ℝ} (hm : m < 1) : ContDiff ℝ ∞ (jacobiCnParam m) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiParam_nat hm n).2.1

/-- For `m < 1`, `dn(· | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_jacobiDnParam {m : ℝ} (hm : m < 1) : ContDiff ℝ ∞ (jacobiDnParam m) :=
  contDiff_infty.2 fun n ↦ (contDiff_jacobiParam_nat hm n).2.2

/-- For `m < 1`, `am(· | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_jacobiAmParam {m : ℝ} (hm : m < 1) : ContDiff ℝ ∞ (jacobiAmParam m) := by
  refine contDiff_infty_iff_deriv.2
    ⟨fun u ↦ (hasDerivAt_jacobiAmParam hm u).differentiableAt, ?_⟩
  rw [deriv_jacobiAmParam hm]
  exact contDiff_jacobiDnParam hm

/-- For `m < 1`, Jacobi's epsilon function `u ↦ E(am(u | m) | m)` is `C^∞`-smooth on `ℝ`. -/
theorem contDiff_legendreEParam_jacobiAmParam {m : ℝ} (hm : m < 1) :
    ContDiff ℝ ∞ (fun t ↦ legendreEParam (jacobiAmParam m t) m) := by
  refine contDiff_infty_iff_deriv.2
    ⟨fun u ↦ (hasDerivAt_legendreEParam_jacobiAmParam hm u).differentiableAt, ?_⟩
  rw [deriv_legendreEParam_jacobiAmParam hm]
  exact (contDiff_jacobiDnParam hm).pow 2

/-! ### Degeneration, Negative-Parameter, and Critical-Threshold Sharpness Witnesses -/

/-- Trigonometric witness at `m = 0`: `sn(π / 2 | 0) = 1`. -/
theorem jacobiSnParam_zero_param_pi_div_two : jacobiSnParam 0 (π / 2) = 1 := by
  simp

/-- Exact quarter-period evaluation at `m = -1`: `dn(K(-1) | -1) = √2`. -/
theorem jacobiDnParam_neg_one_legendreKParam :
    jacobiDnParam (-1) (legendreKParam (-1)) = √2 := by
  rw [jacobiDnParam_legendreKParam (by norm_num)]
  norm_num

/-- Negative-parameter witness at `m = -1`: `1 < dn(K(-1) | -1)`, contrasting with the
real-modulus bound `dn ≤ 1` when `m ≥ 0`. -/
theorem one_lt_jacobiDnParam_neg_one_legendreKParam :
    1 < jacobiDnParam (-1) (legendreKParam (-1)) := by
  rw [jacobiDnParam_neg_one_legendreKParam, lt_sqrt (by norm_num)]
  norm_num

/-- Negative-parameter comparison at `m = -1`: `K(-1) < π / 2`. -/
theorem legendreKParam_neg_one_lt_pi_div_two : legendreKParam (-1) < π / 2 := by
  simpa only [legendreKParam_zero] using
    legendreKParam_lt_of_lt (m₁ := -1) (m₂ := 0) (by norm_num) one_pos

/-- Negative-parameter comparison at `m = -1`: `π / 2 < E(-1)`. -/
theorem pi_div_two_lt_legendreEcParam_neg_one : π / 2 < legendreEcParam (-1) := by
  simpa only [legendreEcParam_zero] using
    legendreEcParam_lt_of_lt (m₁ := -1) (m₂ := 0) (by norm_num)

/-- Critical-parameter radicand vanishing witness at `m = 1`: `1 - 1 * sin²(π / 2) = 0`, showing
why `m < 1` is sharp for integrand positivity and the inverse `am(· | m)`. -/
theorem one_sub_one_mul_sin_pi_div_two_sq : 1 - 1 * sin (π / 2) ^ 2 = 0 := by
  simp

/-- First-kind evaluation at `m = 1`: for `|φ| < π / 2`, `F(φ | 1) = artanh (sin φ)`. -/
theorem legendreFParam_one {φ : ℝ} (hφ : |φ| < π / 2) :
    legendreFParam φ 1 = artanh (sin φ) := by
  rw [show (1 : ℝ) = 1 ^ 2 by norm_num, legendreFParam_sq, legendreF_one_modulus hφ]

/-- Gudermannian inversion at `m = 1`: `F(arcsin (tanh u) | 1) = u` for every `u ∈ ℝ`. -/
theorem legendreFParam_arcsin_tanh_one (u : ℝ) :
    legendreFParam (arcsin (tanh u)) 1 = u := by
  have hφ : |arcsin (tanh u)| < π / 2 := abs_lt.2
    ⟨neg_pi_div_two_lt_arcsin.2 (neg_one_lt_tanh u), arcsin_lt_pi_div_two.2 (tanh_lt_one u)⟩
  rw [legendreFParam_one hφ, sin_arcsin (neg_one_lt_tanh u).le (tanh_lt_one u).le, artanh_tanh]

/-- Second-kind evaluation at `m = 1`: for `|φ| ≤ π / 2`, `E(φ | 1) = sin φ`. -/
theorem legendreEParam_one {φ : ℝ} (hφ : |φ| ≤ π / 2) :
    legendreEParam φ 1 = sin φ := by
  rw [show (1 : ℝ) = 1 ^ 2 by norm_num, legendreEParam_sq, legendreE_one_modulus hφ]

/-- Complete second-kind evaluation at `m = 1`: `E(1) = 1`. -/
@[simp]
theorem legendreEcParam_one : legendreEcParam 1 = 1 := by
  simpa using (legendreEcParam_sq 1).trans legendreEc_one

/-- Blow-up of `F(φ | 1)` at the vertical asymptote `π / 2`: `F(φ | 1) → +∞` as `φ → (π / 2)⁻`. -/
theorem tendsto_legendreFParam_one_nhdsLT_pi_div_two :
    Tendsto (legendreFParam · 1) (𝓝[<] (π / 2)) atTop := by
  rw [tendsto_atTop]
  intro B
  set φ₀ := arcsin (tanh B)
  have hφ₀_lt : φ₀ < π / 2 := arcsin_lt_pi_div_two.2 (tanh_lt_one B)
  have hφ₀_gt : -(π / 2) < φ₀ := neg_pi_div_two_lt_arcsin.2 (neg_one_lt_tanh B)
  filter_upwards [Ioo_mem_nhdsLT hφ₀_lt] with φ hφ
  have hφ_abs : |φ| < π / 2 := abs_lt.2 ⟨hφ₀_gt.trans hφ.1, hφ.2⟩
  rw [legendreFParam_one hφ_abs]
  have hsin_lt : sin φ < 1 := by
    rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨(abs_lt.1 hφ_abs).1.le, hφ.2.le⟩
      ⟨by linarith [pi_pos], le_rfl⟩ hφ.2
  have hsin_le : tanh B ≤ sin φ := by
    rw [← sin_arcsin (neg_one_lt_tanh B).le (tanh_lt_one B).le]
    exact (strictMonoOn_sin ⟨hφ₀_gt.le, hφ₀_lt.le⟩
      ⟨(abs_lt.1 hφ_abs).1.le, hφ.2.le⟩ hφ.1).le
  calc B = artanh (tanh B) := (artanh_tanh B).symm
    _ ≤ artanh (sin φ) := artanh_le_artanh (neg_one_lt_tanh B) hsin_lt hsin_le

/-- Sharpness witness for continuity of `F(· | m)` at `m = 1`: `F(· | 1)` is not continuous at
`π / 2` because `F(φ | 1) → +∞` as `φ → (π / 2)⁻`. -/
theorem not_continuousAt_legendreFParam_one_pi_div_two :
    ¬ ContinuousAt (legendreFParam · 1) (π / 2) := fun hcont ↦
  not_tendsto_nhds_of_tendsto_atTop tendsto_legendreFParam_one_nhdsLT_pi_div_two _
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)

/-- Sharpness witness for integrability at `m = 1`: the first-kind integrand
`θ ↦ (1 - 1 * sin² θ)^(-1/2)` is not interval integrable on `[0, π / 2]`. -/
theorem not_intervalIntegrable_legendreFParam_integrand_one :
    ¬ IntervalIntegrable (fun θ ↦ (1 - 1 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) volume 0 (π / 2) := by
  intro hint
  have hint_on :
      IntegrableOn (fun θ ↦ (1 - 1 * sin θ ^ 2) ^ (-1 / 2 : ℝ)) (uIcc 0 (π / 2)) volume := by
    rw [uIcc_of_le pi_div_two_pos.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le pi_div_two_pos.le).1 hint
  have hcont : ContinuousOn (legendreFParam · 1) (uIcc 0 (π / 2)) :=
    intervalIntegral.continuousOn_primitive_interval hint_on
  have hle : 𝓝[<] (π / 2) ≤ 𝓝[uIcc 0 (π / 2)] (π / 2) := by
    rw [uIcc_of_le pi_div_two_pos.le]
    refine le_inf nhdsWithin_le_nhds (le_principal_iff.2 ?_)
    filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with x hx
    exact ⟨hx.1.le, hx.2.le⟩
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_legendreFParam_one_nhdsLT_pi_div_two _
    ((hcont (π / 2) right_mem_uIcc).tendsto.mono_left hle)

private lemma tendsto_sqrt_nhdsLT_one : Tendsto (fun m : ℝ ↦ √m) (𝓝[<] 1) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Tendsto (fun m : ℝ ↦ √m) (𝓝 1) (𝓝 √1) := continuous_sqrt.tendsto 1
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
    rw [mem_Iio, sqrt_lt' one_pos, one_pow]
    exact hm.2

/-- Complete first-kind blow-up witness as `m → 1⁻`: `K(m) → +∞`. -/
theorem tendsto_legendreKParam_nhdsLT_one : Tendsto legendreKParam (𝓝[<] 1) atTop := by
  refine (tendsto_legendreK_nhdsLT_one.comp tendsto_sqrt_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  simp only [Function.comp_apply, ← legendreKParam_sq, sq_sqrt hm.1.le]

/-- Interior first-kind limit as `m → 1⁻`: for `|φ| < π / 2`, `F(φ | m) → artanh (sin φ)`. -/
theorem tendsto_legendreFParam_nhdsLT_one {φ : ℝ} (hφ : |φ| < π / 2) :
    Tendsto (legendreFParam φ) (𝓝[<] 1) (𝓝 (artanh (sin φ))) := by
  refine ((tendsto_legendreF_nhdsLT_one hφ).comp tendsto_sqrt_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  simp only [Function.comp_apply, ← legendreFParam_sq, sq_sqrt hm.1.le]

/-- Hyperbolic degeneration of `am` as `m → 1⁻`: `am(u | m) → arcsin (tanh u)`. -/
theorem tendsto_jacobiAmParam_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacobiAmParam m u) (𝓝[<] 1) (𝓝 (arcsin (tanh u))) := by
  refine ((tendsto_jacobiAm_nhdsLT_one u).comp tendsto_sqrt_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  simp only [Function.comp_apply, ← jacobiAmParam_sq, sq_sqrt hm.1.le]

/-- Hyperbolic degeneration of `sn` as `m → 1⁻`: `sn(u | m) → tanh u`. -/
theorem tendsto_jacobiSnParam_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacobiSnParam m u) (𝓝[<] 1) (𝓝 (tanh u)) := by
  refine ((tendsto_jacobiSn_nhdsLT_one u).comp tendsto_sqrt_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  simp only [Function.comp_apply, ← jacobiSnParam_sq, sq_sqrt hm.1.le]

/-- Hyperbolic degeneration of `cn` as `m → 1⁻`: `cn(u | m) → 1 / cosh u`. -/
theorem tendsto_jacobiCnParam_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacobiCnParam m u) (𝓝[<] 1) (𝓝 (1 / cosh u)) := by
  refine ((tendsto_jacobiCn_nhdsLT_one u).comp tendsto_sqrt_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  simp only [Function.comp_apply, ← jacobiCnParam_sq, sq_sqrt hm.1.le]

/-- Hyperbolic degeneration of `dn` as `m → 1⁻`: `dn(u | m) → 1 / cosh u`. -/
theorem tendsto_jacobiDnParam_nhdsLT_one (u : ℝ) :
    Tendsto (fun m ↦ jacobiDnParam m u) (𝓝[<] 1) (𝓝 (1 / cosh u)) := by
  refine ((tendsto_jacobiDn_nhdsLT_one u).comp tendsto_sqrt_nhdsLT_one).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with m hm
  simp only [Function.comp_apply, ← jacobiDnParam_sq_param, sq_sqrt hm.1.le]

end Real
