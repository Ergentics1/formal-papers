module

public import PaperLib.Analysis.Complex.HalfPlaneHardy.Basic
public import Mathlib.Algebra.Polynomial.Derivative

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lower-Half-Plane Cayley Transform, Harmonic Weak-(1,1) Bound, and Govorov–Lapenko Inequality

This module develops the harmonic weak-type $(1, 1)$ boundary inequality on $[-1, 1]$ for analytic
functions mapping the open lower half-plane into the open right half-plane, together with its
applications to the Govorov–Lapenko inequality for polynomials with zeros in the upper unit
half-disk and the weak-type $(1, 1)$ bound for logarithmic derivatives of arbitrary polynomials:

1. **Lower-half-plane Cayley transform & harmonic weak-$(1,1)$ inequality**:
   `Complex.lowerHalfCayley` sends the open unit disk `Metric.ball 0 1` biholomorphically onto
   the open lower half-plane `{w : ℂ | w.im < 0}` with `0 ↦ -I` and boundary parametrization
   `θ ↦ -Real.tan (θ / 2)`. Applying the mean value property to a bounded harmonic Poisson-type
   potential yields `Complex.volume_real_Icc_norm_gt_le` (and the streamlined variant
   `Complex.volume_real_Icc_norm_gt_le_of_norm_le` without the redundant `0 ≤ η` assumption):
   for `Φ` analytic on `{w : ℂ | w.im < 0}` with `0 < (Φ w).re`, continuous on
   `Set.Icc (-1 : ℝ) 1 \ S` (for measurable `S`), and `‖Φ (-I)‖ ≤ η < lam`,
   `volume.real {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖}` is bounded above by
   `8 * lam * η / (lam ^ 2 - η ^ 2)`.
2. **Govorov–Lapenko inequality & unconditional logarithmic-derivative weak-$(1,1)$ bound**:
   Applying `Complex.volume_real_Icc_norm_gt_le` to `Φ(w) = I * p(w) / p'(w)` gives
   `Polynomial.volume_real_govorovLapenko_le_of_lt_half` (`16 * δ / (1 - 4 * δ ^ 2)` for
   `0 < δ < 1 / 2`) and `Polynomial.volume_real_govorovLapenko_le_sixtyFour_thirds_of_pos`
   (`(64 / 3) * δ` for all `δ > 0`) for polynomials of degree `≥ 1` whose roots all satisfy
   `‖z‖ ≤ 1` and `0 ≤ z.im`, together with the specialized corollaries
   `Polynomial.volume_real_govorovLapenko_le_of_le_quarter`,
   `Polynomial.volume_real_govorovLapenko_le_sixtyFour_thirds`, and
   `Polynomial.volume_real_govorovLapenko_le` (`< 70 * Real.exp 1 * δ`). Splitting the roots of an
   arbitrary nonzero `r : ℂ[X]` across the upper and lower half-planes and conjugating
   lower-half-plane roots yields the unconditional bound
   `Polynomial.volume_real_logDeriv_gt_le_of_pos` for all `t > 0` (and its restricted form
   `Polynomial.volume_real_logDeriv_gt_le`).

## Main declarations

* `Complex.lowerHalfCayley`, `Complex.lowerHalfCayley_def`, `Complex.lowerHalfCayley_apply`,
  `Complex.lowerHalfCayley_zero`, `Complex.im_lowerHalfCayley_neg`,
  `Complex.analyticOnNhd_lowerHalfCayley`, `Complex.lowerHalfCayley_exp_mul_I`:
  lower-half-plane Cayley transform and boundary values.
* `Complex.volume_real_Icc_norm_gt_le`, `Complex.volume_real_Icc_norm_gt_le_of_norm_le`:
  harmonic weak-$(1,1)$ bound on `Set.Icc (-1 : ℝ) 1`.
* `Polynomial.volume_real_govorovLapenko_le_of_lt_half`,
  `Polynomial.volume_real_govorovLapenko_le_of_le_quarter`,
  `Polynomial.volume_real_govorovLapenko_le_sixtyFour_thirds`,
  `Polynomial.volume_real_govorovLapenko_le_sixtyFour_thirds_of_pos`,
  `Polynomial.volume_real_govorovLapenko_le`: Govorov–Lapenko inequalities on `Set.Icc (-1 : ℝ) 1`.
* `Polynomial.volume_real_logDeriv_gt_le`, `Polynomial.volume_real_logDeriv_gt_le_of_pos`:
  unconditional weak-$(1,1)$ bound for `r' / r`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Polynomial Real

/-! ### Part 1: Lower-Half-Plane Cayley Transform and Harmonic Weak-(1,1) Inequality -/

namespace Complex

section LowerHalfCayley

/-- The lower-half-plane Cayley transform `-I * rightHalfPlaneCayley 0 1 z`, sending the open unit
disk biholomorphically onto the open lower half-plane `{w : ℂ | w.im < 0}` with `0 ↦ -I`. -/
def lowerHalfCayley (z : ℂ) : ℂ :=
  -I * rightHalfPlaneCayley 0 1 z

/-- Definitional formula for `Complex.lowerHalfCayley`. -/
theorem lowerHalfCayley_def :
    lowerHalfCayley = fun z ↦ -I * rightHalfPlaneCayley 0 1 z := by
  ext z
  rw [lowerHalfCayley]

/-- Pointwise evaluation formula for `Complex.lowerHalfCayley`. -/
@[simp, grind =]
theorem lowerHalfCayley_apply (z : ℂ) :
    lowerHalfCayley z = -I * rightHalfPlaneCayley 0 1 z := by
  rw [lowerHalfCayley]

/-- The lower-half-plane Cayley map sends `0` to `-I`. -/
-- Priority 1100 ensures `lowerHalfCayley_zero` fires ahead of `lowerHalfCayley_apply` (`simpNF`).
@[simp 1100]
theorem lowerHalfCayley_zero : lowerHalfCayley 0 = -I := by
  simp [rightHalfPlaneCayley_zero]

/-- `Complex.lowerHalfCayley` maps the open unit disk `Metric.ball 0 1` into the open lower
half-plane `{w : ℂ | w.im < 0}`. -/
theorem im_lowerHalfCayley_neg {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (lowerHalfCayley z).im < 0 := by
  rw [lowerHalfCayley_apply]
  have hre : 0 < (rightHalfPlaneCayley 0 1 z).re :=
    re_rightHalfPlaneCayley_gt zero_lt_one hz
  simpa [Complex.mul_im] using hre

/-- `Complex.lowerHalfCayley` is complex-analytic on the open unit disk `Metric.ball 0 1`. -/
theorem analyticOnNhd_lowerHalfCayley :
    AnalyticOnNhd ℂ lowerHalfCayley (Metric.ball 0 1) := by
  intro z hz
  rw [lowerHalfCayley_def]
  exact analyticAt_const.mul (analyticOnNhd_rightHalfPlaneCayley 0 1 z hz)

/-- For `θ ∈ (-π, π)`, `Complex.lowerHalfCayley (exp (θ * I))` equals the real boundary point
`-Real.tan (θ / 2)`. -/
theorem lowerHalfCayley_exp_mul_I {θ : ℝ} (hθ₁ : -π < θ) (hθ₂ : θ < π) :
    lowerHalfCayley (exp ((θ : ℂ) * I)) = ((-Real.tan (θ / 2) : ℝ) : ℂ) := by
  have h := (rightHalfPlaneCayley_exp_mul_I 0 1 hθ₁ hθ₂).2
  rw [lowerHalfCayley_apply, h]
  simp only [ofReal_zero, zero_add, neg_mul, one_mul, ofReal_neg]
  have hI : -(I * (-((Real.tan (θ / 2) : ℂ) * I))) = ((Real.tan (θ / 2) : ℂ)) * (I * I) := by
    ring
  rw [hI, I_mul_I]
  ring

end LowerHalfCayley

section HarmonicWeakType

private def cayleyTransform (lam : ℝ) (ζ : ℂ) : ℂ :=
  I * (ζ - (lam : ℂ) * I) / (ζ + (lam : ℂ) * I)

private def cayleyLogPotential (lam : ℝ) (ζ : ℂ) : ℝ :=
  (1 / 2 : ℝ) + (Complex.log (cayleyTransform lam ζ)).im / π

private lemma cayleyTransform_den_ne_zero {lam : ℝ} (hlam : 0 < lam) {ζ : ℂ}
    (h : 0 < ζ.re ∨ lam < ‖ζ‖) : ζ + (lam : ℂ) * I ≠ 0 := by
  intro h0
  rcases h with hre | hnorm
  · have hre0 := congrArg Complex.re h0
    simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, zero_re] at hre0
    linarith
  · have hζ : ζ = -((lam : ℂ) * I) := eq_neg_of_add_eq_zero_left h0
    rw [hζ, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hlam.le] at hnorm
    exact lt_irrefl lam hnorm

private lemma cayleyTransform_re_im (lam : ℝ) {ζ : ℂ} (hζ : ζ + (lam : ℂ) * I ≠ 0) :
    (cayleyTransform lam ζ).re = 2 * lam * ζ.re / ‖ζ + (lam : ℂ) * I‖ ^ 2 ∧
      (cayleyTransform lam ζ).im = (‖ζ‖ ^ 2 - lam ^ 2) / ‖ζ + (lam : ℂ) * I‖ ^ 2 := by
  have hden : ‖ζ + (lam : ℂ) * I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hζ)
  have hnsq : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [cayleyTransform]
  constructor
  · rw [div_re, normSq_eq_norm_sq]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, mul_im, add_zero,
      sub_re, ofReal_re, sub_im, ofReal_im, zero_add, add_re, add_im]
    field_simp [hden]
    ring
  · rw [div_im, normSq_eq_norm_sq]
    simp only [mul_re, I_re, zero_mul, I_im, one_mul, zero_sub, mul_im, add_zero,
      sub_re, ofReal_re, sub_im, ofReal_im, zero_add, add_re, add_im]
    rw [← hnsq]
    field_simp [hden]
    ring

private lemma cayleyLogPotential_mem_Ioo_zero_one {lam : ℝ} (hlam : 0 < lam) {ζ : ℂ}
    (hre : 0 < ζ.re) :
    0 < cayleyLogPotential lam ζ ∧ cayleyLogPotential lam ζ < 1 := by
  have hden : ζ + (lam : ℂ) * I ≠ 0 := cayleyTransform_den_ne_zero hlam (Or.inl hre)
  have hre_pos : 0 < (cayleyTransform lam ζ).re := by
    rw [(cayleyTransform_re_im lam hden).1]
    have hden_pos : 0 < ‖ζ + (lam : ℂ) * I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
    positivity
  have habs : |(cayleyTransform lam ζ).arg| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
  rw [abs_lt] at habs
  have hpi : 0 < π := Real.pi_pos
  have hdiv1 : -(1 / 2 : ℝ) < (cayleyTransform lam ζ).arg / π := by
    rw [lt_div_iff₀ hpi]
    linarith [habs.1]
  have hdiv2 : (cayleyTransform lam ζ).arg / π < (1 / 2 : ℝ) := by
    rw [div_lt_iff₀ hpi]
    linarith [habs.2]
  simp only [cayleyLogPotential, log_im]
  constructor <;> linarith

private lemma half_lt_cayleyLogPotential {lam : ℝ} (hlam : 0 < lam) {ζ : ℂ}
    (hnorm : lam < ‖ζ‖) :
    (1 / 2 : ℝ) < cayleyLogPotential lam ζ ∧ cayleyTransform lam ζ ∈ slitPlane := by
  have hden : ζ + (lam : ℂ) * I ≠ 0 := cayleyTransform_den_ne_zero hlam (Or.inr hnorm)
  have him_pos : 0 < (cayleyTransform lam ζ).im := by
    rw [(cayleyTransform_re_im lam hden).2]
    have hden_pos : 0 < ‖ζ + (lam : ℂ) * I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
    have hnum_pos : 0 < ‖ζ‖ ^ 2 - lam ^ 2 := by nlinarith
    exact div_pos hnum_pos hden_pos
  have hsp : cayleyTransform lam ζ ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inr him_pos.ne')
  have harg_nonneg : 0 ≤ (cayleyTransform lam ζ).arg := arg_nonneg_iff.mpr him_pos.le
  have harg_ne : (cayleyTransform lam ζ).arg ≠ 0 := by
    intro h0
    have him0 := (arg_eq_zero_iff.mp h0).2
    linarith
  have harg_pos : 0 < (cayleyTransform lam ζ).arg := lt_of_le_of_ne harg_nonneg harg_ne.symm
  refine ⟨?_, hsp⟩
  simp only [cayleyLogPotential, log_im]
  have hdiv : 0 < (cayleyTransform lam ζ).arg / π := div_pos harg_pos Real.pi_pos
  linarith

private lemma harmonicOnNhd_cayleyLogPotential {Φ : ℂ → ℂ} {lam : ℝ} (hlam : 0 < lam)
    (hΦ_an : AnalyticOnNhd ℂ Φ {w : ℂ | w.im < 0})
    (hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re) :
    InnerProductSpace.HarmonicOnNhd (fun z ↦ cayleyLogPotential lam (Φ (lowerHalfCayley z)))
      (Metric.ball 0 1) := by
  intro z hz
  have him : (lowerHalfCayley z).im < 0 := im_lowerHalfCayley_neg hz
  have hΦ_at : AnalyticAt ℂ Φ (lowerHalfCayley z) := hΦ_an _ him
  have hcay_at : AnalyticAt ℂ lowerHalfCayley z := analyticOnNhd_lowerHalfCayley z hz
  have hcomp_at : AnalyticAt ℂ (fun w ↦ Φ (lowerHalfCayley w)) z := hΦ_at.comp hcay_at
  have hre : 0 < (Φ (lowerHalfCayley z)).re := hΦ_re _ him
  have hden : Φ (lowerHalfCayley z) + (lam : ℂ) * I ≠ 0 :=
    cayleyTransform_den_ne_zero hlam (Or.inl hre)
  have hξ_at : AnalyticAt ℂ (fun w ↦ cayleyTransform lam (Φ (lowerHalfCayley w))) z := by
    simp only [cayleyTransform]
    exact (analyticAt_const.mul (hcomp_at.sub analyticAt_const)).div
      (hcomp_at.add analyticAt_const) hden
  have hξ_re : 0 < (cayleyTransform lam (Φ (lowerHalfCayley z))).re := by
    rw [(cayleyTransform_re_im lam hden).1]
    have hden_pos : 0 < ‖Φ (lowerHalfCayley z) + (lam : ℂ) * I‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hden)
    positivity
  have hξ_sp : cayleyTransform lam (Φ (lowerHalfCayley z)) ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl hξ_re)
  have hlog_at :
      AnalyticAt ℂ (fun w ↦ Complex.log (cayleyTransform lam (Φ (lowerHalfCayley w)))) z :=
    hξ_at.clog hξ_sp
  have him_harm : InnerProductSpace.HarmonicAt
      (fun w ↦ (Complex.log (cayleyTransform lam (Φ (lowerHalfCayley w)))).im) z :=
    hlog_at.harmonicAt_im
  have heq : (fun w ↦ cayleyLogPotential lam (Φ (lowerHalfCayley w))) =
      (fun _ ↦ (1 / 2 : ℝ)) +
        π⁻¹ • (fun w ↦ (Complex.log (cayleyTransform lam (Φ (lowerHalfCayley w)))).im) := by
    ext w
    simp only [cayleyLogPotential, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul,
      mul_comm]
  rw [heq]
  exact (InnerProductSpace.harmonicAt_const (1 / 2 : ℝ)).add him_harm.const_smul

private lemma circleAverage_eq_inv_two_pi_mul_integral_Ioo (f : ℂ → ℝ) (c : ℂ) (r : ℝ) :
    Real.circleAverage f c r = (2 * π)⁻¹ * ∫ θ in Set.Ioo (-π) π, f (circleMap c r θ) := by
  rw [Real.circleAverage_eq_integral_add (-π), smul_eq_mul,
    intervalIntegral.integral_comp_add_right (fun θ ↦ f (circleMap c r θ)) (-π),
    zero_add, show 2 * π + -π = π by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]

private lemma four_pi_mul_cayleyLogPotential_le {lam η : ℝ} (hlam : 0 < lam) (hη_lt : η < lam)
    {ζ : ℂ} (hre : 0 < ζ.re) (hnorm : ‖ζ‖ ≤ η) :
    4 * π * cayleyLogPotential lam ζ ≤ 8 * lam * η / (lam ^ 2 - η ^ 2) := by
  have hden : ζ + (lam : ℂ) * I ≠ 0 := cayleyTransform_den_ne_zero hlam (Or.inl hre)
  have hri := cayleyTransform_re_im lam hden
  have hden_pos : 0 < ‖ζ + (lam : ℂ) * I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hden)
  have hw_re : 0 < (cayleyTransform lam ζ).re := by
    rw [hri.1]
    positivity
  have hnorm_lt : ‖ζ‖ < lam := hnorm.trans_lt hη_lt
  have hw_im : (cayleyTransform lam ζ).im < 0 := by
    rw [hri.2]
    have hnum_neg : ‖ζ‖ ^ 2 - lam ^ 2 < 0 := by nlinarith [norm_nonneg ζ]
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  have harg_abs : |(cayleyTransform lam ζ).arg| < π / 2 :=
    abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
  have harg_neg : (cayleyTransform lam ζ).arg < 0 := arg_neg_iff.mpr hw_im
  let α : ℝ := π / 2 + (cayleyTransform lam ζ).arg
  have hα_pos : 0 < α := by
    dsimp only [α]
    linarith [(abs_lt.mp harg_abs).1]
  have hα_lt : α < π / 2 := by
    dsimp only [α]
    linarith
  have hα_lt_tan : α < Real.tan α := Real.lt_tan hα_pos hα_lt
  have htan_eq : Real.tan α = 2 * lam * ζ.re / (lam ^ 2 - ‖ζ‖ ^ 2) := by
    have hpi2 : α = π / 2 - (-(cayleyTransform lam ζ).arg) := by simp only [α]; ring
    rw [hpi2, Real.tan_pi_div_two_sub, Real.tan_neg, Complex.tan_arg, hri.1, hri.2]
    rw [div_div_div_cancel_right₀ hden_pos.ne', inv_neg, inv_div, ← div_neg, neg_sub]
  have hpot_eq : 4 * π * cayleyLogPotential lam ζ = 4 * α := by
    simp only [cayleyLogPotential, log_im, α]
    field_simp [Real.pi_ne_zero]
  have htan_le : 2 * lam * ζ.re / (lam ^ 2 - ‖ζ‖ ^ 2) ≤ 2 * lam * η / (lam ^ 2 - η ^ 2) := by
    have hη_nonneg : 0 ≤ η := (norm_nonneg ζ).trans hnorm
    have hζ_le : ζ.re ≤ η := (Complex.re_le_norm ζ).trans hnorm
    have hden1 : 0 < lam ^ 2 - η ^ 2 := by nlinarith [norm_nonneg ζ]
    have hden2 : lam ^ 2 - η ^ 2 ≤ lam ^ 2 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
    refine div_le_div₀ (by positivity) (by gcongr) hden1 hden2
  have h4 : 4 * (2 * lam * η / (lam ^ 2 - η ^ 2)) = 8 * lam * η / (lam ^ 2 - η ^ 2) := by ring
  rw [hpot_eq]
  linarith [hα_lt_tan, htan_eq, htan_le, h4]

private lemma re_nonneg_of_continuousAt {Φ : ℂ → ℂ} {x : ℝ}
    (hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re) (hΦ_cont : ContinuousAt Φ (x : ℂ)) :
    0 ≤ (Φ (x : ℂ)).re := by
  have hseq : Tendsto (fun k : ℕ ↦ (x : ℂ) - ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop
      (𝓝 (x : ℂ)) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [Function.comp_apply, ofReal_zero, zero_mul, sub_zero] using
      tendsto_const_nhds.sub ((continuous_ofReal.tendsto 0 |>.comp h0).mul_const I)
  refine ge_of_tendsto (continuous_re.continuousAt.tendsto.comp (hΦ_cont.tendsto.comp hseq)) ?_
  filter_upwards with k
  have him : ((x : ℂ) - ((((k : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I).im < 0 := by
    simp only [sub_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_sub, neg_lt_zero]
    positivity
  exact (hΦ_re _ him).le

private lemma volume_real_Ioo_tan_le {Φ : ℂ → ℂ} {S : Set ℝ} {lam : ℝ}
    (hΦ_an : AnalyticOnNhd ℂ Φ {w : ℂ | w.im < 0})
    (hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re)
    (hΦ_cont : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ S, ContinuousAt Φ (x : ℂ))
    (hlam_pos : 0 < lam) {E₀ E_θ : Set ℝ} (hE_θ_meas : MeasurableSet E_θ)
    (hE_θ_def : E_θ = {θ ∈ Set.Ioo (-π / 2) (π / 2) | -Real.tan (θ / 2) ∈ E₀})
    (hE₀_sub : E₀ ⊆ {x ∈ Set.Ioo (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖}) :
    volume.real E_θ ≤ 4 * π * cayleyLogPotential lam (Φ (-I)) := by
  subst hE_θ_def
  let U : ℂ → ℝ := fun z ↦ cayleyLogPotential lam (Φ (lowerHalfCayley z))
  have hU_harm : InnerProductSpace.HarmonicOnNhd U (Metric.ball 0 1) :=
    harmonicOnNhd_cayleyLogPotential hlam_pos hΦ_an hΦ_re
  have hU_bounds : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < U z ∧ U z < 1 := fun z hz ↦
    cayleyLogPotential_mem_Ioo_zero_one hlam_pos (hΦ_re _ (im_lowerHalfCayley_neg hz))
  let E_θ : Set ℝ := {θ ∈ Set.Ioo (-π / 2) (π / 2) | -Real.tan (θ / 2) ∈ E₀}
  have hE_θ_sub : E_θ ⊆ Set.Ioo (-π) π := fun θ hθ ↦
    ⟨by linarith [hθ.1.1, Real.pi_pos], by linarith [hθ.1.2, Real.pi_pos]⟩
  have hE_θ_lt_top : volume E_θ < ⊤ :=
    (measure_mono (fun θ (hθ : θ ∈ E_θ) ↦ hθ.1)).trans_lt (by simp)
  let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_mem : ∀ k : ℕ, 0 < r k ∧ r k < 1 := fun k ↦ by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hinv_pos : 0 < 1 / ((k : ℝ) + 2) := by positivity
    have hinv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    dsimp only [r]
    constructor <;> linarith
  have hr_tendsto : Tendsto r atTop (𝓝 1) := by
    have hadd : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hadd
    simpa only [r, sub_zero] using tendsto_const_nhds.sub hinv
  let F : ℕ → ℝ → ℝ := fun k θ ↦ U ((r k : ℂ) * exp ((θ : ℂ) * I))
  let f : ℝ → ℝ := fun θ ↦ cayleyLogPotential lam (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ))
  have hF_circle_mem : ∀ k : ℕ, ∀ θ : ℝ, (r k : ℂ) * exp ((θ : ℂ) * I) ∈ Metric.ball (0 : ℂ) 1 :=
    fun k θ ↦ by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hr_mem k).1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hr_mem k).2
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦ by
    refine hU_harm.continuousOn.comp_continuous ?_ (hF_circle_mem k)
    exact continuous_const.mul ((continuous_ofReal.mul continuous_const).cexp)
  have hF_int_bound : ∀ k : ℕ, ∫ θ in E_θ, F k θ ≤ 2 * π * U 0 := fun k ↦ by
    have hcb : Metric.closedBall (0 : ℂ) |r k| ⊆ Metric.ball (0 : ℂ) 1 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos (hr_mem k).1] at hw
      rw [Metric.mem_ball, dist_zero_right]
      exact hw.trans_lt (hr_mem k).2
    have hmvp := InnerProductSpace.HarmonicOnNhd.circleAverage_eq (hU_harm.mono hcb)
    rw [circleAverage_eq_inv_two_pi_mul_integral_Ioo] at hmvp
    have hIoo_eq : ∫ θ in Set.Ioo (-π) π, F k θ = 2 * π * U 0 := by
      have heq : (fun θ : ℝ ↦ U (circleMap 0 (r k) θ)) = F k := by
        ext θ
        simp [F, circleMap]
      rw [← heq, ← hmvp, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    have hF_Ioo : IntegrableOn (F k) (Set.Ioo (-π) π) volume :=
      ((hF_cont k).continuousOn (s := Set.Icc (-π) π)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    calc ∫ θ in E_θ, F k θ ≤ ∫ θ in Set.Ioo (-π) π, F k θ :=
        setIntegral_mono_set hF_Ioo
          (.of_forall fun θ ↦ (hU_bounds _ (hF_circle_mem k θ)).1.le)
          (.of_forall fun _ h ↦ hE_θ_sub h)
      _ = 2 * π * U 0 := hIoo_eq
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) (volume.restrict E_θ) := fun k ↦
    (hF_cont k).aestronglyMeasurable
  have hF_bound : ∀ k : ℕ, ∀ᵐ θ ∂(volume.restrict E_θ), ‖F k θ‖ ≤ (1 : ℝ) := fun k ↦ by
    filter_upwards with θ
    have hb := hU_bounds _ (hF_circle_mem k θ)
    rw [Real.norm_of_nonneg hb.1.le]
    exact hb.2.le
  have h_lim : ∀ᵐ θ ∂(volume.restrict E_θ), Tendsto (fun k ↦ F k θ) atTop (𝓝 (f θ)) := by
    filter_upwards [ae_restrict_mem hE_θ_meas] with θ hθ
    have hθ_pi : -π < θ ∧ θ < π := ⟨by linarith [hθ.1.1, Real.pi_pos],
      by linarith [hθ.1.2, Real.pi_pos]⟩
    let z : ℂ := exp ((θ : ℂ) * I)
    have hz_tend : Tendsto (fun k : ℕ ↦ (r k : ℂ) * z) atTop (𝓝 z) := by
      simpa only [Function.comp_apply, ofReal_one, one_mul] using
        (continuous_ofReal.tendsto 1 |>.comp hr_tendsto).mul_const z
    have h1z : 1 + z ≠ 0 := (rightHalfPlaneCayley_exp_mul_I 0 1 hθ_pi.1 hθ_pi.2).1
    have hcay_cont : ContinuousAt lowerHalfCayley z := by
      rw [lowerHalfCayley_def, rightHalfPlaneCayley_def]
      exact continuousAt_const.mul (continuousAt_const.add
        ((continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).div
          (continuousAt_const.add continuousAt_id) h1z))
    have hcay_tend : Tendsto (fun k : ℕ ↦ lowerHalfCayley ((r k : ℂ) * z)) atTop
        (𝓝 ((-Real.tan (θ / 2) : ℝ) : ℂ)) := by
      rw [← lowerHalfCayley_exp_mul_I hθ_pi.1 hθ_pi.2]
      exact hcay_cont.tendsto.comp hz_tend
    have hx_sub := hE₀_sub hθ.2
    have hΦ_tend : Tendsto (fun k : ℕ ↦ Φ (lowerHalfCayley ((r k : ℂ) * z))) atTop
        (𝓝 (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ))) :=
      (hΦ_cont _ ⟨Set.Ioo_subset_Icc_self hx_sub.1.1, hx_sub.1.2⟩).tendsto.comp hcay_tend
    have hpot := half_lt_cayleyLogPotential hlam_pos hx_sub.2
    have hden_lim : Φ ((-Real.tan (θ / 2) : ℝ) : ℂ) + (lam : ℂ) * I ≠ 0 :=
      cayleyTransform_den_ne_zero hlam_pos (Or.inr hx_sub.2)
    have hξ_cont : ContinuousAt (cayleyTransform lam) (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ)) := by
      change ContinuousAt (fun ζ ↦ I * (ζ - (lam : ℂ) * I) / (ζ + (lam : ℂ) * I)) _
      exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_id.add continuousAt_const) hden_lim
    have hlog_cont : ContinuousAt (fun ζ ↦ cayleyLogPotential lam ζ)
        (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ)) :=
      continuousAt_const.add
        ((continuous_im.continuousAt.comp ((continuousAt_clog hpot.2).comp hξ_cont)).div_const π)
    exact hlog_cont.tendsto.comp hΦ_tend
  have hbound_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict E_θ) :=
    integrableOn_const hE_θ_lt_top.ne
  have hint_tend :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas hbound_int hF_bound h_lim
  have hf_int_le : ∫ θ in E_θ, f θ ≤ 2 * π * U 0 :=
    le_of_tendsto hint_tend (.of_forall hF_int_bound)
  have hf_meas : AEStronglyMeasurable f (volume.restrict E_θ) :=
    aestronglyMeasurable_of_tendsto_ae atTop hF_meas h_lim
  have hf_int : IntegrableOn f E_θ volume := by
    refine hbound_int.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem hE_θ_meas] with θ hθ
    have hx_sub := hE₀_sub hθ.2
    have hre_nonneg : 0 ≤ (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ)).re :=
      re_nonneg_of_continuousAt hΦ_re
        (hΦ_cont _ ⟨Set.Ioo_subset_Icc_self hx_sub.1.1, hx_sub.1.2⟩)
    have hden_lim : Φ ((-Real.tan (θ / 2) : ℝ) : ℂ) + (lam : ℂ) * I ≠ 0 :=
      cayleyTransform_den_ne_zero hlam_pos (Or.inr hx_sub.2)
    have hξ_re : 0 ≤ (cayleyTransform lam (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ))).re := by
      rw [(cayleyTransform_re_im lam hden_lim).1]
      positivity
    have harg_abs : |(cayleyTransform lam (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ))).arg| ≤ π / 2 :=
      abs_arg_le_pi_div_two_iff.mpr hξ_re
    rw [abs_le] at harg_abs
    have hdiv1 : -(1 / 2 : ℝ) ≤
        (cayleyTransform lam (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ))).arg / π := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith [harg_abs.1]
    have hdiv2 : (cayleyTransform lam (Φ ((-Real.tan (θ / 2) : ℝ) : ℂ))).arg / π ≤ 1 / 2 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [harg_abs.2]
    have hf0 : 0 ≤ f θ := by simp only [f, cayleyLogPotential, log_im]; linarith
    have hf1 : f θ ≤ 1 := by simp only [f, cayleyLogPotential, log_im]; linarith
    rw [Real.norm_of_nonneg hf0]
    exact hf1
  have hhalf_le : (1 / 2 : ℝ) * volume.real E_θ ≤ ∫ θ in E_θ, f θ := by
    have hconst : ∫ _ in E_θ, (1 / 2 : ℝ) = (1 / 2 : ℝ) * volume.real E_θ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const hE_θ_lt_top.ne) hf_int hE_θ_meas ?_
    intro θ hθ
    exact (half_lt_cayleyLogPotential hlam_pos (hE₀_sub hθ.2).2).1.le
  have hU0_eq : U 0 = cayleyLogPotential lam (Φ (-I)) := by simp [U]
  rw [hU0_eq] at hf_int_le
  change volume.real E_θ ≤ 4 * π * cayleyLogPotential lam (Φ (-I))
  linarith

private lemma volume_real_Ioo_le_tan {E₀ E_θ : Set ℝ}
    (hE₀_meas : MeasurableSet E₀) (hE_θ_meas : MeasurableSet E_θ)
    (hE₀_Ioo : E₀ ⊆ Set.Ioo (-1 : ℝ) 1)
    (hE_θ_def : E_θ = {θ ∈ Set.Ioo (-π / 2) (π / 2) | -Real.tan (θ / 2) ∈ E₀}) :
    volume.real E₀ ≤ volume.real E_θ := by
  subst hE_θ_def
  let E_θ : Set ℝ := {θ ∈ Set.Ioo (-π / 2) (π / 2) | -Real.tan (θ / 2) ∈ E₀}
  have hE_θ_sub : E_θ ⊆ Set.Ioo (-π) π := fun θ hθ ↦
    ⟨by linarith [hθ.1.1, Real.pi_pos], by linarith [hθ.1.2, Real.pi_pos]⟩
  have hcov := Real.integral_Ioo_neg_pi_pi_comp_tan one_pos (E₀.indicator fun _ ↦ (1 : ℝ))
  have hlhs_cov : ∫ θ in Set.Ioo (-π) π,
      (E₀.indicator fun _ ↦ (1 : ℝ)) (-1 * Real.tan (θ / 2)) = volume.real E_θ := by
    have h_eqon : Set.EqOn (fun θ ↦ (E₀.indicator fun _ ↦ (1 : ℝ)) (-1 * Real.tan (θ / 2)))
        (E_θ.indicator fun _ ↦ (1 : ℝ)) (Set.Ioo (-π) π) := by
      intro θ hθ
      have hiff : -Real.tan (θ / 2) ∈ E₀ ↔ θ ∈ E_θ := by
        constructor
        · intro hmem
          refine ⟨?_, hmem⟩
          have hIoo := hE₀_Ioo hmem
          have htan1 : -1 < Real.tan (θ / 2) := by linarith [hIoo.2]
          have htan2 : Real.tan (θ / 2) < 1 := by linarith [hIoo.1]
          have harctan : Real.arctan (Real.tan (θ / 2)) = θ / 2 :=
            Real.arctan_tan (by linarith [hθ.1]) (by linarith [hθ.2])
          have h1 : Real.arctan (-1) < θ / 2 := harctan ▸ Real.arctan_strictMono htan1
          have h2 : θ / 2 < Real.arctan 1 := harctan ▸ Real.arctan_strictMono htan2
          rw [Real.arctan_neg] at h1
          rw [Real.arctan_one] at h1 h2
          exact ⟨by linarith, by linarith⟩
        · exact fun hmem ↦ hmem.2
      simp only [neg_mul, one_mul]
      by_cases hmem : θ ∈ E_θ
      · have hmem' : -Real.tan (θ / 2) ∈ E₀ := hiff.mpr hmem
        simp [hmem, hmem']
      · have hmem' : -Real.tan (θ / 2) ∉ E₀ := mt hiff.mp hmem
        simp [hmem, hmem']
    rw [setIntegral_congr_fun measurableSet_Ioo h_eqon, setIntegral_indicator hE_θ_meas,
      Set.inter_eq_self_of_subset_right hE_θ_sub, setIntegral_const, smul_eq_mul, mul_one]
  have hrhs_cov : (2 * π)⁻¹ * volume.real E₀ ≤
      ∫ t : ℝ, Real.poissonKernelRight 1 t • (E₀.indicator fun _ ↦ (1 : ℝ)) t := by
    have heq_ind : (fun t : ℝ ↦ Real.poissonKernelRight 1 t • (E₀.indicator fun _ ↦ (1 : ℝ)) t) =
        E₀.indicator (Real.poissonKernelRight 1) := by
      ext t
      by_cases ht : t ∈ E₀ <;> simp [ht]
    rw [heq_ind, integral_indicator hE₀_meas]
    have hE₀_lt_top : volume E₀ < ⊤ := (measure_mono hE₀_Ioo).trans_lt (by simp)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 * π)⁻¹) E₀ volume :=
      integrableOn_const hE₀_lt_top.ne
    have hkern_int : IntegrableOn (Real.poissonKernelRight 1) E₀ volume :=
      (Real.integrable_poissonKernelRight one_pos).integrableOn
    have hconst_eq : (2 * π)⁻¹ * volume.real E₀ = ∫ _ in E₀, (2 * π)⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    rw [hconst_eq]
    refine setIntegral_mono_on hconst_int hkern_int hE₀_meas fun t ht ↦ ?_
    rw [Real.poissonKernelRight_apply, one_div]
    have ht_sq : t ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one t).mpr (abs_lt.mpr (hE₀_Ioo ht))
    have hden_le : π * (1 ^ 2 + t ^ 2) ≤ 2 * π := by nlinarith [Real.pi_pos]
    have hden_pos : 0 < π * (1 ^ 2 + t ^ 2) := by positivity
    simpa only [one_div] using inv_anti₀ hden_pos hden_le
  rw [hlhs_cov, smul_eq_mul] at hcov
  exact le_of_mul_le_mul_left (hrhs_cov.trans_eq hcov.symm) (inv_pos.mpr Real.two_pi_pos)

/-- **Harmonic weak-$(1,1)$ inequality on `[-1, 1]`.**
Let `Φ : ℂ → ℂ` be analytic on the open lower half-plane `{w : ℂ | w.im < 0}` with strictly
positive real part there, and continuous at every point of `Set.Icc (-1 : ℝ) 1 \ S` for a
measurable set `S : Set ℝ`. If `0 ≤ η < lam` and `‖Φ (-I)‖ ≤ η`, then
`volume.real {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖}` is at most
`8 * lam * η / (lam ^ 2 - η ^ 2)`. -/
theorem volume_real_Icc_norm_gt_le {Φ : ℂ → ℂ} {S : Set ℝ} {η lam : ℝ}
    (hΦ_an : AnalyticOnNhd ℂ Φ {w : ℂ | w.im < 0})
    (hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re)
    (hS : MeasurableSet S)
    (hΦ_cont : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ S, ContinuousAt Φ (x : ℂ))
    (hη_nonneg : 0 ≤ η) (hη_lt : η < lam) (hΦ_at : ‖Φ (-I)‖ ≤ η) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} ≤
      8 * lam * η / (lam ^ 2 - η ^ 2) := by
  have hre_at : 0 < (Φ (-I)).re := hΦ_re (-I) (by simp)
  have hlam_pos : 0 < lam := hη_nonneg.trans_lt hη_lt
  let E₀ : Set ℝ := {x ∈ Set.Ioo (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖}
  have hE₀_eq : E₀ = (Set.Ioo (-1 : ℝ) 1 \ S) ∩ interior {y : ℝ | lam < ‖Φ (y : ℂ)‖} := by
    ext x
    constructor
    · rintro ⟨hx, hnorm⟩
      refine ⟨hx, mem_interior_iff_mem_nhds.mpr ?_⟩
      have hx_cont : ContinuousAt (fun y : ℝ ↦ ‖Φ (y : ℂ)‖) x :=
        (hΦ_cont x ⟨Set.Ioo_subset_Icc_self hx.1, hx.2⟩).norm.comp
          continuous_ofReal.continuousAt
      exact hx_cont.preimage_mem_nhds (Ioi_mem_nhds hnorm)
    · rintro ⟨hx, hx_int⟩
      exact ⟨hx, interior_subset hx_int⟩
  have hE₀_meas : MeasurableSet E₀ := by
    rw [hE₀_eq]
    exact (measurableSet_Ioo.diff hS).inter isOpen_interior.measurableSet
  let E_θ : Set ℝ := {θ ∈ Set.Ioo (-π / 2) (π / 2) | -Real.tan (θ / 2) ∈ E₀}
  have htan_meas : Measurable Real.tan := by
    have heq : Real.tan = fun x ↦ Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [heq]
    exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hE_θ_meas : MeasurableSet E_θ :=
    measurableSet_Ioo.inter ((htan_meas.comp (measurable_id.div_const 2)).neg hE₀_meas)
  have hE_θ_vol_le := volume_real_Ioo_tan_le hΦ_an hΦ_re hΦ_cont hlam_pos hE_θ_meas rfl
    (fun _ hx ↦ hx)
  have hE₀_vol_le := volume_real_Ioo_le_tan hE₀_meas hE_θ_meas (fun _ hx ↦ hx.1.1) rfl
  have hE_sub : {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} ⊆ E₀ ∪ ({-1, 1} : Set ℝ) := by
    intro x ⟨⟨hx_icc, hx_notS⟩, hnorm⟩
    rcases eq_or_lt_of_le hx_icc.1 with rfl | hx1
    · exact Or.inr (Set.mem_insert (-1 : ℝ) _)
    · rcases eq_or_lt_of_le hx_icc.2 with rfl | hx2
      · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton 1))
      · exact Or.inl ⟨⟨⟨hx1, hx2⟩, hx_notS⟩, hnorm⟩
  have hE_vol_le : volume.real {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} ≤
      volume.real E₀ := by
    have h2 : volume ({-1, 1} : Set ℝ) = 0 := (by simp : ({-1, 1} : Set ℝ).Finite).measure_zero _
    have hfin : volume (E₀ ∪ ({-1, 1} : Set ℝ)) ≠ ⊤ := by
      have h1 : volume E₀ < ⊤ := (measure_mono (fun x (hx : x ∈ E₀) ↦ hx.1.1)).trans_lt (by simp)
      exact (measure_union_lt_top h1 (h2.symm ▸ ENNReal.zero_ne_top.lt_top)).ne
    have hm1 := measureReal_mono hE_sub hfin
    have hm2 := measureReal_union_le (μ := volume) E₀ ({-1, 1} : Set ℝ)
    have hm3 : volume.real ({-1, 1} : Set ℝ) = 0 := by simp [measureReal_def, h2]
    linarith
  have hfinal := four_pi_mul_cayleyLogPotential_le hlam_pos hη_lt hre_at hΦ_at
  linarith [hE_vol_le, hE₀_vol_le, hE_θ_vol_le, hfinal]

/-- Streamlined variant of `Complex.volume_real_Icc_norm_gt_le` without the redundant `0 ≤ η`
assumption (which follows automatically from `‖Φ (-I)‖ ≤ η`). -/
theorem volume_real_Icc_norm_gt_le_of_norm_le {Φ : ℂ → ℂ} {S : Set ℝ} {η lam : ℝ}
    (hΦ_an : AnalyticOnNhd ℂ Φ {w : ℂ | w.im < 0})
    (hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re)
    (hS : MeasurableSet S)
    (hΦ_cont : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ S, ContinuousAt Φ (x : ℂ))
    (hη_lt : η < lam) (hΦ_at : ‖Φ (-I)‖ ≤ η) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} ≤
      8 * lam * η / (lam ^ 2 - η ^ 2) :=
  volume_real_Icc_norm_gt_le hΦ_an hΦ_re hS hΦ_cont ((norm_nonneg _).trans hΦ_at) hη_lt hΦ_at

end HarmonicWeakType

end Complex

/-! ### Part 2: Govorov–Lapenko Inequality and Logarithmic-Derivative Weak-(1,1) Bound -/

namespace Polynomial

section GovorovLapenko

private lemma im_multiset_sum (s : Multiset ℂ) : s.sum.im = (s.map Complex.im).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp [ih]

private lemma multiset_sum_pos {s : Multiset ℝ} (hne : s ≠ 0) (h : ∀ x ∈ s, 0 < x) :
    0 < s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact absurd rfl hne
  | cons a s ih =>
    rw [Multiset.sum_cons]
    have ha : 0 < a := h a (Multiset.mem_cons_self a s)
    by_cases hs : s = 0
    · simp [hs, ha]
    · exact add_pos ha (ih hs fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))

private lemma norm_multiset_sum_le (s : Multiset ℂ) :
    ‖s.sum‖ ≤ (s.map norm).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma im_inv_sub_pos {w z : ℂ} (hw : w.im < 0) (hz : 0 ≤ z.im) :
    0 < (1 / (w - z)).im := by
  rw [one_div, Complex.inv_im]
  have him_neg : (w - z).im < 0 := by rw [Complex.sub_im]; linarith
  have hne : w - z ≠ 0 := fun h ↦ by
    have h0 := congrArg Complex.im h
    rw [Complex.zero_im] at h0
    linarith
  exact div_pos (neg_pos.mpr him_neg) (Complex.normSq_pos.mpr hne)

private lemma analyticAt_eval (p : ℂ[X]) (w : ℂ) : AnalyticAt ℂ p.eval w := by
  have heq : p.eval = fun z ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * z ^ i := by
    ext z
    simpa [Nat.succ_eq_add_one] using p.eval_eq_sum_range' (Nat.lt_succ_self _) z
  rw [heq]
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ ?_
  exact analyticAt_const.mul (analyticAt_id.pow i)

private lemma sum_map_star_inv_sub (L : Multiset ℂ) (x : ℝ) :
    ((L.map star).map fun z ↦ 1 / ((x : ℂ) - z)).sum =
      star (L.map fun z ↦ 1 / ((x : ℂ) - z)).sum := by
  rw [Multiset.map_map]
  induction L using Multiset.induction_on with
  | empty => simp
  | cons w m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, star_add]
    rw [ih]
    simp

private lemma analyticAt_multiset_sum_inv_sub (M : Multiset ℂ) {w : ℂ}
    (hw : ∀ z ∈ M, w - z ≠ 0) :
    AnalyticAt ℂ (fun u ↦ (M.map fun z ↦ 1 / (u - z)).sum) w := by
  induction M using Multiset.induction_on with
  | empty => simpa using analyticAt_const
  | cons a m ih =>
    have ha : AnalyticAt ℂ (fun u ↦ 1 / (u - a)) w :=
      analyticAt_const.div (analyticAt_id.sub analyticAt_const)
        (hw a (Multiset.mem_cons_self a m))
    have hm := ih fun z hz ↦ hw z (Multiset.mem_cons_of_mem hz)
    simpa only [Multiset.map_cons, Multiset.sum_cons] using ha.fun_add hm

private lemma continuousAt_multiset_sum_inv_sub (M : Multiset ℂ) {w : ℂ}
    (hw : ∀ z ∈ M, w - z ≠ 0) :
    ContinuousAt (fun u ↦ (M.map fun z ↦ 1 / (u - z)).sum) w := by
  induction M using Multiset.induction_on with
  | empty => simpa using continuousAt_const
  | cons a m ih =>
    have ha : ContinuousAt (fun u ↦ 1 / (u - a)) w :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (hw a (Multiset.mem_cons_self a m))
    have hm := ih fun z hz ↦ hw z (Multiset.mem_cons_of_mem hz)
    simpa only [Multiset.map_cons, Multiset.sum_cons] using ha.fun_add hm

private lemma volume_real_multiset_upperHalfPlane_gt_le (M : Multiset ℂ)
    (hM : ∀ z ∈ M, 0 ≤ z.im) {t : ℝ} (ht_pos : 0 < t) (ht : 4 * (M.card : ℝ) ≤ t) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
      (∀ z ∈ M, (x : ℂ) ≠ z) ∧ t / 2 < ‖(M.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖} ≤
      (64 / 3) * (M.card : ℝ) / t := by
  rcases eq_or_ne M 0 with rfl | hM_ne
  · have hemp : {x ∈ Set.Icc (-1 : ℝ) 1 |
        (∀ z ∈ (0 : Multiset ℂ), (x : ℂ) ≠ z) ∧
          t / 2 < ‖((0 : Multiset ℂ).map fun z ↦ 1 / ((x : ℂ) - z)).sum‖} = ∅ := by
      ext x
      simp only [Multiset.notMem_zero, IsEmpty.forall_iff, Multiset.map_zero,
        Multiset.sum_zero, norm_zero, Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_lt]
      intro _ _
      exact (div_pos ht_pos two_pos).le
    rw [hemp]
    simp
  have hcard_pos : 0 < M.card := Multiset.card_pos.mpr hM_ne
  let F : ℂ → ℂ := fun w ↦ (M.map fun z ↦ 1 / (w - z)).sum
  let Φ : ℂ → ℂ := fun w ↦ -Complex.I * F w
  have hΦ_an : AnalyticOnNhd ℂ Φ {w : ℂ | w.im < 0} := fun w hw ↦ by
    refine analyticAt_const.mul (analyticAt_multiset_sum_inv_sub M fun z hz h0 ↦ ?_)
    have him0 := congrArg Complex.im h0
    rw [Complex.sub_im, Complex.zero_im] at him0
    linarith [hM z hz, show w.im < 0 from hw]
  have hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re := by
    intro w hw
    have hre_eq : (Φ w).re = (F w).im := by
      simp [Φ, Complex.mul_re]
    rw [hre_eq]
    dsimp only [F]
    rw [im_multiset_sum, Multiset.map_map]
    refine multiset_sum_pos ?_ fun y hy ↦ ?_
    · intro h0
      have hc : M.card = 0 := by
        simpa only [Multiset.card_map, Multiset.card_zero] using congrArg Multiset.card h0
      exact hM_ne (Multiset.card_eq_zero.mp hc)
    · obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hy
      exact im_inv_sub_pos hw (hM z hz)
  let S : Set ℝ := {x : ℝ | ∃ z ∈ M, (x : ℂ) = z}
  have hS_fin : S.Finite := by
    classical
    have hsub : S ⊆ ((↑) : ℝ → ℂ) ⁻¹' (M.toFinset : Set ℂ) := by
      rintro x ⟨z, hz, rfl⟩
      exact Multiset.mem_toFinset.mpr hz
    exact (M.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn).subset hsub
  have hS_meas : MeasurableSet S := hS_fin.measurableSet
  have hΦ_cont : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ S, ContinuousAt Φ (x : ℂ) := fun x hx ↦ by
    have hnot : ∀ z ∈ M, (x : ℂ) ≠ z := fun z hz heq ↦ hx.2 ⟨z, hz, heq⟩
    exact continuousAt_const.mul
      (continuousAt_multiset_sum_inv_sub M fun z hz ↦ sub_ne_zero.mpr (hnot z hz))
  have hη_nonneg : (0 : ℝ) ≤ (M.card : ℝ) := Nat.cast_nonneg _
  have hη_lt : (M.card : ℝ) < t / 2 := by
    have hcard_r : (0 : ℝ) < (M.card : ℝ) := Nat.cast_pos.mpr hcard_pos
    linarith
  have hΦ_at : ‖Φ (-Complex.I)‖ ≤ (M.card : ℝ) := by
    have hnorm_eq : ‖Φ (-Complex.I)‖ = ‖F (-Complex.I)‖ := by
      simp [Φ, norm_neg, Complex.norm_I]
    rw [hnorm_eq]
    refine (norm_multiset_sum_le _).trans ?_
    rw [Multiset.map_map]
    have hle_sum : (M.map (norm ∘ fun z ↦ 1 / (-Complex.I - z))).sum ≤
        (M.map (norm ∘ fun z ↦ 1 / (-Complex.I - z))).card • (1 : ℝ) := by
      refine Multiset.sum_le_card_nsmul _ 1 fun r hr ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
      have him : 0 ≤ z.im := hM z hz
      have hsq : 1 ≤ ‖-Complex.I - z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, neg_zero, zero_sub,
          Complex.sub_im, Complex.neg_im, Complex.I_im]
        nlinarith
      have hnorm1 : 1 ≤ ‖-Complex.I - z‖ := by nlinarith [norm_nonneg (-Complex.I - z)]
      rw [Function.comp_apply, norm_div, norm_one]
      exact div_le_one_of_le₀ hnorm1 (norm_nonneg _)
    simpa only [Multiset.card_map, nsmul_eq_mul, mul_one] using hle_sum
  have hweak := Complex.volume_real_Icc_norm_gt_le hΦ_an hΦ_re hS_meas hΦ_cont hη_nonneg hη_lt
    hΦ_at
  have hset_eq : {x ∈ Set.Icc (-1 : ℝ) 1 \ S | t / 2 < ‖Φ (x : ℂ)‖} =
      {x ∈ Set.Icc (-1 : ℝ) 1 |
        (∀ z ∈ M, (x : ℂ) ≠ z) ∧ t / 2 < ‖(M.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖} := by
    ext x
    have hnorm_x : ‖Φ (x : ℂ)‖ = ‖(M.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖ := by
      simp [Φ, F, norm_neg, Complex.norm_I]
    simp only [Set.mem_sdiff, S, Set.mem_ofPred_eq, not_exists, not_and, hnorm_x, and_assoc]
  rw [hset_eq] at hweak
  have hbound_le : 8 * (t / 2) * (M.card : ℝ) / ((t / 2) ^ 2 - (M.card : ℝ) ^ 2) ≤
      (64 / 3) * (M.card : ℝ) / t := by
    have hden1 : (3 / 16 : ℝ) * t ^ 2 ≤ (t / 2) ^ 2 - (M.card : ℝ) ^ 2 := by
      have hsq : (M.card : ℝ) ^ 2 ≤ (t / 4) ^ 2 := by
        nlinarith [show (0 : ℝ) ≤ (M.card : ℝ) from hη_nonneg]
      linarith
    have hden_pos : 0 < (3 / 16 : ℝ) * t ^ 2 := by positivity
    calc 8 * (t / 2) * (M.card : ℝ) / ((t / 2) ^ 2 - (M.card : ℝ) ^ 2)
        ≤ 8 * (t / 2) * (M.card : ℝ) / ((3 / 16 : ℝ) * t ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden1
      _ = (64 / 3) * (M.card : ℝ) / t := by
          field_simp [ht_pos.ne']
          ring
  exact hweak.trans hbound_le

private lemma norm_eval_div_derivative_neg_I_le {p : ℂ[X]} (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im)
    (hp'I : p.derivative.eval (-Complex.I) ≠ 0) :
    ‖Complex.I * p.eval (-Complex.I) / p.derivative.eval (-Complex.I)‖ ≤
      2 / (p.natDegree : ℝ) := by
  have hp_ne : p ≠ 0 := fun h0 ↦ by simp [h0] at hp
  have hpI : p.eval (-Complex.I) ≠ 0 := fun h0 ↦ by
    have hm := (mem_roots hp_ne).mpr h0
    have him := (hz (-Complex.I) hm).2
    simp only [Complex.neg_im, Complex.I_im] at him
    linarith
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = p.natDegree := hsplits.natDegree_eq_card_roots.symm
  let ψ : ℂ := p.derivative.eval (-Complex.I) / p.eval (-Complex.I)
  have hψ_eq : ψ = (p.roots.map fun z ↦ 1 / (-Complex.I - z)).sum :=
    hsplits.eval_derivative_div_eval_of_ne_zero hpI
  have hψ_im_ge : (p.natDegree : ℝ) / 2 ≤ ψ.im := by
    rw [hψ_eq, im_multiset_sum, Multiset.map_map]
    have hterm : ∀ z ∈ p.roots, (1 / 2 : ℝ) ≤ (1 / (-Complex.I - z)).im := fun z hz_mem ↦ by
      have hz_b := hz z hz_mem
      have hne : -Complex.I - z ≠ 0 := fun h0 ↦ by
        have him0 := congrArg Complex.im h0
        simp only [Complex.sub_im, Complex.neg_im, Complex.I_im, Complex.zero_im] at him0
        linarith [hz_b.2]
      rw [one_div (-Complex.I - z), Complex.inv_im, Complex.normSq_eq_norm_sq]
      have him_eq : (-Complex.I - z).im = -(1 + z.im) := by
        simp only [Complex.sub_im, Complex.neg_im, Complex.I_im]
        ring
      have hnorm_le : ‖-Complex.I - z‖ ^ 2 ≤ 2 * (1 + z.im) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hnorm_z : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
          have hnsq : Complex.normSq z = z.re ^ 2 + z.im ^ 2 := by
            rw [Complex.normSq_apply]
            ring
          rw [← hnsq, Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg z, hz_b.1]
        simp only [Complex.sub_re, Complex.neg_re, Complex.I_re, neg_zero, zero_sub,
          Complex.sub_im, Complex.neg_im, Complex.I_im]
        nlinarith
      have h1im_pos : 0 < 1 + z.im := by linarith [hz_b.2]
      have hden_pos : 0 < ‖-Complex.I - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      rw [him_eq, neg_neg, le_div_iff₀ hden_pos]
      linarith
    have hhalf_sum : p.roots.card • (1 / 2 : ℝ) ≤
        (p.roots.map (Complex.im ∘ fun z ↦ 1 / (-Complex.I - z))).sum := by
      have hcard_map : (p.roots.map (Complex.im ∘ fun z ↦ 1 / (-Complex.I - z))).card =
          p.roots.card := Multiset.card_map _ _
      rw [← hcard_map]
      refine Multiset.card_nsmul_le_sum fun y hy ↦ ?_
      obtain ⟨z, hz_mem, rfl⟩ := Multiset.mem_map.mp hy
      exact hterm z hz_mem
    rw [hcard, nsmul_eq_mul] at hhalf_sum
    linarith
  have hψ_norm : (p.natDegree : ℝ) / 2 ≤ ‖ψ‖ := hψ_im_ge.trans (Complex.im_le_norm ψ)
  have hΦ_norm : ‖Complex.I * p.eval (-Complex.I) / p.derivative.eval (-Complex.I)‖ = 1 / ‖ψ‖ := by
    have hΦ_eq : Complex.I * p.eval (-Complex.I) / p.derivative.eval (-Complex.I) =
        Complex.I / ψ := by
      dsimp only [ψ]
      field_simp [hpI, hp'I]
    rw [hΦ_eq, norm_div, Complex.norm_I]
  have hn_pos : (0 : ℝ) < (p.natDegree : ℝ) := Nat.cast_pos.mpr hp
  rw [hΦ_norm]
  calc 1 / ‖ψ‖ ≤ 1 / ((p.natDegree : ℝ) / 2) :=
      one_div_le_one_div_of_le (by positivity) hψ_norm
    _ = 2 / (p.natDegree : ℝ) := by ring

/-- **Govorov–Lapenko weak-type inequality for `0 < δ < 1 / 2`.**
If `p : ℂ[X]` has degree `1 ≤ p.natDegree` and all roots of `p` lie in the closed upper unit
half-disk `{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}`, then
`volume.real {x ∈ Icc (-1 : ℝ) 1 | ‖p.derivative.eval (x : ℂ)‖ ≤ δ * p.natDegree * ‖p.eval x‖}`
is at most `16 * δ / (1 - 4 * δ ^ 2)`. -/
theorem volume_real_govorovLapenko_le_of_lt_half {p : ℂ[X]} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 2) (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} ≤
      16 * δ / (1 - 4 * δ ^ 2) := by
  have hp_ne : p ≠ 0 := by
    intro h0
    simp [h0] at hp
  have hp'_ne : p.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  let n : ℕ := p.natDegree
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hp
  let Φ : ℂ → ℂ := fun w ↦ Complex.I * p.eval w / p.derivative.eval w
  have hsplits : p.Splits := IsAlgClosed.splits p
  have hcard : p.roots.card = n := hsplits.natDegree_eq_card_roots.symm
  have hΦ_re_and_ne : ∀ w : ℂ, w.im < 0 → p.derivative.eval w ≠ 0 ∧ 0 < (Φ w).re := by
    intro w hw
    have hpw : p.eval w ≠ 0 := fun h0 ↦ by
      have hw_mem : w ∈ p.roots := (mem_roots hp_ne).mpr h0
      linarith [(hz w hw_mem).2]
    let ψ : ℂ := p.derivative.eval w / p.eval w
    have hψ_eq : ψ = (p.roots.map fun z ↦ 1 / (w - z)).sum :=
      hsplits.eval_derivative_div_eval_of_ne_zero hpw
    have hψ_im : 0 < ψ.im := by
      rw [hψ_eq, im_multiset_sum, Multiset.map_map]
      refine multiset_sum_pos ?_ fun y hy ↦ ?_
      · intro h0
        have hc := congrArg Multiset.card h0
        simp only [Multiset.card_map, Multiset.card_zero] at hc
        omega
      · obtain ⟨z, hz_mem, rfl⟩ := Multiset.mem_map.mp hy
        exact im_inv_sub_pos hw (hz z hz_mem).2
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
      rw [h0, Complex.zero_im] at hψ_im
      exact lt_irrefl 0 hψ_im
    have hp'w : p.derivative.eval w ≠ 0 := fun h0 ↦ by
      apply hψ_ne
      simp [ψ, h0]
    have hΦ_eq : Φ w = Complex.I / ψ := by
      dsimp only [Φ, ψ]
      field_simp [hpw, hp'w]
    have hre : 0 < (Φ w).re := by
      rw [hΦ_eq, Complex.div_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_div, zero_add]
      exact div_pos hψ_im (Complex.normSq_pos.mpr hψ_ne)
    exact ⟨hp'w, hre⟩
  have hΦ_an : AnalyticOnNhd ℂ Φ {w : ℂ | w.im < 0} := fun w hw ↦
    (analyticAt_const.mul (analyticAt_eval p w)).div (analyticAt_eval p.derivative w)
      (hΦ_re_and_ne w hw).1
  have hΦ_re : ∀ w : ℂ, w.im < 0 → 0 < (Φ w).re := fun w hw ↦ (hΦ_re_and_ne w hw).2
  let S : Set ℝ := {x : ℝ | p.eval (x : ℂ) = 0 ∨ p.derivative.eval (x : ℂ) = 0}
  have hS_fin : S.Finite := by
    classical
    have hsub :
        S ⊆ ((↑) : ℝ → ℂ) ⁻¹' ((p.roots.toFinset ∪ p.derivative.roots.toFinset : Finset ℂ) :
          Set ℂ) := by
      intro x hx
      simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset]
      rcases hx with hx | hx
      · exact Or.inl ((mem_roots hp_ne).mpr hx)
      · exact Or.inr ((mem_roots hp'_ne).mpr hx)
    exact ((p.roots.toFinset ∪ p.derivative.roots.toFinset).finite_toSet.preimage
      Complex.ofReal_injective.injOn).subset hsub
  have hS_meas : MeasurableSet S := hS_fin.measurableSet
  have hS_vol : volume.real S = 0 := by simp [measureReal_def, hS_fin.measure_zero volume]
  have hΦ_cont : ∀ x ∈ Set.Icc (-1 : ℝ) 1 \ S, ContinuousAt Φ (x : ℂ) := by
    intro x hx
    have hp'x : p.derivative.eval (x : ℂ) ≠ 0 := fun h0 ↦ hx.2 (Or.inr h0)
    exact (continuousAt_const.mul p.continuous.continuousAt).div
      p.derivative.continuous.continuousAt hp'x
  have hΦ_at : ‖Φ (-Complex.I)‖ ≤ 2 / (n : ℝ) :=
    norm_eval_div_derivative_neg_I_le hp hz (hΦ_re_and_ne (-Complex.I) (by simp)).1
  let A : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 |
    ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (n : ℝ) * ‖p.eval (x : ℂ)‖}
  have hA_bound : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 - δ →
      volume.real A ≤ 16 * (δ + ε) / (1 - 4 * (δ + ε) ^ 2) := by
    intro ε hε_pos hε_lt
    let lam : ℝ := 1 / ((δ + ε) * (n : ℝ))
    have hη_lt : (2 / (n : ℝ)) < lam := by
      dsimp only [lam]
      have h1 : 2 * (δ + ε) < 1 := by linarith
      rw [div_lt_div_iff₀ hn_pos (by positivity)]
      nlinarith
    have hweak := Complex.volume_real_Icc_norm_gt_le hΦ_an hΦ_re hS_meas hΦ_cont
      (by positivity) hη_lt hΦ_at
    have hsub : A \ S ⊆ {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} := by
      intro x ⟨⟨hx_icc, hx_le⟩, hx_notS⟩
      refine ⟨⟨hx_icc, hx_notS⟩, ?_⟩
      have hpx_ne : p.eval (x : ℂ) ≠ 0 := fun h0 ↦ hx_notS (Or.inl h0)
      have hp'x_ne : p.derivative.eval (x : ℂ) ≠ 0 := fun h0 ↦ hx_notS (Or.inr h0)
      have hpx_pos : 0 < ‖p.eval (x : ℂ)‖ := norm_pos_iff.mpr hpx_ne
      have hp'x_pos : 0 < ‖p.derivative.eval (x : ℂ)‖ := norm_pos_iff.mpr hp'x_ne
      have hstrict : ‖p.derivative.eval (x : ℂ)‖ < (δ + ε) * (n : ℝ) * ‖p.eval (x : ℂ)‖ := by
        have hadd : δ * (n : ℝ) * ‖p.eval (x : ℂ)‖ <
            (δ + ε) * (n : ℝ) * ‖p.eval (x : ℂ)‖ := by
          have : 0 < ε * (n : ℝ) * ‖p.eval (x : ℂ)‖ := by positivity
          linarith
        exact hx_le.trans_lt hadd
      have hΦ_norm : ‖Φ (x : ℂ)‖ = ‖p.eval (x : ℂ)‖ / ‖p.derivative.eval (x : ℂ)‖ := by
        simp [Φ]
      rw [hΦ_norm]
      dsimp only [lam]
      rw [div_lt_div_iff₀ (by positivity) hp'x_pos]
      linarith
    have hA_le_diff : volume.real A ≤ volume.real (A \ S) := by
      have hfin : volume ((A \ S) ∪ S) ≠ ⊤ := by
        have h1 : volume (A \ S) < ⊤ :=
          (measure_mono (fun x (hx : x ∈ A \ S) ↦ hx.1.1)).trans_lt (by simp)
        have h2 : volume S = 0 := hS_fin.measure_zero volume
        exact (measure_union_lt_top h1 (h2.symm ▸ ENNReal.zero_ne_top.lt_top)).ne
      have hm1 := measureReal_mono (Set.subset_sdiff_union A S) hfin
      have hm2 := measureReal_union_le (μ := volume) (A \ S) S
      linarith
    have hdiff_le : volume.real (A \ S) ≤
        volume.real {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} := by
      have hfin : volume {x ∈ Set.Icc (-1 : ℝ) 1 \ S | lam < ‖Φ (x : ℂ)‖} ≠ ⊤ :=
        ((measure_mono (fun x (hx : x ∈ {x ∈ Set.Icc (-1 : ℝ) 1 \ S |
          lam < ‖Φ (x : ℂ)‖}) ↦ hx.1.1)).trans_lt (by simp)).ne
      exact measureReal_mono hsub hfin
    have hrhs_eq : 8 * lam * (2 / (n : ℝ)) / (lam ^ 2 - (2 / (n : ℝ)) ^ 2) =
        16 * (δ + ε) / (1 - 4 * (δ + ε) ^ 2) := by
      dsimp only [lam]
      have hδε : δ + ε ≠ 0 := by positivity
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hden1 : 1 - 4 * (δ + ε) ^ 2 ≠ 0 := by nlinarith
      have hden2 : (1 / ((δ + ε) * (n : ℝ))) ^ 2 - (2 / (n : ℝ)) ^ 2 ≠ 0 := by
        have : (1 / ((δ + ε) * (n : ℝ))) ^ 2 - (2 / (n : ℝ)) ^ 2 =
            (1 - 4 * (δ + ε) ^ 2) / ((δ + ε) ^ 2 * (n : ℝ) ^ 2) := by
          field_simp [hδε, hn0]
          ring
        rw [this]
        exact div_ne_zero hden1 (by positivity)
      field_simp [hδε, hn0, hden1, hden2]
      ring
    exact (hA_le_diff.trans hdiff_le).trans (hweak.trans_eq hrhs_eq)
  have h_tend : Tendsto (fun ε : ℝ ↦ 16 * (δ + ε) / (1 - 4 * (δ + ε) ^ 2))
      (𝓝[>] (0 : ℝ)) (𝓝 (16 * δ / (1 - 4 * δ ^ 2))) := by
    have hcont : ContinuousAt (fun ε : ℝ ↦ 16 * (δ + ε) / (1 - 4 * (δ + ε) ^ 2)) 0 := by
      have hden0 : 1 - 4 * (δ + 0) ^ 2 ≠ 0 := by nlinarith
      exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
        (continuousAt_const.sub (continuousAt_const.mul
          ((continuousAt_const.add continuousAt_id).pow 2))) hden0
    simpa only [add_zero] using hcont.continuousWithinAt.tendsto
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      volume.real A ≤ 16 * (δ + ε) / (1 - 4 * (δ + ε) ^ 2) := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < 1 / 2 - δ)] with ε hε
    exact hA_bound ε hε.1 hε.2
  exact ge_of_tendsto h_tend hev

/-- **Govorov–Lapenko weak-type inequality for `0 < δ ≤ 1 / 4`.**
Specialization of `Polynomial.volume_real_govorovLapenko_le_of_lt_half` to `0 < δ ≤ 1 / 4`. -/
theorem volume_real_govorovLapenko_le_of_le_quarter {p : ℂ[X]} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} ≤
      16 * δ / (1 - 4 * δ ^ 2) :=
  volume_real_govorovLapenko_le_of_lt_half hδ_pos (by linarith) hp hz

/-- **Govorov–Lapenko inequality with constant `64 / 3` for `0 < δ ≤ 1 / 4`.** -/
theorem volume_real_govorovLapenko_le_sixtyFour_thirds {p : ℂ[X]} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 4) (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} ≤
      (64 / 3) * δ := by
  have hbase := volume_real_govorovLapenko_le_of_le_quarter hδ_pos hδ_le hp hz
  have hden : (3 / 4 : ℝ) ≤ 1 - 4 * δ ^ 2 := by nlinarith
  have h1 : 16 * δ / (1 - 4 * δ ^ 2) ≤ 16 * δ / (3 / 4) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  linarith

/-- **Govorov–Lapenko inequality with constant `64 / 3` for all `δ > 0`.**
If `p : ℂ[X]` has degree `1 ≤ p.natDegree` and all roots of `p` lie in the closed upper unit
half-disk `{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}`, then for every `δ > 0`,
`volume.real {x ∈ Icc (-1 : ℝ) 1 | ‖p.derivative.eval (x : ℂ)‖ ≤ δ * p.natDegree * ‖p.eval x‖}`
is at most `(64 / 3) * δ`. -/
theorem volume_real_govorovLapenko_le_sixtyFour_thirds_of_pos {p : ℂ[X]} {δ : ℝ}
    (hδ_pos : 0 < δ) (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} ≤
      (64 / 3) * δ := by
  rcases le_or_gt δ (1 / 4) with hδ_le | hδ_gt
  · exact volume_real_govorovLapenko_le_sixtyFour_thirds hδ_pos hδ_le hp hz
  · have hle := measureReal_mono (μ := volume)
      (fun x (hx : x ∈ {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖}) ↦ hx.1)
      (by simp)
    have hvol : volume.real (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    linarith

/-- **Govorov–Lapenko inequality on `[-1, 1]` for all `δ > 0`.**
For any complex polynomial `p` of degree `≥ 1` whose roots all lie in the closed upper unit
half-disk `{z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}` and any `δ > 0`,
`volume.real {x ∈ Icc (-1 : ℝ) 1 | ‖p.derivative.eval (x : ℂ)‖ ≤ δ * p.natDegree * ‖p.eval x‖}`
is strictly less than `70 * Real.exp 1 * δ`. -/
theorem volume_real_govorovLapenko_le {p : ℂ[X]} {δ : ℝ}
    (hδ_pos : 0 < δ) (hp : 1 ≤ p.natDegree)
    (hz : ∀ z ∈ p.roots, ‖z‖ ≤ 1 ∧ 0 ≤ z.im) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        ‖p.derivative.eval (x : ℂ)‖ ≤ δ * (p.natDegree : ℝ) * ‖p.eval (x : ℂ)‖} <
      70 * Real.exp 1 * δ := by
  have hexp : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h64 := volume_real_govorovLapenko_le_sixtyFour_thirds_of_pos hδ_pos hp hz
  have hcoef : (64 / 3 : ℝ) < 70 * Real.exp 1 := by linarith
  exact h64.trans_lt (mul_lt_mul_of_pos_right hcoef hδ_pos)

/-- **Unconditional weak-$(1,1)$ upper-tail bound for logarithmic derivatives.**
For any nonzero `r : ℂ[X]` and any `t > 0` with `4 * r.natDegree ≤ t`, without any modulus
restriction on the roots of `r`,
`volume.real {x ∈ Icc (-1 : ℝ) 1 | r.eval x ≠ 0 ∧ t < ‖r.derivative.eval x / r.eval x‖}`
is at most `(64 / 3) * r.natDegree / t`. -/
theorem volume_real_logDeriv_gt_le {r : ℂ[X]} (hr : r ≠ 0) {t : ℝ}
    (ht : 4 * (r.natDegree : ℝ) ≤ t) (ht_pos : 0 < t) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        r.eval (x : ℂ) ≠ 0 ∧ t < ‖r.derivative.eval (x : ℂ) / r.eval (x : ℂ)‖} ≤
      (64 / 3) * (r.natDegree : ℝ) / t := by
  classical
  let U : Multiset ℂ := r.roots.filter (fun z : ℂ ↦ 0 ≤ z.im)
  let L : Multiset ℂ := r.roots.filter (fun z : ℂ ↦ ¬(0 ≤ z.im))
  let L' : Multiset ℂ := L.map star
  have hsplit : U + L = r.roots := Multiset.filter_add_not (fun z : ℂ ↦ 0 ≤ z.im) r.roots
  have hsplits : r.Splits := IsAlgClosed.splits r
  have hcard_sum : U.card + L.card = r.natDegree := by
    rw [← Multiset.card_add, hsplit, hsplits.natDegree_eq_card_roots]
  have hU_im : ∀ z ∈ U, 0 ≤ z.im := fun z hz ↦ (Multiset.mem_filter.mp hz).2
  have hL'_im : ∀ z ∈ L', 0 ≤ z.im := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
    have hw_neg : w.im < 0 := not_le.mp (Multiset.mem_filter.mp hw).2
    simp only [Complex.star_def, Complex.conj_im, neg_nonneg]
    exact hw_neg.le
  have hU_t : 4 * (U.card : ℝ) ≤ t := by
    have : (U.card : ℝ) ≤ (r.natDegree : ℝ) := by exact_mod_cast (by omega : U.card ≤ r.natDegree)
    linarith
  have hL'_t : 4 * (L'.card : ℝ) ≤ t := by
    have hL'card : L'.card = L.card := Multiset.card_map star L
    have : (L'.card : ℝ) ≤ (r.natDegree : ℝ) := by
      exact_mod_cast (by omega : L'.card ≤ r.natDegree)
    linarith
  have hU_vol := volume_real_multiset_upperHalfPlane_gt_le U hU_im ht_pos hU_t
  have hL'_vol := volume_real_multiset_upperHalfPlane_gt_le L' hL'_im ht_pos hL'_t
  let E_U : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 |
    (∀ z ∈ U, (x : ℂ) ≠ z) ∧ t / 2 < ‖(U.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖}
  let E_L' : Set ℝ := {x ∈ Set.Icc (-1 : ℝ) 1 |
    (∀ z ∈ L', (x : ℂ) ≠ z) ∧ t / 2 < ‖(L'.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖}
  have hsub : {x ∈ Set.Icc (-1 : ℝ) 1 |
      r.eval (x : ℂ) ≠ 0 ∧ t < ‖r.derivative.eval (x : ℂ) / r.eval (x : ℂ)‖} ⊆ E_U ∪ E_L' := by
    intro x ⟨hx_icc, hx_ne, hx_gt⟩
    have hroots_ne : ∀ z ∈ r.roots, (x : ℂ) ≠ z := fun z hz heq ↦ by
      rw [heq] at hx_ne
      exact hx_ne ((mem_roots hr).mp hz)
    have hU_ne : ∀ z ∈ U, (x : ℂ) ≠ z := fun z hz ↦
      hroots_ne z (Multiset.mem_filter.mp hz).1
    have hL'_ne : ∀ z ∈ L', (x : ℂ) ≠ z := by
      intro z hz heq
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
      have hconj : (x : ℂ) = w := by
        have := congrArg star heq
        simpa using this
      exact hroots_ne w (Multiset.mem_filter.mp hw).1 hconj
    have hsum_eq : r.derivative.eval (x : ℂ) / r.eval (x : ℂ) =
        (U.map fun z ↦ 1 / ((x : ℂ) - z)).sum + (L.map fun z ↦ 1 / ((x : ℂ) - z)).sum := by
      rw [hsplits.eval_derivative_div_eval_of_ne_zero hx_ne, ← hsplit,
        Multiset.map_add, Multiset.sum_add]
    have hL'_norm : ‖(L'.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖ =
        ‖(L.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖ := by
      have hconj_sum : (L'.map fun z ↦ 1 / ((x : ℂ) - z)).sum =
          star (L.map fun z ↦ 1 / ((x : ℂ) - z)).sum := sum_map_star_inv_sub L x
      rw [hconj_sum, Complex.star_def, Complex.norm_conj]
    have htri : t < ‖(U.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖ +
        ‖(L'.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖ := by
      rw [hL'_norm]
      have hnorm_le := norm_add_le (U.map fun z ↦ 1 / ((x : ℂ) - z)).sum
        (L.map fun z ↦ 1 / ((x : ℂ) - z)).sum
      rw [← hsum_eq] at hnorm_le
      exact hx_gt.trans_le hnorm_le
    by_cases hU : t / 2 < ‖(U.map fun z ↦ 1 / ((x : ℂ) - z)).sum‖
    · exact Or.inl ⟨hx_icc, hU_ne, hU⟩
    · refine Or.inr ⟨hx_icc, hL'_ne, ?_⟩
      linarith
  have hfin : volume (E_U ∪ E_L') ≠ ⊤ := by
    have h1 : volume E_U < ⊤ := (measure_mono (fun x (hx : x ∈ E_U) ↦ hx.1)).trans_lt (by simp)
    have h2 : volume E_L' < ⊤ := (measure_mono (fun x (hx : x ∈ E_L') ↦ hx.1)).trans_lt (by simp)
    exact (measure_union_lt_top h1 h2).ne
  have hm1 := measureReal_mono hsub hfin
  have hm2 := measureReal_union_le (μ := volume) E_U E_L'
  have hL'_card_eq : (L'.card : ℝ) = (L.card : ℝ) := by
    dsimp only [L']
    rw [Multiset.card_map]
  have hrhs_eq : (64 / 3) * (U.card : ℝ) / t + (64 / 3) * (L'.card : ℝ) / t =
      (64 / 3) * (r.natDegree : ℝ) / t := by
    rw [hL'_card_eq, ← hcard_sum]
    push_cast
    ring
  linarith

/-- **Unconditional weak-$(1,1)$ upper-tail bound for logarithmic derivatives for all `t > 0`.**
For any nonzero `r : ℂ[X]` and any `t > 0`, without any modulus restriction on the roots of `r`
or lower threshold on `t`,
`volume.real {x ∈ Icc (-1 : ℝ) 1 | r.eval x ≠ 0 ∧ t < ‖r.derivative.eval x / r.eval x‖}`
is at most `(64 / 3) * r.natDegree / t`. -/
theorem volume_real_logDeriv_gt_le_of_pos {r : ℂ[X]} (hr : r ≠ 0) {t : ℝ}
    (ht_pos : 0 < t) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        r.eval (x : ℂ) ≠ 0 ∧ t < ‖r.derivative.eval (x : ℂ) / r.eval (x : ℂ)‖} ≤
      (64 / 3) * (r.natDegree : ℝ) / t := by
  rcases le_or_gt (4 * (r.natDegree : ℝ)) t with ht | ht
  · exact volume_real_logDeriv_gt_le hr ht ht_pos
  · have hle := measureReal_mono (μ := volume)
      (fun x (hx : x ∈ {x ∈ Set.Icc (-1 : ℝ) 1 |
        r.eval (x : ℂ) ≠ 0 ∧ t < ‖r.derivative.eval (x : ℂ) / r.eval (x : ℂ)‖}) ↦ hx.1)
      (by simp)
    have hvol : volume.real (Set.Icc (-1 : ℝ) 1) = 2 := by
      rw [Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    have hbound : (2 : ℝ) ≤ (64 / 3) * (r.natDegree : ℝ) / t := by
      rw [le_div_iff₀ ht_pos]
      linarith
    linarith

end GovorovLapenko

end Polynomial
