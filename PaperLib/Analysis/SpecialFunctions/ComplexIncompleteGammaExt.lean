module

public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaPochhammer
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Tricomi

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.ParametricIntegral

/-!
# Complex Incomplete Gamma Function on the Logarithmic Riemann Surface

This module develops the analytic continuation of the upper incomplete Gamma function to the
logarithmic Riemann surface `w = log z ∈ ℂ` (`Complex.upperGammaSheet a w`, Prym's entire
decomposition) and its principal branch `Complex.upperGamma a z` on `ℂ` (extending
`PaperLib.IncompleteGamma.upperIncompleteGamma a x` from `x > 0` to `ℂ`).

## Main declarations

* `Complex.upperGammaSheet`, `Complex.upperGamma`: Prym's entire function on the logarithmic sheet
  and its principal branch on `ℂ`, with `_def` and evaluation lemmas.
* `Complex.hasDerivAt_upperGammaSheet`, `Complex.differentiable_upperGammaSheet_right`,
  `Complex.differentiable_upperGammaSheet_left`, `Complex.hasDerivAt_upperGamma`,
  `Complex.differentiableOn_upperGamma_slitPlane`: derivatives and holomorphy in both arguments.
* `Complex.upperGammaSheet_ofReal_log`, `Complex.upperGamma_ofReal`,
  `Complex.ofReal_upperIncompleteGamma_eq_upperGamma`, `Complex.upperGammaSheet_one_left`,
  `Complex.upperGammaSheet_add_one`, `Complex.upperGammaSheet_conj`: real-axis bridges,
  exponential case, parameter recurrence, and Schwarz conjugation symmetry.
* `Complex.upperGammaSheet_eq_sub_tricomi`, `Complex.upperGammaSheet_add_two_pi_I_mul_int`,
  `Complex.exp_neg_pi_I_mul_upperGammaSheet_add_pi_I`,
  `Complex.im_exp_neg_pi_I_mul_upperGammaSheet_add_pi_I`,
  `Complex.im_exp_pi_I_mul_upperGammaSheet_sub_pi_I`: Tricomi connection, monodromy, and
  branch-cut identities along the negative real axis.
* `Complex.tendsto_upperGammaSheet_comap_re_atBot`,
  `Complex.tendsto_exp_neg_mul_upperGammaSheet_comap_re_atBot`,
  `Complex.tendsto_exp_neg_mul_upperGammaSheet`,
  `Complex.tendsto_exp_mul_upperGammaSheet_zero_left`,
  `Complex.tendsto_upperGammaSheet_zero_left_div_neg`: small-argument asymptotics as `w.re → -∞`.
* `Complex.upperGammaSheet_eq_stieltjes_integral`, `Complex.upperGammaSheet_eq_kummer_integral`,
  `Complex.upperGammaSheet_ne_zero_of_lt_one`, `Complex.strictMonoOn_norm_scaledUpperGammaSheet`:
  Stieltjes and Kummer integral representations for `a.re < 1` and `|w.im| < π`, non-vanishing on
  `|w.im| ≤ π` for `a < 1`, and strict angular monotonicity of the scaled modulus on `[0, π]`.
-/

public section

noncomputable section

open Filter MeasureTheory PaperLib.IncompleteGamma Set
open scoped Nat Topology Interval Real

namespace Complex

/-! ### Prym definition and basic evaluations -/

/-- Prym's analytic continuation of the upper incomplete Gamma function `Γ(a, e^w)` to the
logarithmic Riemann surface `w ∈ ℂ`:
`Γ(a, 1) - ∑' k, ((-1)^k / k!) * ∫ t in 0..1, w * exp ((a + k) * w * t)`. -/
def upperGammaSheet (a w : ℂ) : ℂ :=
  PaperLib.IncompleteGamma.upperIncompleteGamma a 1 -
    ∑' k : ℕ, ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
      ∫ t in (0 : ℝ)..1, w * Complex.exp ((a + (k : ℂ)) * w * (t : ℂ))

/-- Unfolding lemma for `Complex.upperGammaSheet`. -/
theorem upperGammaSheet_def (a w : ℂ) :
    upperGammaSheet a w =
      PaperLib.IncompleteGamma.upperIncompleteGamma a 1 -
        ∑' k : ℕ, ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
          ∫ t in (0 : ℝ)..1, w * Complex.exp ((a + (k : ℂ)) * w * (t : ℂ)) := by
  rfl

/-- Principal branch of the complex upper incomplete Gamma function on `ℂ`:
`upperGamma a 0 = PaperLib.IncompleteGamma.upperIncompleteGamma a 0` and
`upperGamma a z = upperGammaSheet a (Complex.log z)` for `z ≠ 0`. -/
def upperGamma (a z : ℂ) : ℂ :=
  if z = 0 then PaperLib.IncompleteGamma.upperIncompleteGamma a 0
  else upperGammaSheet a (Complex.log z)

/-- Unfolding lemma for `Complex.upperGamma`. -/
theorem upperGamma_def (a z : ℂ) :
    upperGamma a z =
      if z = 0 then PaperLib.IncompleteGamma.upperIncompleteGamma a 0
      else upperGammaSheet a (Complex.log z) := by
  rfl

/-- At `z = 0`, `upperGamma a 0 = PaperLib.IncompleteGamma.upperIncompleteGamma a 0`. -/
@[simp]
theorem upperGamma_zero_right (a : ℂ) :
    upperGamma a 0 = PaperLib.IncompleteGamma.upperIncompleteGamma a 0 := by
  rw [upperGamma_def, ite_eq_left rfl]

/-- Off `z = 0`, `upperGamma a z = upperGammaSheet a (Complex.log z)`. -/
theorem upperGamma_of_ne_zero (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    upperGamma a z = upperGammaSheet a (Complex.log z) := by
  rw [upperGamma_def, ite_eq_right hz]

/-- At `w = 0` (`z = 1`),
`upperGammaSheet a 0 = PaperLib.IncompleteGamma.upperIncompleteGamma a 1`. -/
@[simp]
theorem upperGammaSheet_zero_right (a : ℂ) :
    upperGammaSheet a 0 = PaperLib.IncompleteGamma.upperIncompleteGamma a 1 := by
  simp [upperGammaSheet_def]

/-! ### Prym kernel lemmas and holomorphy in both variables -/

private noncomputable def prymCell (a w : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, w * Complex.exp (a * w * (t : ℂ))

private lemma prymCell_def (a w : ℂ) :
    prymCell a w = ∫ t in (0 : ℝ)..1, w * Complex.exp (a * w * (t : ℂ)) := rfl

private lemma prymCell_eq_of_eq_zero {a : ℂ} (ha : a = 0) (w : ℂ) : prymCell a w = w := by
  simp [prymCell, ha]

private lemma prymCell_eq_of_ne_zero {a : ℂ} (ha : a ≠ 0) (w : ℂ) :
    prymCell a w = (Complex.exp (a * w) - 1) / a := by
  by_cases hw : w = 0
  · simp [prymCell, hw]
  · have hint := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) (mul_ne_zero ha hw)
    simp only [prymCell, intervalIntegral.integral_const_mul, ofReal_one, mul_one,
      ofReal_zero, mul_zero, Complex.exp_zero] at hint ⊢
    rw [hint]; field_simp [ha, hw]

private lemma re_add_nat_mul_le {a w : ℂ} {R S t : ℝ} (ha : ‖a‖ ≤ R) (hw : ‖w‖ ≤ S) (k : ℕ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ((a + (k : ℂ)) * w * (t : ℂ)).re ≤ (R + (k : ℝ)) * S := by
  have hR : 0 ≤ R := (norm_nonneg a).trans ha
  have hS : 0 ≤ S := (norm_nonneg w).trans hw
  have hnorm : ‖a + (k : ℂ)‖ ≤ R + (k : ℝ) :=
    (norm_add_le a (k : ℂ)).trans (by simpa using add_le_add_right ha (k : ℝ))
  refine (re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg ht0]
  exact (mul_le_mul (mul_le_mul hnorm hw (norm_nonneg w) (by positivity))
    ht1 ht0 (by positivity)).trans_eq (mul_one _)

private lemma exp_add_nat_mul_eq (R S : ℝ) (k : ℕ) :
    Real.exp ((R + (k : ℝ)) * S) = Real.exp (R * S) * (Real.exp S ^ k) := by
  rw [add_mul, Real.exp_add, ← Real.exp_nat_mul, mul_comm (k : ℝ) S]

private lemma norm_prymCell_le (a w : ℂ) : ‖prymCell a w‖ ≤ ‖w‖ * Real.exp (‖a‖ * ‖w‖) := by
  have hle : ∀ t ∈ Ι (0 : ℝ) 1, ‖w * exp (a * w * (t : ℂ))‖ ≤ ‖w‖ * Real.exp (‖a‖ * ‖w‖) := by
    intro t ht; rw [uIoc_of_le zero_le_one] at ht; rw [norm_mul, norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 <| by
      simpa using re_add_nat_mul_le (a := a) (w := w) le_rfl le_rfl 0 ht.1.le ht.2)
      (norm_nonneg w)
  rw [prymCell_def]; simpa using intervalIntegral.norm_integral_le_of_norm_le_const hle

private lemma hasDerivAt_prymCell_right (a w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ prymCell a u) (exp (a * w)) w := by
  by_cases ha : a = 0
  · subst ha; rw [show (fun u : ℂ ↦ prymCell 0 u) = id from funext (prymCell_eq_of_eq_zero rfl)]
    simpa using hasDerivAt_id w
  · rw [show (fun u : ℂ ↦ prymCell a u) = fun u ↦ (exp (a * u) - 1) / a from
      funext (prymCell_eq_of_ne_zero ha)]
    have h1 : HasDerivAt (fun u : ℂ ↦ a * u) a w := by simpa using (hasDerivAt_id' w).const_mul a
    simpa [mul_div_cancel_right₀ _ ha] using ((h1.cexp).sub_const 1).div_const a

private lemma norm_prymCell_deriv_le (a : ℂ) (k : ℕ) {R : ℝ} (w : ℂ) (hw : ‖w‖ ≤ R) :
    ‖((-1 : ℂ) ^ k / (k.factorial : ℂ)) * exp ((a + (k : ℂ)) * w)‖ ≤
      Real.exp (‖a‖ * R) * (Real.exp R ^ k / (k.factorial : ℝ)) := by
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, one_div, norm_exp]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
    simpa using re_add_nat_mul_le (a := a) (w := w) le_rfl hw k zero_le_one le_rfl))
    (by positivity)).trans_eq (by rw [exp_add_nat_mul_eq]; ring)

private lemma summable_prym_bound (a : ℂ) (R : ℝ) :
    Summable fun k : ℕ ↦ Real.exp (‖a‖ * R) * (Real.exp R ^ k / (k.factorial : ℝ)) :=
  (Real.summable_pow_div_factorial (Real.exp R)).mul_left _

private lemma summable_prym_terms (a w : ℂ) :
    Summable fun k : ℕ ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * prymCell (a + (k : ℂ)) w := by
  refine .of_norm_bounded ((summable_prym_bound a ‖w‖).mul_left ‖w‖) fun k ↦ ?_
  rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, one_div]
  refine (mul_le_mul_of_nonneg_left (norm_prymCell_le _ w) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simpa using norm_add_le a (k : ℂ))
      (norm_nonneg w))) (norm_nonneg w)) (by positivity)).trans_eq ?_
  rw [exp_add_nat_mul_eq]; ring

/-- Complex derivative of `w ↦ upperGammaSheet a w`:
`HasDerivAt (upperGammaSheet a) (-Complex.exp (a * w - Complex.exp w)) w` for all `a, w : ℂ`. -/
theorem hasDerivAt_upperGammaSheet (a w : ℂ) :
    HasDerivAt (upperGammaSheet a) (-Complex.exp (a * w - Complex.exp w)) w := by
  let R : ℝ := ‖w‖ + 1
  let g : ℕ → ℂ → ℂ := fun k u ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * prymCell (a + (k : ℂ)) u
  let g' : ℕ → ℂ → ℂ := fun k u ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * exp ((a + (k : ℂ)) * u)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (summable_prym_bound a R) Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun k z _ ↦ (hasDerivAt_prymCell_right (a + (k : ℂ)) z).const_mul _)
    (fun k z hz ↦ norm_prymCell_deriv_le a k z (mem_ball_zero_iff.1 hz).le)
    (by simp only [Metric.mem_ball, dist_self]; positivity) (summable_prym_terms a 0)
    (by simp [R] : w ∈ Metric.ball (0 : ℂ) R)
  have hsum_exp : HasSum (fun k : ℕ ↦ g' k w) (exp (a * w - exp w)) := by
    have hpow := (NormedSpace.expSeries_div_hasSum_exp (-exp w)).mul_left (exp (a * w))
    rw [← exp_eq_exp_ℂ, ← exp_add, ← sub_eq_add_neg] at hpow
    refine hpow.congr_fun fun k ↦ ?_
    dsimp only [g']; rw [neg_pow (exp w) k, ← exp_nat_mul, add_mul, exp_add]; ring
  rw [show upperGammaSheet a = fun z ↦ upperIncompleteGamma a 1 - ∑' k : ℕ, g k z from
    funext (upperGammaSheet_def a), hsum_exp.tsum_eq.symm]
  exact hderiv.const_sub _

/-- `w ↦ upperGammaSheet a w` is entire on `ℂ` for every `a : ℂ`. -/
@[fun_prop]
theorem differentiable_upperGammaSheet_right (a : ℂ) : Differentiable ℂ (upperGammaSheet a) :=
  fun w ↦ (hasDerivAt_upperGammaSheet a w).differentiableAt

private lemma differentiable_upperIncompleteGamma_one :
    Differentiable ℂ (fun a : ℂ ↦ upperIncompleteGamma a 1) := by
  rw [show (fun a : ℂ ↦ upperIncompleteGamma a 1) = fun a ↦
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (a - 1) * exp (-t) from
    funext fun a ↦ upperIncompleteGamma_eq_integral zero_le_one (Or.inr zero_lt_one)]
  intro a₀; let R : ℝ := ‖a₀‖ + 2
  let F : ℂ → ℝ → ℂ := fun a t ↦ (t : ℂ) ^ (a - 1) * exp (-t)
  let F' : ℂ → ℝ → ℂ := fun a t ↦ (t : ℂ) ^ (a - 1) * log (t : ℂ) * exp (-t)
  have hF'_cont : ContinuousOn (F' a₀) (Ioi (1 : ℝ)) :=
    ((continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
      (continuousAt_cpow_const (ofReal_mem_slitPlane.2 (zero_lt_one.trans ht))).comp
        continuous_ofReal.continuousAt).mul
      (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦
        (hasDerivAt_log (ofReal_mem_slitPlane.2 (zero_lt_one.trans ht))).continuousAt.comp
          continuous_ofReal.continuousAt)).mul
      (continuous_exp.comp continuous_ofReal.neg).continuousOn
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))), ∀ a ∈ Metric.ball a₀ 1,
      ‖F' a t‖ ≤ t ^ (R - 1) * Real.exp (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (1 : ℝ) < t) a ha
    have ht0 := zero_lt_one.trans ht
    have htri : ‖a‖ ≤ ‖a - a₀‖ + ‖a₀‖ := by simpa [sub_add_cancel] using norm_add_le (a - a₀) a₀
    have ha_re : a.re ≤ ‖a₀‖ + 1 := by linarith [(mem_ball_iff_norm.1 ha).le, re_le_norm a]
    dsimp only [F']
    rw [← ofReal_log ht0.le, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re,
      norm_real, Real.norm_of_nonneg (Real.log_nonneg ht.le), norm_exp, neg_re, ofReal_re]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith : a.re - 1 ≤ ‖a₀‖))
      ((Real.log_le_sub_one_of_pos ht0).trans (sub_le_self t zero_le_one))
      (Real.log_nonneg ht.le) (by positivity)) (Real.exp_pos _).le).trans_eq ?_
    rw [show R - 1 = ‖a₀‖ + 1 by dsimp [R]; ring, Real.rpow_add ht0, Real.rpow_one]
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))), ∀ a ∈ Metric.ball a₀ 1,
      HasDerivAt (fun x : ℂ ↦ F x t) (F' a t) a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : (1 : ℝ) < t) a _
    simpa only [F, F', mul_one] using (((hasDerivAt_id' a).sub_const 1).const_cpow
      (Or.inl (ofReal_ne_zero.2 (zero_lt_one.trans ht).ne'))).mul_const (exp (-t))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.ball_mem_nhds a₀ zero_lt_one)
    (Eventually.of_forall fun a ↦ (integrableOn_cpow_mul_exp_neg_Ioi (s := a)
      zero_lt_one).aestronglyMeasurable) (integrableOn_cpow_mul_exp_neg_Ioi zero_lt_one)
    (hF'_cont.aestronglyMeasurable measurableSet_Ioi) h_bound
    (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := R) zero_lt_one) h_diff).2.differentiableAt

private lemma hasDerivAt_prymCell_left (a w : ℂ) :
    HasDerivAt (fun x : ℂ ↦ prymCell x w)
      (∫ t in Ioc (0 : ℝ) 1, w ^ 2 * (t : ℂ) * exp (a * w * (t : ℂ))) a := by
  rw [show (fun x : ℂ ↦ prymCell x w) = fun x ↦
      ∫ t in Ioc (0 : ℝ) 1, w * exp (x * w * (t : ℂ)) from
    funext fun x ↦ by simp only [prymCell, intervalIntegral.integral_of_le zero_le_one] ]
  let R : ℝ := ‖a‖ + 1; let F : ℂ → ℝ → ℂ := fun x t ↦ w * exp (x * w * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun x t ↦ w ^ 2 * (t : ℂ) * exp (x * w * (t : ℂ))
  have hF_int : ∀ x : ℂ, Integrable (F x) (volume.restrict (Ioc (0 : ℝ) 1)) := fun x ↦
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ x ∈ Metric.ball (0 : ℂ) R,
      ‖F' x t‖ ≤ ‖w‖ ^ 2 * Real.exp (R * ‖w‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t (ht : t ∈ Ioc (0 : ℝ) 1) x hx
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.1.le, norm_exp]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) (Real.exp_le_exp.2 (by
      simpa using re_add_nat_mul_le (w := w) (mem_ball_zero_iff.1 hx).le le_rfl 0 ht.1.le ht.2))
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) 1)), ∀ x ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (fun y : ℂ ↦ F y t) (F' x t) x := by
    filter_upwards with t x _
    exact ((by simpa using ((hasDerivAt_id x).mul_const w).mul_const (t : ℂ) :
      HasDerivAt (fun y : ℂ ↦ y * w * (t : ℂ)) (w * (t : ℂ)) x).cexp.const_mul w).congr_deriv
      (by dsimp only [F']; ring)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (Metric.isOpen_ball.mem_nhds (by simp [R]))
    (Eventually.of_forall fun x ↦ (hF_int x).aestronglyMeasurable) (hF_int a)
    ((Continuous.continuousOn (by fun_prop : Continuous (F' a))).aestronglyMeasurable
      measurableSet_Ioc) h_bound (integrableOn_const (hs := measure_Ioc_lt_top.ne)) h_diff).2

/-- `a ↦ upperGammaSheet a w` is entire on `ℂ` for every `w : ℂ`. -/
@[fun_prop]
theorem differentiable_upperGammaSheet_left (w : ℂ) :
    Differentiable ℂ (fun a ↦ upperGammaSheet a w) := by
  intro a₀; let R : ℝ := ‖a₀‖ + 1
  let h : ℕ → ℂ → ℂ := fun k a ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * prymCell (a + (k : ℂ)) w
  let h' : ℕ → ℂ → ℂ := fun k a ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
    ∫ t in Ioc (0 : ℝ) 1, w ^ 2 * (t : ℂ) * exp ((a + (k : ℂ)) * w * (t : ℂ))
  let u : ℕ → ℝ := fun k ↦ ‖w‖ ^ 2 * Real.exp (R * ‖w‖) * (Real.exp ‖w‖ ^ k / (k.factorial : ℝ))
  have hg : ∀ k a, a ∈ Metric.ball (0 : ℂ) R → HasDerivAt (h k) (h' k a) a := fun k a _ ↦ by
    simpa [h, h'] using ((hasDerivAt_prymCell_left (a + (k : ℂ)) w).comp a
      ((hasDerivAt_id a).add_const _)).const_mul ((-1 : ℂ) ^ k / (k.factorial : ℂ))
  have hg' : ∀ k a, a ∈ Metric.ball (0 : ℂ) R → ‖h' k a‖ ≤ u k := fun k a ha ↦ by
    have hconst : ∀ t ∈ Ioc (0 : ℝ) 1, ‖w ^ 2 * (t : ℂ) * exp ((a + (k : ℂ)) * w * (t : ℂ))‖ ≤
        ‖w‖ ^ 2 * Real.exp ((R + (k : ℝ)) * ‖w‖) := fun t ht ↦ by
      rw [norm_mul, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ht.1.le, norm_exp]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) (Real.exp_le_exp.2
        (re_add_nat_mul_le (w := w) (mem_ball_zero_iff.1 ha).le le_rfl k ht.1.le ht.2))
        (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
    dsimp only [h', u]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, one_div]
    exact (mul_le_mul_of_nonneg_left (by simpa [Real.volume_real_Ioc] using
      norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hconst)
      (by positivity)).trans_eq (by rw [exp_add_nat_mul_eq]; ring)
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    ((Real.summable_pow_div_factorial (Real.exp ‖w‖)).mul_left (‖w‖ ^ 2 * Real.exp (R * ‖w‖)))
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg hg'
    (by simp only [Metric.mem_ball, dist_self]; positivity) (summable_prym_terms 0 w)
    (by simp [R] : a₀ ∈ Metric.ball (0 : ℂ) R)
  rw [show (fun a ↦ upperGammaSheet a w) = fun a ↦ upperIncompleteGamma a 1 - ∑' k : ℕ, h k a
    from funext fun a ↦ upperGammaSheet_def a w]
  exact (differentiable_upperIncompleteGamma_one a₀).sub hderiv.differentiableAt

/-- For `z ∈ Complex.slitPlane`, `upperGamma a` has complex derivative
`-(z ^ (a - 1) * Complex.exp (-z))` at `z`. -/
theorem hasDerivAt_upperGamma {a z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (upperGamma a) (-(z ^ (a - 1) * Complex.exp (-z))) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hev : upperGamma a =ᶠ[𝓝 z] fun u : ℂ ↦ upperGammaSheet a (log u) := by
    filter_upwards [isOpen_slitPlane.mem_nhds hz] with u hu
    exact upperGamma_of_ne_zero a (slitPlane_ne_zero hu)
  refine (((hasDerivAt_upperGammaSheet a (log z)).comp z
    (hasDerivAt_log hz)).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [exp_log hz0, sub_eq_add_neg, exp_add, mul_comm a (log z), ← cpow_def_of_ne_zero hz0,
    ← cpow_neg_one z]
  have hmul : z ^ a * z ^ (-1 : ℂ) = z ^ (a - 1) := by rw [← cpow_add a (-1) hz0, sub_eq_add_neg]
  linear_combination -exp (-z) * hmul

/-- `upperGamma a` is holomorphic on `Complex.slitPlane` for every `a : ℂ`. -/
@[fun_prop]
theorem differentiableOn_upperGamma_slitPlane (a : ℂ) :
    DifferentiableOn ℂ (upperGamma a) Complex.slitPlane :=
  fun _ hz ↦ (hasDerivAt_upperGamma hz).differentiableAt.differentiableWithinAt

/-! ### Real-axis compatibility, recurrence, and conjugation symmetry -/

private lemma upperIncompleteGamma_sub_of_pos (a : ℂ) {b y : ℝ} (hb : 0 < b) (hby : b ≤ y) :
    upperIncompleteGamma a y =
      upperIncompleteGamma a b - ∫ t in b..y, (t : ℂ) ^ (a - 1) * exp (-t) := by
  rw [upperIncompleteGamma_eq_integral (hb.le.trans hby) (Or.inr (hb.trans_le hby)),
    upperIncompleteGamma_eq_integral hb.le (Or.inr hb), intervalIntegral.integral_of_le hby]
  have hint := integrableOn_cpow_mul_exp_neg_Ioi (s := a) hb
  have hu := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hby))
  rw [Ioc_union_Ioi_eq_Ioi hby] at hu; linear_combination -hu

/-- For every `a : ℂ` and `x > 0`,
`upperGammaSheet a (Real.log x) = PaperLib.IncompleteGamma.upperIncompleteGamma a x`. -/
theorem upperGammaSheet_ofReal_log (a : ℂ) {x : ℝ} (hx : 0 < x) :
    upperGammaSheet a (Real.log x) = PaperLib.IncompleteGamma.upperIncompleteGamma a x := by
  let f : ℝ → ℂ := fun y ↦ upperGammaSheet a (Real.log y)
  let g : ℝ → ℂ := fun y ↦ upperIncompleteGamma a y
  have hf_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt f (-(y : ℂ) ^ (a - 1) * exp (-y)) y := fun y (hy : 0 < y) ↦ by
    have hc := (hasDerivAt_upperGammaSheet a (Real.log y)).scomp y
      (by simpa using (Real.hasDerivAt_log hy.ne').ofReal_comp)
    refine hc.congr_deriv ?_
    have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
    have hmul : (y : ℂ) ^ a * (y : ℂ)⁻¹ = (y : ℂ) ^ (a - 1) := by
      rw [← cpow_neg_one (y : ℂ), ← cpow_add a (-1) hy0, sub_eq_add_neg]
    rw [smul_eq_mul, show exp (Real.log y : ℂ) = (y : ℂ) by rw [← ofReal_exp, Real.exp_log hy],
      sub_eq_add_neg, exp_add, show exp (a * (Real.log y : ℂ)) = (y : ℂ) ^ a by
        rw [cpow_def_of_ne_zero hy0, ← ofReal_log hy.le, mul_comm] ]
    linear_combination -exp (-y) * hmul
  have hg_deriv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivAt g (-(y : ℂ) ^ (a - 1) * exp (-y)) y := fun y (hy : 0 < y) ↦ by
    have hcont : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-t)) (Ioi 0) :=
      (continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
        (continuousAt_cpow_const (ofReal_mem_slitPlane.2 ht)).comp
          continuous_ofReal.continuousAt).mul
        (continuous_exp.comp continuous_ofReal.neg).continuousOn
    have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-t)) volume (y / 2) y :=
      (hcont.mono (uIcc_of_le (half_lt_self hy).le ▸
        fun _ ht ↦ (half_pos hy).trans_le ht.1)).intervalIntegrable
    have hderiv := intervalIntegral.integral_hasDerivAt_right hint
      (hcont.stronglyMeasurableAtFilter isOpen_Ioi y hy)
      (((continuousAt_cpow_const (ofReal_mem_slitPlane.2 hy)).comp
        continuous_ofReal.continuousAt).mul
        (continuous_exp.comp continuous_ofReal.neg).continuousAt)
    refine ((hderiv.const_sub (upperIncompleteGamma a (y / 2))).congr_of_eventuallyEq
      ?_).congr_deriv (by ring)
    filter_upwards [eventually_gt_nhds (half_lt_self hy)] with u hu
    exact upperIncompleteGamma_sub_of_pos a (half_pos hy) hu.le
  exact sub_eq_zero.1 ((isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun y hy ↦ ((hf_deriv y hy).sub (hg_deriv y hy)).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ ((hf_deriv y hy).fun_sub (hg_deriv y hy)).congr_deriv (sub_self _) |>.deriv)
    hx zero_lt_one).trans (by simp [f, g, Real.log_one, upperGammaSheet_zero_right]))

/-- For `a : ℂ` and `x > 0`,
`upperGamma a x = PaperLib.IncompleteGamma.upperIncompleteGamma a x`. -/
theorem upperGamma_ofReal (a : ℂ) {x : ℝ} (hx : 0 < x) :
    upperGamma a (x : ℂ) = PaperLib.IncompleteGamma.upperIncompleteGamma a x := by
  rw [upperGamma_of_ne_zero a (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  exact upperGammaSheet_ofReal_log a hx

/-- For `a : ℝ` and `x > 0`, `(Real.upperIncompleteGamma a x : ℂ) = upperGamma a x`. -/
theorem ofReal_upperIncompleteGamma_eq_upperGamma (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (Real.upperIncompleteGamma a x : ℂ) = upperGamma (a : ℂ) (x : ℂ) := by
  rw [ofReal_upperIncompleteGamma, upperGamma_ofReal (a : ℂ) hx]

/-- At `a = 1`, `upperGammaSheet 1 w = Complex.exp (-Complex.exp w)` for all `w : ℂ`. -/
@[simp]
theorem upperGammaSheet_one_left (w : ℂ) :
    upperGammaSheet 1 w = Complex.exp (-Complex.exp w) := by
  let f : ℂ → ℂ := fun u ↦ upperGammaSheet 1 u - exp (-exp u)
  have hf_diff : Differentiable ℂ f :=
    (differentiable_upperGammaSheet_right 1).sub (differentiable_exp.comp differentiable_exp.neg)
  have hf_deriv : ∀ u : ℂ, deriv f u = 0 := fun u ↦ (((hasDerivAt_upperGammaSheet 1 u).sub
    (((hasDerivAt_exp u).neg).cexp.congr_deriv (by
      rw [Pi.neg_apply, one_mul, sub_eq_add_neg, exp_add]; ring))).congr_deriv
    (sub_self _)).deriv
  exact sub_eq_zero.1 ((is_const_of_deriv_eq_zero hf_diff hf_deriv w 0).trans
    (by simp [f, upperGammaSheet_zero_right, upperIncompleteGamma_one_left zero_le_one]))

/-- Functional recurrence for `upperGammaSheet`: for all `a, w : ℂ`,
`upperGammaSheet (a + 1) w = a * upperGammaSheet a w + Complex.exp (a * w - Complex.exp w)`. -/
theorem upperGammaSheet_add_one (a w : ℂ) :
    upperGammaSheet (a + 1) w =
      a * upperGammaSheet a w + Complex.exp (a * w - Complex.exp w) := by
  let f : ℂ → ℂ := fun u ↦ upperGammaSheet (a + 1) u - a * upperGammaSheet a u - exp (a * u - exp u)
  have hf_diff : Differentiable ℂ f := ((differentiable_upperGammaSheet_right (a + 1)).sub
    ((differentiable_upperGammaSheet_right a).const_mul a)).sub
    (differentiable_exp.comp ((differentiable_id.const_mul a).sub differentiable_exp))
  have hf_deriv : ∀ u : ℂ, deriv f u = 0 := fun u ↦ by
    have ha : HasDerivAt (fun v : ℂ ↦ a * v) a u := by simpa using (hasDerivAt_id u).const_mul a
    rw [(((hasDerivAt_upperGammaSheet (a + 1) u).fun_sub
      ((hasDerivAt_upperGammaSheet a u).const_mul a)).fun_sub
      (ha.fun_sub (hasDerivAt_exp u)).cexp).deriv, show exp ((a + 1) * u - exp u) =
      exp (a * u - exp u) * exp u by rw [← exp_add]; congr 1; ring]
    ring
  linear_combination sub_eq_zero.1 ((is_const_of_deriv_eq_zero hf_diff hf_deriv w 0).trans (by
    simp [f, upperGammaSheet_zero_right, upperIncompleteGamma_add_one_of_pos_right a zero_lt_one]))

/-- Schwarz conjugation symmetry of `upperGammaSheet`:
`upperGammaSheet (starRingEnd ℂ a) (starRingEnd ℂ w) = starRingEnd ℂ (upperGammaSheet a w)`. -/
theorem upperGammaSheet_conj (a w : ℂ) :
    upperGammaSheet (starRingEnd ℂ a) (starRingEnd ℂ w) =
      starRingEnd ℂ (upperGammaSheet a w) := by
  have h1 : upperIncompleteGamma (starRingEnd ℂ a) 1 =
      starRingEnd ℂ (upperIncompleteGamma a 1) := by
    rw [upperIncompleteGamma_eq_integral zero_le_one (Or.inr zero_lt_one),
      upperIncompleteGamma_eq_integral zero_le_one (Or.inr zero_lt_one), ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    rw [map_mul, ← exp_conj, ← TauCeti.ofReal_cpow_conj (zero_lt_one.trans ht).le]
    simp [map_sub, map_neg]
  have hcell : ∀ k : ℕ, prymCell (starRingEnd ℂ a + (k : ℂ)) (starRingEnd ℂ w) =
      starRingEnd ℂ (prymCell (a + (k : ℂ)) w) := fun k ↦ by
    simp only [prymCell, ← intervalIntegral.intervalIntegral_conj]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t _ ↦ ?_)
    rw [map_mul, ← exp_conj]; simp [map_mul, map_add]
  rw [upperGammaSheet_def, upperGammaSheet_def]; simp_rw [← prymCell_def]
  rw [map_sub, h1, ← ((((summable_prym_terms a w).hasSum.map (starRingEnd ℂ)
    continuous_conj).congr_fun fun k ↦ by
      simp only [Function.comp_apply, map_mul, map_div₀, map_pow, map_neg, map_one, map_natCast,
        hcell k]) : HasSum (fun k : ℕ ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) *
      prymCell (starRingEnd ℂ a + (k : ℂ)) (starRingEnd ℂ w)) _).tsum_eq]

/-! ### Tricomi connection, monodromy, and negative real-axis imaginary part -/

private lemma tendsto_add_inv_nat_nhdsNE (c : ℂ) :
    Tendsto (fun n : ℕ ↦ c + ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] c) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
    add_ne_left.2 (ofReal_ne_zero.2 (inv_ne_zero (by positivity)))⟩
  have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div _
  simpa only [Function.comp_apply, add_zero, ofReal_zero] using
    tendsto_const_nhds.add (continuous_ofReal.continuousAt.tendsto.comp hlim)

private lemma upperGammaSheet_eq_sub_tricomi_of_re_pos_ofReal {a : ℂ} (ha : 0 < a.re) (u : ℝ) :
    upperGammaSheet a (u : ℂ) =
      Gamma a * (1 - exp (a * (u : ℂ)) * tricomiIncompleteGamma a (exp (u : ℂ))) := by
  let x : ℝ := Real.exp u; have hx : 0 < x := Real.exp_pos u
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  have hsub : (x : ℂ) ^ a * ∫ t in (0 : ℝ)..1, (t : ℂ) ^ (a - 1) * exp (-((x : ℂ) * t)) =
      lowerIncompleteGamma a x := by
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : ∀ t ∈ Ι (0 : ℝ) 1, (x : ℂ) ^ a * ((t : ℂ) ^ (a - 1) * exp (-((x : ℂ) * t))) =
        (x : ℂ) * (((x * t : ℝ) : ℂ) ^ (a - 1) * exp (-((x * t : ℝ) : ℂ))) := fun t _ ↦ by
      have hpow : (x : ℂ) ^ a = (x : ℂ) * (x : ℂ) ^ (a - 1) := by
        conv_lhs => rw [show a = 1 + (a - 1) by ring, cpow_add _ _ hx0, cpow_one]
      rw [hpow, ofReal_mul, TauCeti.ofReal_mul_cpow hx.le]; ring
    rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ (s : ℂ) ^ (a - 1) * exp (-(s : ℂ))) hx.ne',
      mul_zero, mul_one, real_smul, ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul,
      lowerIncompleteGamma_eq_partialGamma ha hx.le, partialGamma]
    exact intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ by
      rw [← ofReal_neg, ← ofReal_exp, mul_comm])
  have hcomp := lowerIncompleteGamma_add_upperIncompleteGamma ha hx.le
  rw [← upperGammaSheet_ofReal_log a hx, Real.log_exp] at hcomp
  have hmul := congrArg (Gamma a * ·) (tricomiIncompleteGamma_eq_integral ha (x : ℂ))
  rw [← mul_assoc, mul_inv_cancel₀ (Gamma_ne_zero fun n h ↦ by
    have := congrArg re h; simp at this; linarith), one_mul] at hmul
  rw [show exp (u : ℂ) = (x : ℂ) from (ofReal_exp u).symm,
    show exp (a * (u : ℂ)) = (x : ℂ) ^ a by rw [mul_comm, ← TauCeti.ofReal_exp_cpow] ]
  linear_combination (by rw [mul_left_comm, hmul, hsub, eq_sub_of_add_eq hcomp] :
    Gamma a * ((x : ℂ) ^ a * tricomiIncompleteGamma a (x : ℂ)) = Gamma a - upperGammaSheet a u)

private lemma upperGammaSheet_eq_sub_tricomi_of_re_pos {a : ℂ} (ha : 0 < a.re) (w : ℂ) :
    upperGammaSheet a w =
      Gamma a * (1 - exp (a * w) * tricomiIncompleteGamma a (exp w)) := by
  let g : ℂ → ℂ := fun z ↦ Gamma a * (1 - exp (a * z) * tricomiIncompleteGamma a (exp z))
  have hg_diff : Differentiable ℂ g := ((differentiable_const 1).sub
    (((differentiable_id.const_mul a).cexp).mul
      ((differentiable_tricomiIncompleteGamma a).comp differentiable_exp))).const_mul _
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), upperGammaSheet a z = g z :=
    (tendsto_add_inv_nat_nhdsNE 0).frequently (Frequently.of_forall fun n ↦ by
      simpa only [zero_add] using
        upperGammaSheet_eq_sub_tricomi_of_re_pos_ofReal ha ((n : ℝ) + 1)⁻¹)
  exact ((differentiable_upperGammaSheet_right a).differentiableOn.analyticOnNhd
    isOpen_univ).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ 0)
    hfreq (mem_univ w)

/-- Tricomi connection formula (DLMF 8.2.4): for `a ∉ -ℕ` and all `w : ℂ`,
`upperGammaSheet a w =`
`Complex.Gamma a * (1 - Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w))`.
-/
theorem upperGammaSheet_eq_sub_tricomi {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (w : ℂ) :
    upperGammaSheet a w =
      Complex.Gamma a *
        (1 - Complex.exp (a * w) * Complex.tricomiIncompleteGamma a (Complex.exp w)) := by
  let U : Set ℂ := (Set.range (fun n : ℕ ↦ -(n : ℂ)))ᶜ
  have hU_open : IsOpen U := isOpen_iff_mem_nhds.2 fun z hz ↦ by
    let N : ℕ := Nat.ceil (‖z‖ + 1)
    have hzF : z ∈ (↑((Finset.range N).image fun k : ℕ ↦ -(k : ℂ)) : Set ℂ)ᶜ := fun hm ↦ by
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hm) with ⟨k, _, rfl⟩; exact hz ⟨k, rfl⟩
    refine Filter.mem_of_superset (IsOpen.mem_nhds (Metric.isOpen_ball.inter
      ((Finset.range N).image _).finite_toSet.isClosed.isOpen_compl)
      ⟨Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2), hzF⟩) ?_
    rintro y ⟨hy_ball, hy_F⟩ ⟨k, rfl⟩
    by_cases hk : k < N
    · exact hy_F (Finset.mem_coe.2 (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩))
    · have htri := norm_add_le (-(k : ℂ) - z) z
      simp only [sub_add_cancel, norm_neg, norm_natCast] at htri
      linarith [Nat.ceil_le.1 (not_lt.1 hk), mem_ball_iff_norm.1 hy_ball]
  have hU_pre : IsPreconnected U :=
    ((Set.countable_range (fun n : ℕ ↦ -(n : ℂ))).isConnected_compl_of_one_lt_rank
      (by rw [rank_real_complex]; norm_num)).isPreconnected
  let g : ℂ → ℂ := fun z ↦ Gamma z * (1 - exp (z * w) * tricomiIncompleteGamma z (exp w))
  have hg_diff : DifferentiableOn ℂ g U := fun z hz ↦
    ((differentiableAt_Gamma z fun n h ↦ hz ⟨n, h.symm⟩).mul ((differentiableAt_const 1).sub
      (((hasDerivAt_id z).mul_const w).cexp.differentiableAt.mul
        (differentiable_tricomiIncompleteGamma_left (exp w) z)))).differentiableWithinAt
  have h1U : (1 : ℂ) ∈ U := fun ⟨n, hn⟩ ↦ by
    have := congrArg re hn; simp at this; linarith
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), upperGammaSheet z w = g z :=
    (tendsto_add_inv_nat_nhdsNE 1).frequently (Frequently.of_forall fun n ↦
      upperGammaSheet_eq_sub_tricomi_of_re_pos (by rw [add_re, one_re, ofReal_re]; positivity) w)
  exact ((differentiable_upperGammaSheet_left w).differentiableOn.analyticOnNhd
    hU_open).eqOn_of_preconnected_of_frequently_eq
    (hg_diff.analyticOnNhd hU_open) hU_pre h1U hfreq (fun ⟨n, hn⟩ ↦ ha n hn.symm)

/-- Monodromy formula on the logarithmic sheet: for `a ∉ -ℕ`, `w : ℂ`, and `m : ℤ`,
`upperGammaSheet a (w + 2 * π * I * m) =`
`exp (2 * π * I * m * a) * upperGammaSheet a w + (1 - exp (2 * π * I * m * a)) * Gamma a`. -/
theorem upperGammaSheet_add_two_pi_I_mul_int {a : ℂ} (ha : ∀ n : ℕ, a ≠ -(n : ℂ)) (w : ℂ)
    (m : ℤ) :
    upperGammaSheet a (w + 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a) * upperGammaSheet a w +
        (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * a)) * Complex.Gamma a := by
  rw [upperGammaSheet_eq_sub_tricomi ha, upperGammaSheet_eq_sub_tricomi ha,
    show exp (w + 2 * (Real.pi : ℂ) * I * (m : ℂ)) = exp w by
      rw [exp_add, mul_comm (2 * (Real.pi : ℂ) * I) (m : ℂ), exp_int_mul, exp_two_pi_mul_I,
        one_zpow, mul_one],
    show exp (a * (w + 2 * (Real.pi : ℂ) * I * (m : ℂ))) =
      exp (2 * (Real.pi : ℂ) * I * (m : ℂ) * a) * exp (a * w) by rw [← exp_add]; congr 1; ring]
  ring

private lemma gamma_mul_sin_pi_eq {a : ℝ} (ha : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ)) :
    Real.Gamma a * Real.sin (Real.pi * a) = Real.pi / Real.Gamma (1 - a) := by
  by_cases hsin : Real.sin (Real.pi * a) = 0
  · rw [hsin, mul_zero]; rw [mul_comm, Real.sin_eq_zero_iff] at hsin; rcases hsin with ⟨k, hk⟩
    have ha_int := (mul_left_injective₀ Real.pi_pos.ne') hk.symm
    have hk_pos : 0 < k := by
      by_contra hk_le; push Not at hk_le
      have hk_eq : ((-k).toNat : ℂ) = -(k : ℂ) := by
        exact_mod_cast Int.toNat_of_nonneg (Int.neg_nonneg.2 hk_le)
      exact ha (-k).toNat (by rw [ha_int, ofReal_intCast, ← neg_neg (k : ℂ), ← hk_eq])
    have h1a : 1 - a = -(((k - 1).toNat : ℕ) : ℝ) := by
      linarith [show ((k - 1).toNat : ℝ) = (k : ℝ) - 1 by
        exact_mod_cast Int.toNat_of_nonneg (Int.sub_nonneg_of_le hk_pos)]
    rw [h1a, Real.Gamma_neg_nat_eq_zero, div_zero]
  · have hG1 : Real.Gamma (1 - a) ≠ 0 := fun h0 ↦ by
      have hprod := Real.Gamma_mul_Gamma_one_sub a; rw [h0, mul_zero] at hprod
      exact div_ne_zero Real.pi_pos.ne' hsin hprod.symm
    rw [eq_div_iff hG1, mul_right_comm, Real.Gamma_mul_Gamma_one_sub a, div_mul_cancel₀ _ hsin]

/-- Explicit branch-cut representation along the upper bank `log s + π * I` (DLMF 8.2.11):
for real `a ∉ -ℕ` and `s > 0`,
`exp (-(π * I * (a - 1))) * upperGammaSheet a (log s + π * I) =`
`Gamma a * (-cos (π * a) + s ^ a * tricomiIncompleteGamma a (-s)) + (π * I) / Gamma (1 - a)`. -/
theorem exp_neg_pi_I_mul_upperGammaSheet_add_pi_I {a : ℝ} (ha : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ))
    {s : ℝ} (hs : 0 < s) :
    Complex.exp (-((Real.pi : ℂ) * Complex.I * ((a : ℂ) - 1))) *
        upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I) =
      Complex.Gamma (a : ℂ) *
          (-(Real.cos (Real.pi * a) : ℂ) +
            (s : ℂ) ^ (a : ℂ) * Complex.tricomiIncompleteGamma (a : ℂ) (-(s : ℂ))) +
        ((Real.pi : ℂ) * Complex.I) / Complex.Gamma (1 - (a : ℂ)) := by
  let w : ℂ := (Real.log s : ℂ) + (Real.pi : ℂ) * I
  have hexp_w : exp w = -(s : ℂ) := by
    rw [exp_add, ← ofReal_exp, Real.exp_log hs, exp_pi_mul_I, mul_neg_one]
  have hexp_aw : exp ((a : ℂ) * w) = (s : ℂ) ^ (a : ℂ) * exp ((Real.pi : ℂ) * I * (a : ℂ)) := by
    rw [mul_add, exp_add, cpow_def_of_ne_zero (ofReal_ne_zero.2 hs.ne'),
      ← ofReal_log hs.le, mul_comm (a : ℂ) (Real.log s : ℂ)]; congr 2; ring
  have hexp_pref : exp (-((Real.pi : ℂ) * I * ((a : ℂ) - 1))) =
      -exp (-((Real.pi : ℂ) * (a : ℂ) * I)) := by
    rw [show -((Real.pi : ℂ) * I * ((a : ℂ) - 1)) = -((Real.pi : ℂ) * (a : ℂ) * I) +
      (Real.pi : ℂ) * I by ring, exp_add, exp_pi_mul_I, mul_neg_one]
  have hexp_cancel : exp (-((Real.pi : ℂ) * I * ((a : ℂ) - 1))) *
      exp ((Real.pi : ℂ) * I * (a : ℂ)) = -1 := by
    rw [← exp_add, show -((Real.pi : ℂ) * I * ((a : ℂ) - 1)) +
      (Real.pi : ℂ) * I * (a : ℂ) = (Real.pi : ℂ) * I by ring, exp_pi_mul_I]
  have heuler : -exp (-((Real.pi : ℂ) * (a : ℂ) * I)) =
      -(Real.cos (Real.pi * a) : ℂ) + (Real.sin (Real.pi * a) : ℂ) * I := by
    rw [show -((Real.pi : ℂ) * (a : ℂ) * I) = (((-(Real.pi * a) : ℝ) : ℂ) * I) by
      push_cast; ring, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [upperGammaSheet_eq_sub_tricomi ha w, hexp_w, hexp_aw]
  refine (show exp (-((Real.pi : ℂ) * I * ((a : ℂ) - 1))) *
      (Gamma (a : ℂ) * (1 - (s : ℂ) ^ (a : ℂ) * exp ((Real.pi : ℂ) * I * (a : ℂ)) *
        tricomiIncompleteGamma (a : ℂ) (-(s : ℂ)))) =
      Gamma (a : ℂ) * (exp (-((Real.pi : ℂ) * I * ((a : ℂ) - 1))) -
        (s : ℂ) ^ (a : ℂ) * (exp (-((Real.pi : ℂ) * I * ((a : ℂ) - 1))) *
          exp ((Real.pi : ℂ) * I * (a : ℂ))) * tricomiIncompleteGamma (a : ℂ) (-(s : ℂ))) by
      ring).trans ?_
  rw [hexp_cancel, hexp_pref, heuler, Gamma_ofReal]
  calc ((Real.Gamma a : ℂ) * (-(Real.cos (Real.pi * a) : ℂ) +
        (Real.sin (Real.pi * a) : ℂ) * I - (s : ℂ) ^ (a : ℂ) * (-1) *
        tricomiIncompleteGamma (a : ℂ) (-(s : ℂ))))
      = (Real.Gamma a : ℂ) * (-(Real.cos (Real.pi * a) : ℂ) +
          (s : ℂ) ^ (a : ℂ) * tricomiIncompleteGamma (a : ℂ) (-(s : ℂ))) +
          ((Real.Gamma a * Real.sin (Real.pi * a) : ℝ) : ℂ) * I := by push_cast; ring
    _ = _ := by
        rw [gamma_mul_sin_pi_eq ha, ofReal_div, ← ofReal_one, ← ofReal_sub]
        simp only [← Gamma_ofReal]; ring

private lemma im_tricomiIncompleteGamma_ofReal (a x : ℝ) :
    (tricomiIncompleteGamma (a : ℂ) (x : ℂ)).im = 0 := by
  have hsum := (hasSum_tricomiIncompleteGamma (a : ℂ) (x : ℂ)).map imCLM imCLM.continuous
  have hzero : (imCLM ∘ fun k : ℕ ↦
      exp (-(x : ℂ)) * (x : ℂ) ^ k / Gamma ((a : ℂ) + (k : ℂ) + 1)) = fun _ ↦ (0 : ℝ) := by
    ext k
    rw [Function.comp_apply, imCLM_apply, show exp (-(x : ℂ)) * (x : ℂ) ^ k /
        Gamma ((a : ℂ) + (k : ℂ) + 1) = ((Real.exp (-x) * x ^ k / Real.Gamma (a + k + 1) : ℝ) : ℂ)
      by push_cast; rw [← Gamma_ofReal]; push_cast; rfl, ofReal_im]
  rw [hzero] at hsum; exact (hasSum_zero.unique hsum).symm

/-- Imaginary part of `exp (-π * I * (a - 1)) * upperGammaSheet a (log s + π * I)` for all real
`a : ℝ` and `s > 0` (DLMF 8.2.9–8.2.11): equals `π / Real.Gamma (1 - a)`. -/
theorem im_exp_neg_pi_I_mul_upperGammaSheet_add_pi_I (a : ℝ) {s : ℝ} (hs : 0 < s) :
    (Complex.exp (-((Real.pi : ℂ) * Complex.I * ((a : ℂ) - 1))) *
      upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I)).im =
      Real.pi / Real.Gamma (1 - a) := by
  let lhs : ℝ → ℝ := fun t ↦ (exp (-((Real.pi : ℂ) * I * ((t : ℂ) - 1))) *
    upperGammaSheet (t : ℂ) ((Real.log s : ℂ) + (Real.pi : ℂ) * I)).im
  let rhs : ℝ → ℝ := fun t ↦ Real.pi / Real.Gamma (1 - t)
  have h_eq_off : ∀ t : ℝ, (∀ n : ℕ, (t : ℂ) ≠ -(n : ℂ)) → lhs t = rhs t := fun t ht ↦ by
    dsimp only [lhs, rhs]; rw [exp_neg_pi_I_mul_upperGammaSheet_add_pi_I ht hs]
    have htri : (tricomiIncompleteGamma (t : ℂ) (-(s : ℂ))).im = 0 := by
      simpa only [ofReal_neg] using im_tricomiIncompleteGamma_ofReal t (-s)
    have hpow : ((s : ℂ) ^ (t : ℂ)).im = 0 := by rw [← ofReal_cpow hs.le t, ofReal_im]
    have hreal : (Gamma (t : ℂ) * (-(Real.cos (Real.pi * t) : ℂ) +
        (s : ℂ) ^ (t : ℂ) * tricomiIncompleteGamma (t : ℂ) (-(s : ℂ)))).im = 0 := by
      rw [Gamma_ofReal, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, add_im, neg_im,
        ofReal_im, neg_zero, zero_add, mul_im, hpow, htri]; ring
    rw [add_im, hreal, zero_add, ← ofReal_one, ← ofReal_sub, Gamma_ofReal, div_eq_mul_inv,
      ← ofReal_inv, mul_assoc, mul_comm I, ← mul_assoc, ← ofReal_mul, mul_I_im, ofReal_re,
      div_eq_mul_inv]
  have hlhs_cont : Continuous lhs := continuous_im.comp ((continuous_exp.comp
    ((continuous_const.mul (continuous_ofReal.sub continuous_const)).neg)).mul
    ((differentiable_upperGammaSheet_left _).continuous.comp continuous_ofReal))
  have hrhs_cont : Continuous rhs := by
    rw [show rhs = fun t : ℝ ↦ Real.pi * (Real.Gamma (1 - t))⁻¹ from
      funext fun t ↦ div_eq_mul_inv _ _]
    exact continuous_const.mul (Real.continuous_inv_Gamma.comp (continuous_const.sub continuous_id))
  have hdense : Dense {t : ℝ | ∀ n : ℕ, (t : ℂ) ≠ -(n : ℂ)} :=
    ((Set.countable_range (fun n : ℕ ↦ -(n : ℝ))).dense_compl ℝ).mono
      (show (Set.range (fun n : ℕ ↦ -(n : ℝ)))ᶜ ⊆ {t : ℝ | ∀ n : ℕ, (t : ℂ) ≠ -(n : ℂ)} from
        fun t ht n heq ↦ ht ⟨n, ofReal_injective (by simpa using heq.symm)⟩)
  exact congrFun (hlhs_cont.ext_on hdense hrhs_cont h_eq_off) a

/-- Conjugate branch-cut imaginary part along the lower bank `log s - π * I`: equals
`-(π / Real.Gamma (1 - a))` for all `a : ℝ` and `s > 0`. -/
theorem im_exp_pi_I_mul_upperGammaSheet_sub_pi_I (a : ℝ) {s : ℝ} (hs : 0 < s) :
    (Complex.exp ((Real.pi : ℂ) * Complex.I * ((a : ℂ) - 1)) *
      upperGammaSheet (a : ℂ) ((Real.log s : ℂ) - (Real.pi : ℂ) * Complex.I)).im =
      -(Real.pi / Real.Gamma (1 - a)) := by
  have hconj : exp ((Real.pi : ℂ) * I * ((a : ℂ) - 1)) *
        upperGammaSheet (a : ℂ) ((Real.log s : ℂ) - (Real.pi : ℂ) * I) =
      starRingEnd ℂ (exp (-((Real.pi : ℂ) * I * ((a : ℂ) - 1))) *
        upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (Real.pi : ℂ) * I)) := by
    rw [map_mul, ← exp_conj, ← upperGammaSheet_conj]; simp [map_sub, map_add, map_mul, map_neg]
    ring_nf
  rw [hconj, conj_im, im_exp_neg_pi_I_mul_upperGammaSheet_add_pi_I a hs]

/-! ### Small-argument behavior as `w.re → -∞` -/

private lemma tendsto_exp_mul_comap_re_atBot {c : ℝ} (hc : 0 < c) :
    Tendsto (fun w : ℂ ↦ exp ((c : ℂ) * w)) (comap re atBot) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, show (fun w : ℂ ↦ ‖exp ((c : ℂ) * w)‖) =
    fun w ↦ Real.exp (c * w.re) from funext fun w ↦ by
      rw [norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] ]
  exact Real.tendsto_exp_atBot.comp (tendsto_comap.const_mul_atBot hc)

private lemma tendsto_exp_neg_exp_comap_re_atBot (B : ℝ) :
    Tendsto (fun w : ℂ ↦ exp (-exp w)) (comap re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 1) := by
  have hexp : Tendsto exp (comap re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 0) := by
    simpa only [ofReal_one, one_mul] using
      (tendsto_exp_mul_comap_re_atBot zero_lt_one).mono_left inf_le_left
  simpa only [exp_zero, Function.comp_def, Pi.neg_apply, neg_zero] using
    continuous_exp.continuousAt.tendsto.comp hexp.neg

/-- For `a > 0`, `upperGammaSheet a w → Complex.Gamma a` as `w.re → -∞` (uniformly in `w.im`). -/
theorem tendsto_upperGammaSheet_comap_re_atBot {a : ℝ} (ha : 0 < a) :
    Tendsto (fun w : ℂ ↦ upperGammaSheet (a : ℂ) w)
      (comap Complex.re atBot) (𝓝 (Complex.Gamma (a : ℂ))) := by
  have ha_nat : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg re h; simp at this; linarith
  rw [show (fun w : ℂ ↦ upperGammaSheet (a : ℂ) w) = fun w ↦
      Gamma (a : ℂ) * (1 - exp ((a : ℂ) * w) * tricomiIncompleteGamma (a : ℂ) (exp w))
    from funext (upperGammaSheet_eq_sub_tricomi ha_nat)]
  have htri := (differentiable_tricomiIncompleteGamma (a : ℂ) 0).continuousAt.tendsto.comp
    (by simpa only [ofReal_one, one_mul] using tendsto_exp_mul_comap_re_atBot zero_lt_one :
      Tendsto exp (comap re atBot) (𝓝 0))
  simpa only [Function.comp_apply, zero_mul, mul_zero, sub_zero, mul_one] using
    (tendsto_const_nhds (x := Gamma (a : ℂ))).mul
      ((tendsto_const_nhds (x := (1 : ℂ))).sub ((tendsto_exp_mul_comap_re_atBot ha).mul htri))

/-- For `a < 0` with `a ∉ -ℕ`, `exp (-a * w) * upperGammaSheet a w → -(1 / a)` as `w.re → -∞`
(uniformly in `w.im`). -/
theorem tendsto_exp_neg_mul_upperGammaSheet_comap_re_atBot {a : ℝ} (ha : a < 0)
    (ha_nat : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ)) :
    Tendsto (fun w : ℂ ↦ Complex.exp (-(a : ℂ) * w) * upperGammaSheet (a : ℂ) w)
      (comap Complex.re atBot) (𝓝 (-(1 / (a : ℂ)))) := by
  have hfn : (fun w : ℂ ↦ exp (-(a : ℂ) * w) * upperGammaSheet (a : ℂ) w) = fun w ↦
      Gamma (a : ℂ) * exp (-(a : ℂ) * w) -
        Gamma (a : ℂ) * tricomiIncompleteGamma (a : ℂ) (exp w) := by
    ext w
    rw [upperGammaSheet_eq_sub_tricomi ha_nat w, show exp (-(a : ℂ) * w) * (Gamma (a : ℂ) *
      (1 - exp ((a : ℂ) * w) * tricomiIncompleteGamma (a : ℂ) (exp w))) =
      Gamma (a : ℂ) * exp (-(a : ℂ) * w) - Gamma (a : ℂ) * (exp (-(a : ℂ) * w) *
        exp ((a : ℂ) * w)) * tricomiIncompleteGamma (a : ℂ) (exp w) by ring,
      ← exp_add, show -(a : ℂ) * w + (a : ℂ) * w = 0 by ring, exp_zero, mul_one]
  have hexp1 : Tendsto (fun w : ℂ ↦ exp (-(a : ℂ) * w)) (comap re atBot) (𝓝 0) := by
    simpa only [ofReal_neg] using tendsto_exp_mul_comap_re_atBot (neg_pos.2 ha)
  have htri := (differentiable_tricomiIncompleteGamma (a : ℂ) 0).continuousAt.tendsto.comp
    (by simpa only [ofReal_one, one_mul] using tendsto_exp_mul_comap_re_atBot zero_lt_one :
      Tendsto exp (comap re atBot) (𝓝 0))
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne
  have hG0 : Gamma (a : ℂ) ≠ 0 := Gamma_ne_zero ha_nat
  have hlim : Gamma (a : ℂ) * 0 - Gamma (a : ℂ) * tricomiIncompleteGamma (a : ℂ) 0 =
      -(1 / (a : ℂ)) := by
    rw [tricomiIncompleteGamma_zero_right, Gamma_add_one (a : ℂ) ha0, mul_zero, zero_sub]
    field_simp [ha0, hG0]
  rw [hfn, ← hlim]
  exact ((tendsto_const_nhds (x := Gamma (a : ℂ))).mul hexp1).sub
    ((tendsto_const_nhds (x := Gamma (a : ℂ))).mul htri)

private lemma norm_upperGammaSheet_zero_left_add_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ≤ 0 → ‖upperGammaSheet 0 w + w‖ ≤ C := by
  refine ⟨‖upperIncompleteGamma 0 1‖ + 2 * Real.exp 1, by positivity, fun w hw ↦ ?_⟩
  let g : ℕ → ℂ := fun k ↦ ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * prymCell (0 + (k : ℂ)) w
  have hsum : Summable g := summable_prym_terms 0 w
  have htail_bound : ∀ m : ℕ, ‖g (m + 1)‖ ≤ 2 * (1 / ((m + 1).factorial : ℝ)) := fun m ↦ by
    have hcell : prymCell (0 + ((m + 1 : ℕ) : ℂ)) w =
        (exp (((m + 1 : ℕ) : ℂ) * w) - 1) / ((m + 1 : ℕ) : ℂ) := by
      rw [zero_add]; exact prymCell_eq_of_ne_zero (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)) w
    have hexp_le : ‖exp (((m + 1 : ℕ) : ℂ) * w)‖ ≤ 1 := by
      rw [norm_exp, ← Real.exp_zero]; refine Real.exp_le_exp.2 (by
        rw [show (((m + 1 : ℕ) : ℂ) * w).re = ((m + 1 : ℕ) : ℝ) * w.re by simp]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hw)
    have hnum_le : ‖exp (((m + 1 : ℕ) : ℂ) * w) - 1‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num at *; linarith [norm_one (α := ℂ)])
    dsimp only [g]
    rw [hcell, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_natCast, norm_div,
      norm_natCast]
    exact (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum_le zero_lt_one
      (by exact_mod_cast Nat.succ_pos m)) (by positivity)).trans_eq (by ring)
  have htail_le : ‖∑' m : ℕ, g (m + 1)‖ ≤ 2 * Real.exp 1 := by
    have h0 : (∑' k : ℕ, 1 / (k.factorial : ℝ)) = 1 + ∑' m : ℕ, 1 / ((m + 1).factorial : ℝ) := by
      simpa using (Real.summable_pow_div_factorial 1).tsum_eq_zero_add
    have hexp1 : HasSum (fun k : ℕ ↦ 1 / (k.factorial : ℝ)) (Real.exp 1) :=
      (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).congr_fun fun k ↦ by simp
    refine (norm_tsum_le_tsum_norm (hsum.comp_injective Nat.succ_injective).norm).trans ?_
    refine ((hsum.comp_injective Nat.succ_injective).norm.tsum_le_tsum htail_bound
      (((Real.summable_pow_div_factorial 1).comp_injective Nat.succ_injective).mul_left 2
        |>.congr fun m ↦ by simp)).trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (by linarith [h0, hexp1.tsum_eq]) (by positivity)
  have hgs : upperGammaSheet 0 w + w = upperIncompleteGamma 0 1 - ∑' m : ℕ, g (m + 1) := by
    rw [upperGammaSheet_def]; simp_rw [← prymCell_def]
    have hg0 : g 0 = w := by dsimp only [g]; simp [prymCell_eq_of_eq_zero rfl w]
    rw [show (∑' k : ℕ, ((-1 : ℂ) ^ k / (k.factorial : ℂ)) * prymCell (0 + (k : ℂ)) w) =
      w + ∑' m : ℕ, g (m + 1) by simpa only [g, hg0] using hsum.tsum_eq_zero_add]
    ring
  rw [hgs]; exact (norm_sub_le _ _).trans (add_le_add_right htail_le _)

/-- For `a = 0` and any `c > 0`, `exp (c * w) * upperGammaSheet 0 w → 0` as `w.re → -∞` with
bounded imaginary part `|w.im| ≤ B`. -/
theorem tendsto_exp_mul_upperGammaSheet_zero_left {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Tendsto (fun w : ℂ ↦ Complex.exp ((c : ℂ) * w) * upperGammaSheet 0 w)
      (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := norm_upperGammaSheet_zero_left_add_le
  have hlim1 : Tendsto (fun t : ℝ ↦ t * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    rw [mul_zero] at h0
    exact h0.congr fun t ↦ by simp only [Function.comp_apply, id_eq, pow_one]; field_simp [hc.ne']
  have hlim2 : Tendsto (fun t : ℝ ↦ (C + B) * Real.exp (-(c * t))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, id_eq, mul_zero] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc))).const_mul (C + B)
  have hlim : Tendsto (fun w : ℂ ↦ (-w.re + (C + B)) * Real.exp (c * w.re))
      (comap re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 0) := by
    simpa only [add_mul, add_zero, neg_neg] using ((hlim1.add hlim2).comp
      ((tendsto_neg_atBot_atTop.comp tendsto_comap).mono_left inf_le_left)).congr
      fun w ↦ by simp [add_mul]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_comap.mono_left inf_le_left) (eventually_le_atBot 0),
    mem_inf_of_right (mem_principal_self {w : ℂ | |w.im| ≤ B})] with w hw_re hw_im
  have h0 : ‖upperGammaSheet 0 w‖ ≤ -w.re + (C + B) := by
    have h1 := norm_add_le (upperGammaSheet 0 w + w) (-w); rw [add_neg_cancel_right, norm_neg] at h1
    have hw_norm := norm_le_abs_re_add_abs_im w; rw [abs_of_nonpos hw_re] at hw_norm
    linarith [hbound w hw_re]
  rw [norm_mul, norm_exp, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le

/-- Logarithmic asymptotic at `a = 0`: `upperGammaSheet 0 w / (-w) → 1` as `w.re → -∞` with
bounded imaginary part `|w.im| ≤ B`. -/
theorem tendsto_upperGammaSheet_zero_left_div_neg (B : ℝ) :
    Tendsto (fun w : ℂ ↦ upperGammaSheet 0 w / (-w))
      (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 1) := by
  obtain ⟨C, _, hbound⟩ := norm_upperGammaSheet_zero_left_add_le
  have hzero : Tendsto (fun w : ℂ ↦ (upperGammaSheet 0 w + w) / (-w))
      (comap re atBot) (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp
      (tendsto_neg_atBot_atTop.comp (tendsto_comap (f := re)))).const_mul C
    rw [mul_zero] at h0
    refine squeeze_zero_norm' ?_
      (h0.congr (f₂ := fun w : ℂ ↦ C / (-w.re)) fun w ↦ by
        simp only [Function.comp_apply, div_eq_mul_inv])
    filter_upwards [tendsto_comap (eventually_le_atBot (-1))] with w (hw : w.re ≤ -1)
    have hnorm_ge : -w.re ≤ ‖-w‖ := by
      rw [norm_neg]; exact (neg_le_abs w.re).trans (abs_re_le_norm w)
    rw [norm_div]
    exact div_le_div₀ (by positivity) (hbound w (by linarith)) (by linarith) hnorm_ge
  have hlim1 : Tendsto (fun w : ℂ ↦ 1 + (upperGammaSheet 0 w + w) / (-w))
      (comap re atBot) (𝓝 1) := by simpa only [add_zero] using tendsto_const_nhds.add hzero
  refine (hlim1.mono_left inf_le_left).congr' ?_
  filter_upwards [tendsto_comap.mono_left inf_le_left (eventually_le_atBot (-1))] with w
    (hw : w.re ≤ -1)
  have hw0 : -w ≠ 0 := fun h ↦ by have := congrArg re h; rw [neg_re, zero_re] at this; linarith
  field_simp [neg_ne_zero.1 hw0, hw0]; ring

/-- For ALL `a < 0` (including negative integers),
`exp (-a * w) * upperGammaSheet a w → -(1 / a)` as `w.re → -∞` with bounded imaginary part
`|w.im| ≤ B`. -/
theorem tendsto_exp_neg_mul_upperGammaSheet {a : ℝ} (ha : a < 0) (B : ℝ) :
    Tendsto (fun w : ℂ ↦ Complex.exp (-(a : ℂ) * w) * upperGammaSheet (a : ℂ) w)
      (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 (-(1 / (a : ℂ)))) := by
  by_cases ha_nat : ∀ n : ℕ, (a : ℂ) ≠ -(n : ℂ)
  · exact (tendsto_exp_neg_mul_upperGammaSheet_comap_re_atBot ha ha_nat).mono_left inf_le_left
  · push Not at ha_nat; rcases ha_nat with ⟨n, hn⟩
    have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
      have := congrArg re hn; simp [h0] at this; linarith
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
    have hexp_w : Tendsto exp (comap re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 0) := by
      simpa only [ofReal_one, one_mul] using
        (tendsto_exp_mul_comap_re_atBot zero_lt_one).mono_left inf_le_left
    have hgoal : ∀ k : ℕ,
        Tendsto (fun w : ℂ ↦ exp (((k + 1 : ℕ) : ℂ) * w) * upperGammaSheet (-((k + 1 : ℕ) : ℂ)) w)
          (comap re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ B}) (𝓝 (1 / ((k + 1 : ℕ) : ℂ))) := by
      intro k; induction k with
      | zero =>
        have hfn : (fun w : ℂ ↦ exp (((0 + 1 : ℕ) : ℂ) * w) *
            upperGammaSheet (-((0 + 1 : ℕ) : ℂ)) w) =
            fun w ↦ exp (-exp w) - exp ((1 : ℂ) * w) * upperGammaSheet 0 w := by
          ext w
          have hneg1 : upperGammaSheet (-1) w = exp ((-1 : ℂ) * w - exp w) - upperGammaSheet 0 w :=
            by have := upperGammaSheet_add_one (-1 : ℂ) w
               rw [show (-1 : ℂ) + 1 = 0 by ring] at this; linear_combination this
          rw [show ((0 + 1 : ℕ) : ℂ) = 1 by norm_num, one_mul, hneg1, mul_sub,
            show exp w * exp ((-1 : ℂ) * w - exp w) = exp (-exp w) by rw [← exp_add]; congr 1; ring]
        rw [hfn, show (1 / ((0 + 1 : ℕ) : ℂ)) = 1 - 0 by norm_num]
        refine (tendsto_exp_neg_exp_comap_re_atBot B).sub ?_
        simpa only [ofReal_one] using tendsto_exp_mul_upperGammaSheet_zero_left zero_lt_one B
      | succ k ih =>
        have hfn : (fun w : ℂ ↦ exp (((k + 1 + 1 : ℕ) : ℂ) * w) *
            upperGammaSheet (-((k + 1 + 1 : ℕ) : ℂ)) w) = fun w ↦
            (exp (-exp w) - exp w * (exp (((k + 1 : ℕ) : ℂ) * w) *
              upperGammaSheet (-((k + 1 : ℕ) : ℂ)) w)) / ((k + 1 + 1 : ℕ) : ℂ) := by
          ext w
          have hrec := upperGammaSheet_add_one (-((k + 1 + 1 : ℕ) : ℂ)) w
          rw [show -((k + 1 + 1 : ℕ) : ℂ) + 1 = -((k + 1 : ℕ) : ℂ) by push_cast; ring] at hrec
          have h' : ((k + 1 + 1 : ℕ) : ℂ) * upperGammaSheet (-((k + 1 + 1 : ℕ) : ℂ)) w =
              exp (-((k + 1 + 1 : ℕ) : ℂ) * w - exp w) -
                upperGammaSheet (-((k + 1 : ℕ) : ℂ)) w := by linear_combination hrec
          rw [eq_div_iff (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (k + 1))), mul_assoc,
            mul_comm (upperGammaSheet _ _), h', mul_sub,
            show exp (((k + 1 + 1 : ℕ) : ℂ) * w) * exp (-((k + 1 + 1 : ℕ) : ℂ) * w - exp w) =
              exp (-exp w) by rw [← exp_add]; congr 1; ring,
            show exp (((k + 1 + 1 : ℕ) : ℂ) * w) = exp w * exp (((k + 1 : ℕ) : ℂ) * w) by
              rw [← exp_add]; congr 1; push_cast; ring, mul_assoc]
        have hlim := ((tendsto_exp_neg_exp_comap_re_atBot B).sub (hexp_w.mul ih)).div_const
          ((k + 1 + 1 : ℕ) : ℂ)
        rw [hfn]; rwa [zero_mul, sub_zero] at hlim
    rw [hn, ← div_neg, neg_neg]; exact hgoal m

/-! ### Stieltjes/Kummer integral representations, non-vanishing, and angular monotonicity -/

private lemma arg_exp_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) : (exp w).arg = w.im := by
  rw [abs_lt] at hw; rw [arg_exp, (toIocMod_eq_self Real.two_pi_pos).2 ⟨hw.1, by linarith⟩]

private lemma exp_mem_slitPlane_of_abs_im_lt_pi {w : ℂ} (hw : |w.im| < Real.pi) :
    exp w ∈ slitPlane := by
  rw [abs_lt] at hw
  rw [exp_mem_slitPlane, (toIocMod_eq_self Real.two_pi_pos).2 ⟨hw.1, by linarith⟩]
  exact hw.2.ne

private lemma one_add_mul_exp_neg_cpow {u : ℝ} (hu : 0 ≤ u) (s : ℂ) {w : ℂ}
    (hw : |w.im| < Real.pi) :
    (1 + (u : ℂ) * exp (-w)) ^ s = exp (-(w * s)) * ((u : ℂ) + exp w) ^ s := by
  have hw' : |(-w).im| < Real.pi := by simpa only [neg_im, abs_neg] using hw
  have harg_add : (exp (-w)).arg + ((u : ℂ) + exp w).arg ∈ Ioc (-Real.pi) Real.pi := by
    rw [arg_exp_of_abs_im_lt_pi hw', neg_im]
    by_cases h0 : w.im = 0
    · have harg2 : ((u : ℂ) + exp w).arg = 0 := by
        rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [h0]), ← ofReal_exp, ← ofReal_add]
        exact arg_ofReal_of_nonneg (add_nonneg hu (Real.exp_pos _).le)
      rw [h0, neg_zero, harg2, add_zero]; exact ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos.le⟩
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · have hsin : Real.sin w.im < 0 := by
          simpa [Real.sin_neg] using Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hlt)
            (by linarith [(abs_lt.1 hw).1])
        have him : ((u : ℂ) + exp w).im < 0 := by
          rw [add_im, ofReal_im, zero_add, exp_im]
          exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin
        exact ⟨by linarith [(abs_lt.1 hw).2, neg_pi_lt_arg ((u : ℂ) + exp w)],
          by linarith [(abs_lt.1 hw).1, arg_neg_iff.2 him]⟩
      · have him : 0 < ((u : ℂ) + exp w).im := by
          rw [add_im, ofReal_im, zero_add, exp_im]
          exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hgt (abs_lt.1 hw).2)
        exact ⟨by linarith [arg_nonneg_iff.2 him.le, (abs_lt.1 hw).2],
          by linarith [arg_lt_pi_iff.2 (Or.inr him.ne'), (abs_lt.1 hw).1]⟩
  rw [show 1 + (u : ℂ) * exp (-w) = exp (-w) * ((u : ℂ) + exp w) by
      rw [mul_add, ← exp_add, neg_add_cancel, exp_zero, mul_comm (u : ℂ)]; ring,
    TauCeti.mul_cpow_of_arg_add_mem harg_add s]; congr 1
  rw [cpow_def_of_ne_zero (exp_ne_zero _), log_exp (abs_lt.1 hw').1 (abs_lt.1 hw').2.le, neg_mul]

private lemma stieltjes_integrand_eq {w : ℂ} {s : ℝ} :
    exp w * ((s : ℂ) + exp w) ^ (-1 : ℂ) = (1 + (s : ℂ) * exp (-w))⁻¹ := by
  rw [cpow_neg_one, ← inv_inv (exp w), ← exp_neg, ← mul_inv]
  congr 1; simp [add_mul, add_comm, mul_comm (exp (-w))]

private lemma aesm_ofReal_add_one_cpow (c : ℂ) :
    AEStronglyMeasurable (fun u : ℝ ↦ ((u : ℂ) + 1) ^ c) (volume.restrict (Ioi (0 : ℝ))) :=
  ((TauCeti.continuousOn_ofReal_add_cpow_Ici one_mem_slitPlane c).mono
    Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi

private lemma norm_ofReal_add_one_cpow_le_one {c : ℂ} (hc : c.re ≤ 0) :
    ∀ᵐ u : ℝ ∂(volume.restrict (Ioi (0 : ℝ))), ‖((u : ℂ) + 1) ^ c‖ ≤ 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [show (u : ℂ) + 1 = ((u + 1 : ℝ) : ℂ) by push_cast; rfl,
    norm_cpow_eq_rpow_re_of_pos (by linarith)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hc

private lemma kummer_integrableOn {a : ℂ} (ha : a.re < 1) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * ((u : ℂ) + 1) ^ (a - 1)) (Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun ((ofRealCLM.integrable_comp (integrableOn_exp_neg_Ioi 0)).bdd_mul
    (aesm_ofReal_add_one_cpow (a - 1))
    (norm_ofReal_add_one_cpow_le_one (by rw [sub_re, one_re]; linarith)))
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

private lemma stieltjes_integrableOn {a : ℂ} (ha : a.re < 1) :
    IntegrableOn
      (fun s : ℝ ↦ ((s : ℂ) ^ (-a) * (Real.exp (-s) : ℂ)) * ((s : ℂ) + 1) ^ (-1 : ℂ))
      (Ioi (0 : ℝ)) :=
  IntegrableOn.congr_fun (((integrableOn_cpow_mul_exp_neg_Ioi_zero (s := 1 - a)
    (by rw [sub_re, one_re, sub_pos]; exact ha)).congr_fun
    (fun s _ ↦ by rw [sub_sub_cancel_left, ← ofReal_neg, ofReal_exp])
    measurableSet_Ioi).bdd_mul (aesm_ofReal_add_one_cpow (-1))
    (norm_ofReal_add_one_cpow_le_one (by rw [neg_re, one_re]; norm_num)))
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi

private lemma upperGammaSheet_eq_kummer_integral_ofReal_log (a : ℂ) {x : ℝ} (hx : 0 < x) :
    exp ((1 - a) * (Real.log x : ℂ) + exp (Real.log x : ℂ)) * upperGammaSheet a (Real.log x) =
      ∫ u in Ioi (0 : ℝ),
        (Real.exp (-u) : ℂ) * (1 + (u : ℂ) * exp (-(Real.log x : ℂ))) ^ (a - 1) := by
  have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx.ne'
  rw [upperGammaSheet_ofReal_log a hx, upperIncompleteGamma_eq_integral hx.le (Or.inr hx)]
  have hshift : (∫ t in Ioi x, (t : ℂ) ^ (a - 1) * exp (-t)) =
      ∫ u in Ioi (0 : ℝ), ((x + u : ℝ) : ℂ) ^ (a - 1) * exp (-((x + u : ℝ) : ℂ)) := by
    simpa only [show (fun u : ℝ ↦ x + u) ⁻¹' Ioi x = Ioi (0 : ℝ) by ext; simp [mem_Ioi] ] using
      ((measurePreserving_add_left volume x).setIntegral_preimage_emb
        (Homeomorph.addLeft x).measurableEmbedding
        (fun t : ℝ ↦ (t : ℂ) ^ (a - 1) * exp (-(t : ℂ))) (Ioi x)).symm
  rw [hshift, ← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hexpl : exp (Real.log x : ℂ) = (x : ℂ) := by rw [← ofReal_exp, Real.exp_log hx]
  have hexpl_neg : exp (-(Real.log x : ℂ)) = (x : ℂ)⁻¹ := by rw [exp_neg, hexpl]
  have hcpow : ((x + u : ℝ) : ℂ) ^ (a - 1) =
      (x : ℂ) ^ (a - 1) * (1 + (u : ℂ) * (x : ℂ)⁻¹) ^ (a - 1) := by
    rw [show ((x + u : ℝ) : ℂ) = (x : ℂ) * (1 + (u : ℂ) * (x : ℂ)⁻¹) by
      push_cast; field_simp [hx0], TauCeti.ofReal_mul_cpow hx.le]
  rw [exp_add, hexpl, show exp ((1 - a) * (Real.log x : ℂ)) = (x : ℂ) ^ (1 - a) by
      rw [cpow_def_of_ne_zero hx0, ← ofReal_log hx.le, mul_comm], hcpow, hexpl_neg]
  linear_combination (Real.exp (-u) : ℂ) * (1 + (u : ℂ) * (x : ℂ)⁻¹) ^ (a - 1) *
    (by rw [← cpow_add _ _ hx0, show (1 - a) + (a - 1) = 0 by ring, cpow_zero] :
      (x : ℂ) ^ (1 - a) * (x : ℂ) ^ (a - 1) = 1) +
    ((1 + (u : ℂ) * (x : ℂ)⁻¹) ^ (a - 1) * ((x : ℂ) ^ (1 - a) * (x : ℂ) ^ (a - 1))) *
    (by rw [← exp_add, show (x : ℂ) + -((x + u : ℝ) : ℂ) = (-u : ℝ) by push_cast; ring,
        ofReal_exp] : exp (x : ℂ) * exp (-((x + u : ℝ) : ℂ)) = (Real.exp (-u) : ℂ))

private lemma stieltjes_gamma_cpow_eq {a : ℂ} (ha : a.re < 1) {c : ℝ} (hc : 0 < c) :
    Gamma (1 - a) * (c : ℂ) ^ (a - 1) =
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-a) * exp (-((c : ℂ) * (s : ℂ))) := by
  have hc0 : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc.ne'
  have hsub := integral_comp_mul_left_Ioi (fun v : ℝ ↦ (v : ℂ) ^ (-a) * exp (-(v : ℂ))) 0 hc
  have hGamma : (∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (-a) * exp (-(v : ℂ))) = Gamma (1 - a) := by
    have ha' : 0 < (1 - a).re := by rw [sub_re, one_re, sub_pos]; exact ha
    rw [← upperIncompleteGamma_zero_right ha', upperIncompleteGamma_eq_integral le_rfl (Or.inl ha')]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [sub_sub_cancel_left]
  have hlhs : (∫ s in Ioi (0 : ℝ), ((c * s : ℝ) : ℂ) ^ (-a) * exp (-((c * s : ℝ) : ℂ))) =
      (c : ℂ) ^ (-a) * ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-a) * exp (-((c : ℂ) * (s : ℂ))) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [ofReal_mul, TauCeti.ofReal_mul_cpow hc.le]; ring
  rw [mul_zero, real_smul, ofReal_inv, hGamma, hlhs] at hsub
  have hmul := congrArg ((c : ℂ) ^ a * ·) hsub
  rw [← mul_assoc, ← cpow_add _ _ hc0, add_neg_cancel, cpow_zero, one_mul, ← mul_assoc,
    ← cpow_neg_one (c : ℂ), ← cpow_add _ _ hc0, ← sub_eq_add_neg, mul_comm] at hmul
  exact hmul.symm

private lemma upperGammaSheet_eq_stieltjes_integral_ofReal_log {a : ℂ} (ha : a.re < 1) {x : ℝ}
    (hx : 0 < x) :
    upperGammaSheet a (Real.log x) =
      exp ((a - 1) * (Real.log x : ℂ) - exp (Real.log x : ℂ)) / Gamma (1 - a) *
        ∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (-a) * Real.exp (-s) / (1 + (s : ℂ) * exp (-(Real.log x : ℂ))) := by
  have hG0 : Gamma (1 - a) ≠ 0 := Gamma_ne_zero fun n h ↦ by
    have := congrArg re h; simp at this; linarith
  have hk := congrArg (Gamma (1 - a) * ·) (upperGammaSheet_eq_kummer_integral_ofReal_log a hx)
  have hexpl : exp (Real.log x : ℂ) = (x : ℂ) := by rw [← ofReal_exp, Real.exp_log hx]
  have hexpl_neg : exp (-(Real.log x : ℂ)) = (x : ℂ)⁻¹ := by rw [exp_neg, hexpl]
  let F : ℝ → ℝ → ℂ := fun u s ↦
    (Real.exp (-u) : ℂ) * ((s : ℂ) ^ (-a) * exp (-((1 + (u : ℂ) / (x : ℂ)) * (s : ℂ))))
  have hf_int : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hcont : ContinuousOn (Function.uncurry F) (Ioi 0 ×ˢ Ioi 0) :=
      ((continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).comp
        continuous_fst).continuousOn.mul ((((continuous_ofReal.comp
        continuous_snd).continuousOn).cpow_const fun _ hp ↦ Or.inl (by simpa using hp.2)).mul
        (continuous_exp.comp (((continuous_const.add ((continuous_ofReal.comp
        continuous_fst).div_const _)).mul (continuous_ofReal.comp continuous_snd)).neg)
        ).continuousOn)
    have hprod := (integrableOn_exp_neg_Ioi 0).mul_prod
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (s := 1 - a.re) (sub_pos.2 ha)
        le_rfl).congr_fun (fun _ _ ↦ by rw [sub_sub_cancel_left]) measurableSet_Ioi)
    rw [Measure.prod_restrict] at hprod ⊢
    refine hprod.mono' (hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with
      p ⟨(hu : 0 < p.1), (hs : 0 < p.2)⟩
    rw [Function.uncurry_apply_pair, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hs, neg_re, norm_exp]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
      rw [← ofReal_div, ← ofReal_one, ← ofReal_add, ← ofReal_mul, ← ofReal_neg, ofReal_re]
      linarith [show 0 ≤ p.1 / x * p.2 by positivity]))
      (Real.rpow_nonneg hs.le _)) (Real.exp_pos _).le
  have hinner : Gamma (1 - a) * ∫ u in Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (1 + (u : ℂ) * exp (-(Real.log x : ℂ))) ^ (a - 1) =
      ∫ u in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F u s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [show (1 + (u : ℂ) * exp (-(Real.log x : ℂ))) ^ (a - 1) =
        ((1 + u / x : ℝ) : ℂ) ^ (a - 1) by rw [hexpl_neg]; congr 1; push_cast; rw [div_eq_mul_inv],
      mul_left_comm, stieltjes_gamma_cpow_eq ha (by positivity), ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by dsimp only [F]; push_cast; rfl
  have hrhs : (∫ s in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), F u s) =
      ∫ s in Ioi (0 : ℝ),
        (s : ℂ) ^ (-a) * Real.exp (-s) / (1 + (s : ℂ) * exp (-(Real.log x : ℂ))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hc : 0 < 1 + s / x := by positivity
    have hfactor : (∫ u in Ioi (0 : ℝ), F u s) =
        (s : ℂ) ^ (-a) * (Real.exp (-s) : ℂ) *
          ∫ u in Ioi (0 : ℝ), (Real.exp (-((1 + s / x) * u)) : ℂ) := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ ?_
      dsimp only [F]; simp only [ofReal_exp]; rw [mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
      congr 2; push_cast; ring
    have hint_re : IntegrableOn (fun u : ℝ ↦ Real.exp (-((1 + s / x) * u))) (Ioi (0 : ℝ)) :=
      (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos (s := 1) (c := 1 + s / x) (a := 0)
        zero_lt_one hc le_rfl).congr_fun
        (fun u _ ↦ by dsimp only; rw [sub_self, Real.rpow_zero, one_mul]) measurableSet_Ioi
    have hcomm := ofRealCLM.integral_comp_comm hint_re
    have hreal : ∫ t in Ioi (0 : ℝ), Real.exp (-((1 + s / x) * t)) = (1 + s / x)⁻¹ := by
      simpa [Real.rpow_neg_one] using Real.integral_Ioi_zero_rpow_mul_exp_neg_mul zero_lt_one hc
    simp only [ofRealCLM_apply] at hcomm
    rw [hfactor, hcomm, hreal, ofReal_inv, hexpl_neg]; push_cast; ring
  rw [hinner, integral_integral_swap hf_int, hrhs] at hk
  rw [div_eq_mul_inv, ← hk, mul_assoc (exp _), ← mul_assoc (Gamma (1 - a))⁻¹,
    inv_mul_cancel₀ hG0, one_mul, ← mul_assoc, ← exp_add,
    show (a - 1) * (Real.log x : ℂ) - exp (Real.log x : ℂ) +
      ((1 - a) * (Real.log x : ℂ) + exp (Real.log x : ℂ)) = 0 by ring, exp_zero, one_mul]

private abbrev slitStrip : Set ℂ := {z : ℂ | |z.im| < Real.pi}

private lemma isOpen_slitStrip : IsOpen slitStrip := by
  rw [show slitStrip = im ⁻¹' Ioo (-Real.pi) Real.pi from by ext; simp [slitStrip, abs_lt] ]
  exact isOpen_Ioo.preimage continuous_im

private lemma differentiableOn_exp_integral_ofReal_add_cpow {g : ℝ → ℂ} (c : ℂ)
    (hg : IntegrableOn (fun t : ℝ ↦ g t * ((t : ℂ) + 1) ^ c) (Ioi (0 : ℝ))) :
    DifferentiableOn ℂ (fun z : ℂ ↦ ∫ t in Ioi (0 : ℝ), g t * ((t : ℂ) + exp z) ^ c) slitStrip :=
  (TauCeti.differentiableOn_integral_mul_ofReal_add_cpow one_mem_slitPlane hg).comp
    differentiable_exp.differentiableOn fun _ hz ↦ exp_mem_slitPlane_of_abs_im_lt_pi hz

private lemma strip_analytic_ext {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f slitStrip)
    (hg : AnalyticOnNhd ℂ g slitStrip) (hreal : ∀ x : ℝ, 0 < x → f (Real.log x) = g (Real.log x))
    {w : ℂ} (hw : |w.im| < Real.pi) : f w = g w := by
  have hS_pre : IsPreconnected slitStrip := by
    simpa [slitStrip, abs_lt, Set.ofPred_and] using ((convex_halfSpace_im_gt (-Real.pi)).inter
      (convex_halfSpace_im_lt Real.pi)).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = g z := by
    have htend : Tendsto (fun n : ℕ ↦ ((Real.log (1 + ((n : ℝ) + 1)⁻¹) : ℝ) : ℂ))
        atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ofReal_ne_zero.2
        (Real.log_pos (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity])).ne'⟩
      have h1 : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa only [add_zero] using tendsto_const_nhds.add
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div _)
      have h3 := continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
      rw [Real.log_one, ofReal_zero] at h3; exact h3.congr fun _ ↦ rfl
    exact htend.frequently
      (Frequently.of_forall fun n ↦ hreal (1 + ((n : ℝ) + 1)⁻¹) (by positivity))
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hS_pre (by simp [slitStrip, Real.pi_pos])
    hfreq hw

/-- Stieltjes integral representation (DLMF 8.6.4): for `a.re < 1` and `|w.im| < π`,
`upperGammaSheet a w =`
`(exp ((a - 1) * w - exp w) / Gamma (1 - a)) *`
`∫ s in Ioi 0, s ^ (-a) * exp (-s) / (1 + s * exp (-w))`. -/
theorem upperGammaSheet_eq_stieltjes_integral {a w : ℂ} (ha : a.re < 1)
    (hw : |w.im| < Real.pi) :
    upperGammaSheet a w =
      Complex.exp ((a - 1) * w - Complex.exp w) / Complex.Gamma (1 - a) *
        ∫ s in Ioi (0 : ℝ),
          (s : ℂ) ^ (-a) * Real.exp (-s) / (1 + (s : ℂ) * Complex.exp (-w)) := by
  let g : ℂ → ℂ := fun z ↦ exp ((a - 1) * z - exp z) / Gamma (1 - a) * (exp z *
    ∫ s in Ioi (0 : ℝ), ((s : ℂ) ^ (-a) * (Real.exp (-s) : ℂ)) * ((s : ℂ) + exp z) ^ (-1 : ℂ))
  have hg_an : AnalyticOnNhd ℂ g slitStrip :=
    ((((differentiable_exp.comp ((differentiable_id.const_mul (a - 1)).sub
      differentiable_exp)).div_const _).differentiableOn).mul
      (differentiable_exp.differentiableOn.mul (differentiableOn_exp_integral_ofReal_add_cpow (-1)
        (stieltjes_integrableOn ha)))).analyticOnNhd isOpen_slitStrip
  have hrhs_eq (z : ℂ) : (exp ((a - 1) * z - exp z) / Gamma (1 - a) *
      ∫ s in Ioi (0 : ℝ), (s : ℂ) ^ (-a) * Real.exp (-s) / (1 + (s : ℂ) * exp (-z))) = g z := by
    dsimp only [g]; congr 1; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [mul_left_comm, stieltjes_integrand_eq, div_eq_mul_inv]
  rw [hrhs_eq w]
  refine strip_analytic_ext
    ((differentiable_upperGammaSheet_right a).differentiableOn.analyticOnNhd isOpen_slitStrip)
    hg_an (fun x hx ↦ by
      rw [← hrhs_eq (Real.log x)]; exact upperGammaSheet_eq_stieltjes_integral_ofReal_log ha hx)
    hw

/-- Kummer integral representation (DLMF 13.4.4 / 8.6.4): for `a.re < 1` and `|w.im| < π`,
`exp ((1 - a) * w + exp w) * upperGammaSheet a w =`
`∫ u in Ioi 0, exp (-u) * (1 + u * exp (-w)) ^ (a - 1)`. -/
theorem upperGammaSheet_eq_kummer_integral {a w : ℂ} (ha : a.re < 1)
    (hw : |w.im| < Real.pi) :
    Complex.exp ((1 - a) * w + Complex.exp w) * upperGammaSheet a w =
      ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (1 + (u : ℂ) * Complex.exp (-w)) ^ (a - 1) := by
  let f : ℂ → ℂ := fun z ↦ exp ((1 - a) * z + exp z) * upperGammaSheet a z
  let g : ℂ → ℂ := fun z ↦ exp ((1 - a) * z) *
    ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) + exp z) ^ (a - 1)
  have hf_an : AnalyticOnNhd ℂ f slitStrip :=
    ((differentiable_exp.comp ((differentiable_id.const_mul (1 - a)).add differentiable_exp)).mul
      (differentiable_upperGammaSheet_right a)).differentiableOn.analyticOnNhd isOpen_slitStrip
  have hg_an : AnalyticOnNhd ℂ g slitStrip :=
    ((differentiable_exp.comp (differentiable_id.const_mul (1 - a))).differentiableOn.mul
      (differentiableOn_exp_integral_ofReal_add_cpow (a - 1)
        (kummer_integrableOn ha))).analyticOnNhd isOpen_slitStrip
  have hrhs_eq (z : ℂ) (hz : |z.im| < Real.pi) :
      (∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (1 + (u : ℂ) * exp (-z)) ^ (a - 1)) = g z := by
    dsimp only [g]; rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [one_add_mul_exp_neg_cpow hu.le (a - 1) hz, show -(z * (a - 1)) = (1 - a) * z by ring]
      ring
  rw [hrhs_eq w hw]
  refine strip_analytic_ext hf_an hg_an (fun x hx ↦ by
    rw [← hrhs_eq (Real.log x) (by simp [Real.pi_pos])]
    exact upperGammaSheet_eq_kummer_integral_ofReal_log a hx) hw

private lemma setIntegral_Ioi_pos_of_continuousOn {f : ℝ → ℝ} (hf_int : IntegrableOn f (Ioi 0))
    (hf_cont : ContinuousOn f (Ioi 0)) (hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hf_pos : 0 < f t₀) : 0 < ∫ t in Ioi (0 : ℝ), f t := by
  have hf_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] f :=
    (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hf_nn)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hf_ae hf_int]
  exact (IsOpen.measure_pos volume (hf_cont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi)
    ⟨t₀, ht₀, hf_pos⟩).trans_le (measure_mono fun _ ⟨ht0, hft⟩ ↦ ⟨ne_of_gt hft, ht0⟩)

private lemma upperGammaSheet_ne_zero_of_lt_one_pos_im {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw0 : 0 < w.im) (hwpi : w.im < Real.pi) : upperGammaSheet (a : ℂ) w ≠ 0 := by
  have hw : |w.im| < Real.pi := abs_lt.2 ⟨by linarith [Real.pi_pos], hwpi⟩
  rw [upperGammaSheet_eq_stieltjes_integral (by rw [ofReal_re]; exact ha) hw]
  have hG0 : Gamma (1 - (a : ℂ)) ≠ 0 := by
    rw [← ofReal_one, ← ofReal_sub, Gamma_ofReal]
    exact ofReal_ne_zero.2 (Real.Gamma_pos_of_pos (sub_pos.2 ha)).ne'
  refine mul_ne_zero (div_ne_zero (exp_ne_zero _) hG0) fun hI ↦ ?_
  let f : ℝ → ℂ := fun s ↦ (s : ℂ) ^ (-(a : ℂ)) * Real.exp (-s) / (1 + (s : ℂ) * exp (-w))
  have hf_int : IntegrableOn f (Ioi (0 : ℝ)) :=
    IntegrableOn.congr_fun (((TauCeti.integrableOn_mul_ofReal_add_cpow_iff one_mem_slitPlane
      (exp_mem_slitPlane_of_abs_im_lt_pi hw) (-1 : ℂ)).1
      (stieltjes_integrableOn (by rw [ofReal_re]; exact ha))).const_mul (exp w))
      (fun s _ ↦ by dsimp only [f]; rw [mul_left_comm, stieltjes_integrand_eq, div_eq_mul_inv])
      measurableSet_Ioi
  have him_eq : (∫ s in Ioi (0 : ℝ), (f s).im) = 0 := by
    have hcomm := imCLM.integral_comp_comm hf_int; rw [hI, map_zero] at hcomm; exact hcomm
  have him_exp : (exp (-w)).im < 0 := by
    simpa [exp_im] using mul_neg_of_pos_of_neg (Real.exp_pos _)
      (neg_lt_zero.2 (Real.sin_pos_of_pos_of_lt_pi hw0 hwpi))
  have him_pos : ∀ s ∈ Ioi (0 : ℝ), 0 < (f s).im := fun s (hs : 0 < s) ↦ by
    have hrpow : (s : ℂ) ^ (-(a : ℂ)) * (Real.exp (-s) : ℂ) =
        ((s ^ (-a) * Real.exp (-s) : ℝ) : ℂ) := by
      rw [← ofReal_neg, ← ofReal_cpow hs.le, ofReal_mul]
    have hden_im : (1 + (s : ℂ) * exp (-w)).im = s * (exp (-w)).im := by simp [mul_im]
    have hden_norm : 0 < normSq (1 + (s : ℂ) * exp (-w)) := by
      rw [normSq_pos]; intro hz0; have := congrArg im hz0; rw [hden_im, zero_im] at this
      linarith [mul_neg_of_pos_of_neg hs him_exp]
    dsimp only [f]; rw [hrpow, div_eq_mul_inv, mul_im, ofReal_im, zero_mul, add_zero, inv_im]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hs _) (Real.exp_pos _))
      (div_pos (by rw [hden_im]; nlinarith) hden_norm)
  have hf_im_cont : ContinuousOn (fun s ↦ (f s).im) (Ioi 0) :=
    continuous_im.continuousOn.comp (ContinuousOn.div
      ((continuousOn_of_forall_continuousAt fun s (hs : 0 < s) ↦
        (continuousAt_cpow_const (ofReal_mem_slitPlane.2 hs)).comp
          continuous_ofReal.continuousAt).mul
        (continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousOn)
      (continuousOn_const.add (continuous_ofReal.continuousOn.mul continuousOn_const))
      fun s (hs : 0 < s) hz0 ↦ (mul_neg_of_pos_of_neg hs him_exp).ne (by
        have h := congrArg im hz0; rwa [add_im, one_im, zero_add, mul_im, ofReal_im, zero_mul,
          add_zero, ofReal_re, zero_im] at h))
      (mapsTo_univ _ _)
  have hpos := setIntegral_Ioi_pos_of_continuousOn (imCLM.integrable_comp hf_int)
    hf_im_cont (fun s hs ↦ (him_pos s hs).le) zero_lt_one (him_pos 1 zero_lt_one)
  simp only [imCLM_apply] at hpos; linarith

/-- Non-vanishing of `upperGammaSheet (a : ℂ) w` on the closed strip `|w.im| ≤ π` for every
real `a < 1`. -/
theorem upperGammaSheet_ne_zero_of_lt_one {a : ℝ} (ha : a < 1) {w : ℂ}
    (hw : |w.im| ≤ Real.pi) : upperGammaSheet (a : ℂ) w ≠ 0 := by
  by_cases hpi : w.im = Real.pi
  · intro h0
    have him := im_exp_neg_pi_I_mul_upperGammaSheet_add_pi_I a (Real.exp_pos w.re)
    rw [Real.log_exp, show (w.re : ℂ) + (Real.pi : ℂ) * I = w from
      Complex.ext (by simp) (by simp [hpi]), h0, mul_zero, zero_im] at him
    exact (div_ne_zero Real.pi_pos.ne' (Real.Gamma_pos_of_pos (sub_pos.2 ha)).ne') him.symm
  · by_cases hnpi : w.im = -Real.pi
    · intro h0
      have him := im_exp_pi_I_mul_upperGammaSheet_sub_pi_I a (Real.exp_pos w.re)
      rw [Real.log_exp, show (w.re : ℂ) - (Real.pi : ℂ) * I = w from
        Complex.ext (by simp) (by simp [hnpi]), h0, mul_zero, zero_im] at him
      exact (neg_ne_zero.2 (div_ne_zero Real.pi_pos.ne'
        (Real.Gamma_pos_of_pos (sub_pos.2 ha)).ne')) him.symm
    · have hw_lt : |w.im| < Real.pi := abs_lt.2 ⟨lt_of_le_of_ne (abs_le.1 hw).1 (Ne.symm hnpi),
        lt_of_le_of_ne (abs_le.1 hw).2 hpi⟩
      by_cases h0 : w.im = 0
      · rw [show w = (Real.log (Real.exp w.re) : ℂ) by
            rw [Real.log_exp]; exact Complex.ext (by simp) (by simp [h0]),
          upperGammaSheet_ofReal_log (a : ℂ) (Real.exp_pos w.re), ← ofReal_upperIncompleteGamma]
        exact ofReal_ne_zero.2 (Real.upperIncompleteGamma_pos_of_pos_right (Real.exp_pos w.re)).ne'
      · rcases lt_or_gt_of_ne h0 with hneg | hpos
        · have hne := upperGammaSheet_ne_zero_of_lt_one_pos_im ha (by rw [conj_im]; linarith)
            (by rw [conj_im]; linarith [(abs_lt.1 hw_lt).1])
          rw [show upperGammaSheet (a : ℂ) (starRingEnd ℂ w) =
            starRingEnd ℂ (upperGammaSheet (a : ℂ) w) by
              simpa only [conj_ofReal] using upperGammaSheet_conj (a : ℂ) w] at hne
          exact fun h0' ↦ hne (by rw [h0', map_zero])
        · exact upperGammaSheet_ne_zero_of_lt_one_pos_im ha hpos (abs_lt.1 hw_lt).2

/-- Strict angular monotonicity of the Kummer-scaled modulus
`θ ↦ ‖exp ((1 - a) * (log s + θ * I) + s * exp (θ * I)) * upperGammaSheet a (log s + θ * I)‖`
on `[0, π]` for every real `a < 1` and `s > 0`. -/
theorem strictMonoOn_norm_scaledUpperGammaSheet {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    StrictMonoOn
      (fun θ : ℝ ↦
        ‖Complex.exp ((1 - (a : ℂ)) * ((Real.log s : ℂ) + (θ : ℂ) * Complex.I) +
            (s : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
          upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (θ : ℂ) * Complex.I)‖)
      (Icc 0 Real.pi) := by
  let w : ℝ → ℂ := fun θ ↦ (Real.log s : ℂ) + (θ : ℂ) * I
  let F : ℂ → ℂ := fun u ↦ exp ((1 - (a : ℂ)) * u + exp u) * upperGammaSheet (a : ℂ) u
  let psi : ℝ → ℝ := fun θ ↦ ‖F (w θ)‖ ^ 2
  have hexpw : ∀ θ : ℝ, exp (w θ) = (s : ℂ) * exp ((θ : ℂ) * I) := fun θ ↦ by
    dsimp only [w]; rw [exp_add, ← ofReal_exp, Real.exp_log hs]
  rw [show (fun θ : ℝ ↦ ‖exp ((1 - (a : ℂ)) * ((Real.log s : ℂ) + (θ : ℂ) * I) +
      (s : ℂ) * exp ((θ : ℂ) * I)) * upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (θ : ℂ) * I)‖) =
      fun θ ↦ ‖F (w θ)‖ from funext fun θ ↦ by dsimp only [F]; rw [← hexpw θ] ]
  have hF_diff : Differentiable ℂ F := (differentiable_exp.comp
    ((differentiable_id.const_mul (1 - (a : ℂ))).add differentiable_exp)).mul
    (differentiable_upperGammaSheet_right (a : ℂ))
  have hw_cont : Continuous w := continuous_const.add (continuous_ofReal.mul continuous_const)
  have hpsi_mono : StrictMonoOn psi (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      (((hF_diff.continuous.comp hw_cont).norm.pow 2).continuousOn) fun θ hθ ↦ ?_
    rw [interior_Icc] at hθ; rcases hθ with ⟨hθ0, hθpi⟩
    let z : ℂ := exp (w θ); let γ : ℂ := F (w θ)
    let γ' : ℂ := ((1 - (a : ℂ) + z) * γ - z) * I
    have hF_deriv : HasDerivAt F ((1 - (a : ℂ) + z) * γ - z) (w θ) := by
      have hlin : HasDerivAt (fun u : ℂ ↦ (1 - (a : ℂ)) * u + exp u) (1 - (a : ℂ) + z) (w θ) := by
        simpa only [id, mul_one] using
          ((hasDerivAt_id (w θ)).const_mul (1 - (a : ℂ))).fun_add (hasDerivAt_exp (w θ))
      refine (hlin.cexp.fun_mul (hasDerivAt_upperGammaSheet (a : ℂ) (w θ))).congr_deriv ?_
      have hcancel : exp ((1 - (a : ℂ)) * w θ + exp (w θ)) *
          exp ((a : ℂ) * w θ - exp (w θ)) = z := by rw [← exp_add]; congr 1; ring
      dsimp only [γ, F, z]; linear_combination -hcancel
    have hw_deriv : HasDerivAt w I θ :=
      ((((hasDerivAt_id' θ).ofReal_comp.mul_const I).const_add (Real.log s : ℂ)).congr_deriv
        (by simp))
    have hγ : HasDerivAt (fun t : ℝ ↦ F (w t)) γ' θ :=
      (hF_deriv.scomp θ hw_deriv).congr_deriv (by dsimp only [γ']; rw [smul_eq_mul]; ring)
    have hpsi_deriv : HasDerivAt psi (2 * (starRingEnd ℂ γ * γ').re) θ := by
      rw [show psi = fun t ↦ (F (w t)).re * (F (w t)).re + (F (w t)).im * (F (w t)).im from
        funext fun t ↦ by dsimp only [psi]; rw [← normSq_eq_norm_sq, normSq_apply] ]
      refine (((reCLM.hasFDerivAt.comp_hasDerivAt θ hγ).fun_mul
        (reCLM.hasFDerivAt.comp_hasDerivAt θ hγ)).fun_add
        ((imCLM.hasFDerivAt.comp_hasDerivAt θ hγ).fun_mul
        (imCLM.hasFDerivAt.comp_hasDerivAt θ hγ))).congr_deriv ?_
      change γ'.re * γ.re + γ.re * γ'.re + (γ'.im * γ.im + γ.im * γ'.im) =
        2 * (starRingEnd ℂ γ * γ').re
      rw [mul_re (starRingEnd ℂ γ) γ', conj_re, conj_im]; ring
    rw [hpsi_deriv.deriv]
    let G : ℂ := exp (-w θ) * γ
    have hγG : γ = z * G := by
      dsimp only [G, z]; rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have hprod_re : (starRingEnd ℂ γ * γ').re = ‖z‖ ^ 2 * (-‖G‖ ^ 2 * z.im - G.im) := by
      have hfac : starRingEnd ℂ γ * γ' = ((‖z‖ ^ 2 : ℝ) : ℂ) *
          (((‖G‖ ^ 2 : ℝ) : ℂ) * ((1 - (a : ℂ) + z) * I) - starRingEnd ℂ G * I) := by
        dsimp only [γ']; rw [hγG, map_mul]
        refine (show (starRingEnd ℂ z * starRingEnd ℂ G) * (((1 - (a : ℂ) + z) * (z * G) - z) * I) =
          (starRingEnd ℂ z * z) * ((starRingEnd ℂ G * G) * ((1 - (a : ℂ) + z) * I) -
            starRingEnd ℂ G * I) by ring).trans ?_
        rw [mul_comm _ z, mul_conj, normSq_eq_norm_sq, mul_comm _ G, mul_conj, normSq_eq_norm_sq]
      rw [hfac, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re, mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, mul_I_re, mul_I_re, conj_im,
        show (1 - (a : ℂ) + z).im = z.im by simp]; ring
    have hw_abs : |(w θ).im| < Real.pi := by simpa [w, abs_of_pos hθ0] using hθpi
    have hz_im : 0 < z.im := by
      simpa [z, hexpw θ, mul_im] using mul_pos hs (Real.sin_pos_of_pos_of_lt_pi hθ0 hθpi)
    let ρ : ℝ → ℝ := fun t ↦ t ^ (-a) * Real.exp (-t) / Real.Gamma (1 - a)
    let h : ℝ → ℂ := fun t ↦ ((t : ℂ) + z)⁻¹
    have hρ_int : IntegrableOn ρ (Ioi 0) :=
      ((Real.integrableOn_rpow_mul_exp_neg_Ioi_of_pos (sub_pos.2 ha) le_rfl).congr_fun
        (fun t _ ↦ by rw [sub_sub_cancel_left]) measurableSet_Ioi).div_const _
    have hρ_one : ∫ t in Ioi (0 : ℝ), ρ t = 1 := by
      have h0 := Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (sub_pos.2 ha) zero_lt_one
      simp only [Real.one_rpow, one_mul, sub_sub_cancel_left] at h0
      rw [integral_div, h0, div_self (Real.Gamma_pos_of_pos (sub_pos.2 ha)).ne']
    have hG_eq : G = ∫ t in Ioi (0 : ℝ), (ρ t : ℂ) * h t := by
      dsimp only [G, γ, F]
      have hpref : exp (-w θ) * exp ((1 - (a : ℂ)) * w θ + exp (w θ)) *
          (exp ((a - 1) * w θ - exp (w θ)) / Gamma (1 - (a : ℂ))) =
          exp (-w θ) / Gamma (1 - (a : ℂ)) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
      rw [upperGammaSheet_eq_stieltjes_integral (by rw [ofReal_re]; exact ha) hw_abs,
        ← mul_assoc, ← mul_assoc, hpref, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hm := congrArg (exp (-w θ) * ·) (stieltjes_integrand_eq (w := w θ) (s := t))
      rw [cpow_neg_one, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hm
      have hr : (ρ t : ℂ) = (t : ℂ) ^ (-(a : ℂ)) * (Real.exp (-t) : ℂ) / Gamma (1 - (a : ℂ)) := by
        dsimp only [ρ]; push_cast
        rw [ofReal_cpow ht.le, ← ofReal_one, ← ofReal_sub, ← Gamma_ofReal]; push_cast; rfl
      dsimp only [h, z]; rw [hr, hm]; ring
    have hh_bdd (t : ℝ) : ‖h t‖ ≤ z.im⁻¹ := (norm_inv _).trans_le (inv_anti₀ hz_im
      (by simpa [abs_of_pos hz_im] using abs_im_le_norm ((t : ℂ) + z)))
    have hh_cont : ContinuousOn h (Ioi 0) :=
      ContinuousOn.inv₀ (continuous_ofReal.continuousOn.add continuousOn_const) fun _ _ h0 ↦ by
        have := congrArg im h0; simp only [add_im, ofReal_im, zero_add, zero_im] at this; linarith
    have hρh_int : IntegrableOn (fun t : ℝ ↦ (ρ t : ℂ) * h t) (Ioi 0) :=
      IntegrableOn.congr_fun ((ofRealCLM.integrable_comp hρ_int).bdd_mul
        (hh_cont.aestronglyMeasurable measurableSet_Ioi) (ae_of_all _ hh_bdd))
        (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
    have hρh2_int : IntegrableOn (fun t : ℝ ↦ ρ t * ‖h t‖ ^ 2) (Ioi 0) :=
      IntegrableOn.congr_fun (hρ_int.bdd_mul (c := z.im⁻¹ ^ 2)
        ((hh_cont.norm.pow 2).aestronglyMeasurable measurableSet_Ioi) (ae_of_all _ fun t ↦ by
          simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)] using
            sq_le_sq' (by linarith [norm_nonneg (h t), inv_pos.2 hz_im]) (hh_bdd t)))
        (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
    have hGim : G.im = -z.im * ∫ t in Ioi (0 : ℝ), ρ t * ‖h t‖ ^ 2 := by
      have hcomm := imCLM.integral_comp_comm hρh_int; rw [← hG_eq, imCLM_apply] at hcomm
      rw [← hcomm, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [imCLM_apply, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]; dsimp only [h]
      rw [inv_im, add_im, ofReal_im, zero_add, normSq_eq_norm_sq, norm_inv, inv_pow]; ring
    have hρdiff_int : IntegrableOn (fun t : ℝ ↦ ρ t * ‖h t - G‖ ^ 2) (Ioi 0) :=
      IntegrableOn.congr_fun (hρ_int.bdd_mul (c := (z.im⁻¹ + ‖G‖) ^ 2)
        (((hh_cont.sub continuousOn_const).norm.pow 2).aestronglyMeasurable measurableSet_Ioi)
        (ae_of_all _ fun t ↦ by
          simpa only [Pi.pow_apply, Pi.sub_apply, Real.norm_of_nonneg (sq_nonneg _)] using
            pow_le_pow_left₀ (norm_nonneg _)
              ((norm_sub_le _ _).trans (by linarith [hh_bdd t])) 2))
        (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi
    have hvar : (∫ t in Ioi (0 : ℝ), ρ t * ‖h t - G‖ ^ 2) =
        (∫ t in Ioi (0 : ℝ), ρ t * ‖h t‖ ^ 2) - ‖G‖ ^ 2 := by
      have hre_int : IntegrableOn (fun t ↦ ρ t * (h t).re) (Ioi 0) := IntegrableOn.congr_fun
        (reCLM.integrable_comp hρh_int) (fun _ _ ↦ by simp [mul_re]) measurableSet_Ioi
      have him_int : IntegrableOn (fun t ↦ ρ t * (h t).im) (Ioi 0) := IntegrableOn.congr_fun
        (imCLM.integrable_comp hρh_int) (fun _ _ ↦ by simp [mul_im]) measurableSet_Ioi
      have hGre : ∫ t in Ioi (0 : ℝ), ρ t * (h t).re = G.re := by
        simpa [mul_re, ← hG_eq] using reCLM.integral_comp_comm hρh_int
      have hGim' : ∫ t in Ioi (0 : ℝ), ρ t * (h t).im = G.im := by
        simpa [mul_im, ← hG_eq] using imCLM.integral_comp_comm hρh_int
      have hsub1 : IntegrableOn (fun t : ℝ ↦ ρ t * ‖h t‖ ^ 2 - 2 * G.re * (ρ t * (h t).re))
          (Ioi 0) := hρh2_int.sub (hre_int.const_mul _)
      have hsub2 : IntegrableOn (fun t : ℝ ↦ ρ t * ‖h t‖ ^ 2 - 2 * G.re * (ρ t * (h t).re) -
          2 * G.im * (ρ t * (h t).im)) (Ioi 0) := hsub1.sub (him_int.const_mul _)
      have h12 : (∫ t in Ioi (0 : ℝ), ρ t * ‖h t‖ ^ 2 - 2 * G.re * (ρ t * (h t).re) -
            2 * G.im * (ρ t * (h t).im) + ‖G‖ ^ 2 * ρ t) =
          (∫ t in Ioi (0 : ℝ), ρ t * ‖h t‖ ^ 2) - 2 * G.re ^ 2 - 2 * G.im ^ 2 + ‖G‖ ^ 2 := by
        rw [integral_add hsub2 (hρ_int.const_mul _), integral_sub hsub1 (him_int.const_mul _),
          integral_sub hρh2_int (hre_int.const_mul _), integral_const_mul, integral_const_mul,
          integral_const_mul, hGre, hGim', hρ_one]; ring
      rw [show (∫ t in Ioi (0 : ℝ), ρ t * ‖h t - G‖ ^ 2) =
          ∫ t in Ioi (0 : ℝ), ρ t * ‖h t‖ ^ 2 - 2 * G.re * (ρ t * (h t).re) -
            2 * G.im * (ρ t * (h t).im) + ‖G‖ ^ 2 * ρ t from
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
          rw [← normSq_eq_norm_sq, normSq_apply, ← normSq_eq_norm_sq, normSq_apply,
            ← normSq_eq_norm_sq, normSq_apply]; simp only [sub_re, sub_im]; ring, h12,
        ← normSq_eq_norm_sq G, normSq_apply]; ring
    have hvar_pos : 0 < ∫ t in Ioi (0 : ℝ), ρ t * ‖h t - G‖ ^ 2 := by
      have hρ_pos : ∀ t : ℝ, 0 < t → 0 < ρ t := fun t ht ↦
        div_pos (mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _))
          (Real.Gamma_pos_of_pos (sub_pos.2 ha))
      have hcont : ContinuousOn (fun t : ℝ ↦ ρ t * ‖h t - G‖ ^ 2) (Ioi 0) :=
        (ContinuousOn.div_const ((continuousOn_of_forall_continuousAt fun t (ht : 0 < t) ↦
          Real.continuousAt_rpow_const t (-a) (Or.inl ht.ne')).mul
          (Real.continuous_exp.comp continuous_neg).continuousOn) _).mul
          ((hh_cont.sub continuousOn_const).norm.pow 2)
      obtain ⟨t₀, ht₀, ht₀_ne⟩ : ∃ t₀ : ℝ, 0 < t₀ ∧ h t₀ ≠ G := by
        by_contra hall; push Not at hall
        have h12 : ((1 : ℝ) : ℂ) + z = ((2 : ℝ) : ℂ) + z :=
          inv_injective ((hall 1 zero_lt_one).trans (hall 2 (by norm_num)).symm)
        exact absurd (ofReal_injective (add_right_cancel h12)) (by norm_num)
      exact setIntegral_Ioi_pos_of_continuousOn hρdiff_int hcont
        (fun t ht ↦ mul_nonneg (hρ_pos t ht).le (sq_nonneg _)) ht₀
        (mul_pos (hρ_pos t₀ ht₀) (sq_pos_of_pos (norm_sub_pos_iff.2 ht₀_ne)))
    rw [hprod_re, hGim,
      show ‖z‖ ^ 2 * (-‖G‖ ^ 2 * z.im - -z.im * ∫ t in Ioi (0 : ℝ), ρ t * ‖h t‖ ^ 2) =
        ‖z‖ ^ 2 * z.im * ∫ t in Ioi (0 : ℝ), ρ t * ‖h t - G‖ ^ 2 by rw [hvar]; ring]
    exact mul_pos two_pos (mul_pos (mul_pos (sq_pos_iff.2 (norm_ne_zero_iff.2
      (exp_ne_zero _))) hz_im) hvar_pos)
  exact fun _ hθ₁ _ hθ₂ hlt ↦ (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hpsi_mono hθ₁ hθ₂ hlt)

end Complex

end
