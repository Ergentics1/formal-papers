module

public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGamma
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.IncompleteGammaDeriv

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-!
# Complex-Order Exponential Integrals $E_\nu(z)$ and Incomplete Gamma Order Derivatives

This module develops the generalized complex-order exponential integral $E_\nu(z)$ for arbitrary
complex order $\nu \in \mathbb{C}$ and complex argument $z \in \mathbb{C}$, together with the
complex shape-parameter derivative $\frac{\partial}{\partial a} \Gamma(a, z)$ of the complex
upper incomplete Gamma function `Complex.incompleteGamma`:

- **Definition and special values**: $E_\nu(z) \coloneqq z^{\nu - 1} \Gamma(1 - \nu, z)$,
  recovering $E_1(z)$ (`Complex.expIntegralE1`) at $\nu = 1$ and $e^{-z}/z$ at $\nu = 0$ for all
  $z \ne 0$.
- **Right-half-plane integral and real-argument bridge**: analytic continuation of the Laplace
  tail integral $E_\nu(z) = \int_1^\infty t^{-\nu} e^{-z t}\,dt$ for $\mathrm{Re}(z) > 0$,
  agreeing with `Complex.expIntegralTail ν x` on $x \in (0, \infty)$.
- **Recurrence and holomorphicity**: the global recurrence $z E_\nu(z) + \nu E_{\nu + 1}(z) =
  e^{-z}$ for $z \ne 0$, slit-plane holomorphicity in $z$ with derivative
  $\frac{\partial}{\partial z} E_\nu(z) = -E_{\nu - 1}(z)$, and entirety in $\nu \in \mathbb{C}$
  for every fixed $z \ne 0$.
- **Order derivative of $\Gamma(a, z)$**: Lebesgue integrability of
  $(\log t)\, t^{a - 1} e^{-z t}$ on $(1, \infty)$ and differentiation under the integral sign for
  $\mathrm{Re}(z) > 0$, compatibility with `Real.upperIncompleteGamma` on $x > 0$, and the
  exact closed form $\left.\frac{\partial}{\partial w}\Gamma(w, z)\right|_{w = 1} =
  (\log z)\, e^{-z} + E_1(z)$ valid for every $z \ne 0$.

All results in this module are proved under standard Lean axioms with zero external axioms or
placeholders.

## Main declarations

- `Complex.expIntegralE`, `Complex.expIntegralE_def`, `Complex.expIntegralE_apply`:
  definition and unfolding API for $E_\nu(z)$.
- `Complex.expIntegralE_one_left`, `Complex.expIntegralE_zero_left`: special orders $\nu = 1$
  and $\nu = 0$ for $z \ne 0$.
- `Complex.expIntegralE_eq_integral_Ioi`, `Complex.expIntegralE_ofReal_pos`: Laplace tail
  integral representation for $\mathrm{Re}(z) > 0$ and agreement with `Complex.expIntegralTail`.
- `Complex.expIntegralE_recurrence`, `Complex.hasDerivAt_expIntegralE_right`,
  `Complex.differentiableOn_expIntegralE_right`, `Complex.differentiable_expIntegralE_left`:
  global recurrence, slit-plane holomorphicity in $z$, and entirety in $\nu$.
- `Complex.integrableOn_log_mul_cpow_mul_exp_neg_Ioi`,
  `Complex.hasDerivAt_incompleteGamma_left_integral`,
  `Complex.deriv_incompleteGamma_left_eq_integral`,
  `Complex.deriv_incompleteGamma_left_ofReal_eq`,
  `Complex.deriv_incompleteGamma_left_one_eq_log_add_expIntegralE1`:
  order-parameter integrability and derivative formulas for `Complex.incompleteGamma`.
- Concrete witnesses: `Complex.expIntegralE_one_one`, `Complex.expIntegralE_two_one`,
  `Complex.deriv_incompleteGamma_left_one_one`.
-/

public section

namespace Complex

open Filter MeasureTheory Set
open scoped Topology

/-! ### Definition and Core Properties of $E_\nu(z)$ -/

/-- The generalized complex-order exponential integral $E_\nu(z)$, defined for arbitrary complex
order $\nu \in \mathbb{C}$ and argument $z \in \mathbb{C}$ by
$E_\nu(z) = z^{\nu - 1} \Gamma(1 - \nu, z)$. -/
noncomputable def expIntegralE (ν z : ℂ) : ℂ :=
  z ^ (ν - 1) * Complex.incompleteGamma (1 - ν) z

/-- Definitional unfolding lemma for `Complex.expIntegralE`. -/
theorem expIntegralE_def :
    expIntegralE = fun ν z : ℂ ↦ z ^ (ν - 1) * Complex.incompleteGamma (1 - ν) z := by
  rfl

/-- Pointwise evaluation of `Complex.expIntegralE`. -/
@[simp, grind =]
theorem expIntegralE_apply (ν z : ℂ) :
    expIntegralE ν z = z ^ (ν - 1) * Complex.incompleteGamma (1 - ν) z := by
  rfl

/-- At order $\nu = 1$ and $z \ne 0$, `Complex.expIntegralE 1 z` equals
`Complex.expIntegralE1 z`. -/
theorem expIntegralE_one_left {z : ℂ} (hz : z ≠ 0) :
    expIntegralE 1 z = Complex.expIntegralE1 z := by
  rw [expIntegralE_apply, sub_self, Complex.cpow_zero, one_mul,
    Complex.incompleteGamma_zero_left hz]

/-- At order $\nu = 0$ and $z \ne 0$, `Complex.expIntegralE 0 z` equals $e^{-z} / z$. -/
theorem expIntegralE_zero_left {z : ℂ} (hz : z ≠ 0) :
    expIntegralE 0 z = Complex.exp (-z) / z := by
  rw [expIntegralE_apply, zero_sub, sub_zero, Complex.cpow_neg_one,
    Complex.incompleteGamma_one_left z]
  field_simp [hz]

/-- Right-half-plane Laplace integral representation valid for every $\nu \in \mathbb{C}$ and
$\mathrm{Re}(z) > 0$:
$$E_\nu(z) = \int_1^\infty t^{-\nu} e^{-z t}\,dt.$$ -/
theorem expIntegralE_eq_integral_Ioi (ν : ℂ) {z : ℂ} (hz : 0 < z.re) :
    expIntegralE ν z =
      ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-ν) * Complex.exp (-z * (t : ℂ)) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_re] at hz
    exact lt_irrefl 0 hz
  rw [expIntegralE_apply, Complex.incompleteGamma_eq_cpow_mul_integral (1 - ν) hz, ← mul_assoc,
    ← Complex.cpow_add (ν - 1) (1 - ν) hz0, show (ν - 1) + (1 - ν) = 0 by ring,
    Complex.cpow_zero, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [show (1 - ν) - 1 = -ν by ring]

/-- For every complex order $\nu \in \mathbb{C}$ and positive real $x > 0$,
`Complex.expIntegralE ν (x : ℂ)` coincides with `Complex.expIntegralTail ν x`. -/
theorem expIntegralE_ofReal_pos (ν : ℂ) {x : ℝ} (hx : 0 < x) :
    expIntegralE ν (x : ℂ) = Complex.expIntegralTail ν x := by
  rw [expIntegralE_eq_integral_Ioi ν (by simpa using hx), Complex.expIntegralTail_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [neg_mul]

/-- Global recurrence for the complex-order exponential integral: for every $\nu \in \mathbb{C}$
and $z \ne 0$,
$$z E_\nu(z) + \nu E_{\nu + 1}(z) = e^{-z}.$$ -/
theorem expIntegralE_recurrence (ν : ℂ) {z : ℂ} (hz : z ≠ 0) :
    z * expIntegralE ν z + ν * expIntegralE (ν + 1) z = Complex.exp (-z) := by
  have hrec := Complex.incompleteGamma_add_one (-ν) hz
  rw [show -ν + 1 = 1 - ν by ring] at hrec
  have hpow1 : z * z ^ (ν - 1) = z ^ ν := by
    conv_rhs =>
      rw [show ν = 1 + (ν - 1) by ring, Complex.cpow_add 1 (ν - 1) hz, Complex.cpow_one]
  have hpow2 : z ^ ν * z ^ (-ν) = 1 := by
    rw [← Complex.cpow_add ν (-ν) hz, add_neg_cancel, Complex.cpow_zero]
  rw [expIntegralE_apply, expIntegralE_apply, show (ν + 1) - 1 = ν by ring,
    show 1 - (ν + 1) = -ν by ring, hrec]
  calc
    z * (z ^ (ν - 1) * (-ν * Complex.incompleteGamma (-ν) z + z ^ (-ν) * Complex.exp (-z))) +
        ν * (z ^ ν * Complex.incompleteGamma (-ν) z)
      = (z * z ^ (ν - 1)) *
          (-ν * Complex.incompleteGamma (-ν) z + z ^ (-ν) * Complex.exp (-z)) +
          ν * (z ^ ν * Complex.incompleteGamma (-ν) z) := by ring
    _ = z ^ ν * (-ν * Complex.incompleteGamma (-ν) z + z ^ (-ν) * Complex.exp (-z)) +
          ν * (z ^ ν * Complex.incompleteGamma (-ν) z) := by rw [hpow1]
    _ = (z ^ ν * z ^ (-ν)) * Complex.exp (-z) := by ring
    _ = Complex.exp (-z) := by rw [hpow2, one_mul]

/-- Complex derivative of $E_\nu(z)$ in the argument on `Complex.slitPlane`:
$$\frac{\partial}{\partial z} E_\nu(z) = -E_{\nu - 1}(z).$$ -/
theorem hasDerivAt_expIntegralE_right (ν : ℂ) {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (expIntegralE ν) (-expIntegralE (ν - 1) z) z := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have hcpow : HasDerivAt (fun w : ℂ ↦ w ^ (ν - 1)) ((ν - 1) * z ^ (ν - 1 - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const hz
  have hgamma :
      HasDerivAt (Complex.incompleteGamma (1 - ν)) (-(z ^ ((1 - ν) - 1) * Complex.exp (-z))) z :=
    Complex.hasDerivAt_incompleteGamma_right (1 - ν) hz
  have hprod := hcpow.fun_mul hgamma
  have heq : (fun w : ℂ ↦ w ^ (ν - 1) * Complex.incompleteGamma (1 - ν) w) = expIntegralE ν := by
    ext w
    exact (expIntegralE_apply ν w).symm
  rw [heq] at hprod
  refine hprod.congr_deriv ?_
  have hrec := Complex.incompleteGamma_add_one (1 - ν) hz0
  have hpow1 : z ^ (ν - 1) * z ^ ((1 - ν) - 1) = z ^ (-1 : ℂ) := by
    rw [← Complex.cpow_add _ _ hz0]
    congr 1
    ring
  have hpow2 : z ^ (ν - 1 - 1) * z ^ (1 - ν) = z ^ (-1 : ℂ) := by
    rw [← Complex.cpow_add _ _ hz0]
    congr 1
    ring
  rw [expIntegralE_apply, show 1 - (ν - 1) = (1 - ν) + 1 by ring, hrec]
  calc
    (ν - 1) * z ^ (ν - 1 - 1) * Complex.incompleteGamma (1 - ν) z +
        z ^ (ν - 1) * -(z ^ ((1 - ν) - 1) * Complex.exp (-z))
      = (ν - 1) * z ^ (ν - 1 - 1) * Complex.incompleteGamma (1 - ν) z -
          (z ^ (ν - 1) * z ^ ((1 - ν) - 1)) * Complex.exp (-z) := by ring
    _ = (ν - 1) * z ^ (ν - 1 - 1) * Complex.incompleteGamma (1 - ν) z -
          (z ^ (ν - 1 - 1) * z ^ (1 - ν)) * Complex.exp (-z) := by rw [hpow1, hpow2]
    _ = -(z ^ (ν - 1 - 1) * ((1 - ν) * Complex.incompleteGamma (1 - ν) z +
          z ^ (1 - ν) * Complex.exp (-z))) := by ring

/-- For every $\nu \in \mathbb{C}$, $z \mapsto E_\nu(z)$ is holomorphic on `Complex.slitPlane`. -/
theorem differentiableOn_expIntegralE_right (ν : ℂ) :
    DifferentiableOn ℂ (expIntegralE ν) slitPlane :=
  fun _ hz ↦ (hasDerivAt_expIntegralE_right ν hz).differentiableAt.differentiableWithinAt

/-- For every fixed nonzero $z \ne 0$, $\nu \mapsto E_\nu(z)$ is entire on $\mathbb{C}$. -/
theorem differentiable_expIntegralE_left {z : ℂ} (hz : z ≠ 0) :
    Differentiable ℂ (fun ν ↦ expIntegralE ν z) := by
  have heq : (fun ν : ℂ ↦ expIntegralE ν z) =
      fun ν ↦ z ^ (ν - 1) * Complex.incompleteGamma (1 - ν) z := by
    ext ν
    exact expIntegralE_apply ν z
  rw [heq]
  have hcpow : Differentiable ℂ (fun ν : ℂ ↦ z ^ (ν - 1)) := fun ν ↦
    (((Complex.hasStrictDerivAt_const_cpow (Or.inl hz)).hasDerivAt).differentiableAt).comp ν
      (differentiableAt_id.sub_const 1)
  have hgamma : Differentiable ℂ (fun ν ↦ Complex.incompleteGamma (1 - ν) z) :=
    (Complex.differentiable_incompleteGamma_left hz).comp
      ((differentiable_const (1 : ℂ)).sub differentiable_id)
  exact hcpow.mul hgamma

/-! ### Complex Order Derivative of `Complex.incompleteGamma` -/

private lemma continuousOn_log_mul_cpow_mul_exp_neg (a z : ℂ) :
    ContinuousOn
      (fun t : ℝ ↦ (Real.log t : ℂ) * (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)))
      (Ioi (1 : ℝ)) := by
  refine ((continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦ ?_).mul
    (continuousOn_of_forall_continuousAt fun t (ht : 1 < t) ↦ ?_)).mul
    (continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousOn
  · exact (continuous_ofReal.continuousAt (x := Real.log t)).comp
      (Real.continuousAt_log (zero_lt_one.trans ht).ne')
  · exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr (zero_lt_one.trans ht))).comp
      continuous_ofReal.continuousAt

/-- Lebesgue integrability of the order-differentiated Laplace kernel
$t \mapsto (\log t)\, t^{a - 1} e^{-z t}$ on $(1, \infty)$ for every $a \in \mathbb{C}$ and
$\mathrm{Re}(z) > 0$. -/
theorem integrableOn_log_mul_cpow_mul_exp_neg_Ioi (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.log t : ℂ) * (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)))
      (Set.Ioi (1 : ℝ)) := by
  refine (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re + 1) hz zero_lt_one).mono'
    ((continuousOn_log_mul_cpow_mul_exp_neg a z).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
  have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
  rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hlog_nn,
    Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, Complex.norm_exp, mul_re, neg_re,
    neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
  have hmul : t * t ^ (a.re - 1) = t ^ (a.re + 1 - 1) := by
    rw [add_sub_cancel_right]
    calc
      t * t ^ (a.re - 1) = t ^ (1 : ℝ) * t ^ (a.re - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (a.re - 1)) := (Real.rpow_add ht0 1 (a.re - 1)).symm
      _ = t ^ a.re := by ring_nf
  rw [← hmul, mul_assoc, ← mul_assoc (Real.log t)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg ht0.le _)) (Real.exp_nonneg _)

/-- Complex order derivative of `Complex.incompleteGamma` on the right half-plane
$\mathrm{Re}(z) > 0$ via differentiation under the Laplace tail integral:
$$\frac{\partial}{\partial a}\Gamma(a, z) = (\log z)\,\Gamma(a, z) +
z^a \int_1^\infty (\log t)\, t^{a - 1} e^{-z t}\,dt.$$ -/
theorem hasDerivAt_incompleteGamma_left_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun w : ℂ ↦ Complex.incompleteGamma w z)
      (Complex.log z * Complex.incompleteGamma a z +
        z ^ a *
          ∫ t in Set.Ioi (1 : ℝ),
            (Real.log t : ℂ) * (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)))
      a := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, zero_re] at hz
    exact lt_irrefl 0 hz
  let F : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))
  let F' : ℂ → ℝ → ℂ :=
    fun w t ↦ (Real.log t : ℂ) * (t : ℂ) ^ (w - 1) * Complex.exp (-z * (t : ℂ))
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) (volume.restrict (Ioi (1 : ℝ))) :=
    fun w ↦
      (PaperLib.IncompleteGamma.integrableOn_cpow_mul_exp_neg_mul_Ioi_one w hz).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' a) (volume.restrict (Ioi (1 : ℝ))) :=
    (integrableOn_log_mul_cpow_mul_exp_neg_Ioi a hz).aestronglyMeasurable
  have hbound : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball a 1, ‖F' w t‖ ≤ t ^ ((a.re + 2) - 1) * Real.exp (-(z.re * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w hw
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hw_re : w.re ≤ a.re + 1 := by
      have hdist : ‖w - a‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have habs : |w.re - a.re| ≤ ‖w - a‖ := by
        simpa [sub_re] using Complex.abs_re_le_norm (w - a)
      linarith [(abs_le.mp (habs.trans hdist.le)).2]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hlog_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht0).trans (by linarith)
    dsimp only [F']
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hlog_nn,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, sub_re, one_re, Complex.norm_exp, mul_re, neg_re,
      neg_im, ofReal_re, ofReal_im, mul_zero, sub_zero, neg_mul]
    have hrpow : t ^ (w.re - 1) ≤ t ^ a.re := by
      refine Real.rpow_le_rpow_of_exponent_le ht.le ?_
      linarith
    have hmul : t * t ^ a.re = t ^ (a.re + 2 - 1) := by
      calc
        t * t ^ a.re = t ^ (1 : ℝ) * t ^ a.re := by rw [Real.rpow_one]
        _ = t ^ (1 + a.re) := (Real.rpow_add ht0 1 a.re).symm
        _ = t ^ (a.re + 2 - 1) := by ring_nf
    rw [← hmul, mul_assoc, ← mul_assoc (Real.log t)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hlog_le hrpow (Real.rpow_nonneg ht0.le _) ht0.le) (Real.exp_nonneg _)
  have hdiff : ∀ᵐ t ∂(volume.restrict (Ioi (1 : ℝ))),
      ∀ w ∈ Metric.ball a 1, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t) w _
    have ht0 : 0 < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0.ne'
    have hpow := ((Complex.hasStrictDerivAt_const_cpow (Or.inl htC)).hasDerivAt).comp w
      ((hasDerivAt_id w).sub_const (1 : ℂ))
    refine (hpow.mul_const (Complex.exp (-z * (t : ℂ)))).congr_deriv ?_
    dsimp only [F']
    rw [← Complex.ofReal_log ht0.le]
    simp only [id_eq]
    ring
  have hJ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a zero_lt_one)
      (Eventually.of_forall hF_meas)
      (PaperLib.IncompleteGamma.integrableOn_cpow_mul_exp_neg_mul_Ioi_one a hz)
      hF'_meas hbound (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := a.re + 2) hz zero_lt_one)
      hdiff).2
  have hcpow : HasDerivAt (fun w : ℂ ↦ z ^ w) (z ^ a * Complex.log z) a :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hz0)).hasDerivAt
  have heq : (fun w : ℂ ↦ Complex.incompleteGamma w z) =
      fun w : ℂ ↦ z ^ w * ∫ t in Set.Ioi (1 : ℝ), F w t := by
    ext w
    exact Complex.incompleteGamma_eq_cpow_mul_integral w hz
  rw [heq]
  refine (hcpow.fun_mul hJ).congr_deriv ?_
  rw [Complex.incompleteGamma_eq_cpow_mul_integral a hz]
  dsimp only [F, F']
  ring

/-- Derivative formula for `fun w ↦ Complex.incompleteGamma w z` at any $a \in \mathbb{C}$ when
$\mathrm{Re}(z) > 0$. -/
theorem deriv_incompleteGamma_left_eq_integral (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    deriv (fun w : ℂ ↦ Complex.incompleteGamma w z) a =
      Complex.log z * Complex.incompleteGamma a z +
        z ^ a *
          ∫ t in Set.Ioi (1 : ℝ),
            (Real.log t : ℂ) * (t : ℂ) ^ (a - 1) * Complex.exp (-z * (t : ℂ)) :=
  (hasDerivAt_incompleteGamma_left_integral a hz).deriv

/-- Compatibility of the complex order derivative of `Complex.incompleteGamma` with the real
shape-parameter derivative of `Real.upperIncompleteGamma` for every $s \in \mathbb{R}$ and
$x > 0$. -/
theorem deriv_incompleteGamma_left_ofReal_eq (s : ℝ) {x : ℝ} (hx : 0 < x) :
    deriv (fun w : ℂ ↦ Complex.incompleteGamma w (x : ℂ)) (s : ℂ) =
      ((deriv (fun r : ℝ ↦ Real.upperIncompleteGamma r x) s : ℝ) : ℂ) := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hc :
      HasDerivAt (fun w : ℂ ↦ Complex.incompleteGamma w (x : ℂ))
        (deriv (fun w : ℂ ↦ Complex.incompleteGamma w (x : ℂ)) (s : ℂ)) (s : ℂ) :=
    (Complex.differentiable_incompleteGamma_left hxC (s : ℂ)).hasDerivAt
  have hr := ((Real.differentiableAt_upperIncompleteGamma_left s hx).hasDerivAt).ofReal_comp
  have heq : (fun r : ℝ ↦ Complex.incompleteGamma (r : ℂ) (x : ℂ)) =
      fun r : ℝ ↦ (Real.upperIncompleteGamma r x : ℂ) := by
    ext r
    exact Complex.incompleteGamma_ofReal_eq r hx.le
  exact hc.comp_ofReal.unique
    (hr.congr_of_eventuallyEq (Eventually.of_forall (congr_fun heq)))

/-- Exact closed form for the order derivative of `Complex.incompleteGamma` at $a = 1$ for every
nonzero complex argument $z \ne 0$:
$$\left.\frac{\partial}{\partial w}\Gamma(w, z)\right|_{w = 1} =
(\log z)\,e^{-z} + E_1(z).$$ -/
theorem deriv_incompleteGamma_left_one_eq_log_add_expIntegralE1 {z : ℂ} (hz : z ≠ 0) :
    deriv (fun w : ℂ ↦ Complex.incompleteGamma w z) 1 =
      Complex.log z * Complex.exp (-z) + Complex.expIntegralE1 z := by
  let U : Set ℂ := Metric.ball (1 : ℂ) (1 / 2)
  let F : ℕ → ℂ → ℂ := fun k w ↦ (-z) ^ k / ((k.factorial : ℂ) * (w + (k : ℂ)))
  let H : ℂ → ℂ := fun w ↦ ∑' k : ℕ, F k w
  have h1U : (1 : ℂ) ∈ U := Metric.mem_ball_self (by norm_num)
  have hre : ∀ w ∈ U, (1 / 2 : ℝ) < w.re := by
    intro w hw
    have hdist : ‖w - 1‖ < 1 / 2 := by simpa [U, dist_eq_norm] using Metric.mem_ball.mp hw
    have habs : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa [sub_re, one_re] using Complex.abs_re_le_norm (w - 1)
    linarith [(abs_lt.mp (habs.trans_lt hdist)).1]
  have hden_lb : ∀ (k : ℕ) (w : ℂ), w ∈ U → (1 / 2 : ℝ) ≤ ‖w + (k : ℂ)‖ := by
    intro k w hw
    have hw_re := hre w hw
    have hk_re : (1 / 2 : ℝ) ≤ (w + (k : ℂ)).re := by
      rw [add_re, natCast_re]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have habs : |(w + (k : ℂ)).re| ≤ ‖w + (k : ℂ)‖ := Complex.abs_re_le_norm _
    exact hk_re.trans ((le_abs_self _).trans habs)
  have hden_ne : ∀ (k : ℕ) (w : ℂ), w ∈ U → w + (k : ℂ) ≠ 0 := by
    intro k w hw h0
    have hlb := hden_lb k w hw
    rw [h0, norm_zero] at hlb
    linarith
  have hF_diff : ∀ k : ℕ, DifferentiableOn ℂ (F k) U := by
    intro k
    refine DifferentiableOn.div (differentiableOn_const _)
      (differentiableOn_const _ |>.mul (differentiableOn_id.add (differentiableOn_const _)))
      fun w hw ↦ ?_
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) (hden_ne k w hw)
  let u : ℕ → ℝ := fun k ↦ 2 * ‖z‖ ^ k / (k.factorial : ℝ)
  have hu : Summable u := by
    have hs := (Real.summable_pow_div_factorial ‖z‖).mul_left 2
    simpa [u, mul_div_assoc] using hs
  have hF_bound : ∀ (k : ℕ) (w : ℂ), w ∈ U → ‖F k w‖ ≤ u k := by
    intro k w hw
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hden := hden_lb k w hw
    dsimp only [F, u]
    rw [norm_div, norm_pow, norm_neg, norm_mul, Complex.norm_natCast, div_eq_mul_inv,
      mul_inv_rev, mul_comm ‖w + (k : ℂ)‖⁻¹]
    calc
      ‖z‖ ^ k * ((k.factorial : ℝ)⁻¹ * ‖w + (k : ℂ)‖⁻¹)
        ≤ ‖z‖ ^ k * ((k.factorial : ℝ)⁻¹ * 2) := by
          gcongr
          rw [inv_le_iff_one_le_mul₀ (by linarith)]
          linarith
      _ = 2 * ‖z‖ ^ k / (k.factorial : ℝ) := by ring
  have hH_diff_on : DifferentiableOn ℂ H U :=
    Complex.differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball hF_bound
  have hH_diff : DifferentiableAt ℂ H 1 :=
    hH_diff_on.differentiableAt (Metric.isOpen_ball.mem_nhds h1U)
  have hH_hasSum : HasSum (fun k : ℕ ↦ deriv (F k) 1) (deriv H 1) :=
    Complex.hasSum_deriv_of_summable_norm hu hF_diff Metric.isOpen_ball hF_bound h1U
  have hFk_deriv : ∀ k : ℕ,
      deriv (F k) 1 = -((-z) ^ k / ((k.factorial : ℂ) * ((k + 1 : ℕ) : ℂ) ^ 2)) := by
    intro k
    have hfac_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hden1 : (k.factorial : ℂ) * (1 + (k : ℂ)) ≠ 0 := by
      rw [show (1 : ℂ) + (k : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring]
      exact mul_ne_zero hfac_ne hk1_ne
    have hd_den :
        HasDerivAt (fun w : ℂ ↦ (k.factorial : ℂ) * (w + (k : ℂ))) (k.factorial : ℂ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).add_const (k : ℂ)).const_mul (k.factorial : ℂ)
    have hd_Fk : HasDerivAt (F k)
        (-((-z) ^ k) * (k.factorial : ℂ) / ((k.factorial : ℂ) * (1 + (k : ℂ))) ^ 2) 1 := by
      simpa [F] using (hasDerivAt_const (1 : ℂ) ((-z) ^ k)).fun_div hd_den hden1
    rw [hd_Fk.deriv, show (1 : ℂ) + (k : ℂ) = ((k + 1 : ℕ) : ℂ) by push_cast; ring]
    field_simp [hfac_ne, hk1_ne]
  have hH_val : H 1 = (1 - Complex.exp (-z)) / z := by
    have hne : ∀ n : ℕ, (1 : ℂ) ≠ -(n : ℂ) := fun n hn ↦ by
      have hre1 := hre 1 h1U
      rw [hn, neg_re, natCast_re] at hre1
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hsum := (Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast hne z).mul_left
      (Complex.Gamma 1)
    have hsum' : HasSum (fun k : ℕ ↦ F k 1)
        (Complex.Gamma 1 * Complex.tricomiIncompleteGamma 1 z) := by
      refine hsum.congr_fun fun k ↦ ?_
      dsimp only [F]
      rw [← mul_assoc, Complex.Gamma_one, inv_one, one_mul, one_mul]
    rw [show H 1 = ∑' k : ℕ, F k 1 from rfl, hsum'.tsum_eq, Complex.Gamma_one, one_mul,
      Complex.tricomiIncompleteGamma_one_left hz]
  have hev : (fun w : ℂ ↦ Complex.incompleteGamma w z) =ᶠ[𝓝 1]
      fun w : ℂ ↦ Complex.Gamma w - z ^ w * H w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds h1U] with w hw
    have hw_ne : ∀ n : ℕ, w ≠ -(n : ℂ) := fun n hn ↦ by
      have hrew := hre w hw
      rw [hn, neg_re, natCast_re] at hrew
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hG_ne : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero hw_ne
    have hsum := (Complex.hasSum_tricomiIncompleteGamma_of_ne_neg_natCast hw_ne z).mul_left
      (Complex.Gamma w)
    have hsum' : HasSum (fun k : ℕ ↦ F k w)
        (Complex.Gamma w * Complex.tricomiIncompleteGamma w z) := by
      refine hsum.congr_fun fun k ↦ ?_
      dsimp only [F]
      rw [← mul_assoc, mul_inv_cancel₀ hG_ne, one_mul]
    rw [Complex.incompleteGamma_of_ne_neg_nat hz hw_ne, mul_sub, mul_one,
      show Complex.Gamma w * (z ^ w * Complex.tricomiIncompleteGamma w z) =
        z ^ w * (Complex.Gamma w * Complex.tricomiIncompleteGamma w z) by ring,
      ← hsum'.tsum_eq]
  have hG1 : HasDerivAt Complex.Gamma (-(Real.eulerMascheroniConstant : ℂ)) 1 :=
    Complex.hasDerivAt_Gamma_one
  have hcpow : HasDerivAt (fun w : ℂ ↦ z ^ w) (z ^ (1 : ℂ) * Complex.log z) 1 :=
    (Complex.hasStrictDerivAt_const_cpow (Or.inl hz)).hasDerivAt
  have hcomb : HasDerivAt (fun w : ℂ ↦ Complex.Gamma w - z ^ w * H w)
      (-(Real.eulerMascheroniConstant : ℂ) -
        ((z ^ (1 : ℂ) * Complex.log z) * H 1 + z ^ (1 : ℂ) * deriv H 1)) 1 :=
    hG1.fun_sub (hcpow.fun_mul hH_diff.hasDerivAt)
  have hd_inc := hcomb.congr_of_eventuallyEq hev
  have hz_sum :
      HasSum
        (fun k : ℕ ↦ (-1 : ℂ) ^ k * z ^ (k + 1) / (((k + 1 : ℕ) : ℂ) * ((k + 1).factorial : ℂ)))
        (-(z * deriv H 1)) := by
    refine ((hH_hasSum.mul_left z).neg).congr_fun fun k ↦ ?_
    rw [hFk_deriv k]
    have hfac : ((k + 1).factorial : ℂ) = ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ k
    have hk_fac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hk1_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [hfac, neg_pow, pow_succ']
    field_simp [hk_fac, hk1_ne]
    ring
  rw [hd_inc.deriv, Complex.cpow_one, hH_val, Complex.expIntegralE1_eq_tsum z, hz_sum.tsum_eq]
  field_simp [hz]
  ring

/-! ### Concrete Evaluation Witnesses -/

/-- Concrete evaluation witness at order $\nu = 1$ and $z = 1$:
`expIntegralE 1 1 = Complex.expIntegralE1 1`. -/
theorem expIntegralE_one_one : expIntegralE 1 1 = Complex.expIntegralE1 1 :=
  expIntegralE_one_left one_ne_zero

/-- Concrete evaluation witness at order $\nu = 2$ and $z = 1$:
`expIntegralE 2 1 = Complex.exp (-1) - Complex.expIntegralE1 1`. -/
theorem expIntegralE_two_one : expIntegralE 2 1 = Complex.exp (-1) - Complex.expIntegralE1 1 := by
  have hrec := expIntegralE_recurrence 1 (one_ne_zero : (1 : ℂ) ≠ 0)
  rw [one_mul, one_mul, expIntegralE_one_one, show (1 : ℂ) + 1 = 2 by ring] at hrec
  linear_combination hrec

/-- Concrete order-derivative witness at $a = 1$ and $z = 1$:
`deriv (fun w ↦ Complex.incompleteGamma w 1) 1 = Complex.expIntegralE1 1`. -/
theorem deriv_incompleteGamma_left_one_one :
    deriv (fun w : ℂ ↦ Complex.incompleteGamma w 1) 1 = Complex.expIntegralE1 1 := by
  rw [deriv_incompleteGamma_left_one_eq_log_add_expIntegralE1 one_ne_zero, Complex.log_one,
    zero_mul, zero_add]

end Complex
