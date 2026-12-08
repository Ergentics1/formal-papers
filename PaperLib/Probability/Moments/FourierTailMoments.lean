module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Moments.ComplexMGF

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Fourier.ExpNegAbs

/-!
# Bromwich–Laplace Positive-Part Inversion Kernels

This module develops the one-dimensional Bromwich–Laplace positive-part inversion kernels,
together with the supporting Dirichlet sine and Lorentzian cosine integral evaluations, the
order-0 conditional limits and uniform exponential cutoff bound, and the higher-order (`j ≥ 1`)
full-line and half-line kernel identities.

## Main declarations

* `MeasureTheory.tendsto_intervalIntegral_sinc_atTop`,
  `MeasureTheory.tendsto_intervalIntegral_sin_div_atTop`,
  `MeasureTheory.integrableOn_Ioi_re_one_div_sub_mul_I`,
  `MeasureTheory.integral_Ioi_re_one_div_sub_mul_I`,
  `MeasureTheory.integral_Ioi_cos_div_sq_add_sq`,
  `MeasureTheory.tendsto_intervalIntegral_re_cexp_sub_mul_I_div`,
  `MeasureTheory.tendsto_intervalIntegral_re_cexp_neg_I_mul_div`,
  `MeasureTheory.abs_intervalIntegral_re_cexp_sub_mul_I_div_le`,
  `MeasureTheory.integrable_cexp_sub_mul_I_div_pow`,
  `MeasureTheory.integral_cexp_sub_mul_I_div_pow`,
  `MeasureTheory.integral_Ioi_re_cexp_sub_mul_I_div_pow`,
  `MeasureTheory.integral_cexp_neg_I_mul_div_pow`,
  `MeasureTheory.integral_Ioi_re_cexp_neg_I_mul_div_pow`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped BigOperators FourierTransform Nat

namespace MeasureTheory

/-! ### Dirichlet sine integral and Bromwich–Laplace positive-part kernels -/

section DirichletAndLorentzian

private lemma integral_Ioi_exp_neg_mul_sin (x : ℝ) (hx : 0 < x) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t * x) * Real.sin x = Real.sin x / x := by
  have h1 : (fun t : ℝ ↦ Real.exp (-t * x) * Real.sin x) =
      fun t : ℝ ↦ Real.exp (-x * t) * Real.sin x := by
    ext t; ring_nf
  rw [h1, integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hx) 0]
  simp only [mul_zero, Real.exp_zero, div_neg]
  ring

private lemma intervalIntegral_exp_neg_mul_sin {t R : ℝ} :
    ∫ x in (0 : ℝ)..R, Real.exp (-t * x) * Real.sin x =
      (1 - Real.exp (-t * R) * (Real.cos R + t * Real.sin R)) / (1 + t ^ 2) := by
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun x ↦ -Real.exp (-t * x) * (Real.cos x + t * Real.sin x) / (1 + t ^ 2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) R,
      HasDerivAt F (Real.exp (-t * x) * Real.sin x) x := by
    intro x _
    have he : HasDerivAt (fun y : ℝ ↦ -Real.exp (-t * y)) (t * Real.exp (-t * x)) x := by
      have h1 : HasDerivAt (fun y : ℝ ↦ -t * y) (-t) x := by
        simpa using (hasDerivAt_id x).const_mul (-t)
      convert h1.exp.neg using 1; ring
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cos y + t * Real.sin y)
        (-Real.sin x + t * Real.cos x) x :=
      (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul t)
    convert (he.mul hc).div_const (1 + t ^ 2) using 1
    field_simp [hpos]
    ring
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (-t * x) * Real.sin x) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 R)]
  dsimp only [F]
  simp only [mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, add_zero, mul_one]
  ring

/-- Convergence of the Dirichlet sinc integral `∫ x in 0..R, Real.sinc x → π / 2` as
`R → ∞`. -/
theorem tendsto_intervalIntegral_sinc_atTop :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sinc x) atTop (𝓝 (Real.pi / 2)) := by
  have hrem_cont : ∀ R : ℝ, Continuous (fun t : ℝ ↦
      Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2)) := fun R ↦
    Continuous.div (by fun_prop) (by fun_prop) (fun t ↦ by positivity)
  have hrem_int : ∀ R : ℝ, 1 ≤ R →
      IntegrableOn (fun t : ℝ ↦
        Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2)) (Set.Ioi 0) := by
    intro R hR
    have hdom : IntegrableOn (fun t : ℝ ↦ 2 * Real.exp (-1 * t)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2
    refine hdom.mono' (hrem_cont R).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have htrig : |Real.cos R + t * Real.sin R| ≤ 2 * (1 + t ^ 2) := by
      have h1 : |Real.cos R + t * Real.sin R| ≤ |Real.cos R| + |t * Real.sin R| := abs_add_le _ _
      have h2 : |Real.cos R| ≤ 1 := Real.abs_cos_le_one R
      have h3 : |t * Real.sin R| ≤ t := by
        rw [abs_mul, abs_of_pos ht0]
        exact mul_le_of_le_one_right ht0.le (Real.abs_sin_le_one R)
      have h4 : t ≤ 1 + t ^ 2 := by nlinarith
      nlinarith [sq_nonneg t]
    have hexp : Real.exp (-t * R) ≤ Real.exp (-1 * t) := by
      rw [Real.exp_le_exp]
      nlinarith
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
    calc Real.exp (-t * R) * |Real.cos R + t * Real.sin R| / (1 + t ^ 2)
        ≤ Real.exp (-1 * t) * (2 * (1 + t ^ 2)) / (1 + t ^ 2) := by gcongr
      _ = 2 * Real.exp (-1 * t) := by field_simp
  have hEq : ∀ R : ℝ, 1 ≤ R →
      ∫ x in (0 : ℝ)..R, Real.sinc x =
        Real.pi / 2 - ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2) := by
    intro R hR
    have hR0 : 0 ≤ R := by linarith
    let f : ℝ → ℝ → ℝ := fun t x ↦ Real.exp (-t * x) * Real.sin x
    have hf_meas : AEStronglyMeasurable (Function.uncurry f) ((volume.restrict (Set.Ioi 0)).prod
        (volume.restrict (Set.Ioc 0 R))) :=
      (by fun_prop : Continuous (Function.uncurry f)).aestronglyMeasurable
    have hf_prod : Integrable (Function.uncurry f) ((volume.restrict (Set.Ioi 0)).prod
        (volume.restrict (Set.Ioc 0 R))) := by
      rw [integrable_prod_iff' hf_meas]
      constructor
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := hx.1
        have h_eq : (fun t : ℝ ↦ Function.uncurry f (t, x)) =
            fun t : ℝ ↦ Real.sin x * Real.exp (-x * t) := by
          ext t; simp only [Function.uncurry_apply_pair, f]; ring_nf
        rw [h_eq]
        exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx0) 0).const_mul _
      · have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioc 0 R) :=
          integrableOn_const (by simp)
        have hmeas_int : AEStronglyMeasurable
            (fun x : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖Function.uncurry f (t, x)‖)
            (volume.restrict (Set.Ioc 0 R)) := by
          have hcont_on : ContinuousOn (fun x : ℝ ↦ |Real.sin x| / x) (Set.Ioc 0 R) :=
            ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx ↦ hx.1.ne')
          refine (hcont_on.aestronglyMeasurable measurableSet_Ioc).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          have hx0 : 0 < x := hx.1
          have h_eq : (fun t : ℝ ↦ ‖Function.uncurry f (t, x)‖) =
              fun t : ℝ ↦ |Real.sin x| * Real.exp (-x * t) := by
            ext t
            simp only [Function.uncurry_apply_pair, f, Real.norm_eq_abs, abs_mul,
              abs_of_pos (Real.exp_pos _)]
            ring_nf
          rw [h_eq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hx0) 0]
          simp only [mul_zero, Real.exp_zero, div_neg]
          ring
        refine hconst.mono' hmeas_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hx0 : 0 < x := hx.1
        have h_eq : (fun t : ℝ ↦ ‖Function.uncurry f (t, x)‖) =
            fun t : ℝ ↦ |Real.sin x| * Real.exp (-x * t) := by
          ext t
          simp only [Function.uncurry_apply_pair, f, Real.norm_eq_abs, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          ring_nf
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), h_eq,
          integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hx0) 0]
        simp only [mul_zero, Real.exp_zero, div_neg]
        have hval : |Real.sin x| * -(-1 / x) = |Real.sin x| / x := by ring
        rw [hval, div_le_one hx0]
        exact Real.abs_sin_le_abs.trans_eq (abs_of_pos hx0)
    have hswap := integral_integral_swap hf_prod
    have hleft : ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioc (0 : ℝ) R, f t x =
        Real.pi / 2 - ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2) := by
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), ∫ x in Set.Ioc (0 : ℝ) R, f t x =
          ∫ t in Set.Ioi (0 : ℝ),
            ((1 + t ^ 2)⁻¹ - Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
        rw [← intervalIntegral.integral_of_le hR0, intervalIntegral_exp_neg_mul_sin]
        ring
      rw [hcongr, integral_sub integrable_inv_one_add_sq.integrableOn (hrem_int R hR),
        integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    have hright : ∫ x in Set.Ioc (0 : ℝ) R, ∫ t in Set.Ioi (0 : ℝ), f t x =
        ∫ x in (0 : ℝ)..R, Real.sinc x := by
      rw [← intervalIntegral.integral_of_le hR0]
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne] with x hx_ne hx_mem
      rw [Set.uIoc_of_le hR0] at hx_mem
      have hx0 : 0 < x := lt_of_le_of_ne hx_mem.1.le (Ne.symm hx_ne)
      rw [integral_Ioi_exp_neg_mul_sin x hx0, Real.sinc_of_ne_zero hx_ne]
    rw [← hright, ← hswap, hleft]
  have htend_rem : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2)) atTop (𝓝 0) := by
    let bound : ℝ → ℝ := fun t ↦ 2 * Real.exp (-1 * t)
    have hbound : IntegrableOn bound (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2
    have hmeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable
        (fun t : ℝ ↦ Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2))
        (volume.restrict (Set.Ioi 0)) :=
      Eventually.of_forall fun R ↦ (hrem_cont R).aestronglyMeasurable
    have hdom : ∀ᶠ R : ℝ in atTop, ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        ‖Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2)‖ ≤ bound t := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have htrig : |Real.cos R + t * Real.sin R| ≤ 2 * (1 + t ^ 2) := by
        have h1 : |Real.cos R + t * Real.sin R| ≤ |Real.cos R| + |t * Real.sin R| := abs_add_le _ _
        have h2 : |Real.cos R| ≤ 1 := Real.abs_cos_le_one R
        have h3 : |t * Real.sin R| ≤ t := by
          rw [abs_mul, abs_of_pos ht0]
          exact mul_le_of_le_one_right ht0.le (Real.abs_sin_le_one R)
        have h4 : t ≤ 1 + t ^ 2 := by nlinarith
        nlinarith [sq_nonneg t]
      have hexp : Real.exp (-t * R) ≤ Real.exp (-1 * t) := by
        rw [Real.exp_le_exp]
        nlinarith
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_pos (by positivity : 0 < 1 + t ^ 2)]
      calc Real.exp (-t * R) * |Real.cos R + t * Real.sin R| / (1 + t ^ 2)
          ≤ Real.exp (-1 * t) * (2 * (1 + t ^ 2)) / (1 + t ^ 2) := by gcongr
        _ = bound t := by dsimp [bound]; field_simp
    have hpt : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        Tendsto (fun R : ℝ ↦ Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2))
          atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := ht
      have hexp0 : Tendsto (fun R : ℝ ↦ Real.exp (-t * R) * (1 + t) / (1 + t ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-t * R)) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp
            (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr ht0) tendsto_id)
        simpa using (h1.mul_const (1 + t)).div_const (1 + t ^ 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun R ↦ -(Real.exp (-t * R) * (1 + t) / (1 + t ^ 2)))
        (h := fun R ↦ Real.exp (-t * R) * (1 + t) / (1 + t ^ 2))
        (by simpa using hexp0.neg) hexp0 (fun R ↦ ?_) (fun R ↦ ?_)
      · dsimp only
        rw [neg_le_iff_add_nonneg]
        have hle : -(Real.cos R + t * Real.sin R) ≤ 1 + t := by
          have hcos := Real.neg_one_le_cos R
          have hsin := Real.neg_one_le_sin R
          nlinarith
        have hnn : 0 ≤ Real.exp (-t * R) * (1 + t + (Real.cos R + t * Real.sin R)) / (1 + t ^ 2) :=
          div_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith)) (by positivity)
        linarith [show Real.exp (-t * R) * (1 + t) / (1 + t ^ 2) +
            Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2) =
            Real.exp (-t * R) * (1 + t + (Real.cos R + t * Real.sin R)) / (1 + t ^ 2) by ring]
      · have hle : Real.cos R + t * Real.sin R ≤ 1 + t := by
          have hcos := Real.cos_le_one R
          have hsin := Real.sin_le_one R
          nlinarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le) (by positivity)
    simpa using tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound hpt
  have hsub : Tendsto (fun R : ℝ ↦ Real.pi / 2 - ∫ t in Set.Ioi (0 : ℝ),
      Real.exp (-t * R) * (Real.cos R + t * Real.sin R) / (1 + t ^ 2)) atTop (𝓝 (Real.pi / 2)) := by
    simpa using tendsto_const_nhds.sub htend_rem
  exact hsub.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hEq R hR).symm)

/-- Convergence of the Dirichlet sine integral `∫ x in 0..R, sin x / x → π / 2` as `R → ∞`. -/
theorem tendsto_intervalIntegral_sin_div_atTop :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, Real.sin x / x) atTop (𝓝 (Real.pi / 2)) := by
  refine tendsto_intervalIntegral_sinc_atTop.congr fun R ↦ ?_
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hx _
  exact Real.sinc_of_ne_zero hx

private lemma exists_bound_intervalIntegral_sinc :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ T : ℝ, 0 ≤ T → |∫ x in (0 : ℝ)..T, Real.sinc x| ≤ M := by
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp tendsto_intervalIntegral_sinc_atTop) 1 zero_lt_one
  let T₁ : ℝ := max 0 T₀
  have hcont : Continuous (fun T : ℝ ↦ |∫ x in (0 : ℝ)..T, Real.sinc x|) :=
    (intervalIntegral.continuous_primitive
      (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0).abs
  obtain ⟨t_max, _, ht_max⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (le_max_left 0 T₀)) hcont.continuousOn
  let M₁ := |∫ x in (0 : ℝ)..t_max, Real.sinc x|
  refine ⟨max M₁ (Real.pi / 2 + 1), le_trans (abs_nonneg _) (le_max_left _ _), fun T hT ↦ ?_⟩
  by_cases hle : T ≤ T₁
  · exact (ht_max ⟨hT, hle⟩).trans (le_max_left _ _)
  · push Not at hle
    have hT0 : T₀ ≤ T := (le_max_right 0 T₀).trans hle.le
    have hdist := hT₀ T hT0
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    have habs : |∫ x in (0 : ℝ)..T, Real.sinc x| ≤ Real.pi / 2 + 1 :=
      abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith⟩
    exact habs.trans (le_max_right _ _)

private lemma re_one_div_sub_mul_I (α u : ℝ) :
    Complex.re (1 / ((α : ℂ) - Complex.I * u)) = α / (α ^ 2 + u ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]
  have hre : ((α : ℂ) - Complex.I * u).re = α := by simp
  have him : ((α : ℂ) - Complex.I * u).im = -u := by simp
  rw [hre, him]
  ring

private lemma re_cexp_sub_mul_I_div (α v u : ℝ) :
    Complex.re (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u)) =
      Real.exp (α * v) * (α * Real.cos (u * v) / (α ^ 2 + u ^ 2) +
        u * Real.sin (u * v) / (α ^ 2 + u ^ 2)) := by
  have hexp : Complex.exp (((α : ℂ) - Complex.I * u) * v) =
      ((Real.exp (α * v) : ℝ) : ℂ) * Complex.exp ((-((u * v : ℝ) : ℂ)) * Complex.I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hre_div : (1 / ((α : ℂ) - Complex.I * u)).re = α / (α ^ 2 + u ^ 2) :=
    re_one_div_sub_mul_I α u
  have him_div : (1 / ((α : ℂ) - Complex.I * u)).im = u / (α ^ 2 + u ^ 2) := by
    rw [one_div, Complex.inv_im, Complex.normSq_apply]
    have hre : ((α : ℂ) - Complex.I * u).re = α := by simp
    have him : ((α : ℂ) - Complex.I * u).im = -u := by simp
    rw [hre, him]; ring
  rw [div_eq_mul_one_div, hexp]
  have hcos : (Complex.exp ((-((u * v : ℝ) : ℂ)) * Complex.I)).re = Real.cos (u * v) := by
    rw [show (-((u * v : ℝ) : ℂ)) * Complex.I = ((-(u * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hsin : (Complex.exp ((-((u * v : ℝ) : ℂ)) * Complex.I)).im = -Real.sin (u * v) := by
    rw [show (-((u * v : ℝ) : ℂ)) * Complex.I = ((-(u * v) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, hcos, hsin, hre_div, him_div]
  ring

/-- Direct Lebesgue integrability of `u ↦ Complex.re (1 / (α - I * u))` on `(0, ∞)` for `α > 0`. -/
theorem integrableOn_Ioi_re_one_div_sub_mul_I {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ Complex.re (1 / ((α : ℂ) - Complex.I * u))) (Set.Ioi 0) := by
  have hscaled : IntegrableOn (fun u : ℝ ↦ α⁻¹ * (1 + (α⁻¹ * u) ^ 2)⁻¹) (Set.Ioi 0) :=
    ((integrable_inv_one_add_mul_sq (inv_ne_zero hα.ne')).const_mul α⁻¹).integrableOn
  refine hscaled.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  rw [re_one_div_sub_mul_I]
  have hα0 : α ≠ 0 := hα.ne'
  field_simp [hα0]

/-- Direct Lebesgue evaluation `∫ u in Ioi 0, Complex.re (1 / (α - I * u)) = π / 2` for `α > 0`. -/
theorem integral_Ioi_re_one_div_sub_mul_I {α : ℝ} (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.re (1 / ((α : ℂ) - Complex.I * u)) = Real.pi / 2 := by
  have hre : (fun u : ℝ ↦ Complex.re (1 / ((α : ℂ) - Complex.I * u))) =
      fun u : ℝ ↦ α / (α ^ 2 + u ^ 2) :=
    funext (re_one_div_sub_mul_I α)
  rw [hre]
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.arctan (x / α)) (α / (α ^ 2 + u ^ 2)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ x / α) α⁻¹ u := by
      simpa using (hasDerivAt_id u).div_const α
    have hcomp : HasDerivAt (fun x : ℝ ↦ Real.arctan (x / α))
        ((1 + (u / α) ^ 2)⁻¹ * α⁻¹) u := by
      simpa only [Function.comp_def, one_div] using (Real.hasDerivAt_arctan (u / α)).comp u h1
    convert hcomp using 1
    have hα0 : α ≠ 0 := hα.ne'
    field_simp [hα0]
  have htend : Tendsto (fun x : ℝ ↦ Real.arctan (x / α)) atTop (𝓝 (Real.pi / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.atTop_div_const hα)
  have hint : IntegrableOn (fun u : ℝ ↦ α / (α ^ 2 + u ^ 2)) (Set.Ioi 0) := by
    simpa only [hre] using integrableOn_Ioi_re_one_div_sub_mul_I hα
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend

/-- Cosine Lorentzian integral on `(0, ∞)`: for `α > 0` and `v : ℝ`,
`∫ u in Ioi 0, α * cos (u * v) / (α ^ 2 + u ^ 2) = (π / 2) * exp (-α * |v|)`. -/
theorem integral_Ioi_cos_div_sq_add_sq {α : ℝ} (hα : 0 < α) (v : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), α * Real.cos (u * v) / (α ^ 2 + u ^ 2) =
      (Real.pi / 2) * Real.exp (-α * |v|) := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-(α * |x|)) : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (by fun_prop)
  have hf_int : Integrable f := (TauCeti.integrable_exp_neg_mul_abs hα).ofReal
  have hF_eq : ∀ ξ : ℝ, 𝓕 f ξ = ((2 * α / (α ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) :=
    fun ξ ↦ TauCeti.fourier_exp_neg_mul_abs hα ξ
  have hF_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ : ℝ ↦ ((2 * α / (α ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) from
      funext hF_eq]
    have hreal : Integrable (fun ξ : ℝ ↦ (2 * α⁻¹) * (1 + ((2 * Real.pi / α) * ξ) ^ 2)⁻¹) :=
      (integrable_inv_one_add_mul_sq (by positivity : (2 * Real.pi / α) ≠ 0)).const_mul _
    refine Integrable.ofReal (hreal.congr (Eventually.of_forall fun ξ ↦ ?_))
    have hα0 : α ≠ 0 := hα.ne'
    have hden : α ^ 2 + (2 * Real.pi * ξ) ^ 2 ≠ 0 := by positivity
    have h1 : 1 + (2 * Real.pi / α * ξ) ^ 2 ≠ 0 := by positivity
    have heq : 2 * α⁻¹ * (1 + (2 * Real.pi / α * ξ) ^ 2)⁻¹ =
        2 * α / (α ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
      field_simp [hα0, hden, h1]
    exact heq
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) v
  rw [Real.fourierInv_eq'] at hinv
  have hchange :
      ∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ ξ v) * Complex.I)) • 𝓕 f ξ =
        ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ u : ℝ, Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) *
            ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ) := by
    have hcomp := Measure.integral_comp_mul_left (g := fun u : ℝ ↦
      Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) * ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr Real.two_pi_pos)] at hcomp
    rw [← hcomp]
    congr 1; ext ξ
    rw [hF_eq ξ, smul_eq_mul]
    congr 2
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [hchange] at hinv
  have hfull : ∫ u : ℝ, Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) *
      ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ) =
      ((2 * Real.pi * Real.exp (-α * |v|) : ℝ) : ℂ) := by
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hmul := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) hinv
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← mul_assoc, mul_inv_cancel₀ hpi, one_mul] at hmul
    rw [hmul]
    dsimp only [f]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, neg_mul, mul_assoc]
  have hint_u : Integrable (fun u : ℝ ↦ Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) *
      ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ)) := by
    let g : ℝ → ℝ := fun u ↦ ‖𝓕 f ((2 * Real.pi)⁻¹ * u)‖
    have hcomp : Integrable g := (hF_int.comp_mul_left' (inv_ne_zero Real.two_pi_pos.ne')).norm
    have hcont_u : Continuous (fun u : ℝ ↦ Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) *
        ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ)) := by
      refine Continuous.mul (by fun_prop) (Complex.continuous_ofReal.comp ?_)
      exact Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    refine hcomp.mono' hcont_u.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    dsimp only [g]
    rw [norm_mul, Complex.norm_exp, show ((u : ℂ) * (v : ℂ) * Complex.I).re = 0 by simp,
      Real.exp_zero, one_mul, hF_eq, Complex.norm_real, Complex.norm_real]
    simp only [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * α),
      abs_of_pos (by positivity : 0 < α ^ 2 + (2 * Real.pi * ((2 * Real.pi)⁻¹ * u)) ^ 2),
      abs_of_pos (by positivity : 0 < α ^ 2 + u ^ 2)]
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  have hre := congrArg Complex.re hfull
  rw [← RCLike.re_to_complex, ← integral_re hint_u] at hre
  have hre_eq : (fun u : ℝ ↦ RCLike.re (Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) *
      ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ))) =
      fun u : ℝ ↦ 2 * (α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) := by
    ext u
    rw [RCLike.re_to_complex, show (u : ℂ) * (v : ℂ) * Complex.I = ((u * v : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring
  rw [hre_eq, integral_const_mul] at hre
  have hcos_int : Integrable (fun u : ℝ ↦ α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) := by
    have hre_int : Integrable (fun u : ℝ ↦ RCLike.re (Complex.exp ((u : ℂ) * (v : ℂ) * Complex.I) *
        ((2 * α / (α ^ 2 + u ^ 2) : ℝ) : ℂ))) := hint_u.re
    rw [hre_eq] at hre_int
    exact (hre_int.const_mul (1 / 2 : ℝ)).congr (Eventually.of_forall fun u ↦ by ring)
  have heven : ∫ u : ℝ, α * Real.cos (u * v) / (α ^ 2 + u ^ 2) =
      2 * ∫ u in Set.Ioi (0 : ℝ), α * Real.cos (u * v) / (α ^ 2 + u ^ 2) := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hcos_int.integrableOn hcos_int.integrableOn]
    have hleft : ∫ u in Set.Iic (0 : ℝ), α * Real.cos (u * v) / (α ^ 2 + u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), α * Real.cos (u * v) / (α ^ 2 + u ^ 2) := by
      rw [← neg_zero, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
      simp only [neg_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      simp [Real.cos_neg]
    rw [hleft]; ring
  rw [heven] at hre
  simp only [Complex.ofReal_re] at hre
  linarith

private lemma integrableOn_Ioi_sin_div_mul_sq_add_sq {α : ℝ} (hα : 0 < α) (v : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.sin (u * v) / (u * (α ^ 2 + u ^ 2))) (Set.Ioi 0) := by
  have hint0 : IntegrableOn (fun u : ℝ ↦ |v| * (α ^ 2 + u ^ 2)⁻¹) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ |v| / α * Complex.re (1 / ((α : ℂ) - Complex.I * u)))
        (Set.Ioi 0) := (integrableOn_Ioi_re_one_div_sub_mul_I hα).const_mul (|v| / α)
    refine hbase.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    simp only [re_one_div_sub_mul_I]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp [hα0]
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ Real.sin (u * v) / (u * (α ^ 2 + u ^ 2)))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun u hu ↦ by have hu0 : 0 < u := hu; positivity)
  refine hint0.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hu0,
    abs_of_pos (by positivity : 0 < α ^ 2 + u ^ 2)]
  have hsin : |Real.sin (u * v)| ≤ u * |v| := by
    calc |Real.sin (u * v)| ≤ |u * v| := Real.abs_sin_le_abs
      _ = u * |v| := by rw [abs_mul, abs_of_pos hu0]
  rw [div_le_iff₀ (mul_pos hu0 (by positivity))]
  calc |Real.sin (u * v)| ≤ u * |v| := hsin
    _ = |v| * (α ^ 2 + u ^ 2)⁻¹ * (u * (α ^ 2 + u ^ 2)) := by
      have hpos : α ^ 2 + u ^ 2 ≠ 0 := by positivity
      field_simp [hpos]

private lemma integral_Ioi_sin_div_mul_sq_add_sq {α : ℝ} (hα : 0 < α) {v : ℝ} (hv : 0 ≤ v) :
    α ^ 2 * ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * v) / (u * (α ^ 2 + u ^ 2)) =
      (Real.pi / 2) * (1 - Real.exp (-α * v)) := by
  let g : ℝ → ℝ := fun t ↦ ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * t) / (u * (α ^ 2 + u ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt g
      (∫ u in Set.Ioi (0 : ℝ), Real.cos (u * t) / (α ^ 2 + u ^ 2)) t := by
    intro t
    let bound : ℝ → ℝ := fun u ↦ (α ^ 2 + u ^ 2)⁻¹
    have hbound : IntegrableOn bound (Set.Ioi 0) := by
      have hbase : IntegrableOn (fun u : ℝ ↦ Complex.re (1 / ((α : ℂ) - Complex.I * u)) / α)
          (Set.Ioi 0) := (integrableOn_Ioi_re_one_div_sub_mul_I hα).div_const α
      refine hbase.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      simp only [re_one_div_sub_mul_I, bound]
      have hα0 : α ≠ 0 := hα.ne'
      field_simp [hα0]
    have hmeas_F : ∀ s : ℝ, AEStronglyMeasurable
        (fun u : ℝ ↦ Real.sin (u * s) / (u * (α ^ 2 + u ^ 2))) (volume.restrict (Set.Ioi 0)) :=
      fun s ↦ ContinuousOn.aestronglyMeasurable
        (ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun u hu ↦ by have hu0 : 0 < u := hu; positivity)) measurableSet_Ioi
    have hmeas_F' : AEStronglyMeasurable
        (fun u : ℝ ↦ Real.cos (u * t) / (α ^ 2 + u ^ 2)) (volume.restrict (Set.Ioi 0)) :=
      (Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)).aestronglyMeasurable
    have h_int_t : Integrable (fun u : ℝ ↦ Real.sin (u * t) / (u * (α ^ 2 + u ^ 2)))
        (volume.restrict (Set.Ioi 0)) := integrableOn_Ioi_sin_div_mul_sq_add_sq hα t
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u ↦ Real.sin (u * s) / (u * (α ^ 2 + u ^ 2)))
      (F' := fun s u ↦ Real.cos (u * s) / (α ^ 2 + u ^ 2))
      (Metric.ball_mem_nhds t zero_lt_one)
      (Eventually.of_forall hmeas_F) h_int_t hmeas_F' ?_ hbound ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      intro s _
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < α ^ 2 + u ^ 2)]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (by positivity) |>.trans_eq
        (one_div _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      intro s _
      have hu0 : 0 < u := hu
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.sin (u * x)) (u * Real.cos (u * s)) s := by
        have hlin : HasDerivAt (fun x : ℝ ↦ u * x) u s := by
          simpa using (hasDerivAt_id s).const_mul u
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (u * s)).comp s hlin
      convert h1.div_const (u * (α ^ 2 + u ^ 2)) using 1
      field_simp [hu0.ne']
  have hderiv_val : ∀ t ∈ Set.uIcc 0 v,
      HasDerivAt g ((Real.pi / (2 * α)) * Real.exp (-α * t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hv] at ht
    have hcos := integral_Ioi_cos_div_sq_add_sq hα t
    have hmul_eq : α * ∫ u in Set.Ioi (0 : ℝ), Real.cos (u * t) / (α ^ 2 + u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ), α * Real.cos (u * t) / (α ^ 2 + u ^ 2) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    have hdiv : ∫ u in Set.Ioi (0 : ℝ), Real.cos (u * t) / (α ^ 2 + u ^ 2) =
        (Real.pi / (2 * α)) * Real.exp (-α * t) := by
      have hα0 : α ≠ 0 := hα.ne'
      have h2 : α * ∫ u in Set.Ioi (0 : ℝ), Real.cos (u * t) / (α ^ 2 + u ^ 2) =
          (Real.pi / 2) * Real.exp (-α * t) := by
        rw [hmul_eq, hcos, abs_of_nonneg ht.1]
      have h3 := congrArg (fun z : ℝ ↦ z / α) h2
      rw [mul_div_cancel_left₀ _ hα0] at h3
      rw [h3]; ring
    rw [← hdiv]
    exact hderiv t
  have hg0 : g 0 = 0 := by simp [g]
  have hint_exp : ∫ x in (0 : ℝ)..v, Real.exp (-α * x) = (1 - Real.exp (-α * v)) / α := by
    have hd : ∀ x ∈ Set.uIcc 0 v,
        HasDerivAt (fun y : ℝ ↦ -Real.exp (-α * y) / α) (Real.exp (-α * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ ↦ -α * y) (-α) x := by
        simpa using (hasDerivAt_id x).const_mul (-α)
      convert h1.exp.neg.div_const α using 1
      field_simp [hα.ne']
    have hcont_exp : Continuous (fun x : ℝ ↦ Real.exp (-α * x)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_exp.intervalIntegrable 0 v)]
    simp; ring
  have hcont_rhs : Continuous (fun x : ℝ ↦ (Real.pi / (2 * α)) * Real.exp (-α * x)) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_val
    (hcont_rhs.intervalIntegrable 0 v)
  rw [hg0, sub_zero, intervalIntegral.integral_const_mul, hint_exp] at hftc
  rw [show ∫ u in Set.Ioi (0 : ℝ), Real.sin (u * v) / (u * (α ^ 2 + u ^ 2)) = g v from rfl,
    ← hftc]
  field_simp [hα.ne']

private lemma tendsto_intervalIntegral_mul_sin_div_sq_add_sq {α : ℝ} (hα : 0 < α) {v : ℝ}
    (hv : 0 < v) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2)) atTop
      (𝓝 ((Real.pi / 2) * Real.exp (-α * v))) := by
  have hsplit : ∀ R : ℝ, 0 ≤ R →
      ∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2) =
        (∫ x in (0 : ℝ)..(v * R), Real.sinc x) -
          α ^ 2 * ∫ u in (0 : ℝ)..R, Real.sin (u * v) / (u * (α ^ 2 + u ^ 2)) := by
    intro R hR
    have h1 : ∫ u in (0 : ℝ)..R, v * Real.sinc (v * u) = ∫ x in (0 : ℝ)..(v * R), Real.sinc x := by
      have hcomp :=
        intervalIntegral.integral_comp_mul_left (f := Real.sinc) (a := 0) (b := R) hv.ne'
      simp only [mul_zero, smul_eq_mul] at hcomp
      rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ v * Real.sinc (v * u)) volume 0 R :=
      (Continuous.const_mul (Real.continuous_sinc.comp (continuous_const_mul v))
        v).intervalIntegrable 0 R
    have hbase : IntervalIntegrable (fun u : ℝ ↦ Real.sin (u * v) / (u * (α ^ 2 + u ^ 2)))
        volume 0 R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
      exact (integrableOn_Ioi_sin_div_mul_sq_add_sq hα v).mono_set Set.Ioc_subset_Ioi_self
    have hint2 : IntervalIntegrable (fun u : ℝ ↦
        α ^ 2 * (Real.sin (u * v) / (u * (α ^ 2 + u ^ 2)))) volume 0 R :=
      hbase.const_mul (α ^ 2)
    rw [← h1, ← intervalIntegral.integral_const_mul (α ^ 2),
      ← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
    filter_upwards [hne] with u hu _
    rw [Real.sinc_of_ne_zero (mul_ne_zero hv.ne' hu)]
    have hden : α ^ 2 + u ^ 2 ≠ 0 := by positivity
    field_simp [hv.ne', hu, hden]
    ring
  have hT1 : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..(v * R), Real.sinc x) atTop (𝓝 (Real.pi / 2)) :=
    tendsto_intervalIntegral_sinc_atTop.comp (tendsto_id.const_mul_atTop hv)
  have hT2 : Tendsto (fun R : ℝ ↦
      α ^ 2 * ∫ u in (0 : ℝ)..R, Real.sin (u * v) / (u * (α ^ 2 + u ^ 2))) atTop
      (𝓝 ((Real.pi / 2) * (1 - Real.exp (-α * v)))) := by
    have htend := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (integrableOn_Ioi_sin_div_mul_sq_add_sq hα v) tendsto_id).const_mul (α ^ 2)
    rw [integral_Ioi_sin_div_mul_sq_add_sq hα hv.le] at htend
    exact htend
  have hdiff : Tendsto (fun R : ℝ ↦ (∫ x in (0 : ℝ)..(v * R), Real.sinc x) -
      α ^ 2 * ∫ u in (0 : ℝ)..R, Real.sin (u * v) / (u * (α ^ 2 + u ^ 2))) atTop
      (𝓝 (Real.pi / 2 - (Real.pi / 2) * (1 - Real.exp (-α * v)))) :=
    hT1.sub hT2
  rw [show Real.pi / 2 - (Real.pi / 2) * (1 - Real.exp (-α * v)) =
      (Real.pi / 2) * Real.exp (-α * v) by ring] at hdiff
  exact hdiff.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (hsplit R hR).symm)

/-- Conditional `j = 0` Bromwich–Laplace positive-part limit: for `α > 0` and `v : ℝ`,
`∫ u in 0..R, Complex.re (Complex.exp ((α - I * u) * v) / (α - I * u))` converges as
`R → ∞` to `π` if `0 < v`, `π / 2` if `v = 0`, and `0` if `v < 0`. -/
theorem tendsto_intervalIntegral_re_cexp_sub_mul_I_div {α : ℝ} (hα : 0 < α) (v : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R,
      Complex.re (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u)))
      atTop (𝓝 (if 0 < v then Real.pi else if v = 0 then Real.pi / 2 else 0)) := by
  have hcos_int :
      IntegrableOn (fun u : ℝ ↦ α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) (Set.Ioi 0) := by
    have hbase : IntegrableOn (fun u : ℝ ↦ Complex.re (1 / ((α : ℂ) - Complex.I * u)))
        (Set.Ioi 0) :=
      integrableOn_Ioi_re_one_div_sub_mul_I hα
    refine hbase.mono' (Continuous.div (by fun_prop) (by fun_prop)
        (fun u ↦ by positivity)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [re_one_div_sub_mul_I, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hα, abs_of_pos (by positivity : 0 < α ^ 2 + u ^ 2)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hα.le (Real.abs_cos_le_one _))
      (by positivity)
  have hcos_tend : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, α * Real.cos (u * v) / (α ^ 2 + u ^ 2))
      atTop (𝓝 ((Real.pi / 2) * Real.exp (-α * |v|))) := by
    simpa only [integral_Ioi_cos_div_sq_add_sq hα v, id_eq] using
      intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hcos_int tendsto_id
  have hsin_tend : Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2))
      atTop (𝓝 (if 0 < v then (Real.pi / 2) * Real.exp (-α * v)
        else if v = 0 then 0 else -((Real.pi / 2) * Real.exp (α * v)))) := by
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · have hv_pos : 0 < -v := neg_pos.mpr hv
      have hneg : Tendsto (fun R : ℝ ↦
          -(∫ u in (0 : ℝ)..R, u * Real.sin (u * (-v)) / (α ^ 2 + u ^ 2))) atTop
          (𝓝 (-((Real.pi / 2) * Real.exp (-α * (-v))))) :=
        (tendsto_intervalIntegral_mul_sin_div_sq_add_sq hα hv_pos).neg
      have hiff : (if 0 < v then (Real.pi / 2) * Real.exp (-α * v)
          else if v = 0 then 0 else -((Real.pi / 2) * Real.exp (α * v))) =
          -((Real.pi / 2) * Real.exp (-α * (-v))) := by
        simp only [not_lt.mpr hv.le, ↓reduceIte, hv.ne]
        ring_nf
      rw [hiff]
      refine hneg.congr fun R ↦ ?_
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      simp [Real.sin_neg]; ring
    · simp only [lt_self_iff_false, ↓reduceIte, mul_zero, Real.sin_zero, zero_div,
        intervalIntegral.integral_zero, tendsto_const_nhds]
    · simp only [hv, ↓reduceIte]
      exact tendsto_intervalIntegral_mul_sin_div_sq_add_sq hα hv
  have hsplit : ∀ R : ℝ,
      ∫ u in (0 : ℝ)..R, Complex.re
          (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u)) =
        Real.exp (α * v) *
          ((∫ u in (0 : ℝ)..R, α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) +
           (∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2))) := by
    intro R
    have hc1 : Continuous (fun u : ℝ ↦ α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    have hc2 : Continuous (fun u : ℝ ↦ u * Real.sin (u * v) / (α ^ 2 + u ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 R) (hc2.intervalIntegrable 0 R),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    exact re_cexp_sub_mul_I_div α v u
  have hcomb := (hcos_tend.add hsin_tend).const_mul (Real.exp (α * v))
  have hlim : Real.exp (α * v) * ((Real.pi / 2) * Real.exp (-α * |v|) +
      (if 0 < v then (Real.pi / 2) * Real.exp (-α * v)
        else if v = 0 then 0 else -((Real.pi / 2) * Real.exp (α * v)))) =
      if 0 < v then Real.pi else if v = 0 then Real.pi / 2 else 0 := by
    rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp only [not_lt.mpr hv.le, ↓reduceIte, hv.ne, abs_of_neg hv]
      ring_nf
    · simp
    · simp only [hv, ↓reduceIte, abs_of_pos hv]
      have hsum : (Real.pi / 2) * Real.exp (-α * v) + (Real.pi / 2) * Real.exp (-α * v) =
          Real.pi * Real.exp (-α * v) := by ring
      rw [hsum, show Real.exp (α * v) * (Real.pi * Real.exp (-α * v)) =
          Real.pi * (Real.exp (α * v) * Real.exp (-α * v)) by ring, ← Real.exp_add,
        show α * v + -α * v = 0 by ring, Real.exp_zero, mul_one]
  rw [hlim] at hcomb
  exact hcomb.congr fun R ↦ (hsplit R).symm

/-- Conditional `j = 0` damped Bromwich–Laplace positive-part limit: for `α > 0` and `v : ℝ`,
`∫ u in 0..R, Complex.re (Complex.exp (-I * u * v) / (α - I * u))` converges as `R → ∞` to
`exp (-α * v) * (if 0 < v then π else if v = 0 then π / 2 else 0)`. -/
theorem tendsto_intervalIntegral_re_cexp_neg_I_mul_div {α : ℝ} (hα : 0 < α) (v : ℝ) :
    Tendsto (fun R : ℝ ↦ ∫ u in (0 : ℝ)..R,
      Complex.re (Complex.exp (-Complex.I * u * v) / ((α : ℂ) - Complex.I * u)))
      atTop (𝓝 (Real.exp (-α * v) *
        (if 0 < v then Real.pi else if v = 0 then Real.pi / 2 else 0))) := by
  have h := (tendsto_intervalIntegral_re_cexp_sub_mul_I_div hα v).const_mul (Real.exp (-α * v))
  refine h.congr fun R ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have heq : ((Real.exp (-α * v) : ℝ) : ℂ) *
      (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u)) =
      Complex.exp (-Complex.I * u * v) / ((α : ℂ) - Complex.I * u) := by
    rw [Complex.ofReal_exp, mul_div_assoc', ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [← heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Uniform exponential bound on the finite-cutoff Bromwich–Laplace order-0 integral:
for `α > 0`, there exists `C ≥ 0` independent of `v, R` such that for all `R ≥ 0`,
`|\int_0^R Re(e^{(α - i u) v} / (α - i u)) du| ≤ C e^{α v}`. -/
theorem abs_intervalIntegral_re_cexp_sub_mul_I_div_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (v R : ℝ), 0 ≤ R →
      |∫ u in (0 : ℝ)..R,
        Complex.re (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u))| ≤
        C * Real.exp (α * v) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_intervalIntegral_sinc
  refine ⟨Real.pi / 2 + 2 * M, by positivity, fun v R hR ↦ ?_⟩
  have hsplit :
      ∫ u in (0 : ℝ)..R, Complex.re
          (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u)) =
        Real.exp (α * v) *
          ((∫ u in (0 : ℝ)..R, α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) +
           (∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2))) := by
    have hc1 : Continuous (fun u : ℝ ↦ α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    have hc2 : Continuous (fun u : ℝ ↦ u * Real.sin (u * v) / (α ^ 2 + u ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 R) (hc2.intervalIntegrable 0 R),
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ ↦ re_cexp_sub_mul_I_div α v u
  have hcos_le : |∫ u in (0 : ℝ)..R, α * Real.cos (u * v) / (α ^ 2 + u ^ 2)| ≤ Real.pi / 2 := by
    have hc1 : Continuous (fun u : ℝ ↦ α * Real.cos (u * v) / (α ^ 2 + u ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    have hc0 : Continuous (fun u : ℝ ↦ α / (α ^ 2 + u ^ 2)) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    calc |∫ u in (0 : ℝ)..R, α * Real.cos (u * v) / (α ^ 2 + u ^ 2)|
        ≤ ∫ u in (0 : ℝ)..R, |α * Real.cos (u * v) / (α ^ 2 + u ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hR
      _ ≤ ∫ u in (0 : ℝ)..R, α / (α ^ 2 + u ^ 2) := by
          refine intervalIntegral.integral_mono_on hR (hc1.abs.intervalIntegrable 0 R)
            (hc0.intervalIntegrable 0 R) fun u _ ↦ ?_
          rw [abs_div, abs_mul, abs_of_pos hα, abs_of_pos (by positivity : 0 < α ^ 2 + u ^ 2)]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hα.le (Real.abs_cos_le_one _))
            (by positivity)
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), α / (α ^ 2 + u ^ 2) := by
          rw [intervalIntegral.integral_of_le hR]
          have hint : IntegrableOn (fun u : ℝ ↦ α / (α ^ 2 + u ^ 2)) (Set.Ioi 0) := by
            simpa only [re_one_div_sub_mul_I] using integrableOn_Ioi_re_one_div_sub_mul_I hα
          exact setIntegral_mono_set hint (ae_of_all _ fun u ↦ by positivity)
            Set.Ioc_subset_Ioi_self.eventuallySubset
      _ = Real.pi / 2 := by
          simpa only [re_one_div_sub_mul_I] using integral_Ioi_re_one_div_sub_mul_I hα
  have hsin_le : |∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2)| ≤ 2 * M := by
    let S : ℝ → ℝ := fun u ↦ ∫ s in (0 : ℝ)..u, v * Real.sinc (v * s)
    have hS_bound : ∀ u : ℝ, 0 ≤ u → |S u| ≤ M := by
      intro u hu
      by_cases hv : v = 0
      · subst hv; simp [S, hM0]
      · have hcomp := intervalIntegral.integral_comp_mul_left (f := Real.sinc) (a := 0) (b := u) hv
        simp only [mul_zero, smul_eq_mul] at hcomp
        have hSu : S u = ∫ x in (0 : ℝ)..(v * u), Real.sinc x := by
          dsimp [S]
          rw [intervalIntegral.integral_const_mul, hcomp, ← mul_assoc, mul_inv_cancel₀ hv, one_mul]
        rw [hSu]
        rcases le_or_gt 0 (v * u) with hvu | hvu
        · exact hM (v * u) hvu
        · have hvu_pos : 0 ≤ -(v * u) := by linarith
          have hneg : ∫ x in (0 : ℝ)..(v * u), Real.sinc x =
              -(∫ x in (0 : ℝ)..(-(v * u)), Real.sinc x) := by
            have hcomp2 :=
              intervalIntegral.integral_comp_neg (f := Real.sinc) (a := 0) (b := -(v * u))
            simp only [neg_zero, neg_neg, Real.sinc_neg] at hcomp2
            rw [intervalIntegral.integral_symm (v * u) 0, ← hcomp2]
          rw [hneg, abs_neg]
          exact hM (-(v * u)) hvu_pos
    have hS_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) R, HasDerivAt S (v * Real.sinc (v * u)) u := by
      intro u _
      have hcont : Continuous (fun s : ℝ ↦ v * Real.sinc (v * s)) :=
        Continuous.const_mul (Real.continuous_sinc.comp (continuous_const_mul v)) v
      exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
        (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    let W : ℝ → ℝ := fun u ↦ u ^ 2 / (α ^ 2 + u ^ 2)
    have hW_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
        HasDerivAt W (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2) u := by
      intro u _
      have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have h2 : HasDerivAt (fun x : ℝ ↦ α ^ 2 + x ^ 2) (2 * u) u := h1.const_add (α ^ 2)
      convert h1.div h2 (by positivity : α ^ 2 + u ^ 2 ≠ 0) using 1
      field_simp; ring
    have hcont_S' : Continuous (fun u : ℝ ↦ v * Real.sinc (v * u)) :=
      Continuous.const_mul (Real.continuous_sinc.comp (continuous_const_mul v)) v
    have hcont_W' : Continuous (fun u : ℝ ↦ 2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ by positivity)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hS_deriv hW_deriv
      (hcont_S'.intervalIntegrable 0 R) (hcont_W'.intervalIntegrable 0 R)
    have h_eq_lhs : ∫ u in (0 : ℝ)..R, (v * Real.sinc (v * u)) * W u =
        ∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hne : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := ae_iff.mpr (by simp)
      filter_upwards [hne] with u hu _
      by_cases hv : v = 0
      · simp [hv]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hv hu)]
        dsimp [W]
        have hden : α ^ 2 + u ^ 2 ≠ 0 := by positivity
        field_simp [hv, hu, hden]
    have hS0 : S 0 = 0 := by simp [S]
    have hW0 : W 0 = 0 := by simp [W]
    rw [h_eq_lhs, hS0, hW0, zero_mul, sub_zero] at hibp
    have hW_eval : ∫ u in (0 : ℝ)..R, 2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2 = W R := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hW_deriv
        (hcont_W'.intervalIntegrable 0 R)
      rw [hW0, sub_zero] at this
      exact this
    have hSW_le : |∫ u in (0 : ℝ)..R, S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)| ≤ M * W R := by
      calc |∫ u in (0 : ℝ)..R, S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)|
          ≤ ∫ u in (0 : ℝ)..R, |S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)| :=
            intervalIntegral.abs_integral_le_integral_abs hR
        _ ≤ ∫ u in (0 : ℝ)..R, M * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2) := by
            have hc_l : Continuous (fun u : ℝ ↦ S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)) :=
              (intervalIntegral.continuous_primitive
                (fun a b ↦ hcont_S'.intervalIntegrable a b) (0 : ℝ)).mul hcont_W'
            refine intervalIntegral.integral_mono_on hR (hc_l.abs.intervalIntegrable 0 R)
              ((hcont_W'.const_mul M).intervalIntegrable 0 R) fun u hu ↦ ?_
            have hu0 : 0 ≤ u := hu.1
            rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2 by positivity)]
            exact mul_le_mul_of_nonneg_right (hS_bound u hu0) (by positivity)
        _ = M * W R := by rw [intervalIntegral.integral_const_mul, hW_eval]
    have hWR_nn : 0 ≤ W R := div_nonneg (sq_nonneg R) (by positivity)
    have hWR_le : W R ≤ 1 := by
      dsimp [W]
      rw [div_le_one (by positivity : 0 < α ^ 2 + R ^ 2)]
      nlinarith [sq_nonneg α]
    have h1 : |S R * W R| ≤ M := by
      rw [abs_mul, abs_of_nonneg hWR_nn]
      calc |S R| * W R ≤ M * 1 := mul_le_mul (hS_bound R hR) hWR_le hWR_nn hM0
        _ = M := mul_one M
    have h2 : |∫ u in (0 : ℝ)..R, S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)| ≤ M :=
      hSW_le.trans (by calc M * W R ≤ M * 1 := mul_le_mul_of_nonneg_left hWR_le hM0
        _ = M := mul_one M)
    have heq_sub : ∫ u in (0 : ℝ)..R, u * Real.sin (u * v) / (α ^ 2 + u ^ 2) =
        S R * W R - ∫ u in (0 : ℝ)..R, S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2) := by
      linarith
    rw [heq_sub]
    calc |S R * W R - ∫ u in (0 : ℝ)..R, S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)|
        ≤ |S R * W R| + |∫ u in (0 : ℝ)..R, S u * (2 * α ^ 2 * u / (α ^ 2 + u ^ 2) ^ 2)| :=
          abs_sub _ _
      _ ≤ M + M := add_le_add h1 h2
      _ = 2 * M := by ring
  rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos (α * v)), mul_comm (Real.pi / 2 + 2 * M)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  exact (abs_add_le _ _).trans (add_le_add hcos_le hsin_le)

end DirichletAndLorentzian

section HigherOrderKernels

private lemma integrableOn_Ioi_pow_mul_exp_neg_mul_local (k : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-a * x)) (Set.Ioi 0) := by
  have hbase : IntegrableOn
      (fun x : ℝ ↦ ((2 / a) ^ k * (k.factorial : ℝ)) * Real.exp (-(a / 2) * x)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (show -(a / 2) < 0 by linarith) 0).const_mul _
  refine hbase.mono'
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ k * Real.exp (-a * x)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_ge : (a / 2 * x) ^ k / (k.factorial : ℝ) ≤ Real.exp (a / 2 * x) := by
    have hhs := NormedSpace.expSeries_div_hasSum_exp (a / 2 * x)
    rw [← Real.exp_eq_exp_ℝ] at hhs
    rw [← hhs.tsum_eq]
    exact hhs.summable.le_tsum k fun j _ ↦ by positivity
  have hmul := mul_le_mul_of_nonneg_right hexp_ge (Real.exp_nonneg (-a * x))
  rw [← Real.exp_add, show a / 2 * x + -a * x = -(a / 2) * x by ring] at hmul
  have hpow : x ^ k = ((2 / a) ^ k * (k.factorial : ℝ)) *
      ((a / 2 * x) ^ k / (k.factorial : ℝ)) := by
    rw [mul_pow, div_pow, div_pow]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [hfac, ha0]
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma tendsto_pow_mul_cexp_neg_atTop_local (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    Tendsto (fun x : ℝ ↦ ((x : ℂ) ^ k) * Complex.exp (-a * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hreal : Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-a.re * x)) atTop (𝓝 0) := by
    have := tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hcomp := this.comp (tendsto_id.const_mul_atTop ha)
    have hdiv := hcomp.div_const (a.re ^ k)
    rw [zero_div] at hdiv
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨0, fun x _ ↦ ?_⟩)
    simp only [Function.comp_apply, id_eq, mul_pow, neg_mul]
    rw [mul_div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero k ha.ne')]
  refine hreal.congr' (Filter.eventually_atTop.mpr ⟨0, fun x hx ↦ ?_⟩)
  dsimp only
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx, Complex.norm_exp]
  simp [neg_mul]

private lemma integral_Ioi_pow_mul_cexp_neg_local (k : ℕ) {a : ℂ} (ha : 0 < a.re) :
    ∫ x in Set.Ioi (0 : ℝ), ((x : ℂ) ^ k) * Complex.exp (-a * (x : ℂ)) =
      (k.factorial : ℂ) / a ^ (k + 1) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hint : ∀ j : ℕ, IntegrableOn (fun x : ℝ ↦ ((x : ℂ) ^ j) * Complex.exp (-a * (x : ℂ)))
      (Set.Ioi 0) := fun j ↦ by
    refine (integrableOn_Ioi_pow_mul_exp_neg_mul_local j ha).mono' ?_
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
    · exact (by fun_prop : Continuous fun x : ℝ ↦
        ((x : ℂ) ^ j) * Complex.exp (-a * (x : ℂ))).aestronglyMeasurable
    · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hx),
        Complex.norm_exp]
      simp [neg_mul]
  induction k with
  | zero =>
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ -(a⁻¹ * Complex.exp (-a * (t : ℂ))))
        (Complex.exp (-a * (x : ℂ))) x := fun x ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
      have h2 := h1.cexp.const_mul a⁻¹ |>.neg
      convert h2 using 1
      field_simp [ha0]
    have htop : Tendsto (fun t : ℝ ↦ -(a⁻¹ * Complex.exp (-a * (t : ℂ)))) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_cexp_neg_atTop_local 0 ha).const_mul a⁻¹).neg
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
      (by simpa using hint 0) htop
    simpa [pow_one, one_div] using h
  | succ k ih =>
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t : ℝ ↦ -(((t : ℂ) ^ (k + 1) / a) * Complex.exp (-a * (t : ℂ))))
          (((x : ℂ) ^ (k + 1)) * Complex.exp (-a * (x : ℂ)) -
            (((k + 1 : ℕ) : ℂ) / a) * (((x : ℂ) ^ k) * Complex.exp (-a * (x : ℂ)))) x := fun x ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (k + 1) / a)
          (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k / a) x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).pow (k + 1)).div_const a
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-a * (t : ℂ)))
          (-a * Complex.exp (-a * (x : ℂ))) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ -a * (t : ℂ)) (-a) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-a)
        simpa [mul_comm] using h1.cexp
      have hmul := (hpow.mul hexp).neg
      convert hmul using 1
      field_simp [ha0]
      ring
    have htop : Tendsto (fun t : ℝ ↦ -(((t : ℂ) ^ (k + 1) / a) * Complex.exp (-a * (t : ℂ))))
        atTop (𝓝 0) := by
      have h1 := ((tendsto_pow_mul_cexp_neg_atTop_local (k + 1) ha).div_const a).neg
      simpa [div_mul_eq_mul_div] using h1
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
      ((hint (k + 1)).sub ((hint k).const_mul _)) htop
    simp only [Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero k), zero_div, zero_mul, neg_zero,
      sub_zero] at hftc
    rw [integral_sub (hint (k + 1)) ((hint k).const_mul _), integral_const_mul, sub_eq_zero] at hftc
    rw [hftc, ih, Nat.factorial_succ]
    push_cast
    field_simp [ha0]
    ring

private lemma norm_sub_mul_I_eq (α u : ℝ) :
    ‖(α : ℂ) - Complex.I * u‖ = Real.sqrt (α ^ 2 + u ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply]
  have hre : ((α : ℂ) - Complex.I * u).re = α := by simp
  have him : ((α : ℂ) - Complex.I * u).im = -u := by simp
  rw [hre, him]; simp [sq]

private lemma sub_mul_I_ne_zero {α : ℝ} (hα : 0 < α) (u : ℝ) :
    (α : ℂ) - Complex.I * u ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith

private lemma norm_inv_sub_mul_I_pow_le {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (u : ℝ) :
    ‖((α : ℂ) - Complex.I * u) ^ (j + 1)‖⁻¹ ≤ (α ^ (j - 1) * (α ^ 2 + u ^ 2))⁻¹ := by
  rw [norm_pow, norm_sub_mul_I_eq]
  have h1 : α ≤ Real.sqrt (α ^ 2 + u ^ 2) :=
    (Real.sqrt_sq hα.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
  have h2 : α ^ (j - 1) ≤ Real.sqrt (α ^ 2 + u ^ 2) ^ (j - 1) :=
    pow_le_pow_left₀ hα.le h1 (j - 1)
  have hsq : Real.sqrt (α ^ 2 + u ^ 2) ^ 2 = α ^ 2 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hpow : α ^ (j - 1) * (α ^ 2 + u ^ 2) ≤ Real.sqrt (α ^ 2 + u ^ 2) ^ (j + 1) := by
    rw [show j + 1 = (j - 1) + 2 by omega, pow_add, hsq]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  exact inv_anti₀ (by positivity) hpow

/-- Integrability over `ℝ` of the `j`-th Bromwich–Laplace kernel for `j ≥ 1` and `α > 0`. -/
theorem integrable_cexp_sub_mul_I_div_pow {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1)) := by
  have hbase : Integrable (fun u : ℝ ↦
      (Real.exp (α * v) / α ^ (j + 1)) * (1 + (α⁻¹ * u) ^ 2)⁻¹) :=
    (integrable_inv_one_add_mul_sq (inv_ne_zero hα.ne')).const_mul _
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun u ↦ pow_ne_zero _ (sub_mul_I_ne_zero hα u))
  refine hbase.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
  rw [norm_div, Complex.norm_exp,
    show (((α : ℂ) - Complex.I * u) * v).re = α * v by simp,
    div_eq_mul_inv]
  have hle := norm_inv_sub_mul_I_pow_le hα hj u
  have heq : (Real.exp (α * v) / α ^ (j + 1)) * (1 + (α⁻¹ * u) ^ 2)⁻¹ =
      Real.exp (α * v) * (α ^ (j - 1) * (α ^ 2 + u ^ 2))⁻¹ := by
    have hα0 : α ≠ 0 := hα.ne'
    have hden1 : 1 + (α⁻¹ * u) ^ 2 ≠ 0 := by positivity
    have hden2 : α ^ 2 + u ^ 2 ≠ 0 := by positivity
    rw [show j + 1 = (j - 1) + 2 by omega, pow_add]
    field_simp [hα0, hden1, hden2]
  rw [heq]
  exact mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma integral_cexp_one_sub_mul_I_div_pow {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    ∫ t : ℝ, Complex.exp (((1 : ℂ) - Complex.I * t) * v) / ((1 : ℂ) - Complex.I * t) ^ (j + 1) =
      if 0 < v then ((2 * Real.pi * v ^ j / (j.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun x ↦
    if 0 < x then ((x ^ j * Real.exp (-x) / (j.factorial : ℝ) : ℝ) : ℂ) else 0
  have hf_cont : Continuous f := by
    have h0 : ((0 : ℝ) ^ j * Real.exp (-0) / (j.factorial : ℝ) : ℝ) = 0 := by
      simp [zero_pow (by omega : j ≠ 0)]
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · exact continuousAt_const.congr
        (Filter.eventually_of_mem (Iio_mem_nhds hx) fun y hy ↦
          (ite_eq_right (not_lt_of_gt hy)).symm)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      have hcont0 : ContinuousAt
          (fun y : ℝ ↦ ((y ^ j * Real.exp (-y) / (j.factorial : ℝ) : ℝ) : ℂ)) 0 := by fun_prop
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont0 ε hε
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      simp only [f, lt_self_iff_false, ↓reduceIte]
      split_ifs with hy0
      · have hball' := hball hy
        rw [h0, Complex.ofReal_zero, dist_zero_right] at hball'
        simpa [dist_zero_right] using hball'
      · simpa using hε
    · exact (by fun_prop : Continuous fun y : ℝ ↦
        ((y ^ j * Real.exp (-y) / (j.factorial : ℝ) : ℝ) : ℂ)).continuousAt.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy ↦ (ite_eq_left hy).symm)
  have hf_int : Integrable f := by
    have h1 : IntegrableOn (fun x : ℝ ↦
        ((x ^ j * Real.exp (-x) / (j.factorial : ℝ) : ℝ) : ℂ)) (Set.Ioi 0) := by
      have hr : IntegrableOn (fun x : ℝ ↦ x ^ j * Real.exp (-x)) (Set.Ioi 0) := by
        simpa [neg_one_mul] using integrableOn_Ioi_pow_mul_exp_neg_mul_local j zero_lt_one
      exact (hr.div_const (j.factorial : ℝ)).ofReal
    rw [← integrable_indicator_iff measurableSet_Ioi] at h1
    refine h1.congr (Eventually.of_forall fun x ↦ ?_)
    simp [Set.indicator, f]
  have hF : ∀ ξ : ℝ, 𝓕 f ξ = ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)⁻¹ ^ (j + 1) := by
    intro ξ
    rw [Real.fourier_eq']
    have hind : (fun x : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I)) • f x) =
        (Set.Ioi (0 : ℝ)).indicator (fun x : ℝ ↦
          ((j.factorial : ℂ)⁻¹) *
            (((x : ℂ) ^ j) *
              Complex.exp (-(1 + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (x : ℂ)))) := by
      ext x
      by_cases hx : 0 < x
      · have hxI : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hx
        simp only [Set.indicator_of_mem hxI, f, ite_eq_left hx, smul_eq_mul, RCLike.inner_apply,
          conj_trivial]
        push_cast
        rw [div_eq_inv_mul]
        have hrearr :
            Complex.exp (-2 * (Real.pi : ℂ) * ((ξ : ℂ) * (x : ℂ)) * Complex.I) *
              (((j.factorial : ℂ))⁻¹ * ((x : ℂ) ^ j * Complex.exp (-(x : ℂ)))) =
            ((j.factorial : ℂ))⁻¹ *
              ((x : ℂ) ^ j *
                (Complex.exp (-2 * (Real.pi : ℂ) * ((ξ : ℂ) * (x : ℂ)) * Complex.I) *
                  Complex.exp (-(x : ℂ)))) := by ring
        rw [hrearr, ← Complex.exp_add]
        congr 3; ring
      · simp [f, hx]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul]
    have ha : 0 < ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I).re := by simp
    rw [integral_Ioi_pow_mul_cexp_neg_local j ha]
    have hfac : ((j.factorial : ℂ)) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul, inv_pow]
  have hF_int : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun ξ : ℝ ↦ ((1 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)⁻¹ ^ (j + 1) from
      funext hF]
    have hbase := integrable_cexp_sub_mul_I_div_pow zero_lt_one hj 0
    have hcomp := hbase.comp_mul_left' (show (-2 * Real.pi) ≠ 0 by positivity)
    refine hcomp.congr (Eventually.of_forall fun ξ ↦ ?_)
    simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_div, inv_pow]
    congr 1
    push_cast; ring
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hF_int) v
  rw [Real.fourierInv_eq'] at hinv
  have hchange :
      ∫ ξ : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ ξ v) * Complex.I)) • 𝓕 f ξ =
        ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ t : ℝ, Complex.exp (-Complex.I * t * v) / ((1 : ℂ) - Complex.I * t) ^ (j + 1) := by
    have hcomp := Measure.integral_comp_mul_left (g := fun t : ℝ ↦
      Complex.exp (-Complex.I * t * v) / ((1 : ℂ) - Complex.I * t) ^ (j + 1)) (-2 * Real.pi)
    rw [abs_inv, neg_mul, abs_neg, abs_of_pos Real.two_pi_pos] at hcomp
    rw [← hcomp]
    congr 1; ext ξ
    rw [hF ξ, smul_eq_mul, inv_pow, div_eq_mul_inv]
    congr 2
    · simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    · congr 1; push_cast; ring
  rw [hchange] at hinv
  have hmul := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (v : ℂ) * z) hinv
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hlhs : ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (v : ℂ) *
      (((2 * Real.pi)⁻¹ : ℝ) •
        ∫ t : ℝ, Complex.exp (-Complex.I * t * v) / ((1 : ℂ) - Complex.I * t) ^ (j + 1)) =
      ∫ t : ℝ, Complex.exp (((1 : ℂ) - Complex.I * t) * v) /
        ((1 : ℂ) - Complex.I * t) ^ (j + 1) := by
    rw [Complex.real_smul]
    have hrearr :
        ((2 * Real.pi : ℝ) : ℂ) * Complex.exp (v : ℂ) *
          ((((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
            ∫ t : ℝ, Complex.exp (-Complex.I * t * v) / ((1 : ℂ) - Complex.I * t) ^ (j + 1)) =
        (((2 * Real.pi) * (2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (Complex.exp (v : ℂ) *
            ∫ t : ℝ, Complex.exp (-Complex.I * t * v) / ((1 : ℂ) - Complex.I * t) ^ (j + 1)) := by
      push_cast; ring
    rw [hrearr, mul_inv_cancel₀ hpi, Complex.ofReal_one, one_mul, ← integral_const_mul]
    congr 1; ext t
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2; ring
  rw [hlhs] at hmul
  rw [hmul]
  dsimp only [f]
  split_ifs with hv
  · push_cast
    have hrearr :
        2 * (Real.pi : ℂ) * Complex.exp (v : ℂ) *
          ((v : ℂ) ^ j * Complex.exp (-(v : ℂ)) / (j.factorial : ℂ)) =
        2 * (Real.pi : ℂ) * (v : ℂ) ^ j *
          (Complex.exp (v : ℂ) * Complex.exp (-(v : ℂ))) / (j.factorial : ℂ) := by ring
    rw [hrearr, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  · simp

/-- Full-line Bromwich–Laplace positive-part kernel identity for `j ≥ 1` and `α > 0`:
`∫ u : ℝ, Complex.exp ((α - I * u) * v) / (α - I * u) ^ (j + 1)` equals
`if 0 < v then 2π v^j / j! else 0`. -/
theorem integral_cexp_sub_mul_I_div_pow {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    ∫ u : ℝ, Complex.exp (((α : ℂ) - Complex.I * u) * v) /
        ((α : ℂ) - Complex.I * u) ^ (j + 1) =
      if 0 < v then ((2 * Real.pi * v ^ j / (j.factorial : ℝ) : ℝ) : ℂ) else 0 := by
  have hcomp := Measure.integral_comp_mul_left (g := fun u : ℝ ↦
    Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1)) α
  rw [abs_inv, abs_of_pos hα] at hcomp
  have hcongr : ∫ t : ℝ,
      Complex.exp (((α : ℂ) - Complex.I * (α * t : ℝ)) * v) /
        ((α : ℂ) - Complex.I * (α * t : ℝ)) ^ (j + 1) =
      ((α : ℂ) ^ (j + 1))⁻¹ *
        ∫ t : ℝ, Complex.exp (((1 : ℂ) - Complex.I * t) * ((α * v : ℝ) : ℂ)) /
          ((1 : ℂ) - Complex.I * t) ^ (j + 1) := by
    rw [← integral_const_mul]
    congr 1; ext t
    have hfac : ((α : ℂ) - Complex.I * (α * t : ℝ)) ^ (j + 1) =
        (α : ℂ) ^ (j + 1) * ((1 : ℂ) - Complex.I * t) ^ (j + 1) := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hexp : Complex.exp (((α : ℂ) - Complex.I * (α * t : ℝ)) * v) =
        Complex.exp (((1 : ℂ) - Complex.I * t) * ((α * v : ℝ) : ℂ)) := by
      congr 1; push_cast; ring
    rw [hfac, hexp, div_eq_mul_inv, mul_inv, mul_comm ((α : ℂ) ^ (j + 1))⁻¹, ← mul_assoc,
      mul_comm _ ((α : ℂ) ^ (j + 1))⁻¹, div_eq_mul_inv]
  have hα_pos_iff : 0 < α * v ↔ 0 < v := mul_pos_iff_of_pos_left hα
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have hfull : ∫ t : ℝ,
      Complex.exp (((α : ℂ) - Complex.I * (α * t : ℝ)) * v) /
        ((α : ℂ) - Complex.I * (α * t : ℝ)) ^ (j + 1) =
      (α⁻¹ : ℝ) •
        ∫ u : ℝ, Complex.exp (((α : ℂ) - Complex.I * u) * v) /
          ((α : ℂ) - Complex.I * u) ^ (j + 1) :=
    hcomp
  have hmul := congrArg (fun z : ℂ ↦ (α : ℂ) * z) hfull.symm
  rw [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hα0, one_mul] at hmul
  rw [hmul, hcongr, integral_cexp_one_sub_mul_I_div_pow hj (α * v)]
  split_ifs with hαv hv hv'
  · push_cast
    rw [mul_pow, pow_succ]
    field_simp [hα0]
  · exact absurd (hα_pos_iff.mp hαv) hv
  · exact absurd (hα_pos_iff.mpr hv') hαv
  · simp

/-- Half-line real-part Bromwich–Laplace positive-part kernel identity for `j ≥ 1` and `α > 0`:
`∫ u in Ioi 0, Complex.re (exp ((α - I * u) * v) / (α - I * u) ^ (j + 1))` equals
`(π / j!) * (if 0 < v then v^j else 0)`. -/
theorem integral_Ioi_re_cexp_sub_mul_I_div_pow {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j)
    (v : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.re (Complex.exp (((α : ℂ) - Complex.I * u) * v) /
        ((α : ℂ) - Complex.I * u) ^ (j + 1)) =
      (Real.pi / (j.factorial : ℝ)) * (if 0 < v then v ^ j else 0) := by
  let g : ℝ → ℂ := fun u ↦
    Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1)
  have hg_int : Integrable g := integrable_cexp_sub_mul_I_div_pow hα hj v
  have hre_int : Integrable (fun u : ℝ ↦ (g u).re) := hg_int.re
  have hconj : ∀ u : ℝ, g (-u) = (starRingEnd ℂ) (g u) := fun u ↦ by
    dsimp [g]
    rw [map_div₀, map_pow, ← Complex.exp_conj]
    congr 2
    · simp [Complex.conj_ofReal]
    · simp [Complex.conj_ofReal]
  have heven_re : ∀ u : ℝ, (g (-u)).re = (g u).re := fun u ↦ by
    rw [hconj u]
    simp
  have hsplit : ∫ u : ℝ, (g u).re = 2 * ∫ u in Set.Ioi (0 : ℝ), (g u).re := by
    rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
      hre_int.integrableOn hre_int.integrableOn]
    have hleft : ∫ u in Set.Iic (0 : ℝ), (g u).re = ∫ u in Set.Ioi (0 : ℝ), (g u).re := by
      rw [← neg_zero, ← integral_comp_neg_Ioi (c := (0 : ℝ))]
      simp only [neg_zero]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ heven_re u
    rw [hleft]; ring
  have hre := congrArg Complex.re (integral_cexp_sub_mul_I_div_pow hα hj v)
  rw [← RCLike.re_to_complex, ← integral_re hg_int] at hre
  have hre_eq : ∫ u : ℝ, RCLike.re (g u) = 2 * ∫ u in Set.Ioi (0 : ℝ), (g u).re := hsplit
  rw [hre_eq] at hre
  have hval : ∫ u in Set.Ioi (0 : ℝ), (g u).re =
      (Real.pi / (j.factorial : ℝ)) * (if 0 < v then v ^ j else 0) := by
    split_ifs at hre ⊢ with hv
    · simp only [Complex.ofReal_re] at hre
      rw [show 2 * Real.pi * v ^ j / (j.factorial : ℝ) =
        2 * ((Real.pi / (j.factorial : ℝ)) * v ^ j) by ring] at hre
      linarith
    · simp only [Complex.zero_re] at hre; linarith
  exact hval

/-- Damped full-line Bromwich–Laplace positive-part kernel identity for `j ≥ 1` and `α > 0`:
`∫ u : ℝ, Complex.exp (-I * u * v) / (α - I * u) ^ (j + 1)` equals
`if 0 < v then 2π v^j exp(-α v) / j! else 0`. -/
theorem integral_cexp_neg_I_mul_div_pow {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j) (v : ℝ) :
    ∫ u : ℝ, Complex.exp (-Complex.I * u * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1) =
      if 0 < v then ((2 * Real.pi * v ^ j * Real.exp (-α * v) / (j.factorial : ℝ) : ℝ) : ℂ)
      else 0 := by
  have hcongr : ∫ u : ℝ, Complex.exp (-Complex.I * u * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1) =
      Complex.exp (-((α : ℂ) * v)) *
        ∫ u : ℝ, Complex.exp (((α : ℂ) - Complex.I * u) * v) /
          ((α : ℂ) - Complex.I * u) ^ (j + 1) := by
    rw [← integral_const_mul]
    congr 1; ext u
    rw [mul_div_assoc', ← Complex.exp_add]
    congr 2; ring
  rw [hcongr, integral_cexp_sub_mul_I_div_pow hα hj v]
  split_ifs with hv
  · rw [show (-((α : ℂ) * v)) = ((-(α * v) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      neg_mul]
    push_cast; ring
  · simp

/-- Damped half-line real-part Bromwich–Laplace positive-part kernel identity for `j ≥ 1` and
`α > 0`: `∫ u in Ioi 0, Complex.re (exp (-I * u * v) / (α - I * u) ^ (j + 1))` equals
`(π / j!) * (if 0 < v then v^j exp(-α v) else 0)`. -/
theorem integral_Ioi_re_cexp_neg_I_mul_div_pow {α : ℝ} (hα : 0 < α) {j : ℕ} (hj : 1 ≤ j)
    (v : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), Complex.re (Complex.exp (-Complex.I * u * v) /
        ((α : ℂ) - Complex.I * u) ^ (j + 1)) =
      (Real.pi / (j.factorial : ℝ)) * (if 0 < v then v ^ j * Real.exp (-α * v) else 0) := by
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), Complex.re (Complex.exp (-Complex.I * u * v) /
        ((α : ℂ) - Complex.I * u) ^ (j + 1)) =
      Real.exp (-α * v) * ∫ u in Set.Ioi (0 : ℝ),
        Complex.re (Complex.exp (((α : ℂ) - Complex.I * u) * v) /
          ((α : ℂ) - Complex.I * u) ^ (j + 1)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have heq : ((Real.exp (-α * v) : ℝ) : ℂ) *
        (Complex.exp (((α : ℂ) - Complex.I * u) * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1)) =
        Complex.exp (-Complex.I * u * v) / ((α : ℂ) - Complex.I * u) ^ (j + 1) := by
      rw [Complex.ofReal_exp, mul_div_assoc', ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [← heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hcongr, integral_Ioi_re_cexp_sub_mul_I_div_pow hα hj v]
  split_ifs with hv <;> ring

end HigherOrderKernels

end MeasureTheory
