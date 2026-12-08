module

public import PaperLib.Probability.RandomMatrixUniversality.AiryIntegral
public import PaperLib.Probability.RandomMatrixUniversality.DysonKernel

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Steepest-Descent Phase Analysis for `johanssonKernel`

Analytic machinery for the soft-edge steepest-descent limit of the finite-`N` Johansson /
Brézin--Hikami kernel `johanssonKernel` for `A + √t GUE(N)` at `t ∈ (0, 1/8]`:

1. **Joukowsky ellipse and scaled semicircle Cauchy transform**: exact closed form
   `scaledSemicircleCauchy t (joukowskyEllipse t α θ) = (α e^{iθ})⁻¹`, quadratic equation
   `(1 - t) g² - ζ g + 1 = 0`, and exact values of `g`, `g'`, `g''` at the double saddle
   `w_c = 2 - t`.
2. **Exact global steepest-descent phase inequalities**: exact identity for
   `semicircleRePhase` on the Joukowsky ellipse, quartic vertical-line descent on `c_w + i y`
   for `|y| ≤ √(2t)`, and unconditional empirical Gaussian tail on `|y| ≥ √(2t)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory Polynomial ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix Topology

namespace ProbabilityTheory

/-! ### Joukowsky Ellipse and Scaled Semicircle Cauchy Transform -/

/-- Horizontal semi-axis `α + (1 - t) / α` of the Joukowsky ellipse for `A + √t GUE`. -/
def joukowskyA (t α : ℝ) : ℝ := α + (1 - t) / α

/-- Definitional expansion of `ProbabilityTheory.joukowskyA`. -/
theorem joukowskyA_def (t α : ℝ) : joukowskyA t α = α + (1 - t) / α := (rfl)

/-- Vertical semi-axis `α - (1 - t) / α` of the Joukowsky ellipse for `A + √t GUE`. -/
def joukowskyB (t α : ℝ) : ℝ := α - (1 - t) / α

/-- Definitional expansion of `ProbabilityTheory.joukowskyB`. -/
theorem joukowskyB_def (t α : ℝ) : joukowskyB t α = α - (1 - t) / α := (rfl)

/-- Positively oriented Joukowsky ellipse `θ ↦ A cos θ + i B sin θ`. -/
def joukowskyEllipse (t α θ : ℝ) : ℂ :=
  ((joukowskyA t α * Real.cos θ : ℝ) : ℂ) + ((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I

/-- Definitional expansion of `ProbabilityTheory.joukowskyEllipse`. -/
theorem joukowskyEllipse_def (t α θ : ℝ) :
    joukowskyEllipse t α θ =
      ((joukowskyA t α * Real.cos θ : ℝ) : ℂ) +
        ((joukowskyB t α * Real.sin θ : ℝ) : ℂ) * Complex.I := (rfl)

@[simp] theorem joukowskyA_one (t : ℝ) : joukowskyA t 1 = 2 - t := by
  rw [joukowskyA_def]; ring

@[simp] theorem joukowskyB_one (t : ℝ) : joukowskyB t 1 = t := by
  rw [joukowskyB_def]; ring

@[simp] theorem joukowskyEllipse_zero (t α : ℝ) :
    joukowskyEllipse t α 0 = (joukowskyA t α : ℂ) := by
  simp [joukowskyEllipse_def]

/-- Exponential form `α e^{iθ} + ((1 - t) / α) e^{-iθ}` of the Joukowsky ellipse. -/
theorem joukowskyEllipse_eq_exp (t α θ : ℝ) :
    joukowskyEllipse t α θ =
      (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) +
        (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(θ : ℂ) * Complex.I) := by
  rw [joukowskyEllipse_def, joukowskyA_def, joukowskyB_def,
    show -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  apply Complex.ext <;> simp [Real.cos_neg, Real.sin_neg] <;> ring

/-- Focal relation `A² - B² = 4(1 - t)` of the Joukowsky ellipse. -/
theorem joukowskyA_sq_sub_joukowskyB_sq (t : ℝ) {α : ℝ} (hα : α ≠ 0) :
    joukowskyA t α ^ 2 - joukowskyB t α ^ 2 = 4 * (1 - t) := by
  rw [joukowskyA_def, joukowskyB_def]; field_simp [hα]; ring

/-- Distance from the right vertex `joukowskyA t α` to the semicircle edge `2 √(1 - t)`. -/
theorem joukowskyA_sub_two_sqrt {t α : ℝ} (ht : t < 1) (hα : 0 < α) :
    joukowskyA t α - 2 * Real.sqrt (1 - t) = (α - Real.sqrt (1 - t)) ^ 2 / α := by
  have h1t : 0 ≤ 1 - t := by linarith
  rw [joukowskyA_def]; field_simp [hα.ne']; nlinarith [Real.sq_sqrt h1t]

private lemma sqrt_one_sub_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.sqrt (1 - t) < 1 - t / 2 := by
  rw [Real.sqrt_lt' (by linarith)]; nlinarith

/-- For `t ∈ (0, 1/8]` and `α ∈ [1 - t/4, 1]`, the vertex gap satisfies
`joukowskyA t α - 2 √(1 - t) ≥ t² / 16`. -/
theorem joukowskyA_sub_two_sqrt_ge {t α : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (hα_lo : 1 - t / 4 ≤ α) (hα_hi : α ≤ 1) :
    t ^ 2 / 16 ≤ joukowskyA t α - 2 * Real.sqrt (1 - t) := by
  have hα_pos : 0 < α := by linarith
  rw [joukowskyA_sub_two_sqrt (by linarith) hα_pos]
  have hsq : Real.sqrt (1 - t) < 1 - t / 2 := sqrt_one_sub_lt ht0 (by linarith)
  have hgap : t / 4 ≤ α - Real.sqrt (1 - t) := by linarith
  have hnum : (t / 4) ^ 2 ≤ (α - Real.sqrt (1 - t)) ^ 2 := by nlinarith
  rw [le_div_iff₀ hα_pos]
  nlinarith

/-- Exact distance lower bound: every point on the Joukowsky ellipse `joukowskyEllipse t α θ`
(`α > √(1 - t)`) lies at distance at least `joukowskyA t α - 2 √(1 - t)` from the semicircle
support `[-2 √(1 - t), 2 √(1 - t)]`. -/
theorem norm_joukowskyEllipse_sub_ofReal_ge {t α : ℝ} (ht : t < 1)
    (hα : Real.sqrt (1 - t) < α) (θ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))) :
    joukowskyA t α - 2 * Real.sqrt (1 - t) ≤ ‖joukowskyEllipse t α θ - (x : ℂ)‖ := by
  set r := Real.sqrt (1 - t)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hα_pos : 0 < α := lt_of_le_of_lt hr hα
  have hA_ge : 2 * r ≤ joukowskyA t α := by
    have := joukowskyA_sub_two_sqrt ht hα_pos
    have hnn : 0 ≤ (α - r) ^ 2 / α := div_nonneg (sq_nonneg _) hα_pos.le
    linarith
  have hB2 : joukowskyB t α ^ 2 = joukowskyA t α ^ 2 - 4 * r ^ 2 := by
    have := joukowskyA_sq_sub_joukowskyB_sq t hα_pos.ne'
    linarith
  have hnorm_sq : ‖joukowskyEllipse t α θ - (x : ℂ)‖ ^ 2 =
      (joukowskyA t α * Real.cos θ - x) ^ 2 + (joukowskyB t α * Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [joukowskyEllipse_def, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, sub_zero]
    ring
  have hcos_le : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
  have hx_le : |x| ≤ 2 * r := abs_le.mpr hx
  have hxc : x * Real.cos θ ≤ 2 * r := by
    have := mul_le_mul hx_le hcos_le (abs_nonneg _) (by positivity)
    rw [mul_one, ← abs_mul] at this
    exact (le_abs_self _).trans this
  have hsq_le : (joukowskyA t α - 2 * r) ^ 2 ≤ ‖joukowskyEllipse t α θ - (x : ℂ)‖ ^ 2 := by
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    have hid : ‖joukowskyEllipse t α θ - (x : ℂ)‖ ^ 2 - (joukowskyA t α - 2 * r) ^ 2 =
        (joukowskyA t α - 2 * r) * (4 * r - 2 * x * Real.cos θ) +
          (2 * r * Real.cos θ - x) ^ 2 := by
      rw [hnorm_sq, mul_pow, hB2, hsin2]; ring
    nlinarith [sq_nonneg (2 * r * Real.cos θ - x)]
  nlinarith [norm_nonneg (joukowskyEllipse t α θ - (x : ℂ))]

/-- Semicircle density `(2 π (1 - t))⁻¹ √(4 (1 - t) - x²)` of variance `1 - t`. -/
def scaledSemicircleDensity (t x : ℝ) : ℝ :=
  (2 * Real.pi * (1 - t))⁻¹ * Real.sqrt (4 * (1 - t) - x ^ 2)

/-- Definitional expansion of `ProbabilityTheory.scaledSemicircleDensity`. -/
theorem scaledSemicircleDensity_def (t x : ℝ) :
    scaledSemicircleDensity t x =
      (2 * Real.pi * (1 - t))⁻¹ * Real.sqrt (4 * (1 - t) - x ^ 2) := (rfl)

/-- Cauchy--Stieltjes transform of the semicircle law of variance `1 - t`. -/
def scaledSemicircleCauchy (t : ℝ) (ζ : ℂ) : ℂ :=
  ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
    (ζ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)

/-- Definitional expansion of `ProbabilityTheory.scaledSemicircleCauchy`. -/
theorem scaledSemicircleCauchy_def (t : ℝ) (ζ : ℂ) :
    scaledSemicircleCauchy t ζ =
      ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
        (ζ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ) := (rfl)

/-- Empirical Cauchy--Stieltjes transform `N⁻¹ ∑_m (ζ - a_m)⁻¹`. -/
def empiricalCauchy {N : ℕ} (a : Fin N → ℝ) (ζ : ℂ) : ℂ :=
  ((N : ℂ))⁻¹ * ∑ m : Fin N, (ζ - (a m : ℂ))⁻¹

/-- Definitional expansion of `ProbabilityTheory.empiricalCauchy`. -/
theorem empiricalCauchy_def {N : ℕ} (a : Fin N → ℝ) (ζ : ℂ) :
    empiricalCauchy a ζ = ((N : ℂ))⁻¹ * ∑ m : Fin N, (ζ - (a m : ℂ))⁻¹ := (rfl)

/-- `scaledSemicircleDensity t` integrates to `1` over `[-2 √(1 - t), 2 √(1 - t)]` for `t < 1`. -/
theorem integral_scaledSemicircleDensity {t : ℝ} (ht : t < 1) :
    ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      scaledSemicircleDensity t x = 1 := by
  set r := Real.sqrt (1 - t)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(2 * r) ≤ 2 * r)]
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := Real.pi) (f := fun φ ↦ 2 * r * Real.cos φ)
    (f' := fun φ ↦ -(2 * r * Real.sin φ))
    (g := fun x ↦ scaledSemicircleDensity t x)
    (fun φ _ ↦ by
      simpa [mul_assoc, mul_neg, neg_mul] using (Real.hasDerivAt_cos φ).const_mul (2 * r))
    (Continuous.continuousOn (by fun_prop))
    (by
      unfold scaledSemicircleDensity
      exact Continuous.continuousOn (by fun_prop))
  have hbounds : 2 * r * Real.cos 0 = 2 * r ∧ 2 * r * Real.cos Real.pi = -(2 * r) := by
    simp [Real.cos_zero, Real.cos_pi]
  rw [hbounds.1, hbounds.2, intervalIntegral.integral_symm (-(2 * r)) (2 * r)] at hsub
  have hsub' : ∫ φ in (0 : ℝ)..Real.pi,
      (-(2 * r * Real.sin φ)) * scaledSemicircleDensity t (2 * r * Real.cos φ) =
      -(∫ x in (-(2 * r))..(2 * r), scaledSemicircleDensity t x) := by
    simpa [Function.comp_def, mul_comm] using hsub
  have hval : ∫ φ in (0 : ℝ)..Real.pi,
      (-(2 * r * Real.sin φ)) * scaledSemicircleDensity t (2 * r * Real.cos φ) = -1 := by
    have hcongr : ∀ φ ∈ Set.uIcc (0 : ℝ) Real.pi,
        (-(2 * r * Real.sin φ)) * scaledSemicircleDensity t (2 * r * Real.cos φ) =
          -(2 / Real.pi) * Real.sin φ ^ 2 := by
      intro φ hφ
      rw [Set.uIcc_of_le Real.pi_pos.le] at hφ
      have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
      have hsq : Real.sqrt (4 * (1 - t) - (2 * r * Real.cos φ) ^ 2) = 2 * r * Real.sin φ := by
        rw [show 4 * (1 - t) - (2 * r * Real.cos φ) ^ 2 = (2 * r * Real.sin φ) ^ 2 by
          rw [mul_pow, mul_pow, mul_pow, hr2]; nlinarith [Real.sin_sq_add_cos_sq φ]]
        exact Real.sqrt_sq (by positivity)
      rw [scaledSemicircleDensity_def, hsq, ← hr2]
      field_simp [Real.pi_ne_zero, hr.ne']
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_sin_sq]
    simp only [Real.sin_zero, Real.sin_pi, zero_mul, sub_zero, sub_self, zero_add]
    field_simp [Real.pi_ne_zero]
  linarith

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ φ in (-Real.pi)..Real.pi, Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm; simp [two_mul]
  · simp only [hm, ↓reduceIte]
    have hmc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have hderiv (φ : ℝ) : HasDerivAt
        (fun x : ℝ ↦ Complex.exp ((m : ℂ) * (x : ℂ) * Complex.I) / ((m : ℂ) * Complex.I))
        (Complex.exp ((m : ℂ) * (φ : ℂ) * Complex.I)) φ := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℂ) * (x : ℂ) * Complex.I)
          ((m : ℂ) * Complex.I) φ := by
        simpa [mul_assoc] using
          ((Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (m : ℂ)).mul_const Complex.I
      have h2 := (Complex.hasDerivAt_exp _).comp φ h1
      simpa [mul_div_cancel_right₀ _ hmc] using h2.div_const ((m : ℂ) * Complex.I)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ ↦ hderiv φ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have heq : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
        Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) := by
      have hdiff : (m : ℂ) * (Real.pi : ℂ) * Complex.I -
          (m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [← sub_eq_zero]
      have h := Complex.exp_int_mul_two_pi_mul_I m
      have hfac : Complex.exp ((m : ℂ) * (Real.pi : ℂ) * Complex.I) =
          Complex.exp ((m : ℂ) * ((-Real.pi : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [hfac, h, mul_one, sub_self]
    rw [heq, sub_self]

private lemma sub_mul_exp_I_ne_zero {u : ℂ} (hu : ‖u‖ < 1) (φ : ℝ) :
    1 - u * Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
  have : ‖u * Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one] at this; linarith

private lemma integral_two_sin_sq_div_one_sub_exp {u : ℂ} (hu : ‖u‖ < 1) :
    ∫ φ in (-Real.pi)..Real.pi,
        ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) * (1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ =
      (Real.pi : ℂ) * (2 - u ^ 2) := by
  have h2sin (φ : ℝ) : ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) =
      1 - (Complex.exp ((2 : ℂ) * (φ : ℂ) * Complex.I) +
        Complex.exp ((-2 : ℂ) * (φ : ℂ) * Complex.I)) / 2 := by
    have h1 : Complex.exp ((2 : ℂ) * (φ : ℂ) * Complex.I) =
        ((Real.cos (2 * φ) : ℝ) : ℂ) + ((Real.sin (2 * φ) : ℝ) : ℂ) * Complex.I := by
      rw [show (2 : ℂ) * (φ : ℂ) * Complex.I = ((2 * φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I]
    have h2 : Complex.exp ((-2 : ℂ) * (φ : ℂ) * Complex.I) =
        ((Real.cos (2 * φ) : ℝ) : ℂ) - ((Real.sin (2 * φ) : ℝ) : ℂ) * Complex.I := by
      rw [show (-2 : ℂ) * (φ : ℂ) * Complex.I = ((-(2 * φ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
    rw [h1, h2, show ((Real.cos (2 * φ) : ℝ) : ℂ) + ((Real.sin (2 * φ) : ℝ) : ℂ) * Complex.I +
        (((Real.cos (2 * φ) : ℝ) : ℂ) - ((Real.sin (2 * φ) : ℝ) : ℂ) * Complex.I) =
        2 * ((Real.cos (2 * φ) : ℝ) : ℂ) by ring, mul_div_cancel_left₀ _ two_ne_zero]
    apply Complex.ext
    · simp only [Complex.ofReal_re, Complex.sub_re, Complex.one_re, Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    · simp only [Complex.ofReal_im, Complex.sub_im, Complex.one_im, sub_self]
  let f : ℕ → ℝ → ℂ := fun n φ ↦
    ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) * (u * Complex.exp ((φ : ℂ) * Complex.I)) ^ n
  have hsum_pt (φ : ℝ) :
      ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) * (1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ =
        ∑' n : ℕ, f n φ := by
    have hnu : ‖u * Complex.exp ((φ : ℂ) * Complex.I)‖ < 1 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]; exact hu
    dsimp only [f]; rw [← tsum_geometric_of_norm_lt_one hnu]; exact tsum_mul_left.symm
  have hterm (n : ℕ) : ∫ φ in (-Real.pi)..Real.pi, f n φ =
      if n = 0 then (2 * Real.pi : ℂ) else if n = 2 then -(Real.pi : ℂ) * u ^ 2 else 0 := by
    have hf_rew (φ : ℝ) : f n φ = u ^ n * Complex.exp (((n : ℤ) : ℂ) * (φ : ℂ) * Complex.I) -
        (u ^ n / 2) * Complex.exp ((((n : ℤ) + 2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) -
        (u ^ n / 2) * Complex.exp ((((n : ℤ) - 2 : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by
      dsimp only [f]; rw [h2sin, mul_pow, ← Complex.exp_nat_mul]
      have hmul (k : ℤ) : Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) *
          Complex.exp ((n : ℂ) * ((φ : ℂ) * Complex.I)) =
          Complex.exp ((((n : ℤ) + k : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have ha := hmul 2; have hb := hmul (-2)
      have hc : Complex.exp ((n : ℂ) * ((φ : ℂ) * Complex.I)) =
          Complex.exp (((n : ℤ) : ℂ) * (φ : ℂ) * Complex.I) := by congr 1; push_cast; ring
      simp only [Int.cast_ofNat, Int.cast_neg, sub_eq_add_neg] at ha hb ⊢
      linear_combination -(u ^ n / 2) * ha - (u ^ n / 2) * hb + u ^ n * hc
    simp_rw [hf_rew]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_exp_int_mul_I, integral_exp_int_mul_I, integral_exp_int_mul_I]
    rcases n with _ | _ | _ | k
    · simp
    · simp
    · simp; ring
    · simp only [Nat.cast_add, Nat.cast_one]
      have h1 : (k : ℤ) + 1 + 1 + 1 ≠ 0 := by omega
      have h2 : (k : ℤ) + 1 + 1 + 1 + 2 ≠ 0 := by omega
      have h3 : (k : ℤ) + 1 + 1 + 1 - 2 ≠ 0 := by omega
      simp only [h1, h2, h3, ↓reduceIte]; simp
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  simp_rw [hsum_pt]; rw [intervalIntegral.integral_of_le hle]
  have htsum : ∫ φ in Set.Ioc (-Real.pi) Real.pi, ∑' n : ℕ, f n φ =
      ∑' n : ℕ, ∫ φ in Set.Ioc (-Real.pi) Real.pi, f n φ := by
    refine integral_tsum
      (fun n ↦ (Continuous.aestronglyMeasurable (by dsimp only [f]; fun_prop))) ?_
    have hnorm_le (n : ℕ) :
        ∫⁻ φ in Set.Ioc (-Real.pi) Real.pi, ‖f n φ‖ₑ ≤
          ENNReal.ofReal (2 * (2 * Real.pi) * ‖u‖ ^ n) := by
      have hpt (φ : ℝ) : ‖f n φ‖ ≤ 2 * ‖u‖ ^ n := by
        dsimp only [f]
        rw [norm_mul, norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        nlinarith [Real.sin_sq_le_one φ, pow_nonneg (norm_nonneg u) n]
      calc ∫⁻ φ in Set.Ioc (-Real.pi) Real.pi, ‖f n φ‖ₑ
          ≤ ∫⁻ _ in Set.Ioc (-Real.pi) Real.pi, ENNReal.ofReal (2 * ‖u‖ ^ n) :=
            lintegral_mono fun φ ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt φ)
        _ = ENNReal.ofReal (2 * (2 * Real.pi) * ‖u‖ ^ n) := by
            rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hnorm_le)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
      ((summable_geometric_of_lt_one (norm_nonneg u) hu).mul_left (2 * (2 * Real.pi)))]
    exact ENNReal.ofReal_ne_top
  rw [htsum]; simp_rw [← intervalIntegral.integral_of_le hle, hterm]
  rw [tsum_eq_sum (s := {0, 2}) (fun n hn ↦ by simp at hn; simp [hn.1, hn.2])]
  simp; ring

/-- **Exact closed form of the scaled semicircle Cauchy transform on any Joukowsky ellipse**:
for `t < 1`, `α > √(1 - t)`, and `θ : ℝ`,
`scaledSemicircleCauchy t (joukowskyEllipse t α θ) = ((α : ℂ) * exp (i θ))⁻¹`. -/
theorem scaledSemicircleCauchy_joukowskyEllipse {t α : ℝ} (ht : t < 1)
    (hα : Real.sqrt (1 - t) < α) (θ : ℝ) :
    scaledSemicircleCauchy t (joukowskyEllipse t α θ) =
      ((α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
  set r := Real.sqrt (1 - t)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have hα_pos : 0 < α := lt_of_lt_of_le hr hα.le
  set w : ℂ := (α : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hw_norm : ‖w‖ = α := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hα_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw_norm]; exact hα_pos.ne')
  set u : ℂ := (r : ℂ) / w
  have hu_norm : ‖u‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, hw_norm, div_lt_one hα_pos]
    exact hα
  have hu_ne : u ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hw_ne
  have h1u2 : 1 - u ^ 2 ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have : ‖u‖ ^ 2 = 1 := by rw [← norm_pow, ← h, norm_one]
    nlinarith [norm_nonneg u]
  have hrc : ((1 - t : ℝ) : ℂ) = (r : ℂ) ^ 2 := by exact_mod_cast hr2.symm
  have hrc0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hζ : joukowskyEllipse t α θ = (r : ℂ) * (u⁻¹ + u) := by
    rw [joukowskyEllipse_eq_exp, show -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) by ring,
      Complex.exp_neg]
    dsimp only [u, w]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have hec : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    rw [show (((1 - t) / α : ℝ) : ℂ) = ((1 - t : ℝ) : ℂ) / (α : ℂ) by push_cast; ring, hrc]
    field_simp [hαc, hec, hrc0]
  rw [scaledSemicircleCauchy_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(2 * r) ≤ 2 * r)]
  have hcont_x : ContinuousOn (fun x : ℝ ↦ (joukowskyEllipse t α θ - (x : ℂ))⁻¹ *
      (scaledSemicircleDensity t x : ℂ)) (Set.Icc (-(2 * r)) (2 * r)) := by
    refine (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ ?_).mul
      (Complex.continuous_ofReal.continuousOn.comp
        (by unfold scaledSemicircleDensity; exact Continuous.continuousOn (by fun_prop))
        (mapsTo_univ _ _))
    have hpos : 0 < joukowskyA t α - 2 * r := by
      rw [joukowskyA_sub_two_sqrt ht hα_pos]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.ne')) hα_pos
    exact norm_ne_zero_iff.mp
      (lt_of_lt_of_le hpos (norm_joukowskyEllipse_sub_ofReal_ge ht hα θ hx)).ne'
  have hsub := intervalIntegral.integral_deriv_smul_comp'
    (a := 0) (b := Real.pi) (f := fun φ ↦ 2 * r * Real.cos φ)
    (f' := fun φ ↦ -(2 * r * Real.sin φ))
    (g := fun x : ℝ ↦ (joukowskyEllipse t α θ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ))
    (fun φ _ ↦ by
      simpa [mul_assoc, mul_neg, neg_mul] using (Real.hasDerivAt_cos φ).const_mul (2 * r))
    (Continuous.continuousOn (by fun_prop))
    (hcont_x.mono fun x hx ↦ by
      rcases hx with ⟨φ, _, rfl⟩
      exact ⟨by nlinarith [Real.neg_one_le_cos φ], by nlinarith [Real.cos_le_one φ]⟩)
  rw [Real.cos_zero, mul_one, Real.cos_pi, mul_neg_one,
    intervalIntegral.integral_symm (-(2 * r)) (2 * r)] at hsub
  have hneg_eq : ∫ x in (-(2 * r))..(2 * r),
      (joukowskyEllipse t α θ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ) =
      ∫ φ in (0 : ℝ)..Real.pi,
        ((2 * r * Real.sin φ : ℝ) : ℂ) *
          ((joukowskyEllipse t α θ - ((2 * r * Real.cos φ : ℝ) : ℂ))⁻¹ *
            (scaledSemicircleDensity t (2 * r * Real.cos φ) : ℂ)) := by
    have h1 := congrArg Neg.neg hsub
    simp only [neg_neg, ← intervalIntegral.integral_neg, Function.comp_def, Complex.real_smul] at h1
    rw [← h1]; refine intervalIntegral.integral_congr fun φ _ ↦ ?_; push_cast; ring
  rw [hneg_eq]
  let G : ℝ → ℂ := fun φ ↦ ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
    ((1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ +
      (1 - u * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I))⁻¹ - 1)
  have hsimp (φ : ℝ) (hφ : φ ∈ Set.Icc 0 Real.pi) :
      ((2 * r * Real.sin φ : ℝ) : ℂ) *
        ((joukowskyEllipse t α θ - ((2 * r * Real.cos φ : ℝ) : ℂ))⁻¹ *
          (scaledSemicircleDensity t (2 * r * Real.cos φ) : ℂ)) =
        (u / ((Real.pi : ℂ) * (r : ℂ) * (1 - u ^ 2))) * G φ := by
    have hsin_nn : 0 ≤ Real.sin φ := Real.sin_nonneg_of_mem_Icc hφ
    have hsq : Real.sqrt (4 * (1 - t) - (2 * r * Real.cos φ) ^ 2) = 2 * r * Real.sin φ := by
      rw [show 4 * (1 - t) - (2 * r * Real.cos φ) ^ 2 = (2 * r * Real.sin φ) ^ 2 by
        rw [mul_pow, mul_pow, mul_pow, hr2]; nlinarith [Real.sin_sq_add_cos_sq φ]]
      exact Real.sqrt_sq (by positivity)
    set a := Complex.exp ((φ : ℂ) * Complex.I)
    set b := Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)
    have ha1 : 1 - u * a ≠ 0 := sub_mul_exp_I_ne_zero hu_norm φ
    have hb1 : 1 - u * b ≠ 0 := sub_mul_exp_I_ne_zero hu_norm (-φ)
    have he1 : a + b = 2 * (Real.cos φ : ℂ) := by
      dsimp only [a, b]; rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    have he2 : a * b = 1 := by dsimp only [a, b]; rw [← Complex.exp_add]; push_cast; simp
    have hprod : (1 - u * a) * (1 - u * b) = u * (u⁻¹ + u - 2 * (Real.cos φ : ℂ)) := by
      calc (1 - u * a) * (1 - u * b) = 1 - u * (a + b) + u ^ 2 * (a * b) := by ring
        _ = 1 - u * (2 * (Real.cos φ : ℂ)) + u ^ 2 * 1 := by rw [he1, he2]
        _ = u * (u⁻¹ + u - 2 * (Real.cos φ : ℂ)) := by field_simp [hu_ne]; ring
    have hden : joukowskyEllipse t α θ - ((2 * r * Real.cos φ : ℝ) : ℂ) =
        (r : ℂ) * (u⁻¹ + u - 2 * (Real.cos φ : ℂ)) := by rw [hζ]; push_cast; ring
    have hden_ne : u⁻¹ + u - 2 * (Real.cos φ : ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg (u * ·) h0; rw [mul_zero, ← hprod] at this; exact mul_ne_zero ha1 hb1 this
    have hpf : (1 - u * a)⁻¹ + (1 - u * b)⁻¹ - 1 =
        (1 - u ^ 2) / (u * (u⁻¹ + u - 2 * (Real.cos φ : ℂ))) := by
      rw [← hprod, eq_div_iff (mul_ne_zero ha1 hb1), sub_mul, add_mul,
        show (1 - u * a)⁻¹ * ((1 - u * a) * (1 - u * b)) = 1 - u * b by
          rw [← mul_assoc, inv_mul_cancel₀ ha1, one_mul],
        show (1 - u * b)⁻¹ * ((1 - u * a) * (1 - u * b)) = 1 - u * a by
          rw [mul_comm (1 - u * a), ← mul_assoc, inv_mul_cancel₀ hb1, one_mul]]
      linear_combination -u ^ 2 * he2
    dsimp only [G]; rw [hden, hpf, scaledSemicircleDensity_def, hsq,
      show (((2 * Real.pi * (1 - t))⁻¹ * (2 * r * Real.sin φ) : ℝ) : ℂ) =
        (2 * (Real.pi : ℂ) * ((1 - t : ℝ) : ℂ))⁻¹ * (2 * (r : ℂ) * (Real.sin φ : ℂ)) by
          push_cast; ring, hrc]
    push_cast; field_simp [hrc0, hpic, hu_ne, h1u2, hden_ne]
  rw [intervalIntegral.integral_congr fun φ hφ ↦
    hsimp φ (by rwa [Set.uIcc_of_le Real.pi_pos.le] at hφ), intervalIntegral.integral_const_mul]
  have hci1 : Continuous fun φ : ℝ ↦ ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
      (1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ :=
    Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) (sub_mul_exp_I_ne_zero hu_norm))
  have hci2 : Continuous fun φ : ℝ ↦ ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
      (1 - u * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I))⁻¹ :=
    Continuous.mul (by fun_prop)
      (Continuous.inv₀ (by fun_prop) fun φ ↦ sub_mul_exp_I_ne_zero hu_norm (-φ))
  have hG_double : ∫ φ in (-Real.pi)..Real.pi, G φ = 2 * ∫ φ in (0 : ℝ)..Real.pi, G φ := by
    have hcontG : Continuous G := by
      have heq : G = fun φ ↦ ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
          (1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ +
          ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
          (1 - u * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I))⁻¹ -
          ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) := funext fun φ ↦ by dsimp only [G]; ring
      rw [heq]; exact (hci1.add hci2).sub (by fun_prop)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcontG.intervalIntegrable (-Real.pi) 0) (hcontG.intervalIntegrable 0 Real.pi)]
    have hleft : ∫ φ in (-Real.pi)..(0 : ℝ), G φ = ∫ φ in (0 : ℝ)..Real.pi, G φ := by
      have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) G
      have hev (φ : ℝ) : G (-φ) = G φ := by
        dsimp only [G]; simp only [Real.sin_neg, neg_sq, neg_neg]; ring
      simpa [hev] using h.symm
    rw [hleft, two_mul]
  have hG_eval : ∫ φ in (-Real.pi)..Real.pi, G φ = 2 * (Real.pi : ℂ) * (1 - u ^ 2) := by
    have h1 := integral_two_sin_sq_div_one_sub_exp hu_norm
    have h2 : ∫ φ in (-Real.pi)..Real.pi, ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
        (1 - u * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I))⁻¹ = (Real.pi : ℂ) * (2 - u ^ 2) := by
      rw [← h1]
      have hneg := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
        (fun φ : ℝ ↦ ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) *
          (1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹)
      rw [neg_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr fun φ _ ↦ ?_
      simp only [Real.sin_neg, neg_sq]
    have h3 : ∫ φ in (-Real.pi)..Real.pi, ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by
      rw [intervalIntegral.integral_ofReal,
        show ∫ φ in (-Real.pi)..Real.pi, 2 * Real.sin φ ^ 2 = 2 * Real.pi by
          rw [intervalIntegral.integral_const_mul, integral_sin_sq]
          simp only [Real.sin_neg, Real.sin_pi, neg_zero, zero_mul, sub_self, zero_add]; ring]
      push_cast; ring
    have hsplit (φ : ℝ) : G φ =
        ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) * (1 - u * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ +
        ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) * (1 - u * Complex.exp (((-φ : ℝ) : ℂ) * Complex.I))⁻¹ -
        ((2 * Real.sin φ ^ 2 : ℝ) : ℂ) := by dsimp only [G]; ring
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub
        ((hci1.intervalIntegrable _ _).add (hci2.intervalIntegrable _ _))
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_add (hci1.intervalIntegrable _ _) (hci2.intervalIntegrable _ _),
      h1, h2, h3]; ring
  have hhalf : ∫ φ in (0 : ℝ)..Real.pi, G φ = (Real.pi : ℂ) * (1 - u ^ 2) := by
    linear_combination (hG_eval - hG_double) / 2
  rw [hhalf]
  calc u / ((Real.pi : ℂ) * (r : ℂ) * (1 - u ^ 2)) * ((Real.pi : ℂ) * (1 - u ^ 2))
      = u / (r : ℂ) := by field_simp [hrc0, hpic, h1u2]
    _ = w⁻¹ := by dsimp only [u]; field_simp [hrc0, hw_ne]

/-- Every point `ζ ∈ ℂ \ [-2 √(1 - t), 2 √(1 - t)]` lies on a Joukowsky ellipse with
`α > √(1 - t)`. -/
theorem exists_joukowskyEllipse_eq {t : ℝ} (ht : t < 1) {ζ : ℂ}
    (hζ : ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), ζ ≠ (x : ℂ)) :
    ∃ α θ : ℝ, Real.sqrt (1 - t) < α ∧ joukowskyEllipse t α θ = ζ := by
  set r := Real.sqrt (1 - t)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (ζ ^ 2 - 4 * ((1 - t : ℝ) : ℂ)) two_pos
  set w₁ : ℂ := (ζ + d) / 2
  set w₂ : ℂ := (ζ - d) / 2
  have hsum : w₁ + w₂ = ζ := by dsimp only [w₁, w₂]; ring
  have hprod : w₁ * w₂ = ((1 - t : ℝ) : ℂ) := by
    dsimp only [w₁, w₂]; linear_combination -hd / 4
  have hnorm_prod : ‖w₁‖ * ‖w₂‖ = r ^ 2 := by
    rw [← norm_mul, hprod, Complex.norm_real, Real.norm_of_nonneg (by linarith), hr2]
  have hnot_eq : ‖w₁‖ ≠ r := by
    intro heq
    have hw1_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [heq]; exact hr.ne')
    have hmul_conj : w₁ * conj w₁ = ((1 - t : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, heq, hr2]
    have hw2_eq : w₂ = conj w₁ := mul_left_cancel₀ hw1_ne (hprod.trans hmul_conj.symm)
    have hζ_re : ζ = ((2 * w₁.re : ℝ) : ℂ) := by
      rw [← hsum, hw2_eq, Complex.add_conj]
    have hmem : 2 * w₁.re ∈ Set.Icc (-(2 * r)) (2 * r) := by
      have habs : |w₁.re| ≤ r := (Complex.abs_re_le_norm w₁).trans_eq heq
      rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
    exact hζ (2 * w₁.re) hmem hζ_re
  have hex : ∃ w : ℂ, r < ‖w‖ ∧ w + ((1 - t : ℝ) : ℂ) / w = ζ := by
    rcases lt_or_gt_of_ne hnot_eq with hlt | hgt
    · refine ⟨w₂, by nlinarith [norm_nonneg w₁, norm_nonneg w₂], ?_⟩
      have hw2_ne : w₂ ≠ 0 := norm_ne_zero_iff.mp (by nlinarith [norm_nonneg w₁, norm_nonneg w₂])
      rw [← hprod, mul_div_cancel_right₀ _ hw2_ne, add_comm, hsum]
    · refine ⟨w₁, hgt, ?_⟩
      have hw1_ne : w₁ ≠ 0 := norm_ne_zero_iff.mp (lt_trans hr hgt).ne'
      rw [← hprod, mul_div_cancel_left₀ _ hw1_ne, hsum]
  obtain ⟨w, hw_gt, hw_eq⟩ := hex
  refine ⟨‖w‖, Complex.arg w, hw_gt, ?_⟩
  rw [joukowskyEllipse_eq_exp]
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (lt_trans hr hw_gt).ne'
  have hw_pol : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hw_inv : Complex.exp (-(Complex.arg w : ℂ) * Complex.I) = (‖w‖ : ℂ) / w := by
    rw [eq_div_iff hw0, show -(Complex.arg w : ℂ) * Complex.I =
      -((Complex.arg w : ℂ) * Complex.I) by ring, Complex.exp_neg]
    have hne : Complex.exp ((Complex.arg w : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    calc (Complex.exp ((Complex.arg w : ℂ) * Complex.I))⁻¹ * w
        = (Complex.exp ((Complex.arg w : ℂ) * Complex.I))⁻¹ *
            ((‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I)) := by rw [hw_pol]
      _ = (‖w‖ : ℂ) := by field_simp [hne]
  rw [hw_pol, hw_inv, ← hw_eq]
  push_cast
  have hn0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hr hw_gt).ne'
  field_simp [hn0, hw0]

/-- **Quadratic equation of the scaled semicircle Cauchy transform**: for `t < 1` and all
`ζ ∉ [-2 √(1 - t), 2 √(1 - t)]`, `(1 - t) g(ζ)² - ζ g(ζ) + 1 = 0`. -/
theorem scaledSemicircleCauchy_quadratic {t : ℝ} (ht : t < 1) {ζ : ℂ}
    (hζ : ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), ζ ≠ (x : ℂ)) :
    ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ ^ 2 -
      ζ * scaledSemicircleCauchy t ζ + 1 = 0 := by
  obtain ⟨α, θ, hα, rfl⟩ := exists_joukowskyEllipse_eq ht hζ
  rw [scaledSemicircleCauchy_joukowskyEllipse ht hα θ, joukowskyEllipse_eq_exp]
  have hα0 : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_of_le_of_lt (Real.sqrt_nonneg _) hα).ne'
  have he0 : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hinv : Complex.exp (-(θ : ℂ) * Complex.I) = (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  rw [hinv]; push_cast; field_simp [hα0, he0]; ring

/-- Complex differentiability and explicit derivative formula of `scaledSemicircleCauchy t`
away from `[-2 √(1 - t), 2 √(1 - t)]`. -/
theorem hasDerivAt_scaledSemicircleCauchy {t : ℝ} (_ht : t < 1) {ζ₀ : ℂ}
    (hζ₀ : ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), ζ₀ ≠ (x : ℂ)) :
    HasDerivAt (scaledSemicircleCauchy t)
      (-(∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
        (ζ₀ - (x : ℂ)) ^ (-2 : ℤ) * (scaledSemicircleDensity t x : ℂ))) ζ₀ := by
  set S : Set ℝ := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
  have hS_comp : IsCompact S := isCompact_Icc
  have hS_ne : S.Nonempty := ⟨0, by simp [S, Real.sqrt_nonneg]⟩
  obtain ⟨x_min, hx_min, hmin⟩ := hS_comp.exists_isMinOn hS_ne
    (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ ‖ζ₀ - (x : ℂ)‖))
  set δ := ‖ζ₀ - (x_min : ℂ)‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hζ₀ x_min hx_min))
  have hdist : ∀ x ∈ S, δ ≤ ‖ζ₀ - (x : ℂ)‖ := fun x hx ↦ hmin hx
  have hball_dist : ∀ ζ ∈ Metric.ball ζ₀ (δ / 2), ∀ x ∈ S, δ / 2 ≤ ‖ζ - (x : ℂ)‖ := by
    intro ζ hζ x hx
    have h1 : ‖ζ - ζ₀‖ < δ / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hζ
    have h2 : δ ≤ ‖ζ₀ - (x : ℂ)‖ := hdist x hx
    have htri : ‖ζ₀ - (x : ℂ)‖ ≤ ‖ζ₀ - ζ‖ + ‖ζ - (x : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ₀ - ζ) (ζ - (x : ℂ))
    rw [norm_sub_rev ζ₀ ζ] at htri; linarith
  have hbound_int :
      IntegrableOn (fun x : ℝ ↦ (δ / 2)⁻¹ ^ 2 * |scaledSemicircleDensity t x|) S volume :=
    (Continuous.continuousOn (by unfold scaledSemicircleDensity; fun_prop)).integrableOn_Icc
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict S) (s := Metric.ball ζ₀ (δ / 2))
    (F := fun ζ x ↦ (ζ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ))
    (F' := fun ζ x ↦ -((ζ - (x : ℂ)) ^ (-2 : ℤ) * (scaledSemicircleDensity t x : ℂ)))
    (bound := fun x ↦ (δ / 2)⁻¹ ^ 2 * |scaledSemicircleDensity t x|)
    (Metric.ball_mem_nhds ζ₀ (by positivity))
    (Eventually.of_forall fun ζ ↦ by
      refine Measurable.aestronglyMeasurable ?_
      unfold scaledSemicircleDensity; fun_prop)
    (by
      refine Integrable.mono' (g := fun x ↦ (δ / 2)⁻¹ * |scaledSemicircleDensity t x|)
        ((Continuous.continuousOn (by unfold scaledSemicircleDensity; fun_prop)).integrableOn_Icc)
        (by unfold scaledSemicircleDensity; exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ (by positivity) (by linarith [hdist x hx])) (abs_nonneg _))
    (by
      refine Measurable.aestronglyMeasurable ?_
      unfold scaledSemicircleDensity; fun_prop)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx ζ hζ
      have hge := hball_dist ζ hζ x hx
      rw [norm_neg, norm_mul, norm_zpow, zpow_neg, zpow_ofNat, ← inv_pow,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) hge) 2) (abs_nonneg _))
    hbound_int
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx ζ hζ
      have hne : ζ - (x : ℂ) ≠ 0 := norm_ne_zero_iff.mp
        (lt_of_lt_of_le (by positivity : 0 < δ / 2) (hball_dist ζ hζ x hx)).ne'
      have h1 := ((hasDerivAt_id ζ).sub_const (x : ℂ)).inv hne
      simpa [zpow_neg, zpow_ofNat, div_eq_mul_inv, neg_mul] using
        h1.mul_const (scaledSemicircleDensity t x : ℂ))
  have hfun : (fun ζ ↦ ∫ x in S, (ζ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)) =
      scaledSemicircleCauchy t := funext fun _ ↦ rfl
  rw [hfun, integral_neg] at hderiv
  exact hderiv.2

/-- Holomorphicity of `scaledSemicircleCauchy t` on `ℂ \ [-2 √(1 - t), 2 √(1 - t)]`. -/
theorem differentiableOn_scaledSemicircleCauchy {t : ℝ} (ht : t < 1) :
    DifferentiableOn ℂ (scaledSemicircleCauchy t)
      {ζ : ℂ | ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), ζ ≠ (x : ℂ)} :=
  fun _ hζ ↦ (hasDerivAt_scaledSemicircleCauchy ht hζ).differentiableAt.differentiableWithinAt

/-- Saddle value `scaledSemicircleCauchy t (2 - t) = 1` for `t ∈ (0, 1)`. -/
theorem scaledSemicircleCauchy_saddle {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    scaledSemicircleCauchy t ((2 - t : ℝ) : ℂ) = 1 := by
  have h1 : Real.sqrt (1 - t) < 1 := by
    rw [Real.sqrt_lt' one_pos]; linarith
  have h := scaledSemicircleCauchy_joukowskyEllipse ht1 h1 0
  simpa [joukowskyEllipse_zero, joukowskyA_one] using h

private lemma isOpen_compl_semicircleSupport (t : ℝ) :
    IsOpen {ζ : ℂ |
      ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), ζ ≠ (x : ℂ)} := by
  have hcomp : IsCompact (Complex.ofReal '' Set.Icc (-(2 * Real.sqrt (1 - t)))
      (2 * Real.sqrt (1 - t))) :=
    isCompact_Icc.image Complex.continuous_ofReal
  convert hcomp.isClosed.isOpen_compl using 1
  ext ζ; simp [eq_comm]

private lemma saddle_mem_compl_semicircleSupport {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      ((2 - t : ℝ) : ℂ) ≠ (x : ℂ) := by
  intro x hx h0
  have hre := congrArg Complex.re h0
  simp only [Complex.ofReal_re] at hre
  linarith [sqrt_one_sub_lt ht0 ht1, hx.2]

private lemma scaledSemicircleCauchy_deriv_rel {t : ℝ} (ht1 : t < 1) {ζ : ℂ}
    (hζ : ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), ζ ≠ (x : ℂ)) :
    (2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ - ζ) *
      deriv (scaledSemicircleCauchy t) ζ - scaledSemicircleCauchy t ζ = 0 := by
  have hev : ∀ᶠ ξ in 𝓝 ζ, ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ξ ^ 2 -
      ξ * scaledSemicircleCauchy t ξ + 1 = 0 :=
    Filter.eventually_of_mem ((isOpen_compl_semicircleSupport t).mem_nhds hζ) fun ξ hξ ↦
      scaledSemicircleCauchy_quadratic ht1 hξ
  have hd : HasDerivAt (scaledSemicircleCauchy t) (deriv (scaledSemicircleCauchy t) ζ) ζ :=
    (hasDerivAt_scaledSemicircleCauchy ht1 hζ).differentiableAt.hasDerivAt
  have hquad_d : HasDerivAt
      (fun ξ : ℂ ↦ ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ξ ^ 2 -
        ξ * scaledSemicircleCauchy t ξ + 1)
      (((1 - t : ℝ) : ℂ) * (2 * scaledSemicircleCauchy t ζ * deriv (scaledSemicircleCauchy t) ζ) -
        (1 * scaledSemicircleCauchy t ζ + ζ * deriv (scaledSemicircleCauchy t) ζ)) ζ := by
    have h1 := ((hd.pow 2).const_mul ((1 - t : ℝ) : ℂ))
    have h2 := (hasDerivAt_id ζ).mul hd
    simpa [mul_assoc, mul_comm, mul_left_comm] using (h1.sub h2).add_const (1 : ℂ)
  have h0 := hquad_d.unique ((hasDerivAt_const ζ (0 : ℂ)).congr_of_eventuallyEq hev)
  linear_combination h0

/-- Saddle first derivative `deriv (scaledSemicircleCauchy t) (2 - t) = -1 / t`. -/
theorem deriv_scaledSemicircleCauchy_saddle {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    deriv (scaledSemicircleCauchy t) ((2 - t : ℝ) : ℂ) = -((t : ℂ))⁻¹ := by
  have h0 := scaledSemicircleCauchy_deriv_rel ht1 (saddle_mem_compl_semicircleSupport ht0 ht1)
  rw [scaledSemicircleCauchy_saddle ht0 ht1] at h0
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hc1 : ((1 - t : ℝ) : ℂ) = 1 - (t : ℂ) := by push_cast; ring
  have hc2 : ((2 - t : ℝ) : ℂ) = 2 - (t : ℂ) := by push_cast; ring
  have hsolve : -(t : ℂ) * deriv (scaledSemicircleCauchy t) ((2 - t : ℝ) : ℂ) = 1 := by
    linear_combination h0 - 2 * hc1 * deriv (scaledSemicircleCauchy t) ((2 - t : ℝ) : ℂ) +
      hc2 * deriv (scaledSemicircleCauchy t) ((2 - t : ℝ) : ℂ)
  field_simp [ht_ne]; linear_combination -hsolve

/-- Saddle second derivative `iteratedDeriv 2 (scaledSemicircleCauchy t) (2 - t) = 2 / t³`. -/
theorem iteratedDeriv_two_scaledSemicircleCauchy_saddle {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    iteratedDeriv 2 (scaledSemicircleCauchy t) ((2 - t : ℝ) : ℂ) = 2 / (t : ℂ) ^ 3 := by
  set w₀ : ℂ := ((2 - t : ℝ) : ℂ)
  have hw₀ := saddle_mem_compl_semicircleSupport ht0 ht1
  have hanal : AnalyticAt ℂ (scaledSemicircleCauchy t) w₀ :=
    (differentiableOn_scaledSemicircleCauchy ht1).analyticAt
      ((isOpen_compl_semicircleSupport t).mem_nhds hw₀)
  have hderiv_eq : ∀ᶠ ζ in 𝓝 w₀,
      (2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ - ζ) *
        deriv (scaledSemicircleCauchy t) ζ - scaledSemicircleCauchy t ζ = 0 :=
    Filter.eventually_of_mem ((isOpen_compl_semicircleSupport t).mem_nhds hw₀) fun ζ hζ ↦
      scaledSemicircleCauchy_deriv_rel ht1 hζ
  have hd1 : HasDerivAt (scaledSemicircleCauchy t) (deriv (scaledSemicircleCauchy t) w₀) w₀ :=
    hanal.differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv (scaledSemicircleCauchy t))
      (iteratedDeriv 2 (scaledSemicircleCauchy t) w₀) w₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact hanal.deriv.differentiableAt.hasDerivAt
  have hprod_d : HasDerivAt
      (fun ζ : ℂ ↦ (2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ - ζ) *
        deriv (scaledSemicircleCauchy t) ζ - scaledSemicircleCauchy t ζ)
      ((2 * ((1 - t : ℝ) : ℂ) * deriv (scaledSemicircleCauchy t) w₀ - 1) *
        deriv (scaledSemicircleCauchy t) w₀ +
        (2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t w₀ - w₀) *
          iteratedDeriv 2 (scaledSemicircleCauchy t) w₀ -
        deriv (scaledSemicircleCauchy t) w₀) w₀ := by
    have ha : HasDerivAt (fun ζ : ℂ ↦ 2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ - ζ)
        (2 * ((1 - t : ℝ) : ℂ) * deriv (scaledSemicircleCauchy t) w₀ - 1) w₀ :=
      (hd1.const_mul (2 * ((1 - t : ℝ) : ℂ))).sub (hasDerivAt_id w₀)
    have hfun : ((fun ζ : ℂ ↦ 2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ - ζ) *
        deriv (scaledSemicircleCauchy t) - scaledSemicircleCauchy t) =
        (fun ζ : ℂ ↦ (2 * ((1 - t : ℝ) : ℂ) * scaledSemicircleCauchy t ζ - ζ) *
          deriv (scaledSemicircleCauchy t) ζ - scaledSemicircleCauchy t ζ) := rfl
    exact hfun ▸ (ha.mul hd2).sub hd1
  have h0 := hprod_d.unique ((hasDerivAt_const w₀ (0 : ℂ)).congr_of_eventuallyEq hderiv_eq)
  rw [scaledSemicircleCauchy_saddle ht0 ht1, deriv_scaledSemicircleCauchy_saddle ht0 ht1] at h0
  set D : ℂ := iteratedDeriv 2 (scaledSemicircleCauchy t) w₀
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hc1 : ((1 - t : ℝ) : ℂ) = 1 - (t : ℂ) := by push_cast; ring
  have hc2 : w₀ = 2 - (t : ℂ) := by dsimp only [w₀]; push_cast; ring
  rw [hc1, hc2] at h0
  field_simp [ht_ne] at h0 ⊢
  linear_combination -h0

/-! ### Exact Phase Functions and Global Steepest Descent -/

/-- Real part of the limiting semicircle steepest-descent phase `F_sc(ζ)`:
`Re((ζ - 2)² / (2 t)) + ∫ log ‖ζ - x‖ dρ_{1 - t}(x)`. -/
def semicircleRePhase (t : ℝ) (ζ : ℂ) : ℝ :=
  ((ζ - 2) ^ 2 / (2 * (t : ℂ))).re +
    ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      Real.log ‖ζ - (x : ℂ)‖ * scaledSemicircleDensity t x

/-- Definitional expansion of `ProbabilityTheory.semicircleRePhase`. -/
theorem semicircleRePhase_def (t : ℝ) (ζ : ℂ) :
    semicircleRePhase t ζ =
      ((ζ - 2) ^ 2 / (2 * (t : ℂ))).re +
        ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
          Real.log ‖ζ - (x : ℂ)‖ * scaledSemicircleDensity t x := (rfl)

/-- Real part of the empirical steepest-descent phase `F_N(ζ)`:
`Re((ζ - 2)² / (2 t)) + N⁻¹ ∑_m log ‖ζ - a_m‖`. -/
def empiricalRePhase (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (ζ : ℂ) : ℝ :=
  ((ζ - 2) ^ 2 / (2 * (t : ℂ))).re +
    ((N : ℝ))⁻¹ * ∑ m : Fin N, Real.log ‖ζ - (a m : ℂ)‖

/-- Definitional expansion of `ProbabilityTheory.empiricalRePhase`. -/
theorem empiricalRePhase_def (t : ℝ) {N : ℕ} (a : Fin N → ℝ) (ζ : ℂ) :
    empiricalRePhase t a ζ =
      ((ζ - 2) ^ 2 / (2 * (t : ℂ))).re +
        ((N : ℝ))⁻¹ * ∑ m : Fin N, Real.log ‖ζ - (a m : ℂ)‖ := (rfl)

/-- Exact modulus identity for the empirical contour factor in terms of `empiricalRePhase`. -/
theorem norm_exp_mul_prod_eq_exp_empiricalRePhase {t : ℝ} {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) {ζ : ℂ} (hζ : ∀ m : Fin N, ζ ≠ (a m : ℂ)) :
    ‖Complex.exp (((N : ℂ) / (2 * (t : ℂ))) * (ζ - 2) ^ 2) *
        ∏ m : Fin N, (ζ - (a m : ℂ))‖ =
      Real.exp ((N : ℝ) * empiricalRePhase t a ζ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [norm_mul, Complex.norm_exp, norm_prod, empiricalRePhase_def, mul_add, Real.exp_add,
    ← mul_assoc, mul_inv_cancel₀ hN0, one_mul, Real.exp_sum]
  congr 1
  · congr 1
    rw [show ((N : ℂ) / (2 * (t : ℂ))) * (ζ - 2) ^ 2 =
      (((N : ℝ) : ℂ) * ((ζ - 2) ^ 2 / (2 * (t : ℂ)))) by push_cast; ring, Complex.re_ofReal_mul]
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    exact (Real.exp_log (norm_pos_iff.mpr (sub_ne_zero.mpr (hζ m)))).symm

private lemma re_sub_two_sq_div_two_t_vert (t c y : ℝ) :
    (((c : ℂ) + (y : ℂ) * Complex.I - 2) ^ 2 / (2 * (t : ℂ))).re =
      ((c - 2) ^ 2 - y ^ 2) / (2 * t) := by
  rw [show (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  congr 1; rw [sq, Complex.mul_re]; simp; ring

private lemma hasDerivAt_re_quad_vert {t : ℝ} (ht0 : 0 < t) (c y : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (((c : ℂ) + (u : ℂ) * Complex.I - 2) ^ 2 / (2 * (t : ℂ))).re)
      (-(y * t⁻¹)) y := by
  simp_rw [re_sub_two_sq_div_two_t_vert]
  have hd :=
    ((hasDerivAt_const y ((c - 2) ^ 2)).fun_sub ((hasDerivAt_id' y).fun_pow 2)).div_const (2 * t)
  convert hd using 1; field_simp [ht0.ne']; ring

private lemma hasDerivAt_log_norm_comp {f : ℝ → ℂ} {f' : ℂ} {u : ℝ}
    (hf : HasDerivAt f f' u) (hf0 : f u ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ Real.log ‖f s‖) ((f' / f u).re) u := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hf
  have hsq : HasDerivAt (fun s ↦ (f s).re ^ 2 + (f s).im ^ 2)
      (2 * (f u).re * f'.re + 2 * (f u).im * f'.im) u := by
    convert (hre.fun_pow 2).fun_add (him.fun_pow 2) using 1; ring
  have hpos : 0 < (f u).re ^ 2 + (f u).im ^ 2 := by
    have h := norm_pos_iff.mpr hf0
    have heq : ‖f u‖ ^ 2 = (f u).re ^ 2 + (f u).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith
  have hlog : HasDerivAt (fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log ((f s).re ^ 2 + (f s).im ^ 2))
      ((2 : ℝ)⁻¹ * ((2 * (f u).re * f'.re + 2 * (f u).im * f'.im) /
        ((f u).re ^ 2 + (f u).im ^ 2))) u := (hsq.log hpos.ne').const_mul ((2 : ℝ)⁻¹)
  have heq_fn : (fun s : ℝ ↦ (2 : ℝ)⁻¹ * Real.log ((f s).re ^ 2 + (f s).im ^ 2)) =
      (fun s : ℝ ↦ Real.log ‖f s‖) := funext fun s ↦ by
    have hns : (f s).re ^ 2 + (f s).im ^ 2 = ‖f s‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hns, Real.log_pow]; push_cast; ring
  rw [heq_fn] at hlog
  convert hlog using 1
  rw [Complex.div_re, Complex.normSq_apply]; field_simp [hpos.ne']

private lemma hasDerivAt_semicircleLogPotential {t : ℝ} {γ : ℝ → ℂ} {γ' : ℂ} {u₀ : ℝ}
    (hγ_deriv : HasDerivAt γ γ' u₀)
    (hγ_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ γ u)
    (hγ_cont : ContinuousAt (deriv γ) u₀)
    (hγ₀ : ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)), γ u₀ ≠ (x : ℂ)) :
    HasDerivAt
      (fun u : ℝ ↦ ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
        Real.log ‖γ u - (x : ℂ)‖ * scaledSemicircleDensity t x)
      ((γ' * scaledSemicircleCauchy t (γ u₀)).re) u₀ := by
  set S : Set ℝ := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
  have hS_ne : S.Nonempty := ⟨0, by simp [S, Real.sqrt_nonneg]⟩
  obtain ⟨x_min, hx_min, hmin⟩ := isCompact_Icc.exists_isMinOn hS_ne
    (Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ ‖γ u₀ - (x : ℂ)‖))
  set δ := ‖γ u₀ - (x_min : ℂ)‖
  have hδ : 0 < δ := norm_pos_iff.mpr (sub_ne_zero.mpr (hγ₀ x_min hx_min))
  have hdist : ∀ x ∈ S, δ ≤ ‖γ u₀ - (x : ℂ)‖ := fun x hx ↦ hmin hx
  have hball_u : ∀ᶠ u in 𝓝 u₀, ‖γ u - γ u₀‖ < δ / 2 := by
    have hc := hγ_deriv.continuousAt.tendsto (Metric.ball_mem_nhds (γ u₀) (half_pos hδ))
    filter_upwards [hc] with u hu; simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hd_bd : ∀ᶠ u in 𝓝 u₀, ‖deriv γ u‖ ≤ ‖γ'‖ + 1 := by
    have h1 := hγ_cont.tendsto (Metric.closedBall_mem_nhds (deriv γ u₀) zero_lt_one)
    filter_upwards [h1] with u hu
    rw [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm, hγ_deriv.deriv] at hu
    have htri := norm_add_le (deriv γ u - γ') γ'
    rw [sub_add_cancel] at htri; linarith
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hball_u.and (hγ_diff.and hd_bd))
  have hdist_ball : ∀ u ∈ Metric.ball u₀ ε, ∀ x ∈ S, δ / 2 ≤ ‖γ u - (x : ℂ)‖ := by
    intro u hu x hx
    have h1 : ‖γ u - γ u₀‖ < δ / 2 := (hball (Metric.mem_ball.mp hu)).1
    have htri : ‖γ u₀ - (x : ℂ)‖ ≤ ‖γ u₀ - γ u‖ + ‖γ u - (x : ℂ)‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (γ u₀ - γ u) (γ u - (x : ℂ))
    rw [norm_sub_rev (γ u₀) (γ u)] at htri; linarith [hdist x hx]
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict S) (s := Metric.ball u₀ ε)
    (F := fun u x ↦ Real.log ‖γ u - (x : ℂ)‖ * scaledSemicircleDensity t x)
    (F' := fun u x ↦ (deriv γ u / (γ u - (x : ℂ))).re * scaledSemicircleDensity t x)
    (bound := fun x ↦ ((‖γ'‖ + 1) / (δ / 2)) * |scaledSemicircleDensity t x|)
    (Metric.ball_mem_nhds u₀ hε)
    (Eventually.of_forall fun u ↦ by
      unfold scaledSemicircleDensity; exact Measurable.aestronglyMeasurable (by fun_prop))
    (((ContinuousOn.log (by fun_prop) fun x hx ↦ (lt_of_lt_of_le hδ (hdist x hx)).ne').mul
      (by
        unfold scaledSemicircleDensity
        exact Continuous.continuousOn (by fun_prop))).integrableOn_Icc)
    (by unfold scaledSemicircleDensity; exact Measurable.aestronglyMeasurable (by fun_prop))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx u hu
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      calc |(deriv γ u / (γ u - (x : ℂ))).re|
          ≤ ‖deriv γ u‖ / ‖γ u - (x : ℂ)‖ := by
            rw [← norm_div]; exact Complex.abs_re_le_norm _
        _ ≤ (‖γ'‖ + 1) / (δ / 2) :=
            div_le_div₀ (by positivity) (hball (Metric.mem_ball.mp hu)).2.2
              (by positivity) (hdist_ball u hu x hx))
    ((Continuous.continuousOn (by unfold scaledSemicircleDensity; fun_prop)).integrableOn_Icc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx u hu
      have hne : γ u - (x : ℂ) ≠ 0 := norm_ne_zero_iff.mp
        (lt_of_lt_of_le (by positivity : 0 < δ / 2) (hdist_ball u hu x hx)).ne'
      have hd_u : HasDerivAt (fun s ↦ γ s - (x : ℂ)) (deriv γ u) u :=
        ((hball (Metric.mem_ball.mp hu)).2.1.hasDerivAt).sub_const (x : ℂ)
      exact (hasDerivAt_log_norm_comp hd_u hne).mul_const (scaledSemicircleDensity t x))
  have hint_c : IntegrableOn (fun x : ℝ ↦
      (γ u₀ - (x : ℂ))⁻¹ * (scaledSemicircleDensity t x : ℂ)) S volume :=
    ((ContinuousOn.inv₀ (by fun_prop) fun x hx ↦
      norm_ne_zero_iff.mp (lt_of_lt_of_le hδ (hdist x hx)).ne').mul
      (Complex.continuous_ofReal.continuousOn.comp
        (by unfold scaledSemicircleDensity; exact Continuous.continuousOn (by fun_prop))
        (mapsTo_univ _ _))).integrableOn_Icc
  have heq : (∫ x in S, (deriv γ u₀ / (γ u₀ - (x : ℂ))).re * scaledSemicircleDensity t x) =
      (γ' * scaledSemicircleCauchy t (γ u₀)).re := by
    rw [hγ_deriv.deriv, scaledSemicircleCauchy_def, ← integral_const_mul, ← Complex.reCLM_apply,
      ← ContinuousLinearMap.integral_comp_comm _ (hint_c.const_mul γ')]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Complex.reCLM_apply, ← mul_assoc, ← div_eq_mul_inv, Complex.mul_re]; simp
  rw [← heq]; exact hderiv.2

/-- **Exact global phase identity on any Joukowsky ellipse**: for `t ∈ (0, 1)`, `α > √(1 - t)`,
and `θ : ℝ`, `semicircleRePhase t (joukowskyEllipse t α θ) - semicircleRePhase t (joukowskyA t α)`
is an explicit quadratic polynomial in `1 - cos θ`. -/
theorem semicircleRePhase_joukowskyEllipse_sub {t α : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hα : Real.sqrt (1 - t) < α) (θ : ℝ) :
    semicircleRePhase t (joukowskyEllipse t α θ) -
        semicircleRePhase t ((joukowskyA t α : ℝ) : ℂ) =
      ((2 / t) * (1 - α) * (α ^ 3 - (1 - t)) / α ^ 2) * (1 - Real.cos θ) +
        ((α ^ 2 + (1 - t) / α ^ 2) / t) * (1 - Real.cos θ) ^ 2 := by
  have hα_pos : 0 < α := lt_of_le_of_lt (Real.sqrt_nonneg _) hα
  set γ : ℝ → ℂ := fun φ ↦ joukowskyEllipse t α φ
  have hγ_deriv (φ : ℝ) : HasDerivAt γ
      (Complex.I * (α : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
        Complex.I * (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) φ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (α : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
        ((α : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) * Complex.I)) φ :=
      ((Complex.hasDerivAt_exp _).comp φ
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).mul_const Complex.I)).const_mul _
    have h2 : HasDerivAt (fun s : ℝ ↦ (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(s : ℂ) * Complex.I))
        ((((1 - t) / α : ℝ) : ℂ) * (Complex.exp (-(φ : ℂ) * Complex.I) * (-Complex.I))) φ := by
      have hb : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * Complex.I) (-Complex.I) φ := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := φ)).neg).mul_const Complex.I
      exact ((Complex.hasDerivAt_exp _).comp φ hb).const_mul _
    have hfun : γ = fun s : ℝ ↦ (α : ℂ) * Complex.exp ((s : ℂ) * Complex.I) +
        (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(s : ℂ) * Complex.I) :=
      funext fun s ↦ joukowskyEllipse_eq_exp t α s
    rw [hfun]; convert h1.fun_add h2 using 1; ring
  have hγ_av (φ : ℝ) : ∀ x ∈ Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      γ φ ≠ (x : ℂ) := fun x hx ↦ by
    have hpos : 0 < joukowskyA t α - 2 * Real.sqrt (1 - t) := by
      rw [joukowskyA_sub_two_sqrt ht1 hα_pos]
      exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hα.ne')) hα_pos
    exact sub_ne_zero.mp (norm_ne_zero_iff.mp
      (lt_of_lt_of_le hpos (norm_joukowskyEllipse_sub_ofReal_ge ht1 hα φ hx)).ne')
  set L : ℝ → ℝ := fun φ ↦
    ∫ x in Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t)),
      Real.log ‖γ φ - (x : ℂ)‖ * scaledSemicircleDensity t x
  have hL_deriv (φ : ℝ) : HasDerivAt L (-((1 - t) / α ^ 2) * Real.sin (2 * φ)) φ := by
    have hd := hasDerivAt_semicircleLogPotential (hγ_deriv φ)
      (Eventually.of_forall fun s ↦ (hγ_deriv s).differentiableAt)
      (by
        have heq : deriv γ = fun s : ℝ ↦ Complex.I * (α : ℂ) * Complex.exp ((s : ℂ) * Complex.I) -
            Complex.I * (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(s : ℂ) * Complex.I) :=
          funext fun s ↦ (hγ_deriv s).deriv
        rw [heq]; exact (by fun_prop : Continuous _).continuousAt)
      (hγ_av φ)
    convert hd using 1
    rw [show γ φ = joukowskyEllipse t α φ from rfl,
      scaledSemicircleCauchy_joukowskyEllipse ht1 hα φ]
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
    have hec : Complex.exp ((φ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have he2 : Complex.exp (-(φ : ℂ) * Complex.I) * (Complex.exp ((φ : ℂ) * Complex.I))⁻¹ =
        Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    have hprod : (Complex.I * (α : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) -
          Complex.I * (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I)) *
          ((α : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))⁻¹ =
        Complex.I - Complex.I * (((1 - t) / α ^ 2 : ℝ) : ℂ) *
          Complex.exp (((-(2 * φ) : ℝ) : ℂ) * Complex.I) := by
      rw [mul_inv, sub_mul,
        show Complex.I * (α : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) *
          ((α : ℂ)⁻¹ * (Complex.exp ((φ : ℂ) * Complex.I))⁻¹) = Complex.I by field_simp [hαc, hec]]
      congr 1
      calc Complex.I * (((1 - t) / α : ℝ) : ℂ) * Complex.exp (-(φ : ℂ) * Complex.I) *
            ((α : ℂ)⁻¹ * (Complex.exp ((φ : ℂ) * Complex.I))⁻¹)
          = Complex.I * ((((1 - t) / α : ℝ) : ℂ) * (α : ℂ)⁻¹) *
            (Complex.exp (-(φ : ℂ) * Complex.I) * (Complex.exp ((φ : ℂ) * Complex.I))⁻¹) := by ring
        _ = _ := by rw [he2]; push_cast; field_simp [hαc]
    rw [hprod, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.sub_re, Complex.I_re, Complex.mul_re, Complex.ofReal_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.ofReal_neg,
      Complex.neg_re, Complex.neg_im]
    ring
  have hL_diff : L θ - L 0 = -((1 - t) / α ^ 2) * Real.sin θ ^ 2 := by
    have hzero (φ : ℝ) : HasDerivAt
        (fun s : ℝ ↦ L s - ((1 - t) / (2 * α ^ 2)) * Real.cos (2 * s)) 0 φ := by
      have hc : HasDerivAt (fun s : ℝ ↦ ((1 - t) / (2 * α ^ 2)) * Real.cos (2 * s))
          (-((1 - t) / α ^ 2) * Real.sin (2 * φ)) φ := by
        have h1 := ((Real.hasDerivAt_cos (2 * φ)).comp φ
          ((hasDerivAt_id' φ).const_mul 2)).const_mul ((1 - t) / (2 * α ^ 2))
        convert h1 using 1
        · ext s; rfl
        · ring
      simpa using (hL_deriv φ).fun_sub hc
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hzero s).differentiableAt)
      (fun s ↦ (hzero s).deriv) θ 0
    rw [mul_zero, Real.cos_zero, mul_one, Real.cos_two_mul] at h
    have hsin : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin] at h
    have hsub : L θ - L 0 = ((1 - t) / (2 * α ^ 2)) * (2 * (1 - Real.sin θ ^ 2) - 1 - 1) := by
      linarith
    rw [hsub]; ring
  have hquad_θ : ((joukowskyEllipse t α θ - 2) ^ 2 / (2 * (t : ℂ))).re =
      ((joukowskyA t α * Real.cos θ - 2) ^ 2 - (joukowskyB t α * Real.sin θ) ^ 2) / (2 * t) := by
    rw [show (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
    congr 1; rw [sq, Complex.mul_re]
    simp only [joukowskyEllipse_def, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      add_zero, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_add]
    ring
  have hquad_0 : ((((joukowskyA t α : ℝ) : ℂ) - 2) ^ 2 / (2 * (t : ℂ))).re =
      (joukowskyA t α - 2) ^ 2 / (2 * t) := by
    rw [show ((((joukowskyA t α : ℝ) : ℂ) - 2) ^ 2 / (2 * (t : ℂ))) =
      (((joukowskyA t α - 2) ^ 2 / (2 * t) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hL0 : semicircleRePhase t ((joukowskyA t α : ℝ) : ℂ) =
      (joukowskyA t α - 2) ^ 2 / (2 * t) + L 0 := by
    rw [semicircleRePhase_def, hquad_0]; simp [L, γ]
  have hLθ : semicircleRePhase t (joukowskyEllipse t α θ) =
      ((joukowskyA t α * Real.cos θ - 2) ^ 2 - (joukowskyB t α * Real.sin θ) ^ 2) / (2 * t) +
        L θ := by rw [semicircleRePhase_def, hquad_θ]
  rw [hLθ, hL0]
  have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have hre : ((joukowskyA t α * Real.cos θ - 2) ^ 2 - (joukowskyB t α * Real.sin θ) ^ 2) / (2 * t) +
      L θ - ((joukowskyA t α - 2) ^ 2 / (2 * t) + L 0) =
      ((joukowskyA t α * Real.cos θ - 2) ^ 2 - (joukowskyB t α * Real.sin θ) ^ 2 -
        (joukowskyA t α - 2) ^ 2) / (2 * t) + (L θ - L 0) := by ring
  rw [hre, hL_diff, joukowskyA_def, joukowskyB_def, mul_pow, hsin2]
  field_simp [ht0.ne', hα_pos.ne']; ring

private lemma hasDerivAt_semicircleRePhase_real {t : ℝ} (ht0 : 0 < t) {u : ℝ}
    (hu : 2 * Real.sqrt (1 - t) < u) :
    HasDerivAt (fun s : ℝ ↦ semicircleRePhase t (s : ℂ))
      ((u - 2) / t + (scaledSemicircleCauchy t (u : ℂ)).re) u := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (((s : ℂ) - 2) ^ 2 / (2 * (t : ℂ))).re) ((u - 2) / t) u := by
    have hfn : (fun s : ℝ ↦ (((s : ℂ) - 2) ^ 2 / (2 * (t : ℂ))).re) =
        fun s : ℝ ↦ (s - 2) ^ 2 / (2 * t) := funext fun s ↦ by
      rw [show (((s : ℂ) - 2) ^ 2 / (2 * (t : ℂ))) = (((s - 2) ^ 2 / (2 * t) : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    rw [hfn]
    have hd := (((hasDerivAt_id' u).sub_const 2).fun_pow 2).div_const (2 * t)
    convert hd using 1; norm_num; field_simp [ht0.ne']
  have h2 := hasDerivAt_semicircleLogPotential (γ := Complex.ofReal) (γ' := 1) (u₀ := u)
    (Complex.ofRealCLM.hasDerivAt)
    (Eventually.of_forall fun _ ↦ Complex.ofRealCLM.differentiableAt)
    (by
      have heq : deriv (Complex.ofReal : ℝ → ℂ) = fun _ ↦ (1 : ℂ) :=
        funext fun _ ↦ Complex.ofRealCLM.hasDerivAt.deriv
      rw [heq]; exact continuousAt_const)
    (fun x hx h0 ↦ by
      have := congrArg Complex.re h0; simp only [Complex.ofReal_re] at this; linarith [hx.2])
  simpa [semicircleRePhase_def, one_mul] using h1.fun_add h2

/-- Real-axis lower bound at the right vertex of the Joukowsky ellipse:
for `t ∈ (0, 1/8]` and `α ∈ [1 - t/4, 1]`,
`semicircleRePhase t (joukowskyA t α) - semicircleRePhase t (2 - t) ≥ -(1 - α)³`. -/
theorem semicircleRePhase_joukowskyA_sub_saddle_ge {t α : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (hα_lo : 1 - t / 4 ≤ α) (hα_hi : α ≤ 1) :
    -(1 - α) ^ 3 ≤
      semicircleRePhase t ((joukowskyA t α : ℝ) : ℂ) -
        semicircleRePhase t ((2 - t : ℝ) : ℂ) := by
  let q : ℝ → ℝ := fun u ↦ semicircleRePhase t ((joukowskyA t u : ℝ) : ℂ) + (1 - u) ^ 3
  have hq_deriv (u : ℝ) (hu : u ∈ Set.Icc α 1) :
      HasDerivAt q ((1 - u) ^ 2 * ((u ^ 2 - (1 - t)) / (t * u ^ 3) - 3)) u := by
    have hu_pos : 0 < u := by linarith [hα_lo, hu.1]
    have hu_gt : Real.sqrt (1 - t) < u :=
      lt_of_lt_of_le (sqrt_one_sub_lt ht0 (by linarith)) (by linarith [hα_lo, hu.1])
    have hA_gt : 2 * Real.sqrt (1 - t) < joukowskyA t u := by
      have h1 := joukowskyA_sub_two_sqrt (t := t) (by linarith) hu_pos
      have hpos : 0 < (u - Real.sqrt (1 - t)) ^ 2 / u :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hu_gt.ne')) hu_pos
      linarith
    have hA_d : HasDerivAt (joukowskyA t) (1 - (1 - t) / u ^ 2) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ s + (1 - t) * s⁻¹) (1 + (1 - t) * (-(u ^ 2)⁻¹)) u :=
        (hasDerivAt_id' u).fun_add ((hasDerivAt_inv hu_pos.ne').const_mul (1 - t))
      have hfn : (fun s : ℝ ↦ s + (1 - t) * s⁻¹) = joukowskyA t := funext fun s ↦ by
        simp [joukowskyA_def, div_eq_mul_inv]
      rw [hfn] at h1; convert h1 using 1; ring
    have hsc := (hasDerivAt_semicircleRePhase_real ht0 hA_gt).comp u hA_d
    have hg : scaledSemicircleCauchy t ((joukowskyA t u : ℝ) : ℂ) = (u : ℂ)⁻¹ := by
      simpa [joukowskyEllipse_zero] using
        scaledSemicircleCauchy_joukowskyEllipse (by linarith) hu_gt 0
    have hc_d : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (-3 * (1 - u) ^ 2) u := by
      have h := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).fun_pow 3)
      convert h using 1; ring
    have hsum := hsc.fun_add hc_d
    have hfn_q : (fun s : ℝ ↦ ((fun r : ℝ ↦ semicircleRePhase t (r : ℂ)) ∘ joukowskyA t) s +
        (1 - s) ^ 3) = q := rfl
    rw [hfn_q] at hsum
    convert hsum using 1
    rw [hg, show ((u : ℂ)⁻¹).re = u⁻¹ by rw [← Complex.ofReal_inv, Complex.ofReal_re],
      joukowskyA_def]
    field_simp [ht0.ne', hu_pos.ne']; ring
  have hanti : AntitoneOn q (Set.Icc α 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc α 1)
      (fun u hu ↦ (hq_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hq_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ ?_)
    have huIcc := interior_subset hu
    rw [(hq_deriv u huIcc).deriv]
    have hu_lo : 31 / 32 ≤ u := by linarith [hα_lo, huIcc.1]
    have hu_pos : 0 < u := by linarith
    have hu2 : (31 / 32 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
    have hu3 : 1 / 3 ≤ u ^ 3 := by nlinarith
    have hnum : u ^ 2 - (1 - t) ≤ t := by nlinarith [huIcc.2]
    have hdiv : (u ^ 2 - (1 - t)) / (t * u ^ 3) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
  have hle := hanti ⟨le_rfl, hα_hi⟩ ⟨hα_hi, le_rfl⟩ hα_hi
  dsimp only [q] at hle
  rw [joukowskyA_one, sub_self, zero_pow three_ne_zero, add_zero] at hle; linarith

/-- Real-axis bounds right of the saddle `2 - t`: for `t ∈ (0, 1)` and `2 - t ≤ c_w`,
`0 ≤ semicircleRePhase t c_w - semicircleRePhase t (2 - t) ≤ (c_w - (2 - t))³ / (3 t³)`. -/
theorem semicircleRePhase_real_sub_saddle_bounds {t c_w : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hcw : 2 - t ≤ c_w) :
    0 ≤ semicircleRePhase t (c_w : ℂ) - semicircleRePhase t ((2 - t : ℝ) : ℂ) ∧
      semicircleRePhase t (c_w : ℂ) - semicircleRePhase t ((2 - t : ℝ) : ℂ) ≤
        (c_w - (2 - t)) ^ 3 / (3 * t ^ 3) := by
  have hslope (u : ℝ) (hu : 2 - t ≤ u) :
      0 ≤ (u - 2) / t + (scaledSemicircleCauchy t (u : ℂ)).re ∧
        (u - 2) / t + (scaledSemicircleCauchy t (u : ℂ)).re ≤ (u - (2 - t)) ^ 2 / t ^ 3 := by
    have hdisc : 0 ≤ u ^ 2 - 4 * (1 - t) := by nlinarith
    set β : ℝ := (u + Real.sqrt (u ^ 2 - 4 * (1 - t))) / 2
    have hβ_ge : 1 ≤ β := by
      have hsq : u - (2 - t) + t ≤ Real.sqrt (u ^ 2 - 4 * (1 - t)) := by
        rw [Real.le_sqrt (by linarith) hdisc]
        have : 0 ≤ (1 - t) * (u - (2 - t)) := by nlinarith
        nlinarith
      dsimp only [β]; linarith
    have hβ_pos : 0 < β := by linarith
    have hβ_gt : Real.sqrt (1 - t) < β :=
      lt_of_lt_of_le (by linarith [sqrt_one_sub_lt ht0 ht1]) hβ_ge
    have hA_eq : joukowskyA t β = u := by
      rw [joukowskyA_def]; field_simp [hβ_pos.ne']; dsimp only [β]; nlinarith [Real.sq_sqrt hdisc]
    have hg : (scaledSemicircleCauchy t (u : ℂ)).re = β⁻¹ := by
      rw [← hA_eq, ← joukowskyEllipse_zero t β,
        scaledSemicircleCauchy_joukowskyEllipse ht1 hβ_gt 0]
      simp [← Complex.ofReal_inv]
    rw [hg, ← hA_eq, joukowskyA_def,
      show (β + (1 - t) / β - 2) / t + β⁻¹ = (β - 1) ^ 2 / (t * β) by
        field_simp [ht0.ne', hβ_pos.ne']; ring,
      show β + (1 - t) / β - (2 - t) = (β - 1) * (β - (1 - t)) / β by
        field_simp [hβ_pos.ne']; ring]
    refine ⟨div_nonneg (sq_nonneg _) (by positivity), ?_⟩
    rw [div_pow, mul_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hfac : (β - (1 - t)) ^ 2 - t ^ 2 * β = (β - 1) ^ 2 + t * (2 - t) * (β - 1) := by ring
    have hnn : 0 ≤ (β - (1 - t)) ^ 2 - t ^ 2 * β := by
      rw [hfac]
      have : 0 ≤ t * (2 - t) * (β - 1) :=
        mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith)
      nlinarith [sq_nonneg (β - 1)]
    have hmul := mul_nonneg (mul_nonneg (sq_nonneg (β - 1)) (mul_pos ht0 hβ_pos).le) hnn
    linarith
  have hd_re (u : ℝ) (hu : u ∈ Set.Icc (2 - t) c_w) :
      HasDerivAt (fun s : ℝ ↦ semicircleRePhase t (s : ℂ))
        ((u - 2) / t + (scaledSemicircleCauchy t (u : ℂ)).re) u :=
    hasDerivAt_semicircleRePhase_real ht0
      (lt_of_lt_of_le (by linarith [sqrt_one_sub_lt ht0 ht1]) hu.1)
  constructor
  · have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (2 - t) c_w)
      (fun u hu ↦ (hd_re u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd_re u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hd_re u (interior_subset hu)).deriv]; exact (hslope u (interior_subset hu).1).1)
    linarith [hmono ⟨le_rfl, hcw⟩ ⟨hcw, le_rfl⟩ hcw]
  · let g : ℝ → ℝ := fun s ↦ semicircleRePhase t (s : ℂ) - (s - (2 - t)) ^ 3 / (3 * t ^ 3)
    have hg_d (u : ℝ) (hu : u ∈ Set.Icc (2 - t) c_w) :
        HasDerivAt g ((u - 2) / t + (scaledSemicircleCauchy t (u : ℂ)).re -
          (u - (2 - t)) ^ 2 / t ^ 3) u := by
      have hpoly : HasDerivAt (fun s : ℝ ↦ (s - (2 - t)) ^ 3 / (3 * t ^ 3))
          ((u - (2 - t)) ^ 2 / t ^ 3) u := by
        have h := (((hasDerivAt_id' u).sub_const (2 - t)).fun_pow 3).div_const (3 * t ^ 3)
        convert h using 1; field_simp [ht0.ne']; ring
      exact (hd_re u hu).fun_sub hpoly
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (2 - t) c_w)
      (fun u hu ↦ (hg_d u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg_d u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [(hg_d u (interior_subset hu)).deriv]; linarith [(hslope u (interior_subset hu).1).2])
    have hle := hanti ⟨le_rfl, hcw⟩ ⟨hcw, le_rfl⟩ hcw
    dsimp only [g] at hle; simp only [sub_self, zero_pow three_ne_zero, zero_div, sub_zero] at hle
    linarith

/-- **Quartic vertical-line steepest descent** for `semicircleRePhase t` on `c_w + i y`:
for `t ∈ (0, 1/8]`, `c_w ∈ [2 - t, 2]`, and `|y| ≤ √(2 t)`,
`semicircleRePhase t (c_w + i y) - semicircleRePhase t c_w` is bounded above by
`-(t² / 1088) (c_w - (2 - t)) y² - (1 / 1088) y⁴`. -/
theorem semicircleRePhase_vertical_sub_le {t c_w y : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 8)
    (hcw_lo : 2 - t ≤ c_w) (hcw_hi : c_w ≤ 2) (hy : |y| ≤ Real.sqrt (2 * t)) :
    semicircleRePhase t ((c_w : ℂ) + (y : ℂ) * Complex.I) - semicircleRePhase t (c_w : ℂ) ≤
      -(t ^ 2 / 1088) * (c_w - (2 - t)) * y ^ 2 - (1 / 1088) * y ^ 4 := by
  set S : Set ℝ := Set.Icc (-(2 * Real.sqrt (1 - t))) (2 * Real.sqrt (1 - t))
  have heven (s : ℝ) : semicircleRePhase t ((c_w : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) =
      semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) := by
    simp only [semicircleRePhase_def, re_sub_two_sq_div_two_t_vert, neg_sq]
    congr 1; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; congr 2; rw [← Complex.norm_conj]
    congr 1; simp [map_sub, map_add, Complex.conj_ofReal, Complex.conj_I]
  suffices hpos : ∀ s ∈ Set.Icc (0 : ℝ) (Real.sqrt (2 * t)),
      semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) - semicircleRePhase t (c_w : ℂ) ≤
        -(t ^ 2 / 1088) * (c_w - (2 - t)) * s ^ 2 - (1 / 1088) * s ^ 4 by
    by_cases h0 : 0 ≤ y
    · exact hpos y ⟨h0, by rwa [abs_of_nonneg h0] at hy⟩
    · have h := hpos (-y) ⟨by linarith, by rwa [abs_of_neg (not_le.mp h0)] at hy⟩
      have heq := heven (-y); rw [neg_neg] at heq
      rw [heq]; rw [neg_sq, show (-y) ^ 4 = y ^ 4 by ring] at h; exact h
  have hw_gap : t ^ 2 / 4 ≤ (2 - t) - 2 * Real.sqrt (1 - t) := by
    have hsq : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
    nlinarith [sqrt_one_sub_lt ht0 (by linarith), sq_nonneg (1 - Real.sqrt (1 - t) - t / 2)]
  have hint_saddle : ∫ x in S, ((2 - t - x) ^ 2)⁻¹ * scaledSemicircleDensity t x = t⁻¹ := by
    have hd1 := hasDerivAt_scaledSemicircleCauchy (t := t) (by linarith)
      (saddle_mem_compl_semicircleSupport ht0 (by linarith))
    have hd2 := deriv_scaledSemicircleCauchy_saddle ht0 (by linarith)
    rw [hd1.deriv] at hd2
    have hre := congrArg Complex.re hd2
    rw [Complex.neg_re, Complex.neg_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hint_c : IntegrableOn (fun x : ℝ ↦
        (((2 - t : ℝ) : ℂ) - (x : ℂ)) ^ (-2 : ℤ) * (scaledSemicircleDensity t x : ℂ)) S volume :=
      ((ContinuousOn.zpow₀ (by fun_prop) (-2) fun x hx ↦
        Or.inl (sub_ne_zero.mpr (saddle_mem_compl_semicircleSupport ht0 (by linarith) x hx))).mul
        (Complex.continuous_ofReal.continuousOn.comp
          (by unfold scaledSemicircleDensity; exact Continuous.continuousOn (by fun_prop))
          (mapsTo_univ _ _))).integrableOn_Icc
    have hre_int : (∫ x in S, (((2 - t : ℝ) : ℂ) - (x : ℂ)) ^ (-2 : ℤ) *
        (scaledSemicircleDensity t x : ℂ)).re =
        ∫ x in S, ((2 - t - x) ^ 2)⁻¹ * scaledSemicircleDensity t x := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint_c]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply,
        show (((2 - t : ℝ) : ℂ) - (x : ℂ)) ^ (-2 : ℤ) * (scaledSemicircleDensity t x : ℂ) =
          ((((2 - t - x) ^ 2)⁻¹ * scaledSemicircleDensity t x : ℝ) : ℂ) by
            rw [zpow_neg, zpow_ofNat]; push_cast; ring, Complex.ofReal_re]
    linarith
  let f : ℝ → ℝ := fun s ↦
    semicircleRePhase t ((c_w : ℂ) + (s : ℂ) * Complex.I) +
      (t ^ 2 / 1088) * (c_w - (2 - t)) * s ^ 2 + (1 / 1088) * s ^ 4
  have hf_deriv (s : ℝ) : HasDerivAt f
      (s * ((∫ x in S, ((c_w - x) ^ 2 + s ^ 2)⁻¹ * scaledSemicircleDensity t x) - t⁻¹) +
        (t ^ 2 / 544) * (c_w - (2 - t)) * s + (1 / 272) * s ^ 3) s := by
    have hγ_d (u : ℝ) : HasDerivAt (fun r : ℝ ↦ (c_w : ℂ) + (r : ℂ) * Complex.I) Complex.I u := by
      simpa using (hasDerivAt_const u (c_w : ℂ)).fun_add
        ((Complex.ofRealCLM.hasDerivAt (x := u)).mul_const Complex.I)
    have hγ_av (x : ℝ) (hx : x ∈ S) : (c_w : ℂ) + (s : ℂ) * Complex.I ≠ (x : ℂ) := fun h0 ↦ by
      have hre := congrArg Complex.re h0; simp at hre; linarith [hx.2, hw_gap, sq_pos_of_pos ht0]
    have hlog_d := hasDerivAt_semicircleLogPotential (hγ_d s)
      (Eventually.of_forall fun u ↦ (hγ_d u).differentiableAt)
      (by
        have heq : deriv (fun r : ℝ ↦ (c_w : ℂ) + (r : ℂ) * Complex.I) = fun _ ↦ Complex.I :=
          funext fun u ↦ (hγ_d u).deriv
        rw [heq]; exact continuousAt_const)
      hγ_av
    have hre_I : (Complex.I * scaledSemicircleCauchy t ((c_w : ℂ) + (s : ℂ) * Complex.I)).re =
        s * ∫ x in S, ((c_w - x) ^ 2 + s ^ 2)⁻¹ * scaledSemicircleDensity t x := by
      rw [scaledSemicircleCauchy_def, ← integral_const_mul, ← Complex.reCLM_apply]
      have hint_I : IntegrableOn (fun x : ℝ ↦
          Complex.I * (((c_w : ℂ) + (s : ℂ) * Complex.I - (x : ℂ))⁻¹ *
            (scaledSemicircleDensity t x : ℂ))) S volume :=
        (ContinuousOn.const_mul (ContinuousOn.mul
          (ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ sub_ne_zero.mpr (hγ_av x hx))
          (Complex.continuous_ofReal.continuousOn.comp
            (by unfold scaledSemicircleDensity; exact Continuous.continuousOn (by fun_prop))
            (mapsTo_univ _ _))) Complex.I).integrableOn_Icc
      rw [← ContinuousLinearMap.integral_comp_comm _ hint_I, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Complex.reCLM_apply, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
        zero_sub, Complex.inv_im, Complex.normSq_apply]
      simp; ring
    have hpoly1 : HasDerivAt (fun r : ℝ ↦ (t ^ 2 / 1088) * (c_w - (2 - t)) * r ^ 2)
        ((t ^ 2 / 544) * (c_w - (2 - t)) * s) s := by
      convert ((hasDerivAt_id' s).fun_pow 2).const_mul ((t ^ 2 / 1088) * (c_w - (2 - t))) using 1
      ring
    have hpoly2 : HasDerivAt (fun r : ℝ ↦ (1 / 1088 : ℝ) * r ^ 4) ((1 / 272) * s ^ 3) s := by
      convert ((hasDerivAt_id' s).fun_pow 4).const_mul (1 / 1088 : ℝ) using 1; ring
    have htot :=
      (((hasDerivAt_re_quad_vert ht0 c_w s).fun_add hlog_d).fun_add hpoly1).fun_add hpoly2
    convert htot using 1
    · ext r; rfl
    · rw [hre_I]; ring
  have hanti : AntitoneOn f (Set.Icc 0 (Real.sqrt (2 * t))) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hf_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    have hsIcc := interior_subset hs
    rw [(hf_deriv s).deriv]
    have hdiff_le : (∫ x in S, ((c_w - x) ^ 2 + s ^ 2)⁻¹ * scaledSemicircleDensity t x) - t⁻¹ ≤
        -((t ^ 2 / 544) * (c_w - (2 - t)) + (1 / 272) * s ^ 2) := by
      rw [← hint_saddle]
      have hi1 : IntegrableOn (fun x : ℝ ↦ ((c_w - x) ^ 2 + s ^ 2)⁻¹ *
          scaledSemicircleDensity t x) S volume :=
        ((ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by
          have : 0 < c_w - x := by linarith [hx.2, hw_gap, sq_pos_of_pos ht0]
          positivity).mul
          (by
            unfold scaledSemicircleDensity
            exact Continuous.continuousOn (by fun_prop))).integrableOn_Icc
      have hi2 : IntegrableOn (fun x : ℝ ↦ ((2 - t - x) ^ 2)⁻¹ *
          scaledSemicircleDensity t x) S volume :=
        ((ContinuousOn.inv₀ (by fun_prop) fun x hx ↦ by
          have : 0 < 2 - t - x := by linarith [hx.2, hw_gap, sq_pos_of_pos ht0]
          positivity).mul
          (by
            unfold scaledSemicircleDensity
            exact Continuous.continuousOn (by fun_prop))).integrableOn_Icc
      have hi3 : IntegrableOn (fun x : ℝ ↦
          (-((t ^ 2 / 544) * (c_w - (2 - t)) + (1 / 272) * s ^ 2)) *
            scaledSemicircleDensity t x) S volume :=
        (Continuous.continuousOn (by unfold scaledSemicircleDensity; fun_prop)).integrableOn_Icc
      rw [← integral_sub hi1 hi2]
      calc ∫ x in S, (((c_w - x) ^ 2 + s ^ 2)⁻¹ * scaledSemicircleDensity t x -
              ((2 - t - x) ^ 2)⁻¹ * scaledSemicircleDensity t x)
          ≤ ∫ x in S, (-((t ^ 2 / 544) * (c_w - (2 - t)) + (1 / 272) * s ^ 2)) *
              scaledSemicircleDensity t x := by
            refine setIntegral_mono_on (hi1.sub hi2) hi3 measurableSet_Icc fun x hx ↦ ?_
            have hρ : 0 ≤ scaledSemicircleDensity t x := by
              rw [scaledSemicircleDensity_def]
              have : 0 ≤ 1 - t := by linarith
              positivity
            have hsr : Real.sqrt (1 - t) ≤ 1 := by rw [Real.sqrt_le_one]; linarith
            have h1 : t ^ 2 / 4 ≤ 2 - t - x := by linarith [hx.2]
            have h2 : 2 - t - x ≤ 4 := by linarith [hx.1]
            have h3 : 0 < c_w - x := by linarith [sq_pos_of_pos ht0]
            have h4 : c_w - x ≤ 4 := by linarith [hx.1]
            have hs2 : s ^ 2 ≤ 2 * t := by
              have := pow_le_pow_left₀ hsIcc.1 hsIcc.2 2
              rwa [Real.sq_sqrt (by positivity)] at this
            have hb1 : (c_w - x) ^ 2 + s ^ 2 ≤ 17 := by nlinarith
            have hb2 : (2 - t - x) ^ 2 ≤ 16 := by nlinarith
            have hden : ((c_w - x) ^ 2 + s ^ 2) * (2 - t - x) ^ 2 ≤ 272 := by
              nlinarith [sq_nonneg (2 - t - x)]
            have hnum : (t ^ 2 / 2) * (c_w - (2 - t)) + s ^ 2 ≤
                ((c_w - x) ^ 2 + s ^ 2) - (2 - t - x) ^ 2 := by nlinarith
            have hc_nn : 0 ≤ (t ^ 2 / 544) * (c_w - (2 - t)) + (1 / 272) * s ^ 2 :=
              add_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
            have hp1 : 0 < (c_w - x) ^ 2 + s ^ 2 := by nlinarith [sq_nonneg s]
            have hp2 : 0 < (2 - t - x) ^ 2 := by nlinarith [sq_pos_of_pos ht0]
            have hfrac : ((c_w - x) ^ 2 + s ^ 2)⁻¹ - ((2 - t - x) ^ 2)⁻¹ ≤
                -((t ^ 2 / 544) * (c_w - (2 - t)) + (1 / 272) * s ^ 2) := by
              rw [inv_sub_inv hp1.ne' hp2.ne', div_le_iff₀ (mul_pos hp1 hp2)]; nlinarith
            nlinarith
        _ = -((t ^ 2 / 544) * (c_w - (2 - t)) + (1 / 272) * s ^ 2) := by
            rw [integral_const_mul, integral_scaledSemicircleDensity (by linarith), mul_one]
    nlinarith [hsIcc.1]
  intro s hs
  have hle := hanti ⟨le_rfl, Real.sqrt_nonneg _⟩ hs hs.1
  dsimp only [f] at hle
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_pow two_ne_zero,
    zero_pow (by norm_num : 4 ≠ 0), mul_zero] at hle
  linarith

/-- **Unconditional Gaussian vertical tail** for ANY empirical configuration `a : Fin N → ℝ`:
for `t > 0`, `N > 0`, `c_w : ℝ`, and `|y| ≥ √(2 t)`,
`empiricalRePhase t a (c_w + i y) - empiricalRePhase t a (c_w + i √(2 t)) ≤ -(y² - 2 t) / (4 t)`. -/
theorem empiricalRePhase_vertical_tail_le {t : ℝ} (ht0 : 0 < t) {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℝ) (c_w y : ℝ) (hy : Real.sqrt (2 * t) ≤ |y|) :
    empiricalRePhase t a ((c_w : ℂ) + (y : ℂ) * Complex.I) -
        empiricalRePhase t a ((c_w : ℂ) + (Real.sqrt (2 * t) : ℂ) * Complex.I) ≤
      -(y ^ 2 - 2 * t) / (4 * t) := by
  have heven (s : ℝ) : empiricalRePhase t a ((c_w : ℂ) + ((-s : ℝ) : ℂ) * Complex.I) =
      empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) := by
    simp only [empiricalRePhase_def, re_sub_two_sq_div_two_t_vert, neg_sq]
    congr 1; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; rw [← Complex.norm_conj]
    congr 1; simp [map_sub, map_add, Complex.conj_ofReal, Complex.conj_I]
  suffices hpos : ∀ s : ℝ, Real.sqrt (2 * t) ≤ s →
      empiricalRePhase t a ((c_w : ℂ) + (s : ℂ) * Complex.I) -
          empiricalRePhase t a ((c_w : ℂ) + (Real.sqrt (2 * t) : ℂ) * Complex.I) ≤
        -(s ^ 2 - 2 * t) / (4 * t) by
    by_cases h0 : 0 ≤ y
    · exact hpos y (by rwa [abs_of_nonneg h0] at hy)
    · have h := hpos (-y) (by rwa [abs_of_neg (not_le.mp h0)] at hy)
      have heq := heven (-y); rw [neg_neg] at heq
      rw [heq]; rwa [neg_sq] at h
  intro s hs
  let f : ℝ → ℝ := fun r ↦
    empiricalRePhase t a ((c_w : ℂ) + (r : ℂ) * Complex.I) + (r ^ 2 - 2 * t) / (4 * t)
  have hf_d (r : ℝ) (hr : 0 < r) : HasDerivAt f
      (r * (((N : ℝ))⁻¹ * ∑ m : Fin N, ((c_w - a m) ^ 2 + r ^ 2)⁻¹ - t⁻¹) + r / (2 * t)) r := by
    have hsum_d : HasDerivAt
        (fun u : ℝ ↦ ∑ m : Fin N, Real.log ‖(c_w : ℂ) + (u : ℂ) * Complex.I - (a m : ℂ)‖)
        (∑ m : Fin N, r * ((c_w - a m) ^ 2 + r ^ 2)⁻¹) r := by
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have hd0 : HasDerivAt (fun u : ℝ ↦ (c_w : ℂ) + (u : ℂ) * Complex.I - (a m : ℂ))
          Complex.I r := by
        simpa using ((hasDerivAt_const r (c_w : ℂ)).fun_add
          ((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const Complex.I)).sub_const (a m : ℂ)
      have hne : (c_w : ℂ) + (r : ℂ) * Complex.I - (a m : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
      convert hasDerivAt_log_norm_comp hd0 hne using 1
      rw [Complex.div_re, Complex.normSq_apply]; simp; ring
    have hpoly : HasDerivAt (fun u : ℝ ↦ (u ^ 2 - 2 * t) / (4 * t)) (r / (2 * t)) r := by
      have hd := (((hasDerivAt_id' r).fun_pow 2).sub_const (2 * t)).div_const (4 * t)
      convert hd using 1; field_simp [ht0.ne']; ring
    have htot := ((hasDerivAt_re_quad_vert ht0 c_w r).fun_add
      (hsum_d.const_mul ((N : ℝ))⁻¹)).fun_add hpoly
    convert htot using 1
    · ext u; rfl
    · rw [← Finset.mul_sum]; ring
  have hanti : AntitoneOn f (Set.Icc (Real.sqrt (2 * t)) s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun r hr ↦ (hf_d r
        (lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hr.1)).continuousAt.continuousWithinAt)
      (fun r hr ↦ (hf_d r (lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity))
        (interior_subset hr).1)).differentiableAt.differentiableWithinAt)
      (fun r hr ↦ ?_)
    have hrIcc := interior_subset hr
    have hr_pos : 0 < r := lt_of_lt_of_le (Real.sqrt_pos.mpr (by positivity)) hrIcc.1
    rw [(hf_d r hr_pos).deriv]
    have hr2 : 2 * t ≤ r ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrIcc.1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have havg : ((N : ℝ))⁻¹ * ∑ m : Fin N, ((c_w - a m) ^ 2 + r ^ 2)⁻¹ ≤ (2 * t)⁻¹ := by
      have hsum_le : ∑ m : Fin N, ((c_w - a m) ^ 2 + r ^ 2)⁻¹ ≤ (N : ℝ) * (2 * t)⁻¹ := by
        refine (Finset.sum_le_sum (g := fun _ : Fin N ↦ (2 * t)⁻¹) fun m _ ↦
          inv_anti₀ (by positivity) (by nlinarith [sq_nonneg (c_w - a m)])).trans_eq ?_
        simp [Finset.sum_const, nsmul_eq_mul]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      calc ((N : ℝ))⁻¹ * ∑ m : Fin N, ((c_w - a m) ^ 2 + r ^ 2)⁻¹
          ≤ ((N : ℝ))⁻¹ * ((N : ℝ) * (2 * t)⁻¹) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (2 * t)⁻¹ := inv_mul_cancel_left₀ hNpos.ne' _
    have h1 := mul_le_mul_of_nonneg_left (show ((N : ℝ))⁻¹ * ∑ m : Fin N,
        ((c_w - a m) ^ 2 + r ^ 2)⁻¹ - t⁻¹ ≤ (2 * t)⁻¹ - t⁻¹ by linarith) hr_pos.le
    have h2 : r * ((2 * t)⁻¹ - t⁻¹) + r / (2 * t) = 0 := by field_simp [ht0.ne']; ring
    linarith
  have hle := hanti ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
  dsimp only [f] at hle
  rw [Real.sq_sqrt (by positivity), sub_self, zero_div, add_zero] at hle
  rw [neg_div]; linarith

end ProbabilityTheory
