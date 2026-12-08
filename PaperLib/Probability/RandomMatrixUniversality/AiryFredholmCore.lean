module

public import PaperLib.Probability.RandomMatrixUniversality.FredholmDet
public import PaperLib.Probability.RandomMatrixUniversality.HermiteKernel
public import PaperLib.Probability.RandomMatrixUniversality.AiryAsymptotics
public import PaperLib.Probability.RandomMatrixUniversality.DysonAiryEdge

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Airy Hankel Fredholm Determinant: Core Analytic Theory

This module develops the analytic foundations of the scalar Hankel Airy Fredholm determinant
`airyHankelCdf` (`F₁(s) = det(I - B_s)`) and its entire complexification `airyHankelCdfC`:

* Complex shifted-contour integral representations and uniform exponential right-tail bounds for
  `TauCeti.airyAi` and `deriv TauCeti.airyAi` on horizontal strips of `ℂ`, together with global
  real exponential bounds for `Real.airyAi` and `deriv Real.airyAi`.
* Identification of `airyHankelCdf` with `measureFredholmDet` on `Ioi 0` and `Ioi s`, absolute
  summability, continuity on `ℝ`, and the right-tail limit `airyHankelCdf s → 1` as `s → +∞`.
* Entire complex analytic continuation `airyHankelCdfC` on `ℂ` agreeing with `airyHankelCdf` on
  real arguments.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Real Set Topology

namespace ProbabilityTheory

/-! ### Part 1: Complex shifted-contour representation and exponential bounds for `Ai` -/

/-- Complex shifted-contour Airy integrand `exp (I * (t + σ * I)^3 / 3 + I * z * (t + σ * I))`. -/
private def airyContourIntegrandC (σ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
    Complex.I * z * ((t : ℂ) + (σ : ℂ) * Complex.I))

private lemma airyPhaseC_re (σ : ℝ) (z : ℂ) (t : ℝ) :
    (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
      Complex.I * z * ((t : ℂ) + (σ : ℂ) * Complex.I)).re =
      -σ * t ^ 2 - z.im * t + σ ^ 3 / 3 - σ * z.re := by
  have h1 : Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
      Complex.I * z * ((t : ℂ) + (σ : ℂ) * Complex.I) =
      ((-σ * t ^ 2 - z.im * t + σ ^ 3 / 3 - σ * z.re : ℝ) : ℂ) +
      ((t ^ 3 / 3 + (z.re - σ ^ 2) * t - σ * z.im : ℝ) : ℂ) * Complex.I := by
    have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
    conv_lhs => rw [hz]
    push_cast; ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; ring
  rw [h1, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
    add_zero]

private lemma norm_airyContourIntegrandC (σ : ℝ) (z : ℂ) (t : ℝ) :
    ‖airyContourIntegrandC σ z t‖ =
      Real.exp (-σ * t ^ 2 - z.im * t + σ ^ 3 / 3 - σ * z.re) := by
  rw [airyContourIntegrandC, Complex.norm_exp, airyPhaseC_re]

private lemma norm_airyContourIntegrandC_le {σ : ℝ} (hσ : 0 < σ) (z : ℂ) (t : ℝ) :
    ‖airyContourIntegrandC σ z t‖ ≤
      Real.exp (σ ^ 3 / 3 + z.im ^ 2 / (2 * σ) - σ * z.re) *
        Real.exp (-(σ / 2) * t ^ 2) := by
  rw [norm_airyContourIntegrandC, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq : 0 ≤ (Real.sqrt (σ / 2) * t + z.im / (2 * Real.sqrt (σ / 2))) ^ 2 := sq_nonneg _
  have hsr : Real.sqrt (σ / 2) ^ 2 = σ / 2 := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (σ / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hcross : (Real.sqrt (σ / 2) * t + z.im / (2 * Real.sqrt (σ / 2))) ^ 2 =
      (σ / 2) * t ^ 2 + z.im * t + z.im ^ 2 / (2 * σ) := by
    field_simp [hne]; rw [hsr]; ring
  linarith

private lemma integrable_abs_mul_exp_neg_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-a * t ^ 2)) := by
  have hcont : Continuous (fun t : ℝ ↦ (1 + |t|) * Real.exp (-a * t ^ 2)) :=
    (continuous_const.add continuous_abs).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
  have hle : ∀ t : ℝ, (1 + |t|) * Real.exp (-a * t ^ 2) ≤
      (2 + 2 / a) * Real.exp (-(a / 2) * t ^ 2) := fun t ↦ by
    have h2 : 1 + |t| ≤ (2 + 2 / a) * Real.exp ((a / 2) * t ^ 2) := by
      have hex : 1 + (a / 2) * t ^ 2 ≤ Real.exp ((a / 2) * t ^ 2) := by
        linarith [Real.add_one_le_exp ((a / 2) * t ^ 2)]
      have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (|t| - 1), sq_abs t]
      have hdiv : (2 / a) * ((a / 2) * t ^ 2) = t ^ 2 := by field_simp [ha.ne']
      have hge1 : 1 ≤ Real.exp ((a / 2) * t ^ 2) := Real.one_le_exp (by positivity)
      nlinarith [Real.exp_pos ((a / 2) * t ^ 2), show (0 : ℝ) < 2 / a by positivity]
    have hmul := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-a * t ^ 2)).le
    refine hmul.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  exact ((integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).const_mul _).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)]
      exact hle t)

private lemma hasDerivAt_integral_airyContourC {σ : ℝ} (hσ : 0 < σ) (z₀ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ∫ t : ℝ, airyContourIntegrandC σ z t)
      (∫ t : ℝ, Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) * airyContourIntegrandC σ z₀ t) z₀ := by
  let w : ℝ → ℂ := fun t ↦ (t : ℂ) + (σ : ℂ) * Complex.I
  let C0 : ℝ := Real.exp (σ ^ 3 / 3 + (‖z₀‖ + 1) ^ 2 / (2 * σ) + σ * (‖z₀‖ + 1))
  let bound : ℝ → ℝ := fun t ↦ (1 + σ) * C0 * ((1 + |t|) * Real.exp (-(σ / 2) * t ^ 2))
  have hbound_int : Integrable bound :=
    (integrable_abs_mul_exp_neg_sq (by positivity : 0 < σ / 2)).const_mul _
  have hpt_bd : ∀ z ∈ Metric.ball z₀ 1, ∀ t : ℝ,
      ‖Complex.I * w t * airyContourIntegrandC σ z t‖ ≤ bound t := fun z hz t ↦ by
    have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
      have hsub : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
      linarith [norm_sub_norm_le z z₀]
    have him : |z.im| ≤ ‖z₀‖ + 1 := (Complex.abs_im_le_norm z).trans hz_norm
    have hre : -z.re ≤ ‖z₀‖ + 1 :=
      (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hz_norm)
    have hw_bd : ‖Complex.I * w t‖ ≤ (1 + σ) * (1 + |t|) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖w t‖ ≤ |t| + σ :=
        (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, abs_of_pos hσ])
      nlinarith [abs_nonneg t]
    have he_bd : ‖airyContourIntegrandC σ z t‖ ≤ C0 * Real.exp (-(σ / 2) * t ^ 2) := by
      refine (norm_airyContourIntegrandC_le hσ z t).trans ?_
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have him2 : z.im ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := by
        rw [← sq_abs z.im]; exact sq_le_sq' (by linarith [abs_nonneg z.im, norm_nonneg z₀]) him
      have hdiv : z.im ^ 2 / (2 * σ) ≤ (‖z₀‖ + 1) ^ 2 / (2 * σ) :=
        div_le_div_of_nonneg_right him2 (by positivity)
      nlinarith
    rw [norm_mul]
    calc ‖Complex.I * w t‖ * ‖airyContourIntegrandC σ z t‖
        ≤ ((1 + σ) * (1 + |t|)) * (C0 * Real.exp (-(σ / 2) * t ^ 2)) :=
          mul_le_mul hw_bd he_bd (norm_nonneg _) (by positivity)
      _ = bound t := by ring
  have hcont_f : ∀ z : ℂ, Continuous (airyContourIntegrandC σ z) := fun z ↦ by
    unfold airyContourIntegrandC; fun_prop
  have hcont_f' : Continuous (fun t : ℝ ↦ Complex.I * w t * airyContourIntegrandC σ z₀ t) := by
    unfold airyContourIntegrandC w; fun_prop
  have hint_z₀ : Integrable (airyContourIntegrandC σ z₀) := by
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < σ / 2)).const_mul
      (Real.exp (σ ^ 3 / 3 + z₀.im ^ 2 / (2 * σ) - σ * z₀.re))).mono'
      (hcont_f z₀).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ norm_airyContourIntegrandC_le hσ z₀ t)
  have hderiv : ∀ t : ℝ, ∀ z ∈ Metric.ball z₀ 1,
      HasDerivAt (fun u : ℂ ↦ airyContourIntegrandC σ u t)
        (Complex.I * w t * airyContourIntegrandC σ z t) z := fun t z _ ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ Complex.I * w t ^ 3 / 3 + Complex.I * u * w t)
        (Complex.I * w t) z := by
      have hmul : HasDerivAt (fun u : ℂ ↦ Complex.I * u * w t) (Complex.I * 1 * w t) z :=
        ((hasDerivAt_id z).const_mul Complex.I).mul_const (w t)
      simpa using hmul.const_add (Complex.I * w t ^ 3 / 3)
    simpa [airyContourIntegrandC, w, mul_comm] using h1.cexp
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z ↦ (hcont_f z).aestronglyMeasurable) hint_z₀
    hcont_f'.aestronglyMeasurable (Eventually.of_forall fun t z hz ↦ hpt_bd z hz t)
    hbound_int (Eventually.of_forall hderiv)).2

private lemma integral_airyContourC_ofReal_im {σ : ℝ} (x : ℝ) :
    (∫ t : ℝ, airyContourIntegrandC σ (x : ℂ) t).im = 0 := by
  have hconj : ∀ t : ℝ, airyContourIntegrandC σ (x : ℂ) (-t) =
      starRingEnd ℂ (airyContourIntegrandC σ (x : ℂ) t) := fun t ↦ by
    simp only [airyContourIntegrandC, ← Complex.exp_conj, map_add, map_div₀, map_mul, map_pow,
      Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, map_ofNat]
    congr 1; ring
  have h1 : ∫ t : ℝ, airyContourIntegrandC σ (x : ℂ) t =
      starRingEnd ℂ (∫ t : ℝ, airyContourIntegrandC σ (x : ℂ) t) := by
    calc ∫ t : ℝ, airyContourIntegrandC σ (x : ℂ) t
        = ∫ t : ℝ, airyContourIntegrandC σ (x : ℂ) (-t) := (integral_neg_eq_self _ _).symm
      _ = ∫ t : ℝ, starRingEnd ℂ (airyContourIntegrandC σ (x : ℂ) t) := by simp_rw [hconj]
      _ = starRingEnd ℂ (∫ t : ℝ, airyContourIntegrandC σ (x : ℂ) t) := integral_conj
  have him := congrArg Complex.im h1
  simp only [Complex.conj_im] at him; linarith

/-- **Complex shifted-contour representation of `TauCeti.airyAi`** for every `σ > 0` and `z ∈ ℂ`. -/
theorem airyAi_eq_contourIntegral_complex {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    TauCeti.airyAi z =
      ((2 * (Real.pi : ℂ))⁻¹) * ∫ t : ℝ,
        Complex.exp (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
          Complex.I * z * ((t : ℂ) + (σ : ℂ) * Complex.I)) := by
  let F : ℂ → ℂ := fun w ↦ ((2 * (Real.pi : ℂ))⁻¹) * ∫ t : ℝ, airyContourIntegrandC σ w t
  have hF_diff : Differentiable ℂ F := fun w ↦
    ((hasDerivAt_integral_airyContourC hσ w).const_mul _).differentiableAt
  have hF_real : ∀ x : ℝ, F (x : ℂ) = TauCeti.airyAi (x : ℂ) := fun x ↦ by
    have hre : (F (x : ℂ)).re = Real.airyAi x := by
      have h0 := tw_ai_eq_contourInt₁ hσ x
      rw [h0]
      have hc : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      have heq : (fun t : ℝ ↦ airyContourIntegrandC σ (x : ℂ) t) = twAiContourInt₁ σ x :=
        funext fun t ↦ by rw [airyContourIntegrandC, tw_aiContourInt_def₁]
      dsimp only [F]; rw [hc, heq, Complex.re_ofReal_mul]
    have him : (F (x : ℂ)).im = 0 := by
      have hc : ((2 * (Real.pi : ℂ))⁻¹) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      dsimp only [F]; rw [hc, Complex.im_ofReal_mul, integral_airyContourC_ofReal_im, mul_zero]
    rw [TauCeti.airyAi_ofReal]
    exact Complex.ext hre him
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), F w = TauCeti.airyAi w := by
    have hseq : Tendsto (fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))⟩
      have h1 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      simpa [Function.comp_def] using h1
    exact hseq.frequently (Frequently.of_forall fun m ↦ hF_real _)
  have hEq := AnalyticOnNhd.eq_of_frequently_eq
    (hF_diff.differentiableOn.analyticOnNhd isOpen_univ)
    (TauCeti.differentiable_airyAi.differentiableOn.analyticOnNhd isOpen_univ) hfreq
  exact (congrFun hEq z).symm

/-- **Complex shifted-contour representation of `deriv TauCeti.airyAi`** for `σ > 0` and `z ∈ ℂ`. -/
theorem deriv_airyAi_eq_contourIntegral_complex {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    deriv TauCeti.airyAi z =
      ((2 * (Real.pi : ℂ))⁻¹) * ∫ t : ℝ,
        Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) ^ 3 / 3 +
            Complex.I * z * ((t : ℂ) + (σ : ℂ) * Complex.I)) := by
  have hfun : TauCeti.airyAi = fun w : ℂ ↦
      ((2 * (Real.pi : ℂ))⁻¹) * ∫ t : ℝ, airyContourIntegrandC σ w t :=
    funext fun w ↦ airyAi_eq_contourIntegral_complex hσ w
  rw [hfun]
  exact ((hasDerivAt_integral_airyContourC hσ z).const_mul _).deriv

/-- **Uniform exponential bound for `TauCeti.airyAi z`** on every horizontal strip `|z.im| ≤ R`
for any decay rate `σ > 0`. -/
theorem norm_airyAi_le_exp_complex {σ : ℝ} (hσ : 0 < σ) (z : ℂ) :
    ‖TauCeti.airyAi z‖ ≤
      (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / σ) *
        Real.exp (σ ^ 3 / 3 + z.im ^ 2 / (4 * σ) - σ * z.re) := by
  rw [airyAi_eq_contourIntegral_complex hσ z, norm_mul, norm_inv]
  have hpi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  have hint : ∫ t : ℝ, ‖airyContourIntegrandC σ z t‖ =
      Real.exp (σ ^ 3 / 3 + z.im ^ 2 / (4 * σ) - σ * z.re) * Real.sqrt (Real.pi / σ) := by
    have hpt : ∀ t : ℝ, ‖airyContourIntegrandC σ z t‖ =
        Real.exp (σ ^ 3 / 3 + z.im ^ 2 / (4 * σ) - σ * z.re) *
          Real.exp (-σ * (t + z.im / (2 * σ)) ^ 2) := fun t ↦ by
      rw [norm_airyContourIntegrandC, ← Real.exp_add]; congr 1; field_simp [hσ.ne']; ring
    simp_rw [hpt, integral_const_mul]
    rw [integral_add_right_eq_self (fun t : ℝ ↦ Real.exp (-σ * t ^ 2)) (z.im / (2 * σ)),
      integral_gaussian]
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, airyContourIntegrandC σ z t‖
      ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖airyContourIntegrandC σ z t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ = (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / σ) *
          Real.exp (σ ^ 3 / 3 + z.im ^ 2 / (4 * σ) - σ * z.re) := by rw [hint]; ring

/-- **Uniform exponential bound for `deriv TauCeti.airyAi z`** on every horizontal strip
`|z.im| ≤ R` for any decay rate `σ > 0`. -/
theorem norm_deriv_airyAi_le_exp_complex {σ : ℝ} (hσ : 0 < σ) (R : ℝ) :
    ∃ C > 0, ∀ z : ℂ, |z.im| ≤ R → ‖deriv TauCeti.airyAi z‖ ≤ C * Real.exp (-σ * z.re) := by
  let R0 : ℝ := max R 0
  let M : ℝ := (2 * Real.pi)⁻¹ * (1 + σ) *
    Real.exp (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ)) *
    ((∫ t : ℝ, (1 + |t|) * Real.exp (-(σ / 2) * t ^ 2)) + 1)
  have hint : Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-(σ / 2) * t ^ 2)) :=
    integrable_abs_mul_exp_neg_sq (by positivity)
  have hint_nn : 0 ≤ ∫ t : ℝ, (1 + |t|) * Real.exp (-(σ / 2) * t ^ 2) :=
    integral_nonneg fun _ ↦ by positivity
  refine ⟨M, by positivity, fun z hz ↦ ?_⟩
  rw [deriv_airyAi_eq_contourIntegral_complex hσ z, norm_mul, norm_inv]
  have hpi : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hpi]
  have hbd : ∀ t : ℝ,
      ‖Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) * airyContourIntegrandC σ z t‖ ≤
        (1 + σ) * Real.exp (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ)) * Real.exp (-σ * z.re) *
          ((1 + |t|) * Real.exp (-(σ / 2) * t ^ 2)) := fun t ↦ by
    have hw : ‖Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)‖ ≤ (1 + σ) * (1 + |t|) := by
      rw [norm_mul, Complex.norm_I, one_mul]
      have h1 : ‖(t : ℂ) + (σ : ℂ) * Complex.I‖ ≤ |t| + σ :=
        (norm_add_le _ _).trans_eq (by simp [Complex.norm_real, abs_of_pos hσ])
      nlinarith [abs_nonneg t]
    have him2 : z.im ^ 2 ≤ R0 ^ 2 := by
      rw [← sq_abs z.im]
      exact sq_le_sq' (by linarith [abs_nonneg z.im, le_max_right R 0]) (hz.trans (le_max_left R 0))
    have he : ‖airyContourIntegrandC σ z t‖ ≤
        Real.exp (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ)) * Real.exp (-σ * z.re) *
          Real.exp (-(σ / 2) * t ^ 2) := by
      refine (norm_airyContourIntegrandC_le hσ z t).trans ?_
      rw [← Real.exp_add (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ))]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
      have hdiv : z.im ^ 2 / (2 * σ) ≤ R0 ^ 2 / (2 * σ) :=
        div_le_div_of_nonneg_right him2 (by positivity)
      linarith
    rw [norm_mul]
    calc ‖Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I)‖ * ‖airyContourIntegrandC σ z t‖
        ≤ ((1 + σ) * (1 + |t|)) * (Real.exp (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ)) *
            Real.exp (-σ * z.re) * Real.exp (-(σ / 2) * t ^ 2)) :=
          mul_le_mul hw he (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hcont : Continuous (fun t : ℝ ↦
      Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) * airyContourIntegrandC σ z t) := by
    unfold airyContourIntegrandC; fun_prop
  have hint_f : Integrable (fun t : ℝ ↦
      Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) * airyContourIntegrandC σ z t) :=
    (hint.const_mul _).mono' hcont.aestronglyMeasurable (Eventually.of_forall hbd)
  calc (2 * Real.pi)⁻¹ * ‖∫ t : ℝ, Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) *
          airyContourIntegrandC σ z t‖
      ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖Complex.I * ((t : ℂ) + (σ : ℂ) * Complex.I) *
          airyContourIntegrandC σ z t‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ((1 + σ) * Real.exp (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ)) *
          Real.exp (-σ * z.re) * ((1 + |t|) * Real.exp (-(σ / 2) * t ^ 2))) :=
        mul_le_mul_of_nonneg_left (integral_mono hint_f.norm (hint.const_mul _) hbd) (by positivity)
    _ ≤ M * Real.exp (-σ * z.re) := by
        rw [integral_const_mul]; dsimp only [M]
        have hpos : 0 ≤ (2 * Real.pi)⁻¹ * (1 + σ) * Real.exp (σ ^ 3 / 3 + R0 ^ 2 / (2 * σ)) *
            Real.exp (-σ * z.re) := by positivity
        nlinarith

/-- Global real exponential bound `|Real.airyAi x| ≤ C * exp (-σ * x)` for every `σ > 0`
and all `x : ℝ`. -/
theorem abs_airyAi_le_exp_mul {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ x : ℝ, |Real.airyAi x| ≤ C * Real.exp (-σ * x) := by
  refine ⟨(2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / σ) * Real.exp (σ ^ 3 / 3),
    by positivity, fun x ↦ ?_⟩
  have h := norm_airyAi_le_exp_complex hσ (x : ℂ)
  rw [TauCeti.airyAi_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im,
    Complex.ofReal_re] at h
  have hexp : Real.exp (σ ^ 3 / 3 + 0 ^ 2 / (4 * σ) - σ * x) =
      Real.exp (σ ^ 3 / 3) * Real.exp (-σ * x) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp] at h; linarith

/-- Global real exponential bound `|deriv Real.airyAi x| ≤ C * exp (-σ * x)` for every `σ > 0`
and all `x : ℝ`. -/
theorem abs_deriv_airyAi_le_exp_mul {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ x : ℝ, |deriv Real.airyAi x| ≤ C * Real.exp (-σ * x) := by
  obtain ⟨C, hC, hbd⟩ := norm_deriv_airyAi_le_exp_complex hσ 0
  refine ⟨C, hC, fun x ↦ ?_⟩
  have h := hbd (x : ℂ) (by simp)
  rw [TauCeti.deriv_airyAi_ofReal, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re] at h
  exact h

/-! ### Part 2: Airy Hankel Fredholm CDF and its entire complexification -/

/-- The `k`-th Hankel Airy Fredholm integral term, matching `EdgeUniversality` definitionally. -/
def airyHankelTerm (k : ℕ) (s : ℝ) : ℝ :=
  ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
    (Matrix.of fun i j : Fin k ↦ (TauCeti.airyAi (x i + x j + s)).re).det

/-- Definitional expansion of `ProbabilityTheory.airyHankelTerm`. -/
theorem airyHankelTerm_def (k : ℕ) (s : ℝ) :
    airyHankelTerm k s =
      ∫ x in Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ)),
        (Matrix.of fun i j : Fin k ↦ (TauCeti.airyAi (x i + x j + s)).re).det := (rfl)

/-- The `k = 0` Hankel Airy Fredholm term equals `1`. -/
@[simp]
theorem airyHankelTerm_zero (s : ℝ) : airyHankelTerm 0 s = 1 := by
  rw [airyHankelTerm_def]
  have hvol : (volume : Measure (Fin 0 → ℝ)).restrict
      (Set.pi Set.univ (fun _ : Fin 0 ↦ Set.Ioi (0 : ℝ))) =
      Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin 0 ↦ (volume : Measure ℝ)) _
  rw [hvol]; simp [Matrix.det_isEmpty, Measure.real]

/-- The GOE Tracy--Widom Hankel Fredholm determinant series `det(I - B_s)` on `(0, ∞)`. -/
def airyHankelCdf (s : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyHankelTerm k s

/-- Definitional expansion of `ProbabilityTheory.airyHankelCdf`. -/
theorem airyHankelCdf_def (s : ℝ) :
    airyHankelCdf s =
      ∑' k : ℕ, (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyHankelTerm k s := (rfl)

/-- Identification of `airyHankelTerm k s` with `measureFredholmTerm` on `Ioi 0`. -/
theorem airyHankelTerm_eq_measureFredholmTerm (k : ℕ) (s : ℝ) :
    airyHankelTerm k s =
      measureFredholmTerm (volume.restrict (Ioi (0 : ℝ)))
        (fun x y ↦ Real.airyAi (x + y + s)) k := by
  rw [airyHankelTerm_def, measureFredholmTerm_def]
  have hvol : (volume : Measure (Fin k → ℝ)).restrict
      (Set.pi Set.univ (fun _ : Fin k ↦ Set.Ioi (0 : ℝ))) =
      Measure.pi (fun _ : Fin k ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) :=
    Measure.restrict_pi_pi (μ := fun _ : Fin k ↦ (volume : Measure ℝ)) _
  rw [hvol]
  congr 1; funext x; congr 1; ext i j
  simp only [Matrix.of_apply, Real.airyAi_def, Complex.ofReal_add]

/-- Identification of `airyHankelCdf s` with `measureFredholmDet` on `volume.restrict (Ioi 0)`. -/
theorem airyHankelCdf_eq_measureFredholmDet (s : ℝ) :
    airyHankelCdf s =
      measureFredholmDet (volume.restrict (Ioi (0 : ℝ)))
        (fun x y ↦ Real.airyAi (x + y + s)) := by
  rw [airyHankelCdf_def, measureFredholmDet_def]
  congr 1; funext k; rw [airyHankelTerm_eq_measureFredholmTerm]

/-- Translation of `volume.restrict (Ioi 0)` to `volume.restrict (Ioi s)` via `x ↦ x + s`. -/
theorem measurePreserving_add_right_Ioi (s : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ x + s)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi s)) := by
  refine ⟨measurable_add_const s, ?_⟩
  ext t ht
  rw [Measure.map_apply (measurable_add_const s) ht, Measure.restrict_apply ht,
    Measure.restrict_apply ((measurable_add_const s) ht)]
  have hpre : (fun x : ℝ ↦ x + s) ⁻¹' t ∩ Ioi (0 : ℝ) = (fun x : ℝ ↦ x + s) ⁻¹' (t ∩ Ioi s) := by
    ext x; simp
  rw [hpre, ← Measure.map_apply (measurable_add_const s) (ht.inter measurableSet_Ioi),
    (measurePreserving_add_right (volume : Measure ℝ) s).map_eq]

/-- Identification of `airyHankelCdf s` with `measureFredholmDet` on `volume.restrict (Ioi s)`
with shifted Hankel kernel `B_s(ξ, η) = Ai(ξ + η - s)`. -/
theorem airyHankelCdf_eq_measureFredholmDet_Ioi (s : ℝ) :
    airyHankelCdf s =
      measureFredholmDet (volume.restrict (Ioi s))
        (fun ξ η ↦ Real.airyAi (ξ + η - s)) := by
  rw [airyHankelCdf_eq_measureFredholmDet, measureFredholmDet_def, measureFredholmDet_def]
  congr 1; funext k; congr 1
  rw [measureFredholmTerm_def, measureFredholmTerm_def]
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) :=
    MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.addRight s
  have hmp : MeasurePreserving e
      (Measure.pi (fun _ : Fin k ↦ volume.restrict (Ioi (0 : ℝ))))
      (Measure.pi (fun _ : Fin k ↦ volume.restrict (Ioi s))) := by
    refine ⟨e.measurable, (Measure.pi_eq fun t ht ↦ ?_).symm⟩
    rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi ht)]
    have hpre : e ⁻¹' Set.univ.pi t = Set.univ.pi (fun i ↦ (fun x : ℝ ↦ x + s) ⁻¹' (t i)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]; rfl
    rw [hpre, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (measurable_add_const s) (ht i),
      (measurePreserving_add_right_Ioi s).map_eq]
  rw [← hmp.integral_comp']
  congr 1; funext x; congr 1; ext i j
  have he : ∀ u : Fin k → ℝ, ∀ a : Fin k, e u a = u a + s := fun _ _ ↦ rfl
  simp only [Matrix.of_apply, he]; congr 1; ring

/-- Absolute summability of the Hankel Airy Fredholm series for every `s : ℝ`. -/
theorem summable_airyHankelTerm (s : ℝ) :
    Summable (fun k : ℕ ↦ (-1 : ℝ) ^ k / (k.factorial : ℝ) * airyHankelTerm k s) := by
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul zero_lt_one
  simp_rw [airyHankelTerm_eq_measureFredholmTerm]
  have hm : Measurable (Function.uncurry fun x y : ℝ ↦ Real.airyAi (x + y + s)) :=
    (Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const)).measurable
  have hK : ∀ x y : ℝ, |Real.airyAi (x + y + s)| ≤
      (C * Real.exp (-s) * Real.exp (-x)) * Real.exp (-y) := fun x y ↦ by
    refine (hbd (x + y + s)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hint : Integrable (fun x : ℝ ↦ (C * Real.exp (-s) * Real.exp (-x)) * Real.exp (-x))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hfun : (fun x : ℝ ↦ (C * Real.exp (-s) * Real.exp (-x)) * Real.exp (-x)) =
        fun x ↦ (C * Real.exp (-s)) * Real.exp ((-2 : ℝ) * x) := funext fun x ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun]
    exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  exact summable_measureFredholmTerm hm (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)
    hK hint

/-- Continuity of `airyHankelCdf` on `ℝ`. -/
theorem continuous_airyHankelCdf : Continuous airyHankelCdf := by
  rw [continuous_iff_seqContinuous]
  intro u s₀ hu
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually (Metric.ball_mem_nhds s₀ zero_lt_one))
  let B : ℝ := |s₀| + 1 + ∑ k ∈ Finset.range N, |u k|
  have hlow : ∀ n : ℕ, -B ≤ u n := fun n ↦ by
    by_cases hn : N ≤ n
    · have h1 : |u n - s₀| < 1 := by simpa [Real.dist_eq] using hN n hn
      have hsum : 0 ≤ ∑ k ∈ Finset.range N, |u k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have h2 := (abs_sub_le_iff.mp h1.le).2
      have h3 := neg_abs_le s₀
      dsimp only [B]; linarith
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle : |u n| ≤ ∑ k ∈ Finset.range N, |u k| :=
        Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _) hmem
      have h3 := neg_abs_le (u n)
      dsimp only [B]; linarith [abs_nonneg s₀]
  simp_rw [Function.comp_def, airyHankelCdf_eq_measureFredholmDet]
  refine tendsto_measureFredholmDet_of_dominated
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (K := fun n x y ↦ Real.airyAi (x + y + u n))
    (w₁ := fun x ↦ C * Real.exp B * Real.exp (-x)) (w₂ := fun y ↦ Real.exp (-y))
    (fun n ↦ ?_) (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le) (fun n x y ↦ ?_) ?_
    fun x y ↦ (Real.continuous_airyAi.tendsto (x + y + s₀)).comp (tendsto_const_nhds.add hu)
  · change Measurable fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + u n)
    exact (Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const)).measurable
  · refine (hbd (x + y + u n)).trans ?_
    have hexp : Real.exp (-(1 : ℝ) * (x + y + u n)) =
        Real.exp (-u n) * Real.exp (-x) * Real.exp (-y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hle : Real.exp (-u n) ≤ Real.exp B := Real.exp_le_exp.mpr (by linarith [hlow n])
    calc C * (Real.exp (-u n) * Real.exp (-x) * Real.exp (-y))
        ≤ C * (Real.exp B * Real.exp (-x) * Real.exp (-y)) := by gcongr
      _ = C * Real.exp B * Real.exp (-x) * Real.exp (-y) := by ring
  · have hfun : (fun x : ℝ ↦ C * Real.exp B * Real.exp (-x) * Real.exp (-x)) =
        fun x ↦ (C * Real.exp B) * Real.exp ((-2 : ℝ) * x) := funext fun x ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun]; exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _

/-- Right-tail limit `airyHankelCdf s → 1` as `s → +∞`. -/
theorem tendsto_airyHankelCdf_atTop : Tendsto airyHankelCdf atTop (𝓝 1) := by
  refine tendsto_of_seq_tendsto fun u hu ↦ ?_
  obtain ⟨C, hC, hbd⟩ := abs_airyAi_le_exp_mul zero_lt_one
  have h0 : measureFredholmDet (volume.restrict (Ioi (0 : ℝ))) (fun _ _ ↦ (0 : ℝ)) = 1 := by
    rw [measureFredholmDet_def, tsum_eq_single 0]
    · simp
    · intro k hk
      rw [measureFredholmTerm_def]
      rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
      have hdet : (Matrix.of fun _ _ : Fin (m + 1) ↦ (0 : ℝ)).det = 0 :=
        Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) fun _ ↦ rfl
      rw [hdet, integral_zero, mul_zero]
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_ge_atTop (0 : ℝ))
  let B : ℝ := ∑ k ∈ Finset.range N, |u k|
  have hlow : ∀ n : ℕ, -B ≤ u n := fun n ↦ by
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    by_cases hn : N ≤ n
    · linarith [hN n hn]
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hle : |u n| ≤ B :=
        Finset.single_le_sum (f := fun k ↦ |u k|) (fun _ _ ↦ abs_nonneg _) hmem
      linarith [neg_abs_le (u n)]
  rw [← h0]; simp_rw [Function.comp_def, airyHankelCdf_eq_measureFredholmDet]
  refine tendsto_measureFredholmDet_of_dominated
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (K := fun n x y ↦ Real.airyAi (x + y + u n))
    (w₁ := fun x ↦ C * Real.exp B * Real.exp (-x)) (w₂ := fun y ↦ Real.exp (-y))
    (fun n ↦ ?_) (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le) (fun n x y ↦ ?_) ?_
    fun x y ↦ ?_
  · change Measurable fun p : ℝ × ℝ ↦ Real.airyAi (p.1 + p.2 + u n)
    exact (Real.continuous_airyAi.comp
      ((continuous_fst.add continuous_snd).add continuous_const)).measurable
  · refine (hbd (x + y + u n)).trans ?_
    have hexp : Real.exp (-(1 : ℝ) * (x + y + u n)) =
        Real.exp (-u n) * Real.exp (-x) * Real.exp (-y) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp]
    have hle : Real.exp (-u n) ≤ Real.exp B := Real.exp_le_exp.mpr (by linarith [hlow n])
    calc C * (Real.exp (-u n) * Real.exp (-x) * Real.exp (-y))
        ≤ C * (Real.exp B * Real.exp (-x) * Real.exp (-y)) := by gcongr
      _ = C * Real.exp B * Real.exp (-x) * Real.exp (-y) := by ring
  · have hfun : (fun x : ℝ ↦ C * Real.exp B * Real.exp (-x) * Real.exp (-x)) =
        fun x ↦ (C * Real.exp B) * Real.exp ((-2 : ℝ) * x) := funext fun x ↦ by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hfun]; exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  · refine squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using hbd (x + y + u n)) ?_
    have hadd : Tendsto (fun n ↦ (x + y) + u n) atTop atTop :=
      tendsto_atTop_add_const_left atTop (x + y) hu
    have hlin : Tendsto (fun n ↦ -(1 : ℝ) * (x + y + u n)) atTop atBot :=
      hadd.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)
    simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul C

/-- Complexification of `airyHankelCdf` on `ℂ` via `measureFredholmDetC`. -/
def airyHankelCdfC (z : ℂ) : ℂ :=
  measureFredholmDetC (volume.restrict (Ioi (0 : ℝ)))
    (fun x y ↦ TauCeti.airyAi ((x : ℂ) + (y : ℂ) + z))

/-- Definitional expansion of `ProbabilityTheory.airyHankelCdfC`. -/
theorem airyHankelCdfC_def (z : ℂ) :
    airyHankelCdfC z = measureFredholmDetC (volume.restrict (Ioi (0 : ℝ)))
      (fun x y ↦ TauCeti.airyAi ((x : ℂ) + (y : ℂ) + z)) := (rfl)

/-- On real arguments, `airyHankelCdfC` agrees with `airyHankelCdf`. -/
theorem airyHankelCdfC_ofReal (s : ℝ) : airyHankelCdfC (s : ℂ) = (airyHankelCdf s : ℂ) := by
  rw [airyHankelCdfC_def, airyHankelCdf_eq_measureFredholmDet, ← measureFredholmDetC_ofReal]
  congr 1; funext x y
  rw [← Complex.ofReal_add, ← Complex.ofReal_add, TauCeti.airyAi_ofReal]

/-- The complexified Airy Hankel Fredholm determinant `airyHankelCdfC` is entire on `ℂ`. -/
theorem differentiable_airyHankelCdfC : Differentiable ℂ airyHankelCdfC := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨C', hC', hbd'⟩ := norm_deriv_airyAi_le_exp_complex zero_lt_one R
  let C : ℝ := max ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 1) *
    Real.exp ((1 : ℝ) ^ 3 / 3 + R ^ 2 / 4 + R)) (C' * Real.exp R)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hdiff : DifferentiableOn ℂ airyHankelCdfC (Metric.ball 0 R) := by
    refine differentiableOn_measureFredholmDetC
      (K := fun (z : ℂ) (x y : ℝ) ↦ TauCeti.airyAi ((x : ℂ) + (y : ℂ) + z))
      (K' := fun (z : ℂ) (x y : ℝ) ↦ deriv TauCeti.airyAi ((x : ℂ) + (y : ℂ) + z))
      (w₁ := fun x : ℝ ↦ C * Real.exp (-x)) (w₂ := fun y : ℝ ↦ Real.exp (-y))
      Metric.isOpen_ball (fun z _ ↦ ?_)
      (fun _ ↦ by positivity) (fun _ ↦ (Real.exp_pos _).le)
      (fun z hz x y ↦ ?_) (fun z hz x y ↦ ?_) (fun z _ x y ↦ ?_) ?_
    · change Measurable fun p : ℝ × ℝ ↦ TauCeti.airyAi ((p.1 : ℂ) + (p.2 : ℂ) + z)
      exact (TauCeti.differentiable_airyAi.continuous.comp
        (((Complex.continuous_ofReal.comp continuous_fst).add
          (Complex.continuous_ofReal.comp continuous_snd)).add continuous_const)).measurable
    · have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have him2 : z.im ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs z.im]
        exact sq_le_sq' (by linarith [abs_nonneg z.im, hR])
          ((Complex.abs_im_le_norm z).trans hzR.le)
      have hre : -z.re ≤ R := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hzR.le)
      have h1 := norm_airyAi_le_exp_complex zero_lt_one ((x : ℂ) + (y : ℂ) + z)
      simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.add_re,
        Complex.ofReal_re, one_mul] at h1
      refine h1.trans ?_
      have hexp : Real.exp ((1 : ℝ) ^ 3 / 3 + z.im ^ 2 / (4 * 1) - (x + y + z.re)) ≤
          Real.exp ((1 : ℝ) ^ 3 / 3 + R ^ 2 / 4 + R) * Real.exp (-x) * Real.exp (-y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hexp (by positivity :
        (0 : ℝ) ≤ (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 1))
      calc (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 1) *
              Real.exp ((1 : ℝ) ^ 3 / 3 + z.im ^ 2 / (4 * 1) - (x + y + z.re))
          ≤ ((2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / 1) *
              Real.exp ((1 : ℝ) ^ 3 / 3 + R ^ 2 / 4 + R)) * Real.exp (-x) * Real.exp (-y) := by
            linarith
        _ ≤ C * Real.exp (-x) * Real.exp (-y) := by gcongr; exact le_max_left _ _
    · have hzR : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have him : |((x : ℂ) + (y : ℂ) + z).im| ≤ R := by
        simp only [Complex.add_im, Complex.ofReal_im, zero_add]
        exact (Complex.abs_im_le_norm z).trans hzR.le
      have hre : -z.re ≤ R := (neg_le_abs z.re).trans ((Complex.abs_re_le_norm z).trans hzR.le)
      have h1 := hbd' ((x : ℂ) + (y : ℂ) + z) him
      simp only [Complex.add_re, Complex.ofReal_re] at h1
      refine h1.trans ?_
      have hexp : Real.exp (-(1 : ℝ) * (x + y + z.re)) ≤
          Real.exp R * Real.exp (-x) * Real.exp (-y) := by
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      calc C' * Real.exp (-(1 : ℝ) * (x + y + z.re))
          ≤ (C' * Real.exp R) * Real.exp (-x) * Real.exp (-y) := by
            have := mul_le_mul_of_nonneg_left hexp hC'.le; linarith
        _ ≤ C * Real.exp (-x) * Real.exp (-y) := by gcongr; exact le_max_right _ _
    · have hd := (TauCeti.differentiable_airyAi ((x : ℂ) + (y : ℂ) + z)).hasDerivAt.comp z
        ((hasDerivAt_id z).const_add ((x : ℂ) + (y : ℂ)))
      simpa [Function.comp_def] using hd
    · have hfun : (fun x : ℝ ↦ C * Real.exp (-x) * Real.exp (-x)) =
          fun x ↦ C * Real.exp ((-2 : ℝ) * x) := funext fun x ↦ by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [hfun]; exact (integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0).const_mul _
  exact hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds
    (by simp [Metric.mem_ball, dist_zero_right, R]))

end ProbabilityTheory
