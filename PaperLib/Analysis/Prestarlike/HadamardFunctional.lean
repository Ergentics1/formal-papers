module

public import PaperLib.Analysis.Prestarlike.Basic

import PaperLib.Analysis.Prestarlike.HalfStarlikeConvolution
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hadamard Difference-Quotient Functional on the Unit Disc

Develops the Fourier–Cauchy integral representation, norm estimate, locally uniform continuity,
parametric differentiation under the integral sign, compact continuity, and single-pole
nonvanishing for the Hadamard difference-quotient functional
`h ↦ dslope (hadamardProd φ (fun w ↦ w * h w)) 0 z` on `Metric.ball (0 : ℂ) 1`.

## Main declarations

- `Complex.hadamardEval`: the Hadamard difference-quotient functional
  `dslope (hadamardProd φ (fun w ↦ w * h w)) 0 z`.
- `Complex.hadamardEval_congr`, `Complex.hadamardEval_add`, `Complex.hadamardEval_const_mul`:
  congruence and linearity of `Complex.hadamardEval`.
- `Complex.tendstoLocallyUniformlyOn_hadamardEval`: locally uniform continuity in `h`.
- `Complex.hasDerivAt_hadamardEval_param`: differentiation under the integral sign in a complex
  parameter.
- `Complex.continuousOn_hadamardEval_compact`: joint continuity on compact parameter sets.
- `Complex.hadamardEval_integral_circle`: Fubini interchange between `Circle` Bochner integrals
  and `Complex.hadamardEval`.
- `Complex.hadamardEval_one_sub_cpow_neg`: evaluation on binomial pole kernels `(1 - x w) ^ (-a)`.
- `Complex.IsPrestarlikeOfOrder.hadamardEval_single_pole_ne_zero`: single-pole nonvanishing for
  `φ ∈ Complex.IsPrestarlikeOfOrder (1 - c / 2)` (`c > 0`).
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace Complex

/-! ### 1. Definition, Taylor series, and Fourier–Cauchy integral representation -/

section HadamardEval

/-- The Hadamard difference-quotient functional
`h ↦ dslope (hadamardProd φ (fun w ↦ w * h w)) 0 z` on `Metric.ball (0 : ℂ) 1`. -/
def hadamardEval (φ : ℂ → ℂ) (z : ℂ) (h : ℂ → ℂ) : ℂ :=
  dslope (hadamardProd φ (fun w ↦ w * h w)) 0 z

theorem hadamardEval_def (φ : ℂ → ℂ) (z : ℂ) (h : ℂ → ℂ) :
    hadamardEval φ z h = dslope (hadamardProd φ (fun w ↦ w * h w)) 0 z := rfl

@[simp, grind =] theorem hadamardEval_apply (φ : ℂ → ℂ) (z : ℂ) (h : ℂ → ℂ) :
    hadamardEval φ z h = dslope (hadamardProd φ (fun w ↦ w * h w)) 0 z := rfl

private def circlePt (r θ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * I)

private lemma norm_circlePt {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖circlePt r θ‖ = r := by
  simp [circlePt, norm_real, Real.norm_of_nonneg hr, norm_exp_ofReal_mul_I]

private lemma circlePt_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circlePt r θ ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_circlePt hr.le]; exact hr)

private lemma continuous_circlePt (r : ℝ) : Continuous (circlePt r) := by
  unfold circlePt; fun_prop

private lemma norm_mul_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg a) hb).trans_lt ha

private lemma one_sub_mul_mem_slitPlane {x w : ℂ} (hxw : ‖x * w‖ < 1) :
    1 - x * w ∈ slitPlane :=
  one_sub_mem_slitPlane_iff.mpr (ball_zero_one_subset_slitPlaneOne (mem_ball_zero_iff.mpr hxw))

/-- Holomorphicity of `w ↦ (1 - x * w) ^ (-a)` on `Metric.ball (0 : ℂ) 1` for `‖x‖ ≤ 1`. -/
theorem differentiableOn_one_sub_mul_cpow (a : ℝ) {x : ℂ} (hx : ‖x‖ ≤ 1) :
    DifferentiableOn ℂ (fun w ↦ (1 - x * w) ^ (-(a : ℂ))) (Metric.ball 0 1) := fun w hw ↦
  (((hasDerivAt_id' w).const_mul x).const_sub 1 |>.cpow_const
    (one_sub_mul_mem_slitPlane (by
      rw [mul_comm]; exact norm_mul_lt_one (mem_ball_zero_iff.mp hw) hx))).differentiableAt
    |>.differentiableWithinAt

private lemma continuousOn_dslope_circle {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1))
    {z : ℂ} {r : ℝ} (hzr : ‖z‖ < r) :
    Continuous (fun θ : ℝ ↦ dslope φ 0 (z * (circlePt r θ)⁻¹)) := by
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hd := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hφ
  exact hd.continuousOn.comp_continuous
    (continuous_const.mul ((continuous_circlePt r).inv₀ (circlePt_ne_zero hr_pos))) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_mul, norm_inv, norm_circlePt hr_pos.le, ← div_eq_mul_inv,
        div_lt_one hr_pos]; exact hzr

private lemma hasSum_dslope_taylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ n) (dslope f 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    simpa [dslope_same, taylorCoeffZero_one] using
      hasSum_sum_of_ne_finset_zero (s := Finset.range 1)
        (f := fun n : ℕ ↦ taylorCoeffZero f (n + 1) * (0 : ℂ) ^ n) fun n hn ↦ by
          simp [zero_pow (show n ≠ 0 from fun h ↦ by subst h; simp at hn)]
  · have h := (hasSum_nat_add_iff' 1).mpr (hasSum_taylorCoeffZero_mul_pow hf hz)
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf0, zero_mul, sub_zero] at h
    rw [dslope_of_ne _ hz0, slope_def_field, hf0, sub_zero, sub_zero]
    exact (h.div_const z).congr_fun fun n ↦ by
      rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz0]

private lemma taylorCoeffZero_mul_id {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    (n : ℕ) : taylorCoeffZero (fun w ↦ w * h w) (n + 1) = taylorCoeffZero h n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => taylorCoeffZero h m
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by
      simpa [a, Finset.sum_range_one, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        (hasSum_taylorCoeffZero_mul_pow hh hz).mul_left z)) (n + 1)

/-- Congruence of `Complex.hadamardEval` for functions agreeing on `Metric.ball (0 : ℂ) 1`. -/
theorem hadamardEval_congr {φ : ℂ → ℂ} {z : ℂ} {h₁ h₂ : ℂ → ℂ}
    (heq : Set.EqOn h₁ h₂ (Metric.ball 0 1)) : hadamardEval φ z h₁ = hadamardEval φ z h₂ := by
  have hev : (fun w ↦ w * h₁ w) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ w * h₂ w :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun w hw ↦ congrArg (w * ·) (heq hw)
  have hprod : hadamardProd φ (fun w ↦ w * h₁ w) = hadamardProd φ (fun w ↦ w * h₂ w) := by
    ext w; simp only [hadamardProd_apply]; congr 1 with n
    rw [taylorCoeffZero_def (fun w ↦ w * h₁ w), taylorCoeffZero_def (fun w ↦ w * h₂ w),
      hev.iteratedDeriv_eq]
  rw [hadamardEval_def, hadamardEval_def, hprod]

/-- Convergent Taylor series of `Complex.hadamardEval φ z h` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_hadamardEval {φ h : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero φ (n + 1) * taylorCoeffZero h n * z ^ n)
      (hadamardEval φ z h) := by
  have hwh : DifferentiableOn ℂ (fun w ↦ w * h w) (Metric.ball 0 1) := differentiableOn_id.mul hh
  have h0 : hadamardProd φ (fun w ↦ w * h w) 0 = 0 := by
    simpa [taylorCoeffZero_zero] using taylorCoeffZero_hadamardProd hφ hwh 0
  exact (hasSum_dslope_taylor (differentiableOn_hadamardProd hφ hwh) h0 hz).congr_fun fun n ↦ by
    rw [taylorCoeffZero_hadamardProd hφ hwh (n + 1), taylorCoeffZero_mul_id hh n]

/-- Additivity of `Complex.hadamardEval` in its second function argument. -/
theorem hadamardEval_add {φ h₁ h₂ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hh₁ : DifferentiableOn ℂ h₁ (Metric.ball 0 1))
    (hh₂ : DifferentiableOn ℂ h₂ (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ h₁ w + h₂ w) = hadamardEval φ z h₁ + hadamardEval φ z h₂ := by
  have hc (n : ℕ) : taylorCoeffZero (fun w ↦ h₁ w + h₂ w) n =
      taylorCoeffZero h₁ n + taylorCoeffZero h₂ n :=
    taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ taylorCoeffZero h₁ m + taylorCoeffZero h₂ m)
      (fun w hw ↦ ((hasSum_taylorCoeffZero_mul_pow hh₁ hw).add
        (hasSum_taylorCoeffZero_mul_pow hh₂ hw)).congr_fun fun m ↦ by ring) n
  exact (hasSum_hadamardEval hφ (fun w hw ↦ (hh₁ w hw).add (hh₂ w hw)) hz).unique
    (((hasSum_hadamardEval hφ hh₁ hz).add (hasSum_hadamardEval hφ hh₂ hz)).congr_fun fun n ↦ by
      change taylorCoeffZero φ (n + 1) * taylorCoeffZero (fun w ↦ h₁ w + h₂ w) n * z ^ n = _
      rw [hc n]; ring)

/-- Homogeneity of `Complex.hadamardEval` under left scalar multiplication. -/
theorem hadamardEval_const_mul {φ h : ℂ → ℂ} (c : ℂ)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ c * h w) = c * hadamardEval φ z h := by
  have hc (n : ℕ) : taylorCoeffZero (fun w ↦ c * h w) n = c * taylorCoeffZero h n :=
    taylorCoeffZero_eq_of_hasSum_on_ball (a := fun m ↦ c * taylorCoeffZero h m)
      (fun w hw ↦ ((hasSum_taylorCoeffZero_mul_pow hh hw).mul_left c).congr_fun fun m ↦ by ring) n
  exact (hasSum_hadamardEval hφ (hh.const_mul c) hz).unique
    (((hasSum_hadamardEval hφ hh hz).mul_left c).congr_fun fun n ↦ by rw [hc n]; ring)

private lemma setIntegral_exp_int_mul_I (k : ℤ) :
    ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * I) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  split_ifs with hk
  · subst hk; simp
  · have hkI : (k : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) I_ne_zero
    have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * I) / ((k : ℂ) * I))
          (Complex.exp ((k : ℂ) * (θ : ℂ) * I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * I) ((k : ℂ) * I) θ := by
        simpa using (((hasDerivAt_id' θ).ofReal_comp.const_mul (k : ℂ)).mul_const I)
      exact (h1.cexp.div_const ((k : ℂ) * I)).congr_deriv (by rw [mul_div_cancel_right₀ _ hkI])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun θ : ℝ ↦ Complex.exp ((k : ℂ) * (θ : ℂ) * I)).intervalIntegrable
        _ _)]
    have hexp : Complex.exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
      rw [show (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by
        push_cast; ring, exp_int_mul, exp_two_pi_mul_I, one_zpow]
    have h0 : Complex.exp ((k : ℂ) * ((0 : ℝ) : ℂ) * I) = 1 := by simp
    rw [hexp, h0, sub_self]

private lemma summable_norm_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  let r' : ℝ≥0 := ⟨r, hr0⟩
  have hlt : (r' : ℝ≥0∞) < 1 := by exact_mod_cast hr1
  have hs := (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)).summable_norm_mul_pow
    (hlt.trans_le (hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le)
  exact hs.congr fun n ↦ by rw [FormalMultilinearSeries.ofScalars_norm]; rfl

private lemma hadamardEval_eq_integral {φ h : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} {r : ℝ}
    (hzr : ‖z‖ < r) (hr1 : r < 1) :
    hadamardEval φ z h = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        dslope φ 0 (z * (circlePt r θ)⁻¹) * h (circlePt r θ) := by
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hw_ball (θ : ℝ) : circlePt r θ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_circlePt hr_pos.le]; exact hr1
  have hzw_norm (θ : ℝ) : ‖z * (circlePt r θ)⁻¹‖ = ‖z‖ / r := by
    rw [norm_mul, norm_inv, norm_circlePt hr_pos.le, div_eq_mul_inv]
  have hzw_ball (θ : ℝ) : z * (circlePt r θ)⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hzw_norm, div_lt_one hr_pos]; exact hzr
  have hd_diff := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hφ
  have hd_coeff (n : ℕ) : taylorCoeffZero (dslope φ 0) n = taylorCoeffZero φ (n + 1) :=
    taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hu ↦ hasSum_dslope_taylor hφ hφ0 hu) n
  have hsum_φ : Summable (fun n : ℕ ↦ ‖taylorCoeffZero φ (n + 1)‖ * (‖z‖ / r) ^ n) := by
    simpa [hd_coeff] using summable_norm_taylorCoeffZero hd_diff
      (div_nonneg (norm_nonneg z) hr_pos.le) ((div_lt_one hr_pos).mpr hzr)
  have hsum_h := summable_norm_taylorCoeffZero hh hr_pos.le hr1
  have hterm_int (n : ℕ) :
      ((2 * Real.pi : ℝ) : ℂ) * (taylorCoeffZero φ (n + 1) * taylorCoeffZero h n * z ^ n) =
        ∫ θ, taylorCoeffZero φ (n + 1) * (z * (circlePt r θ)⁻¹) ^ n * h (circlePt r θ) ∂μ := by
    let c_n : ℝ := ‖taylorCoeffZero φ (n + 1)‖ * (‖z‖ / r) ^ n
    have hint_m (m : ℕ) : Integrable (fun θ : ℝ ↦ taylorCoeffZero φ (n + 1) *
        (z * (circlePt r θ)⁻¹) ^ n * (taylorCoeffZero h m * (circlePt r θ) ^ m)) μ :=
      ((continuous_const.mul ((continuous_const.mul ((continuous_circlePt r).inv₀
        (circlePt_ne_zero hr_pos))).pow n)).mul
          (continuous_const.mul ((continuous_circlePt r).pow m))).integrableOn_Ioc
    have hbound_m : Summable (fun m : ℕ ↦ ∫ θ, ‖taylorCoeffZero φ (n + 1) *
        (z * (circlePt r θ)⁻¹) ^ n * (taylorCoeffZero h m * (circlePt r θ) ^ m)‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (hsum_h.mul_left (μ.real Set.univ * c_n))
      refine (integral_mono (hint_m m).norm
        (integrable_const (c_n * (‖taylorCoeffZero h m‖ * r ^ m))) fun θ ↦ ?_).trans_eq (by
          simp only [integral_const, smul_eq_mul, c_n]; ring)
      simp only [norm_mul, norm_pow, hzw_norm, norm_circlePt hr_pos.le, c_n]; exact le_rfl
    have hswap := hasSum_integral_of_summable_integral_norm hint_m hbound_m
    rw [integral_congr_ae (ae_of_all _ fun θ ↦
      ((hasSum_taylorCoeffZero_mul_pow hh (hw_ball θ)).mul_left _).tsum_eq)] at hswap
    have hsingle (m : ℕ) :
        (∫ θ, taylorCoeffZero φ (n + 1) * (z * (circlePt r θ)⁻¹) ^ n *
            (taylorCoeffZero h m * (circlePt r θ) ^ m) ∂μ) =
          if m = n then ((2 * Real.pi : ℝ) : ℂ) *
            (taylorCoeffZero φ (n + 1) * taylorCoeffZero h n * z ^ n) else 0 := by
      let k : ℤ := (m : ℤ) - (n : ℤ)
      have hrew : (fun θ : ℝ ↦ taylorCoeffZero φ (n + 1) * (z * (circlePt r θ)⁻¹) ^ n *
            (taylorCoeffZero h m * (circlePt r θ) ^ m)) =
          fun θ : ℝ ↦ (taylorCoeffZero φ (n + 1) * taylorCoeffZero h m * z ^ n * (r : ℂ) ^ k) *
              Complex.exp ((k : ℂ) * (θ : ℂ) * I) := funext fun θ ↦ by
        simp only [circlePt, mul_inv, mul_pow, inv_pow]
        have hexp : (Complex.exp ((θ : ℂ) * I) ^ n)⁻¹ * Complex.exp ((θ : ℂ) * I) ^ m =
            Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
          congr 1; dsimp only [k]; push_cast; ring
        have hrpow : ((r : ℂ) ^ n)⁻¹ * (r : ℂ) ^ m = (r : ℂ) ^ k := by
          rw [zpow_sub₀ hr_ne, zpow_natCast, zpow_natCast, div_eq_inv_mul]
        calc taylorCoeffZero φ (n + 1) * (z ^ n * (((r : ℂ) ^ n)⁻¹ *
                (Complex.exp ((θ : ℂ) * I) ^ n)⁻¹)) *
              (taylorCoeffZero h m * ((r : ℂ) ^ m * Complex.exp ((θ : ℂ) * I) ^ m))
            = taylorCoeffZero φ (n + 1) * taylorCoeffZero h m * z ^ n *
                (((r : ℂ) ^ n)⁻¹ * (r : ℂ) ^ m) *
                ((Complex.exp ((θ : ℂ) * I) ^ n)⁻¹ * Complex.exp ((θ : ℂ) * I) ^ m) := by ring
          _ = _ := by rw [hrpow, hexp]
      rw [hrew, integral_const_mul,
        show (∫ θ, Complex.exp ((k : ℂ) * (θ : ℂ) * I) ∂μ) =
          ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Complex.exp ((k : ℂ) * (θ : ℂ) * I) from rfl,
        setIntegral_exp_int_mul_I k]
      by_cases hmn : m = n
      · subst hmn; simp [k, mul_comm]
      · have hk0 : k ≠ 0 := by dsimp [k]; omega
        simp [hmn, hk0]
    exact ((hasSum_ite_eq n (((2 * Real.pi : ℝ) : ℂ) *
      (taylorCoeffZero φ (n + 1) * taylorCoeffZero h n * z ^ n))).congr_fun hsingle).unique hswap
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : ℂ) r).image_of_continuousOn
    (hh.continuousOn.mono fun w hw ↦
      mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hw).trans_lt hr1)).norm).bddAbove
  have hM_le (θ : ℝ) : ‖h (circlePt r θ)‖ ≤ max M 0 :=
    (hM ⟨circlePt r θ, mem_sphere_zero_iff_norm.mpr (norm_circlePt hr_pos.le θ), rfl⟩).trans
      (le_max_left M 0)
  have hint_n (n : ℕ) : Integrable (fun θ : ℝ ↦
      taylorCoeffZero φ (n + 1) * (z * (circlePt r θ)⁻¹) ^ n * h (circlePt r θ)) μ :=
    ((continuous_const.mul ((continuous_const.mul ((continuous_circlePt r).inv₀
      (circlePt_ne_zero hr_pos))).pow n)).mul
        (hh.continuousOn.comp_continuous (continuous_circlePt r) hw_ball)).integrableOn_Ioc
  have hbound_n : Summable (fun n : ℕ ↦
      ∫ θ, ‖taylorCoeffZero φ (n + 1) * (z * (circlePt r θ)⁻¹) ^ n * h (circlePt r θ)‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hsum_φ.mul_left (μ.real Set.univ * max M 0))
    refine (integral_mono (hint_n n).norm
      (integrable_const (‖taylorCoeffZero φ (n + 1)‖ * (‖z‖ / r) ^ n * max M 0))
        fun θ ↦ ?_).trans_eq (by simp only [integral_const, smul_eq_mul]; ring)
    simp only [norm_mul, norm_pow, hzw_norm]
    exact mul_le_mul_of_nonneg_left (hM_le θ) (by positivity)
  have hswap_n := hasSum_integral_of_summable_integral_norm hint_n hbound_n
  rw [integral_congr_ae (ae_of_all _ fun θ ↦
    ((hasSum_dslope_taylor hφ hφ0 (hzw_ball θ)).mul_right
      (h (circlePt r θ))).tsum_eq)] at hswap_n
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  exact (hasSum_hadamardEval hφ hh (mem_ball_zero_iff.mpr (hzr.trans hr1))).unique
    (((hswap_n.congr_fun hterm_int).mul_left ((2 * Real.pi : ℝ) : ℂ)⁻¹).congr_fun fun n ↦ by
      rw [← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul])

private lemma norm_hadamardEval_le {φ h : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) {z : ℂ} {r Mφ Mh : ℝ}
    (hzr : ‖z‖ < r) (hr1 : r < 1) (hMφ0 : 0 ≤ Mφ)
    (hMφ : ∀ u ∈ Metric.closedBall (0 : ℂ) (‖z‖ / r), ‖dslope φ 0 u‖ ≤ Mφ)
    (hMh : ∀ w ∈ Metric.sphere (0 : ℂ) r, ‖h w‖ ≤ Mh) :
    ‖hadamardEval φ z h‖ ≤ Mφ * Mh := by
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hint : Integrable (fun θ : ℝ ↦ dslope φ 0 (z * (circlePt r θ)⁻¹) * h (circlePt r θ))
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) :=
    ((continuousOn_dslope_circle hφ hzr).mul
      (hh.continuousOn.comp_continuous (continuous_circlePt r) fun θ ↦ by
        rw [mem_ball_zero_iff, norm_circlePt hr_pos.le]; exact hr1)).integrableOn_Ioc
  rw [hadamardEval_eq_integral hφ hφ0 hh hzr hr1, norm_mul, norm_inv, norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  have hvol : (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))).real Set.univ = 2 * Real.pi := by
    rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity)]
  have hle : ‖∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      dslope φ 0 (z * (circlePt r θ)⁻¹) * h (circlePt r θ)‖ ≤ (2 * Real.pi) * (Mφ * Mh) :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hint.norm (integrable_const (Mφ * Mh)) fun θ ↦ by
        rw [norm_mul]
        exact mul_le_mul
          (hMφ _ (by rw [mem_closedBall_zero_iff, norm_mul, norm_inv, norm_circlePt hr_pos.le,
            div_eq_mul_inv]))
          (hMh _ (mem_sphere_zero_iff_norm.mpr (norm_circlePt hr_pos.le θ)))
          (norm_nonneg _) hMφ0).trans_eq (by rw [integral_const, smul_eq_mul, hvol]))
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), _‖
      ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * (Mφ * Mh)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = Mφ * Mh := by field_simp [Real.pi_ne_zero]

/-- Locally uniform continuity of `Complex.hadamardEval φ` in its function argument on
`Metric.ball (0 : ℂ) 1`. -/
theorem tendstoLocallyUniformlyOn_hadamardEval {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    {ι : Type*} {l : Filter ι} {h : ι → ℂ → ℂ} {h₀ : ℂ → ℂ}
    (hh : ∀ᶠ i in l, DifferentiableOn ℂ (h i) (Metric.ball 0 1))
    (hh₀ : DifferentiableOn ℂ h₀ (Metric.ball 0 1))
    (hconv : TendstoLocallyUniformlyOn h h₀ l (Metric.ball 0 1)) :
    TendstoLocallyUniformlyOn (fun i z ↦ hadamardEval φ z (h i))
      (fun z ↦ hadamardEval φ z h₀) l (Metric.ball 0 1) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK hK_comp
  obtain ⟨s, hs_pos, hs_lt, hKs⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ K ⊆ Metric.closedBall 0 s := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 2, by norm_num, by norm_num, empty_subset _⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hne continuous_norm.continuousOn
      have hlt : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hK hz₀)
      refine ⟨(‖z₀‖ + 1) / 2, by linarith [norm_nonneg z₀], by linarith, fun z hz ↦ ?_⟩
      have hle : ‖z‖ ≤ ‖z₀‖ := hmax hz; rw [mem_closedBall_zero_iff]; linarith
  let r : ℝ := (s + 1) / 2
  have hsr : s < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hr_pos : 0 < r := hs_pos.trans hsr
  have hd_diff := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hφ
  obtain ⟨Mφ, hMφ⟩ := ((isCompact_closedBall (0 : ℂ) (s / r)).image_of_continuousOn
    (hd_diff.continuousOn.mono
      (Metric.closedBall_subset_ball ((div_lt_one hr_pos).mpr hsr))).norm).bddAbove
  let Mφ' : ℝ := max Mφ 1
  have hMφ'_pos : 0 < Mφ' := lt_of_lt_of_le one_pos (le_max_right Mφ 1)
  have hconv_sph : TendstoUniformlyOn h h₀ l (Metric.sphere (0 : ℂ) r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere 0 r)).mp
      (hconv.mono fun w hw ↦ mem_ball_zero_iff.mpr ((mem_sphere_zero_iff_norm.mp hw).trans_lt hr1))
  rw [Metric.tendstoUniformlyOn_iff] at hconv_sph ⊢
  intro ε hε
  filter_upwards [hh, hconv_sph (ε / (2 * Mφ')) (by positivity)] with i hhi hsph z hz
  have hzs : ‖z‖ ≤ s := mem_closedBall_zero_iff.mp (hKs hz)
  have hzr : ‖z‖ < r := hzs.trans_lt hsr
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hzr.trans hr1)
  have hsub : hadamardEval φ z h₀ - hadamardEval φ z (h i) =
      hadamardEval φ z (fun w ↦ h₀ w - h i w) := by
    have h1 := hadamardEval_add hφ hh₀ (hhi.neg) hz_ball
    have h2 : hadamardEval φ z (fun w ↦ -h i w) = -hadamardEval φ z (h i) := by
      simpa using hadamardEval_const_mul (-1 : ℂ) hφ hhi hz_ball
    rw [sub_eq_add_neg, ← h2]
    exact ((hadamardEval_congr fun _ _ ↦ by simp [sub_eq_add_neg]).symm.trans h1).symm
  rw [dist_eq_norm, hsub]
  have hbd := norm_hadamardEval_le hφ hφ0 (hh₀.sub hhi) hzr hr1 hMφ'_pos.le
    (fun u hu ↦ (hMφ ⟨u, Metric.closedBall_subset_closedBall
      (div_le_div_of_nonneg_right hzs hr_pos.le) hu, rfl⟩).trans (le_max_left Mφ 1))
    (fun w hw ↦ by simpa [dist_eq_norm] using (hsph w hw).le)
  have hlt : Mφ' * (ε / (2 * Mφ')) < ε := by
    rw [show Mφ' * (ε / (2 * Mφ')) = ε / 2 by field_simp [hMφ'_pos.ne']]; linarith
  exact hbd.trans_lt hlt

/-- Differentiation under the integral sign for a holomorphically parameterized family in
`Complex.hadamardEval`. -/
theorem hasDerivAt_hadamardEval_param {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    {z x₀ : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {δ : ℝ} (hδ : 0 < δ)
    {H H' : ℂ → ℂ → ℂ}
    (hH_diff : ∀ x ∈ Metric.ball x₀ δ, DifferentiableOn ℂ (H x) (Metric.ball 0 1))
    (hH'_diff : DifferentiableOn ℂ (H' x₀) (Metric.ball 0 1))
    (hH'_cont : ContinuousOn (fun p : ℂ × ℂ ↦ H' p.1 p.2)
      (Metric.closedBall x₀ δ ×ˢ Metric.sphere (0 : ℂ) ((‖z‖ + 1) / 2)))
    (hderiv : ∀ x ∈ Metric.ball x₀ δ, ∀ w ∈ Metric.sphere (0 : ℂ) ((‖z‖ + 1) / 2),
      HasDerivAt (fun u ↦ H u w) (H' x w) x) :
    HasDerivAt (fun x ↦ hadamardEval φ z (H x)) (hadamardEval φ z (H' x₀)) x₀ := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  have hw_sph (θ : ℝ) : circlePt r θ ∈ Metric.sphere (0 : ℂ) r :=
    mem_sphere_zero_iff_norm.mpr (norm_circlePt hr_pos.le θ)
  let K : ℝ → ℂ := fun θ ↦ dslope φ 0 (z * (circlePt r θ)⁻¹)
  have hK_cont : Continuous K := continuousOn_dslope_circle hφ hzr
  let F : ℂ → ℝ → ℂ := fun x θ ↦ K θ * H x (circlePt r θ)
  let F' : ℂ → ℝ → ℂ := fun x θ ↦ K θ * H' x (circlePt r θ)
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2)
      (Metric.closedBall x₀ δ ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (hK_cont.comp continuous_snd).continuousOn.mul <|
      hH'_cont.comp
        (continuous_fst.prodMk ((continuous_circlePt r).comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, hw_sph p.2⟩
  obtain ⟨M, hM⟩ := (((isCompact_closedBall x₀ δ).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).image_of_continuousOn hF'_cont.norm).bddAbove
  have hcont_F (x : ℂ) (hx : x ∈ Metric.ball x₀ δ) : Continuous (F x) :=
    hK_cont.mul ((hH_diff x hx).continuousOn.comp_continuous (continuous_circlePt r) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circlePt hr_pos.le]; exact hr1)
  have hcont_F' : Continuous (F' x₀) :=
    hK_cont.mul (hH'_diff.continuousOn.comp_continuous (continuous_circlePt r) fun θ ↦ by
      rw [mem_ball_zero_iff, norm_circlePt hr_pos.le]; exact hr1)
  have hbound : ∀ᵐ θ ∂μ, ∀ x ∈ Metric.ball x₀ δ, ‖F' x θ‖ ≤ M := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact ae_of_all _ fun θ hθ x hx ↦
      hM ⟨(x, θ), ⟨Metric.ball_subset_closedBall hx, Set.Ioc_subset_Icc_self hθ⟩, rfl⟩
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F')
    (bound := fun _ : ℝ ↦ M) (μ := μ) (Metric.ball_mem_nhds x₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦
      (hcont_F x hx).aestronglyMeasurable)
    (hcont_F x₀ (Metric.mem_ball_self hδ)).integrableOn_Ioc hcont_F'.aestronglyMeasurable
    hbound (integrable_const M)
    (ae_of_all _ fun θ x hx ↦ (hderiv x hx (circlePt r θ) (hw_sph θ)).const_mul (K θ))).2.const_mul
    ((2 * Real.pi : ℝ) : ℂ)⁻¹
  refine (hint_deriv.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦
      hadamardEval_eq_integral hφ hφ0 (hH_diff x hx) hzr hr1)).congr_deriv ?_
  exact (hadamardEval_eq_integral hφ hφ0 hH'_diff hzr hr1).symm

/-- Continuity of `a ↦ Complex.hadamardEval φ z (H a)` on a compact parameter set `S`. -/
theorem continuousOn_hadamardEval_compact {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {S : Set α} (hS : IsCompact S) {H : α → ℂ → ℂ}
    (hH_diff : ∀ a ∈ S, DifferentiableOn ℂ (H a) (Metric.ball 0 1))
    (hH_cont : ContinuousOn (fun p : α × ℂ ↦ H p.1 p.2)
      (S ×ˢ Metric.sphere (0 : ℂ) ((‖z‖ + 1) / 2))) :
    ContinuousOn (fun a ↦ hadamardEval φ z (H a)) S := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  let K : ℝ → ℂ := fun θ ↦ dslope φ 0 (z * (circlePt r θ)⁻¹)
  have hK_cont : Continuous K := continuousOn_dslope_circle hφ hzr
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hF_cont : ContinuousOn (fun p : α × ℝ ↦ K p.2 * H p.1 (circlePt r p.2))
      (S ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    (hK_cont.comp continuous_snd).continuousOn.mul <|
      hH_cont.comp
        (continuous_fst.prodMk ((continuous_circlePt r).comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, mem_sphere_zero_iff_norm.mpr (norm_circlePt hr_pos.le p.2)⟩
  obtain ⟨M, hM⟩ := ((hS.prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).image_of_continuousOn hF_cont.norm).bddAbove
  refine (continuousOn_const.mul (continuousOn_of_dominated (μ := μ)
    (F := fun a θ ↦ K θ * H a (circlePt r θ)) (bound := fun _ ↦ M)
    (fun a ha ↦ (hK_cont.mul ((hH_diff a ha).continuousOn.comp_continuous (continuous_circlePt r)
      fun θ ↦ by rw [mem_ball_zero_iff, norm_circlePt hr_pos.le]; exact hr1)).aestronglyMeasurable)
    (fun a ha ↦ by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun θ hθ ↦ hM ⟨(a, θ), ⟨ha, Set.Ioc_subset_Icc_self hθ⟩, rfl⟩)
    (integrable_const M)
    (by
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact ae_of_all _ fun θ hθ ↦ hF_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun a ha ↦ ⟨ha, Set.Ioc_subset_Icc_self hθ⟩))).congr
    fun a ha ↦ hadamardEval_eq_integral hφ hφ0 (hH_diff a ha) hzr hr1

/-- Fubini interchange between a `Circle` Bochner integral and `Complex.hadamardEval`. -/
theorem hadamardEval_integral_circle {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (hφ0 : φ 0 = 0)
    (ν : Measure Circle) [IsFiniteMeasure ν] {H : Circle → ℂ → ℂ}
    (hH_diff : ∀ ζ : Circle, DifferentiableOn ℂ (H ζ) (Metric.ball 0 1))
    (hInt_diff : DifferentiableOn ℂ (fun w ↦ ∫ ζ : Circle, H ζ w ∂ν) (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hH_cont : Continuous (fun p : Circle × Metric.sphere (0 : ℂ) ((‖z‖ + 1) / 2) ↦ H p.1 p.2)) :
    hadamardEval φ z (fun w ↦ ∫ ζ : Circle, H ζ w ∂ν) =
      ∫ ζ : Circle, hadamardEval φ z (H ζ) ∂ν := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hzr : ‖z‖ < r := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp hz]
  have hr_pos : 0 < r := (norm_nonneg z).trans_lt hzr
  let K : ℝ → ℂ := fun θ ↦ dslope φ 0 (z * (circlePt r θ)⁻¹)
  have hK_cont : Continuous K := continuousOn_dslope_circle hφ hzr
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let cMap : ℝ → Metric.sphere (0 : ℂ) r :=
    fun θ ↦ ⟨circlePt r θ, mem_sphere_zero_iff_norm.mpr (norm_circlePt hr_pos.le θ)⟩
  have hcMap_cont : Continuous cMap := Continuous.subtype_mk (continuous_circlePt r) _
  let F : ℝ × Circle → ℂ := fun p ↦ K p.1 * H p.2 (circlePt r p.1)
  have hF_cont : Continuous F :=
    (hK_cont.comp continuous_fst).mul
      (hH_cont.comp (continuous_snd.prodMk (hcMap_cont.comp continuous_fst)))
  obtain ⟨M, hM⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    isCompact_univ).image hF_cont.norm).bddAbove
  have hint_prod : Integrable F (μ.prod ν) := by
    refine Integrable.mono' (integrable_const M) hF_cont.aestronglyMeasurable ?_
    have hμ_ae : ∀ᵐ θ ∂μ, θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      rw [ae_restrict_iff' measurableSet_Ioc]; exact ae_of_all _ fun _ h ↦ Set.Ioc_subset_Icc_self h
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_le hF_cont.norm.measurable measurable_const)).mpr
      (hμ_ae.mono fun θ hθ ↦ ae_of_all _ fun ζ ↦ hM ⟨(θ, ζ), ⟨hθ, trivial⟩, rfl⟩)
  rw [hadamardEval_eq_integral hφ hφ0 hInt_diff hzr hr1]
  have hrhs : ∫ ζ : Circle, hadamardEval φ z (H ζ) ∂ν =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ ζ : Circle, (∫ θ, K θ * H ζ (circlePt r θ) ∂μ) ∂ν := by
    rw [← integral_const_mul]
    exact integral_congr_ae
      (ae_of_all _ fun ζ ↦ hadamardEval_eq_integral hφ hφ0 (hH_diff ζ) hzr hr1)
  rw [hrhs, ← integral_integral_swap hint_prod]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun θ ↦ (integral_const_mul (K θ) _).symm)

end HadamardEval

/-! ### 2. Single-pole evaluation and base test for `IsPrestarlikeOfOrder` -/

section SinglePoleBase

/-- Evaluation of `Complex.hadamardEval` on a single binomial pole kernel `(1 - x * w) ^ (-a)`. -/
theorem hadamardEval_one_sub_cpow_neg {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 1)) (a : ℝ) {x z : ℂ}
    (hx : x ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ (1 - x * w) ^ (-(a : ℂ))) = dslope (ruscheweyhOp a φ) 0 (x * z) := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hxz : x * z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (norm_mul_lt_one hx1 (mem_ball_zero_iff.mp hz).le)
  have hh_diff := differentiableOn_one_sub_mul_cpow a hx1.le
  have hh_coeff (n : ℕ) : taylorCoeffZero (fun w ↦ (1 - x * w) ^ (-(a : ℂ))) n =
      (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * x ^ n :=
    taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun m ↦ (((ascPochhammer ℝ m).eval a / (m.factorial : ℝ) : ℝ) : ℂ) * x ^ m)
      (fun w hw ↦ (hasSum_one_sub_cpow_neg_ofReal a (mem_ball_zero_iff.mpr
        (norm_mul_lt_one hx1 (mem_ball_zero_iff.mp hw).le))).congr_fun fun m ↦ by
          rw [mul_pow]; ring) n
  have h0 : ruscheweyhOp a φ 0 = 0 := by
    simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero a hφ
  exact (hasSum_hadamardEval hφ hh_diff hz).unique
    ((hasSum_dslope_taylor (differentiableOn_ruscheweyhOp a hφ) h0 hxz).congr_fun fun n ↦ by
      rw [taylorCoeffZero_ruscheweyhOp_succ a hφ n, hh_coeff n, mul_pow]; ring)

/-- Single-pole nonvanishing for `φ ∈ Complex.IsPrestarlikeOfOrder (1 - c / 2)` (`c > 0`):
for `z, x ∈ Metric.ball 0 1` and `w₀ ∈ Metric.closedBall 0 1`,
`hadamardEval φ z (fun w ↦ (1 - w₀ * w) * (1 - x * w) ^ (-(c + 1))) ≠ 0`. -/
theorem IsPrestarlikeOfOrder.hadamardEval_single_pole_ne_zero {c : ℝ} (hc : 0 < c) {φ : ℂ → ℂ}
    (hφ : IsPrestarlikeOfOrder (1 - c / 2) φ) {z x w₀ : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) (hx : x ∈ Metric.ball (0 : ℂ) 1)
    (hw₀ : w₀ ∈ Metric.closedBall (0 : ℂ) 1) :
    hadamardEval φ z (fun w ↦ (1 - w₀ * w) * (1 - x * w) ^ (-((c + 1 : ℝ) : ℂ))) ≠ 0 := by
  have hs : IsStarlikeOfOrder (1 - c / 2) (ruscheweyhOp c φ) := by
    have h := hφ.2; rwa [show 2 * (1 - (1 - c / 2)) = c by ring] at h
  let G : ℂ → ℂ := dslope (ruscheweyhOp c φ) 0
  let G₁ : ℂ → ℂ := dslope (ruscheweyhOp (c + 1) φ) 0
  have hG_diff : DifferentiableOn ℂ G (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hs.1.1
  have hG₁_diff : DifferentiableOn ℂ G₁ (Metric.ball 0 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (differentiableOn_ruscheweyhOp (c + 1) hφ.1.1)
  have hG_ne : ∀ u ∈ Metric.ball (0 : ℂ) 1, G u ≠ 0 := hs.2.1
  let Q : ℂ → ℂ := fun u ↦ G₁ u / G u
  have hQ_diff : DifferentiableOn ℂ Q (Metric.ball 0 1) := hG₁_diff.div hG_diff hG_ne
  have hG0 : G 0 = 1 := by simp [G, dslope_same, hs.1.2.2]
  have hG₁0 : G₁ 0 = 1 := by simp [G₁, dslope_same, (hφ.1.ruscheweyhOp (c + 1)).2.2]
  have hQ0 : Q 0 = 1 := by simp [Q, hG0, hG₁0]
  have hQ_re (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) 1) : 1 / 2 < (Q u).re := by
    have hrec : G₁ u = G u + (c : ℂ)⁻¹ * (u * deriv G u) :=
      dslope_ruscheweyhOp_add_one_eq hc.ne' hφ.1.1 hu
    have hdiv : Q u = 1 + (c : ℂ)⁻¹ * (logDerivNormalized (ruscheweyhOp c φ) u - 1) := by
      dsimp only [Q]; rw [hrec, logDerivNormalized_def]
      change (G u + (c : ℂ)⁻¹ * (u * deriv G u)) / G u =
        1 + (c : ℂ)⁻¹ * (1 + u * deriv G u / G u - 1)
      field_simp [hG_ne u hu, ofReal_ne_zero.mpr hc.ne']; ring
    rw [hdiv, add_re, one_re, ← ofReal_inv, re_ofReal_mul, sub_re, one_re]
    have h2 := mul_lt_mul_of_pos_left
      (by linarith [hs.2.2 u hu] : -c / 2 < (logDerivNormalized (ruscheweyhOp c φ) u).re - 1)
      (inv_pos.mpr hc)
    have h3 : c⁻¹ * (-c / 2) = -1 / 2 := by field_simp [hc.ne']
    linarith
  have hQ_ne (u : ℂ) (hu : u ∈ Metric.ball (0 : ℂ) 1) : Q u ≠ 0 := fun h0 ↦ by
    have := hQ_re u hu; rw [h0, zero_re] at this; norm_num at this
  let ω : ℂ → ℂ := fun u ↦ 1 - (Q u)⁻¹
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr
    ⟨(differentiableOn_const (1 : ℂ)).sub (hQ_diff.inv hQ_ne), fun u hu ↦ by
      rw [mem_ball_zero_iff]
      have hpos : 0 < normSq (Q u) := normSq_pos.mpr (hQ_ne u hu)
      have hns : normSq (ω u) < 1 := by
        have h1 : normSq (1 - (Q u)⁻¹) = 1 - 2 * ((Q u)⁻¹).re + normSq ((Q u)⁻¹) := by
          simp only [normSq_apply, sub_re, one_re, sub_im, one_im, zero_sub]; ring
        have h2 : normSq (ω u) = 1 - (2 * (Q u).re - 1) / normSq (Q u) := by
          rw [show ω u = 1 - (Q u)⁻¹ from rfl, h1, inv_re, map_inv₀]; field_simp [hpos.ne']; ring
        rw [h2]; linarith [div_pos (by linarith [hQ_re u hu] : 0 < 2 * (Q u).re - 1) hpos]
      rw [normSq_eq_norm_sq] at hns; nlinarith [norm_nonneg (ω u)], by simp [ω, hQ0]⟩
  have hw₀_le : ‖w₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hw₀
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  by_cases hx0 : x = 0
  · subst hx0
    have hlin : hadamardEval φ z (fun w ↦ (1 - w₀ * w) * (1 - 0 * w) ^ (-((c + 1 : ℝ) : ℂ))) =
        1 - w₀ * taylorCoeffZero φ 2 * z := by
      rw [hadamardEval_congr (h₂ := fun w ↦ 1 - w₀ * w) fun _ _ ↦ by simp]
      have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ 1 - w₀ * w) (Metric.ball 0 1) :=
        (differentiableOn_const 1).sub (differentiableOn_id.const_mul w₀)
      let b : ℕ → ℂ := fun n ↦ match n with | 0 => 1 | 1 => -w₀ | _ + 2 => 0
      have hb_coeff := taylorCoeffZero_eq_of_hasSum_on_ball (f := fun w ↦ 1 - w₀ * w) (a := b)
        fun w _ ↦ by
          simpa [Finset.sum_range_succ, b, sub_eq_add_neg] using
            hasSum_sum_of_ne_finset_zero (s := Finset.range 2) (f := fun n : ℕ ↦ b n * w ^ n)
              fun n hn ↦ by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
                simp [b, show 2 + m = m + 2 by omega]
      rw [(hasSum_hadamardEval hφ.1.1 hdiff hz).unique
        (hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
          rw [hb_coeff (2 + m)]; simp [b, show 2 + m = m + 2 by omega])]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hb_coeff, b,
        taylorCoeffZero_one, hφ.1.2.2, pow_zero, pow_one, mul_one]; ring
    have hd_a (a : ℝ) : deriv (dslope (ruscheweyhOp a φ) 0) 0 = (a : ℂ) * taylorCoeffZero φ 2 := by
      have h0 : ruscheweyhOp a φ 0 = 0 := by
        simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero a hφ.1.1
      have hc1 := taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hu ↦
        hasSum_dslope_taylor (differentiableOn_ruscheweyhOp a hφ.1.1) h0 hu) 1
      rw [taylorCoeffZero_one, taylorCoeffZero_ruscheweyhOp_succ a hφ.1.1 1] at hc1
      simpa [ascPochhammer_one] using hc1
    have h0_nhds := isOpen_ball.mem_nhds (mem_ball_self (x := (0 : ℂ)) one_pos)
    have hdQ : deriv Q 0 = taylorCoeffZero φ 2 := by
      have h1 := (hG₁_diff.differentiableAt h0_nhds).hasDerivAt
      have h2 := (hG_diff.differentiableAt h0_nhds).hasDerivAt
      rw [(h1.fun_div h2 (by rw [hG0]; exact one_ne_zero)).deriv, hG0, hG₁0,
        show deriv G₁ 0 = ((c + 1 : ℝ) : ℂ) * taylorCoeffZero φ 2 from hd_a (c + 1),
        show deriv G 0 = (c : ℂ) * taylorCoeffZero φ 2 from hd_a c]
      push_cast; ring
    have hdω : deriv ω 0 = taylorCoeffZero φ 2 := by
      have hQ_at := (hQ_diff.differentiableAt h0_nhds).hasDerivAt
      rw [((hQ_at.fun_inv (by rw [hQ0]; exact one_ne_zero)).const_sub (1 : ℂ)).deriv, hdQ, hQ0]
      ring
    have ha2 : ‖taylorCoeffZero φ 2‖ ≤ 1 := by
      rw [← hdω, ← dslope_same ω 0]; exact hω.norm_dslope_le_one (mem_ball_self one_pos)
    rw [hlin]; refine sub_ne_zero.mpr fun heq ↦ ?_
    have hnorm := congrArg norm heq; rw [norm_one, norm_mul, norm_mul] at hnorm
    have hle : ‖w₀‖ * ‖taylorCoeffZero φ 2‖ * ‖z‖ ≤ 1 * 1 * ‖z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hw₀_le ha2 (norm_nonneg _) zero_le_one) (norm_nonneg z)
    linarith
  · have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hxz : x * z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (norm_mul_lt_one hx1 hz1.le)
    have hsplit : Set.EqOn (fun w ↦ (1 - w₀ * w) * (1 - x * w) ^ (-((c + 1 : ℝ) : ℂ)))
        (fun w ↦ (1 - w₀ / x) * (1 - x * w) ^ (-((c + 1 : ℝ) : ℂ)) +
          (w₀ / x) * (1 - x * w) ^ (-(c : ℂ))) (Metric.ball 0 1) := fun w hw ↦ by
      dsimp only
      have hne : 1 - x * w ≠ 0 := slitPlane_ne_zero
        (one_sub_mul_mem_slitPlane (norm_mul_lt_one hx1 (mem_ball_zero_iff.mp hw).le))
      have hpow : (1 - x * w) ^ (-(c : ℂ)) = (1 - x * w) * (1 - x * w) ^ (-((c + 1 : ℝ) : ℂ)) := by
        rw [show -(c : ℂ) = 1 + (-((c + 1 : ℝ) : ℂ)) by push_cast; ring, cpow_add _ _ hne, cpow_one]
      rw [hpow]; field_simp [hx0]; ring
    rw [hadamardEval_congr hsplit,
      hadamardEval_add hφ.1.1
        ((differentiableOn_one_sub_mul_cpow (c + 1) hx1.le).const_mul (1 - w₀ / x))
        ((differentiableOn_one_sub_mul_cpow c hx1.le).const_mul (w₀ / x)) hz,
      hadamardEval_const_mul _ hφ.1.1 (differentiableOn_one_sub_mul_cpow (c + 1) hx1.le) hz,
      hadamardEval_const_mul _ hφ.1.1 (differentiableOn_one_sub_mul_cpow c hx1.le) hz,
      hadamardEval_one_sub_cpow_neg hφ.1.1 (c + 1) hx hz,
      hadamardEval_one_sub_cpow_neg hφ.1.1 c hx hz]
    have hG₁_ne : G₁ (x * z) ≠ 0 := fun h0 ↦ hQ_ne (x * z) hxz (by simp [Q, h0])
    have hfac : (1 - w₀ / x) * G₁ (x * z) + w₀ / x * G (x * z) =
        G (x * z) * Q (x * z) * (1 - (w₀ / x) * ω (x * z)) := by
      dsimp only [Q, ω]; field_simp [hx0, hG_ne (x * z) hxz, hG₁_ne]; ring
    change (1 - w₀ / x) * G₁ (x * z) + w₀ / x * G (x * z) ≠ 0
    rw [hfac]
    refine mul_ne_zero (mul_ne_zero (hG_ne (x * z) hxz) (hQ_ne (x * z) hxz))
      (sub_ne_zero.mpr fun h ↦ ?_)
    have hnorm := congrArg norm h; rw [norm_one, norm_mul, norm_div] at hnorm
    have hsch := hω.norm_le_norm hxz; rw [norm_mul] at hsch
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hle : ‖w₀‖ / ‖x‖ * ‖ω (x * z)‖ ≤ ‖z‖ :=
      (mul_le_mul (div_le_div_of_nonneg_right hw₀_le hxpos.le) hsch (norm_nonneg _)
        (by positivity)).trans_eq (by field_simp [hxpos.ne'])
    linarith

end SinglePoleBase

end Complex

end
