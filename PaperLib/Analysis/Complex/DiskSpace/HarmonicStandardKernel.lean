/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.HarmonicBergmanProjection
public import PaperLib.Analysis.Complex.DiskSpace.MeasureBergman

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Closed-Form Standard Radial and Unweighted Harmonic Bergman Kernels

Establishes the explicit closed-form reproducing kernels `Complex.analyticStandardKernel`,
`Complex.harmonicStandardKernel`, and `Complex.harmonicBergmanKernel` on the open unit disc
`Metric.ball (0 : ℂ) 1` for the probability-normalized standard radial weights
`Complex.standardRadialWeight α` ($\alpha > -1$), together with the unweighted $L^1(\mathrm{d}A)$
harmonic Bergman reproducing formula under standard Lean axioms.

## Main declarations

* `Complex.analyticStandardKernel`, `Complex.harmonicStandardKernel`:
  explicit analytic kernel $K_\alpha(z, \zeta) = (1 - \bar z \zeta)^{-(2 + \alpha)}$ and harmonic
  weighted kernel $R_\alpha(z, \zeta) = K_\alpha(z, \zeta) + \overline{K_\alpha(z, \zeta)} - 1$.
* `Complex.analyticReproducingKernel_standardRadialWeight_apply`,
  `Complex.norm_sq_analyticReproducingKernel_standardRadialWeight`,
  `Complex.reproducingKernel_standardRadialWeight_apply`,
  `Complex.norm_sq_reproducingKernel_standardRadialWeight`:
  identification of the Riesz reproducing kernels of `DiskMeasureBergmanSpace 2` and
  `DiskMeasureHarmonicBergmanSpace 2` for `standardRadialWeight α` ($\alpha > -1$) and their exact
  diagonal squared norms.
* `Complex.harmonicBergmanKernel_eq_inv_sq`,
  `Complex.harmonicBergmanKernel_eq_harmonicStandardKernel_zero`,
  `Complex.star_harmonicBergmanKernel`, `Complex.norm_harmonicBergmanKernel_le`,
  `Complex.reproducingKernel_one_apply`, `Complex.integral_harmonicBergmanKernel_mul`:
  closed-form rational identity, conjugation invariance, uniform interior norm bound,
  identification with `DiskMeasureHarmonicBergmanSpace.reproducingKernel` for constant weight `1`,
  and reproduction of all harmonic $L^1(\mathrm{d}A)$ functions on the open unit disc.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

namespace Complex

/-! ### 1. Standard Radial Analytic and Harmonic Reproducing Kernels -/

section ExplicitKernels

/-- The analytic standard weighted Bergman kernel
$K_\alpha(z, \zeta) = (1 - \bar z \zeta)^{-(2 + \alpha)}$ on the open unit disc. -/
def analyticStandardKernel (α : ℝ) (z ζ : ℂ) : ℂ :=
  (1 - star z * ζ) ^ (-((2 + α : ℝ) : ℂ))

/-- Definitional expansion of `Complex.analyticStandardKernel`. -/
theorem analyticStandardKernel_def (α : ℝ) (z ζ : ℂ) :
    analyticStandardKernel α z ζ = (1 - star z * ζ) ^ (-((2 + α : ℝ) : ℂ)) := by rfl

@[simp]
theorem analyticStandardKernel_zero_left (α : ℝ) (ζ : ℂ) :
    analyticStandardKernel α 0 ζ = 1 := by
  simp [analyticStandardKernel_def]

@[simp]
theorem analyticStandardKernel_zero_right (α : ℝ) (z : ℂ) :
    analyticStandardKernel α z 0 = 1 := by
  simp [analyticStandardKernel_def]

/-- The harmonic standard weighted Bergman kernel
$R_\alpha(z, \zeta) = K_\alpha(z, \zeta) + \overline{K_\alpha(z, \zeta)} - 1$. -/
def harmonicStandardKernel (α : ℝ) (z ζ : ℂ) : ℂ :=
  analyticStandardKernel α z ζ + star (analyticStandardKernel α z ζ) - 1

/-- Definitional expansion of `Complex.harmonicStandardKernel`. -/
theorem harmonicStandardKernel_def (α : ℝ) (z ζ : ℂ) :
    harmonicStandardKernel α z ζ =
      analyticStandardKernel α z ζ + star (analyticStandardKernel α z ζ) - 1 := by rfl

@[simp]
theorem harmonicStandardKernel_zero_left (α : ℝ) (ζ : ℂ) :
    harmonicStandardKernel α 0 ζ = 1 := by
  simp [harmonicStandardKernel_def]

@[simp]
theorem harmonicStandardKernel_zero_right (α : ℝ) (z : ℂ) :
    harmonicStandardKernel α z 0 = 1 := by
  simp [harmonicStandardKernel_def]

/-- Closed-form rational expansion of `Complex.harmonicBergmanKernel`:
$R(z, \zeta) = (1 - \bar z \zeta)^{-2} + (1 - z \bar \zeta)^{-2} - 1$. -/
theorem harmonicBergmanKernel_eq_inv_sq (z ζ : ℂ) :
    harmonicBergmanKernel z ζ = (1 - star z * ζ)⁻¹ ^ 2 + (1 - z * star ζ)⁻¹ ^ 2 - 1 := by
  rw [harmonicBergmanKernel_def, diskBergmanKernel_def, diskBergmanKernel_def, mul_comm (star ζ) z]

@[simp]
theorem harmonicBergmanKernel_zero_left (ζ : ℂ) :
    harmonicBergmanKernel 0 ζ = 1 := by
  simp [harmonicBergmanKernel_eq_inv_sq]

@[simp]
theorem harmonicBergmanKernel_zero_right (z : ℂ) :
    harmonicBergmanKernel z 0 = 1 := by
  simp [harmonicBergmanKernel_eq_inv_sq]

private lemma one_sub_star_mul_mem_slitPlane {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) : 1 - star z * ζ ∈ slitPlane := by
  refine Or.inl ?_
  have hmul : ‖star z * ζ‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg z, norm_nonneg ζ, mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hζ]
  have hre := Complex.re_le_norm (star z * ζ)
  simp only [sub_re, one_re]; linarith

private lemma star_analyticStandardKernel {α : ℝ} {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    star (analyticStandardKernel α z ζ) = analyticStandardKernel α ζ z := by
  rw [analyticStandardKernel_def, analyticStandardKernel_def]
  have hslit := one_sub_star_mul_mem_slitPlane hz hζ
  have harg : (1 - star z * ζ).arg ≠ Real.pi := Complex.slitPlane_arg_ne_pi hslit
  have hconj := Complex.conj_cpow (1 - star z * ζ) (-((2 + α : ℝ) : ℂ)) harg
  have hexp : starRingEnd ℂ (-((2 + α : ℝ) : ℂ)) = -((2 + α : ℝ) : ℂ) := by
    rw [map_neg, Complex.conj_ofReal]
  rw [hexp] at hconj
  simp only [Complex.star_def] at hconj ⊢
  rw [← hconj]
  congr 1
  simp [mul_comm]

/-- Real-valuedness of `harmonicStandardKernel` on `Metric.ball (0 : ℂ) 1`. -/
@[simp]
theorem star_harmonicStandardKernel (α : ℝ) (z ζ : ℂ) :
    star (harmonicStandardKernel α z ζ) = harmonicStandardKernel α z ζ := by
  simp only [harmonicStandardKernel_def, star_sub, star_add, star_star, star_one]
  ring

/-- Symmetry of `harmonicStandardKernel` on `Metric.ball (0 : ℂ) 1`. -/
theorem harmonicStandardKernel_symm (α : ℝ) {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    harmonicStandardKernel α z ζ = harmonicStandardKernel α ζ z := by
  rw [harmonicStandardKernel_def, harmonicStandardKernel_def,
    star_analyticStandardKernel hz hζ, star_analyticStandardKernel hζ hz]
  ring

private lemma ringChoose_eq_gamma_ratio {α : ℝ} (hα : -1 < α) (n : ℕ) :
    Ring.choose (((2 + α : ℝ) : ℂ) + (n : ℂ) - 1) n =
      ((Real.Gamma ((n : ℝ) + α + 2) / (Real.Gamma ((n : ℝ) + 1) * Real.Gamma (α + 2)) : ℝ) :
        ℂ) := by
  have hα2 : 0 < α + 2 := by linarith
  induction n with
  | zero =>
    rw [Ring.choose_zero_right]
    simp only [Nat.cast_zero, zero_add, Real.Gamma_one, one_mul,
      div_self (Real.Gamma_pos_of_pos hα2).ne', ofReal_one]
  | succ k ih =>
    have hstep : Ring.choose (((2 + α : ℝ) : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) (k + 1) =
        (((2 + α : ℝ) : ℂ) + (k : ℂ)) / ((k + 1 : ℕ) : ℂ) *
          Ring.choose (((2 + α : ℝ) : ℂ) + (k : ℂ) - 1) k := by
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      rw [Ring.choose_eq_smul, Ring.choose_eq_smul]
      simp only [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, mul_inv]
      have hdesc : (descPochhammer ℤ (k + 1)).smeval (((2 + α : ℝ) : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) =
          (((2 + α : ℝ) : ℂ) + (k : ℂ)) *
            (descPochhammer ℤ k).smeval (((2 + α : ℝ) : ℂ) + (k : ℂ) - 1) := by
        rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X]
        have hcomp : Polynomial.smeval (Polynomial.comp (descPochhammer ℤ k) (Polynomial.X - 1))
            (((2 + α : ℝ) : ℂ) + ((k + 1 : ℕ) : ℂ) - 1) =
            (descPochhammer ℤ k).smeval (((2 + α : ℝ) : ℂ) + (k : ℂ) - 1) := by
          rw [Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_one]
          congr 1; push_cast; ring
        rw [hcomp]
        congr 1; push_cast; ring
      rw [hdesc]; field_simp [hk1]
    rw [hstep, ih]
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hka_pos : (0 : ℝ) < (k : ℝ) + α + 2 := by linarith
    have hG1 : Real.Gamma (((k + 1 : ℕ) : ℝ) + α + 2) =
        ((k : ℝ) + α + 2) * Real.Gamma ((k : ℝ) + α + 2) := by
      rw [show ((k + 1 : ℕ) : ℝ) + α + 2 = ((k : ℝ) + α + 2) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hka_pos.ne'
    have hG2 : Real.Gamma (((k + 1 : ℕ) : ℝ) + 1) =
        ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) := by
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = ((k : ℝ) + 1) + 1 by push_cast; ring]
      exact Real.Gamma_add_one hk_pos.ne'
    rw [hG1, hG2]
    push_cast
    have hGk : (Real.Gamma ((k : ℝ) + 1) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hk_pos).ne'
    have hGa : (Real.Gamma (α + 2) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα2).ne'
    have hk1c : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk_pos.ne'
    field_simp [hGk, hGa, hk1c]
    ring

private lemma hasSum_analyticStandardKernel (α : ℝ) {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ Ring.choose (((2 + α : ℝ) : ℂ) + (n : ℂ) - 1) n * (star z * ζ) ^ n)
      (analyticStandardKernel α z ζ) := by
  have hps := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((2 + α : ℝ) : ℂ)
  have hmem : star z * ζ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    refine ENNReal.ofReal_lt_one.mpr ?_
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg z, norm_nonneg ζ, mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hζ]
  have hs := hps.hasSum hmem
  have hval : (1 : ℂ) / (1 - (0 + star z * ζ)) ^ ((2 + α : ℝ) : ℂ) =
      analyticStandardKernel α z ζ := by
    rw [zero_add, one_div, ← Complex.cpow_neg, analyticStandardKernel_def]
  rw [hval] at hs
  exact hs.congr_fun fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]

private lemma ae_norm_lt_one_diskWeightMeasure (w : ℂ → ℝ≥0∞) :
    ∀ᵐ z ∂diskWeightMeasure w, ‖z‖ < 1 :=
  (ae_mem_ball_diskWeightMeasure w).mono fun _ hz ↦ mem_ball_zero_iff.mp hz

private lemma integral_star_pow_mul_pow_standardRadialWeight (α : ℝ) [Fact (-1 < α)] (m n : ℕ) :
    ∫ ζ, star (ζ ^ m) * ζ ^ n ∂diskWeightMeasure (standardRadialWeight α) =
      if m = n then
        ((Real.Gamma ((n : ℝ) + 1) * Real.Gamma (α + 2) / Real.Gamma ((n : ℝ) + α + 2) : ℝ) : ℂ)
      else 0 := by
  let _h12 : Fact ((1 : ℝ) ≤ 2) := ⟨by norm_num⟩
  have hα1 : 0 < α + 1 := by linarith [(Fact.out : -1 < α)]
  have hint : Integrable (fun ζ : ℂ ↦ star (ζ ^ m) * ζ ^ n)
      (diskWeightMeasure (standardRadialWeight α)) := by
    refine Integrable.of_bound (aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
      (by fun_prop)) 1 ((ae_norm_lt_one_diskWeightMeasure _).mono fun ζ hζ ↦ ?_)
    rw [norm_mul, norm_star, norm_pow, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hζ.le) |>.trans
      (pow_le_one₀ (norm_nonneg _) hζ.le)
  split_ifs with hmn
  · subst hmn
    have hnorm := DiskWeightedBergmanSpace.norm_monomial_rpow (p := 2) (α := α) m
    have hnorm_eq : ‖DiskWeightedBergmanSpace.monomial 2 α m‖ ^ (2 : ℝ) =
        ∫ ζ, ‖DiskWeightedBergmanSpace.monomial 2 α m ζ‖ ^ (2 : ℝ) ∂weightedDiskAreaMeasure α :=
      DiskWeightedBergmanSpace.norm_rpow_eq_integral _
    have h2m : (m : ℝ) * 2 / 2 = (m : ℝ) := by ring
    rw [h2m] at hnorm
    have hint_real : ∫ ζ, star (ζ ^ m) * ζ ^ m ∂diskWeightMeasure (standardRadialWeight α) =
        ((1 + α : ℝ) : ℂ) * ((‖DiskWeightedBergmanSpace.monomial 2 α m‖ ^ (2 : ℝ) : ℝ) : ℂ) := by
      rw [integral_standardRadialWeight_eq, Complex.real_smul, hnorm_eq]
      congr 1
      rw [← Complex.ofRealCLM_apply,
        ← Complex.ofRealCLM.integral_comp_comm
          ((DiskWeightedBergmanSpace.monomial 2 α m).integrable_norm_rpow)]
      refine integral_congr_ae ((ae_mem_ball_weightedDiskAreaMeasure α).mono fun ζ hζ ↦ ?_)
      dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
      simp only [DiskWeightedBergmanSpace.monomial_apply_of_mem _ _ _ hζ, Real.rpow_two,
        Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hint_real, hnorm]
    have hGa2 : Real.Gamma (α + 2) = (α + 1) * Real.Gamma (α + 1) := by
      rw [show α + 2 = (α + 1) + 1 by ring]; exact Real.Gamma_add_one hα1.ne'
    rw [hGa2]; push_cast; ring
  · rw [integral_standardRadialWeight_eq,
      integral_weightedDiskAreaMeasure_eq_integral_circleAverage
        ((integrable_standardRadialWeight_iff α).mp hint)]
    have hzero : ∀ r ∈ Ioo (0 : ℝ) 1,
        (2 * r * (1 - r ^ 2) ^ α) • Real.circleAverage (fun ζ : ℂ ↦ star (ζ ^ m) * ζ ^ n) 0 r =
          0 := fun r _ ↦ by
      have havg : Real.circleAverage (fun ζ : ℂ ↦ star (ζ ^ m) * ζ ^ n) 0 r = 0 := by
        rw [Real.circleAverage_def]
        have hpt : ∀ θ : ℝ, star (circleMap 0 r θ ^ m) * circleMap 0 r θ ^ n =
            ((r ^ (m + n) : ℝ) : ℂ) *
              Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) := by
          intro θ
          have hstar_r : star (r : ℂ) = (r : ℂ) := by simp
          have hexp : star (Complex.exp (θ * Complex.I)) = Complex.exp (-(θ * Complex.I)) := by
            rw [Complex.star_def, ← Complex.exp_conj]; simp
          simp only [circleMap, zero_add, mul_pow, star_mul', star_pow, hstar_r, hexp]
          rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
            show ((r : ℂ) ^ m * Complex.exp (m * -(θ * Complex.I))) *
                ((r : ℂ) ^ n * Complex.exp (n * (θ * Complex.I))) =
              ((r : ℂ) ^ m * (r : ℂ) ^ n) *
                (Complex.exp (m * -(θ * Complex.I)) * Complex.exp (n * (θ * Complex.I))) by ring,
            ← pow_add, ← Complex.ofReal_pow, ← Complex.exp_add]
          congr 2; push_cast; ring
        simp_rw [hpt, intervalIntegral.integral_const_mul]
        have hnm_int : (n : ℤ) - (m : ℤ) ≠ 0 :=
          sub_ne_zero.mpr (Int.ofNat_inj.not.mpr (Ne.symm hmn))
        have hnm : ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (by exact_mod_cast hnm_int) Complex.I_ne_zero
        have hint0 : ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I)) = 0 := by
          rw [show (fun θ : ℝ ↦ Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * (θ * Complex.I))) =
            fun θ : ℝ ↦ Complex.exp ((((n : ℤ) - (m : ℤ) : ℂ) * Complex.I) * θ) by
              funext θ; congr 1; ring, integral_exp_mul_complex hnm]
          have hper : Complex.exp (((n : ℤ) - (m : ℤ) : ℂ) * Complex.I *
              ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
            rw [show ((n : ℤ) - (m : ℤ) : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
              (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I]
          rw [hper, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]
        rw [hint0, mul_zero, smul_zero]
      rw [havg, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioo hzero, integral_zero, smul_zero]

private lemma differentiableOn_analyticStandardKernel (α : ℝ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (fun ζ ↦ analyticStandardKernel α z ζ) (ball (0 : ℂ) 1) := by
  intro ζ hζ
  exact (((differentiableAt_const (1 : ℂ)).sub ((differentiableAt_const (star z)).mul
    differentiableAt_id)).cpow_const (one_sub_star_mul_mem_slitPlane hz hζ)).differentiableWithinAt

private lemma norm_analyticStandardKernel_le (α : ℝ) {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖analyticStandardKernel α z ζ‖ ≤ max ((1 - ‖z‖) ^ (-(2 + α))) ((1 + ‖z‖) ^ (-(2 + α))) := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have hslit := one_sub_star_mul_mem_slitPlane hz hζ
  have hne : 1 - star z * ζ ≠ 0 := slitPlane_ne_zero hslit
  rw [analyticStandardKernel_def, Complex.norm_cpow_of_ne_zero hne]
  have him0 : (-((2 + α : ℝ) : ℂ)).im = 0 := by simp
  have hre0 : (-((2 + α : ℝ) : ℂ)).re = -(2 + α) := by simp
  rw [him0, hre0, mul_zero, Real.exp_zero, div_one]
  have hlow : 1 - ‖z‖ ≤ ‖1 - star z * ζ‖ := by
    have h1 : ‖star z * ζ‖ ≤ ‖z‖ := by
      rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) hζ1.le
    have htri := norm_sub_norm_le (1 : ℂ) (star z * ζ)
    rw [norm_one] at htri; linarith
  have hup : ‖1 - star z * ζ‖ ≤ 1 + ‖z‖ := by
    calc ‖1 - star z * ζ‖ ≤ ‖(1 : ℂ)‖ + ‖star z * ζ‖ := norm_sub_le _ _
      _ ≤ 1 + ‖z‖ := by
          rw [norm_one, norm_mul, norm_star]
          linarith [mul_le_of_le_one_right (norm_nonneg z) hζ1.le]
  by_cases hsign : 0 ≤ -(2 + α)
  · exact (Real.rpow_le_rpow (norm_nonneg _) hup hsign).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hz1) hlow (le_of_not_ge hsign)).trans
      (le_max_left _ _)

/-- Explicit closed form for the analytic reproducing kernel of
`DiskMeasureBergmanSpace 2 (standardRadialWeight α)` for `-1 < α`:
`analyticReproducingKernel (standardRadialWeight α) z ζ = (1 - star z * ζ) ^ (-(2 + α))`
for `z, ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem analyticReproducingKernel_standardRadialWeight_apply (α : ℝ) [Fact (-1 < α)] {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    DiskMeasureBergmanSpace.analyticReproducingKernel (standardRadialWeight α) z ζ =
      analyticStandardKernel α z ζ := by
  have hα : -1 < α := Fact.out
  have hK_mem : MemLp (fun w ↦ analyticStandardKernel α z w) (ENNReal.ofReal 2)
      (diskWeightMeasure (standardRadialWeight α)) :=
    MemLp.of_bound (aestronglyMeasurable_diskWeightMeasure_of_continuousOn _
      (differentiableOn_analyticStandardKernel α hz).continuousOn)
      (max ((1 - ‖z‖) ^ (-(2 + α))) ((1 + ‖z‖) ^ (-(2 + α))))
      ((ae_mem_ball_diskWeightMeasure _).mono fun w hw ↦ norm_analyticStandardKernel_le α hz hw)
  let K : DiskMeasureBergmanSpace 2 (standardRadialWeight α) :=
    DiskMeasureBergmanSpace.mkOfDifferentiableOn 2 (standardRadialWeight α)
      (fun w ↦ analyticStandardKernel α z w) (differentiableOn_analyticStandardKernel α hz) hK_mem
  have hK_eq :
      K = DiskMeasureBergmanSpace.analyticReproducingKernel (standardRadialWeight α) z := by
    refine DiskMeasureBergmanSpace.eq_analyticReproducingKernel_of_forall_inner_eq hz fun f ↦ ?_
    have hmon : ∀ n : ℕ, ⟪K, DiskMeasureBergmanSpace.monomialStandardRadial α n⟫_ℂ =
        DiskMeasureBergmanSpace.monomialStandardRadial α n z := fun n ↦ by
      rw [DiskMeasureBergmanSpace.inner_def,
        DiskMeasureBergmanSpace.monomialStandardRadial_apply_of_mem α n hz]
      have hae_K : (fun w ↦ star (K w) * DiskMeasureBergmanSpace.monomialStandardRadial α n w) =ᵐ[
          diskWeightMeasure (standardRadialWeight α)]
          fun w ↦ star (analyticStandardKernel α z w) * w ^ n :=
        (ae_mem_ball_diskWeightMeasure _).mono fun w hw ↦ by
          simp [K, hw]
      rw [integral_congr_ae hae_K]
      have hterm : ∀ w ∈ ball (0 : ℂ) 1,
          HasSum (fun m : ℕ ↦ (Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m) *
            (star (w ^ m) * w ^ n)) (star (analyticStandardKernel α z w) * w ^ n) := fun w hw ↦ by
        have hs := (hasSum_analyticStandardKernel α hw hz).mul_right (w ^ n)
        rw [← star_analyticStandardKernel hz hw] at hs
        refine hs.congr_fun fun m ↦ ?_
        rw [mul_pow, ← star_pow]; ring
      have hbound : Summable (fun m : ℕ ↦
          ‖Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m‖) := by
        let p : FormalMultilinearSeries ℂ ℂ ℂ :=
          FormalMultilinearSeries.ofScalars ℂ fun m ↦
            Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m
        have hps : HasFPowerSeriesOnBall
            (fun x : ℂ ↦ 1 / (1 - x) ^ ((2 + α : ℝ) : ℂ)) p 0 1 :=
          Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero ((2 + α : ℝ) : ℂ)
        have hball : z ∈ Metric.eball (0 : ℂ) 1 := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
          exact ENNReal.ofReal_lt_one.mpr (mem_ball_zero_iff.mp hz)
        have hs := p.summable_norm_apply (Metric.eball_subset_eball hps.r_le hball)
        exact hs.congr fun m ↦ by
          dsimp only [p]
          rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm]
      have hint_m : ∀ m : ℕ, Integrable (fun w : ℂ ↦
          (Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m) *
            (star (w ^ m) * w ^ n)) (diskWeightMeasure (standardRadialWeight α)) := fun m ↦
        Integrable.of_bound (aestronglyMeasurable_diskWeightMeasure_of_continuousOn _ (by fun_prop))
          ‖Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m‖
          ((ae_norm_lt_one_diskWeightMeasure _).mono fun w hw ↦ by
            have hw1 : ‖star (w ^ m) * w ^ n‖ ≤ 1 := by
              rw [norm_mul, norm_star, norm_pow, norm_pow]
              exact (mul_le_of_le_one_right (by positivity)
                (pow_le_one₀ (norm_nonneg _) hw.le)).trans (pow_le_one₀ (norm_nonneg _) hw.le)
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) hw1)
      have htsum_eq : ∫ w, star (analyticStandardKernel α z w) * w ^ n
          ∂diskWeightMeasure (standardRadialWeight α) =
          ∑' m : ℕ, ∫ w, (Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m) *
            (star (w ^ m) * w ^ n) ∂diskWeightMeasure (standardRadialWeight α) := by
        rw [integral_congr_ae ((ae_mem_ball_diskWeightMeasure _).mono fun w hw ↦
          (hterm w hw).tsum_eq.symm)]
        refine integral_tsum (fun m ↦ (hint_m m).aestronglyMeasurable) ?_
        have hle_m : ∀ m : ℕ, ∫⁻ w, ‖(Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m) *
            (star (w ^ m) * w ^ n)‖ₑ ∂diskWeightMeasure (standardRadialWeight α) ≤
            ENNReal.ofReal ‖Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m‖ := fun m ↦
          calc ∫⁻ w, ‖(Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m) *
                  (star (w ^ m) * w ^ n)‖ₑ ∂diskWeightMeasure (standardRadialWeight α)
              ≤ ∫⁻ _w, ‖Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m‖ₑ
                  ∂diskWeightMeasure (standardRadialWeight α) :=
                lintegral_mono_ae ((ae_norm_lt_one_diskWeightMeasure _).mono fun w hw ↦ by
                  rw [← ofReal_norm, ← ofReal_norm]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have hw1 : ‖star (w ^ m) * w ^ n‖ ≤ 1 := by
                    rw [norm_mul, norm_star, norm_pow, norm_pow]
                    exact (mul_le_of_le_one_right (by positivity)
                      (pow_le_one₀ (norm_nonneg _) hw.le)).trans
                      (pow_le_one₀ (norm_nonneg _) hw.le)
                  rw [norm_mul]
                  exact mul_le_of_le_one_right (norm_nonneg _) hw1)
            _ = ENNReal.ofReal ‖Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m‖ := by
                rw [lintegral_const, measure_univ, mul_one, ofReal_norm]
        refine ne_of_lt <| (tsum_le_tsum hle_m).trans_lt ?_
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hbound]
        exact ENNReal.ofReal_lt_top
      rw [htsum_eq]
      have hterm_int : ∀ m : ℕ, ∫ w, (Ring.choose (((2 + α : ℝ) : ℂ) + (m : ℂ) - 1) m * z ^ m) *
          (star (w ^ m) * w ^ n) ∂diskWeightMeasure (standardRadialWeight α) =
          if m = n then z ^ n else 0 := fun m ↦ by
        rw [integral_const_mul, integral_star_pow_mul_pow_standardRadialWeight α m n]
        split_ifs with hmn
        · subst hmn
          rw [ringChoose_eq_gamma_ratio hα m]
          have hG1 : (Real.Gamma ((m : ℝ) + 1) : ℂ) ≠ 0 :=
            ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
          have hG2 : (Real.Gamma (α + 2) : ℂ) ≠ 0 :=
            ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
          have hG3 : (Real.Gamma ((m : ℝ) + α + 2) : ℂ) ≠ 0 :=
            ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith)).ne'
          push_cast; field_simp [hG1, hG2, hG3]
        · rw [mul_zero]
      simp_rw [hterm_int]
      rw [tsum_ite_eq]
    let L₁ : DiskMeasureBergmanSpace 2 (standardRadialWeight α) →L[ℂ] ℂ :=
      InnerProductSpace.toDual ℂ _ K
    let L₂ : DiskMeasureBergmanSpace 2 (standardRadialWeight α) →L[ℂ] ℂ :=
      DiskMeasureBergmanSpace.evalCLM (standardRadialWeight α) z hz
    have hEq : L₁ = L₂ := ContinuousLinearMap.ext_on
      (DiskMeasureBergmanSpace.dense_span_monomial_standardRadialWeight α)
      (by
        rintro _ ⟨n, rfl⟩
        dsimp only [L₁, L₂]
        rw [InnerProductSpace.toDual_apply_apply, DiskMeasureBergmanSpace.evalCLM_apply]
        exact hmon n)
    have hEqf := congrArg (fun T : _ →L[ℂ] ℂ ↦ T f) hEq
    simpa only [L₁, L₂, InnerProductSpace.toDual_apply_apply,
      DiskMeasureBergmanSpace.evalCLM_apply] using hEqf
  rw [← hK_eq]
  exact DiskMeasureBergmanSpace.mkOfDifferentiableOn_apply_of_mem _ _ _ _ _ hζ

/-- Squared norm of the analytic reproducing kernel for `standardRadialWeight α`:
`‖analyticReproducingKernel (standardRadialWeight α) z‖ ^ 2 = (1 - ‖z‖ ^ 2) ^ (-(2 + α))`. -/
theorem norm_sq_analyticReproducingKernel_standardRadialWeight (α : ℝ) [Fact (-1 < α)] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖DiskMeasureBergmanSpace.analyticReproducingKernel (standardRadialWeight α) z‖ ^ 2 =
      (1 - ‖z‖ ^ 2) ^ (-(2 + α)) := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hdiag := DiskMeasureBergmanSpace.analyticReproducingKernel_diag_eq_norm_sq
    (w := standardRadialWeight α) hz
  rw [analyticReproducingKernel_standardRadialWeight_apply α hz hz, analyticStandardKernel_def]
    at hdiag
  have hcz : (1 : ℂ) - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [hcz, show -((2 + α : ℝ) : ℂ) = ((-(2 + α) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h1z.le] at hdiag
  exact (Complex.ofReal_inj.mp hdiag).symm

/-- Explicit closed form for the harmonic reproducing kernel of
`DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α)` for `-1 < α`:
`reproducingKernel (standardRadialWeight α) z ζ = harmonicStandardKernel α z ζ`. -/
theorem reproducingKernel_standardRadialWeight_apply (α : ℝ) [Fact (-1 < α)] {z ζ : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hζ : ζ ∈ ball (0 : ℂ) 1) :
    DiskMeasureHarmonicBergmanSpace.reproducingKernel (standardRadialWeight α) z ζ =
      harmonicStandardKernel α z ζ := by
  let Ka := DiskMeasureBergmanSpace.analyticReproducingKernel (standardRadialWeight α) z
  let C1 : DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α) :=
    DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd 2 (standardRadialWeight α) (fun _ ↦ (1 : ℂ))
      (harmonicOnNhd_const 1) (by rw [ENNReal.ofReal_ofNat]; exact memLp_const (1 : ℂ))
  let R : DiskMeasureHarmonicBergmanSpace 2 (standardRadialWeight α) :=
    Ka.toHarmonic + Ka.toHarmonic.«conj» - C1
  have hR_eq : R =
      DiskMeasureHarmonicBergmanSpace.reproducingKernel (standardRadialWeight α) z := by
    refine DiskMeasureHarmonicBergmanSpace.eq_reproducingKernel_of_forall_inner_eq hz fun f ↦ ?_
    obtain ⟨g, h, hg0, rfl, _, _⟩ :=
      DiskMeasureHarmonicBergmanSpace.exists_orthogonal_decomposition α f
    have hKa0 : Ka 0 = 1 := by
      rw [analyticReproducingKernel_standardRadialWeight_apply α hz (mem_ball_self zero_lt_one),
        analyticStandardKernel_zero_right]
    have hKa_sub : (Ka - DiskMeasureBergmanSpace.monomialStandardRadial α 0) 0 = 0 := by
      simp [hKa0, mem_ball_self zero_lt_one]
    have hC1_eq : C1 = (DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic := by
      ext w hw; simp [C1, hw]
    have hR_split : R = (Ka - DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic +
        Ka.toHarmonic.«conj» := by
      change Ka.toHarmonic + Ka.toHarmonic.«conj» - C1 = _
      rw [hC1_eq, DiskMeasureBergmanSpace.toHarmonic_sub]; abel
    have hC1_inner : ∀ u : DiskMeasureBergmanSpace 2 (standardRadialWeight α),
        ⟪(DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic, u.toHarmonic⟫_ℂ = u 0 :=
      fun u ↦ by
        rw [DiskMeasureHarmonicBergmanSpace.inner_def]
        have heq : (∫ w, star ((DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic w) *
            u.toHarmonic w ∂diskWeightMeasure (standardRadialWeight α)) =
            ∫ w, u w ∂diskWeightMeasure (standardRadialWeight α) :=
          integral_congr_ae ((ae_mem_ball_diskWeightMeasure _).mono fun w hw ↦ by simp [hw])
        rw [heq]
        exact integral_standardRadialWeight_eq_eval_zero α
          (fun w hw ↦ (u.analyticOnNhd w hw).harmonicAt)
          ((u.toHarmonic.memLp_two.integrable one_le_two).congr
            (Eventually.of_forall fun _ ↦ by simp))
    have hcross1 : ⟪(Ka - DiskMeasureBergmanSpace.monomialStandardRadial α 0).toHarmonic,
        h.toHarmonic.«conj»⟫_ℂ = 0 :=
      DiskMeasureHarmonicBergmanSpace.inner_toHarmonic_conj_eq_zero α hKa_sub
    have hcross2 : ⟪Ka.toHarmonic.«conj», g.toHarmonic⟫_ℂ = 0 := by
      rw [← inner_conj_symm,
        DiskMeasureHarmonicBergmanSpace.inner_toHarmonic_conj_eq_zero α hg0, map_zero]
    rw [hR_split, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2, add_zero,
      zero_add, DiskMeasureBergmanSpace.toHarmonic_sub, inner_sub_left,
      DiskMeasureBergmanSpace.inner_toHarmonic,
      DiskMeasureBergmanSpace.inner_analyticReproducingKernel_left hz g, hC1_inner g, hg0, sub_zero,
      DiskMeasureHarmonicBergmanSpace.inner_conj_conj, DiskMeasureBergmanSpace.inner_toHarmonic,
      DiskMeasureBergmanSpace.inner_analyticReproducingKernel_right hz h]
    simp
  rw [← hR_eq]
  simp only [R, C1, Ka, DiskMeasureHarmonicBergmanSpace.sub_apply,
    DiskMeasureHarmonicBergmanSpace.add_apply,
    DiskMeasureBergmanSpace.toHarmonic_apply, DiskMeasureHarmonicBergmanSpace.conj_apply,
    DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hζ,
    analyticReproducingKernel_standardRadialWeight_apply α hz hζ, harmonicStandardKernel_def]

/-- Exact squared norm of the harmonic reproducing kernel for `standardRadialWeight α`:
`‖reproducingKernel (standardRadialWeight α) z‖ ^ 2 = 2 * (1 - ‖z‖ ^ 2) ^ (-(2 + α)) - 1`. -/
theorem norm_sq_reproducingKernel_standardRadialWeight (α : ℝ) [Fact (-1 < α)] {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ‖DiskMeasureHarmonicBergmanSpace.reproducingKernel (standardRadialWeight α) z‖ ^ 2 =
      2 * (1 - ‖z‖ ^ 2) ^ (-(2 + α)) - 1 := by
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by have := mem_ball_zero_iff.mp hz; nlinarith [norm_nonneg z]
  have hdiag := DiskMeasureHarmonicBergmanSpace.reproducingKernel_diag_eq_norm_sq
    (w := standardRadialWeight α) hz
  rw [reproducingKernel_standardRadialWeight_apply α hz hz, harmonicStandardKernel_def,
    analyticStandardKernel_def] at hdiag
  have hcz : (1 : ℂ) - star z * z = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']; push_cast; ring
  rw [hcz, show -((2 + α : ℝ) : ℂ) = ((-(2 + α) : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow h1z.le, Complex.star_def, Complex.conj_ofReal] at hdiag
  have hcast : ((‖DiskMeasureHarmonicBergmanSpace.reproducingKernel
      (standardRadialWeight α) z‖ ^ 2 : ℝ) :
      ℂ) = ((2 * (1 - ‖z‖ ^ 2) ^ (-(2 + α)) - 1 : ℝ) : ℂ) := by
    rw [← hdiag]; push_cast; ring
  exact Complex.ofReal_inj.mp hcast

/-! ### 2. Unweighted Harmonic Bergman Kernel $R(z, \zeta)$ and $L^1(\mathrm{d}A)$ Reproducing -/

/-- `harmonicBergmanKernel z ζ` agrees with `harmonicStandardKernel 0 z ζ` on `ball 0 1`. -/
theorem harmonicBergmanKernel_eq_harmonicStandardKernel_zero {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    harmonicBergmanKernel z ζ = harmonicStandardKernel 0 z ζ := by
  rw [harmonicBergmanKernel_eq_inv_sq, harmonicStandardKernel_def,
    star_analyticStandardKernel hz hζ, analyticStandardKernel_def, analyticStandardKernel_def]
  have h2 : -((2 + (0 : ℝ) : ℝ) : ℂ) = ((-2 : ℤ) : ℂ) := by norm_num
  rw [h2, Complex.cpow_intCast, Complex.cpow_intCast, zpow_neg, zpow_neg, zpow_two, zpow_two,
    inv_pow, inv_pow, mul_comm (star ζ) z, sq, sq]

@[simp]
theorem star_harmonicBergmanKernel (z ζ : ℂ) :
    star (harmonicBergmanKernel z ζ) = harmonicBergmanKernel z ζ :=
  harmonicBergmanKernel_conj z ζ

/-- Pointwise uniform bound `‖harmonicBergmanKernel z ζ‖ ≤ 2 * (1 - ‖z‖)⁻¹ ^ 2 + 1` for
`z, ζ ∈ Metric.ball (0 : ℂ) 1`. -/
theorem norm_harmonicBergmanKernel_le {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖harmonicBergmanKernel z ζ‖ ≤ 2 * (1 - ‖z‖)⁻¹ ^ 2 + 1 := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
  have h1z : 0 < 1 - ‖z‖ := sub_pos.mpr hz1
  have hlow1 : 1 - ‖z‖ ≤ ‖1 - star z * ζ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (star z * ζ)
    rw [norm_one, norm_mul, norm_star] at htri
    linarith [mul_le_of_le_one_right (norm_nonneg z) hζ1.le]
  have hlow2 : 1 - ‖z‖ ≤ ‖1 - z * star ζ‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (z * star ζ)
    rw [norm_one, norm_mul, norm_star] at htri
    linarith [mul_le_of_le_one_right (norm_nonneg z) hζ1.le]
  have hb1 : ‖(1 - star z * ζ)⁻¹ ^ 2‖ ≤ (1 - ‖z‖)⁻¹ ^ 2 := by
    rw [norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h1z hlow1) 2
  have hb2 : ‖(1 - z * star ζ)⁻¹ ^ 2‖ ≤ (1 - ‖z‖)⁻¹ ^ 2 := by
    rw [norm_pow, norm_inv]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ h1z hlow2) 2
  rw [harmonicBergmanKernel_eq_inv_sq]
  calc ‖(1 - star z * ζ)⁻¹ ^ 2 + (1 - z * star ζ)⁻¹ ^ 2 - 1‖
      ≤ ‖(1 - star z * ζ)⁻¹ ^ 2 + (1 - z * star ζ)⁻¹ ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖(1 - star z * ζ)⁻¹ ^ 2‖ + ‖(1 - z * star ζ)⁻¹ ^ 2‖ + 1 := by
        rw [norm_one]; linarith [norm_add_le ((1 - star z * ζ)⁻¹ ^ 2) ((1 - z * star ζ)⁻¹ ^ 2)]
    _ ≤ 2 * (1 - ‖z‖)⁻¹ ^ 2 + 1 := by linarith

/-- The unweighted $b^2(\mathbb{D})$ reproducing kernel coincides with `harmonicBergmanKernel`. -/
theorem reproducingKernel_one_apply {z ζ : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hζ : ζ ∈ ball (0 : ℂ) 1) :
    DiskMeasureHarmonicBergmanSpace.reproducingKernel (fun _ ↦ 1) z ζ =
      harmonicBergmanKernel z ζ := by
  let _h0 : Fact ((-1 : ℝ) < 0) := ⟨by norm_num⟩
  have hw : (fun _ : ℂ ↦ (1 : ℝ≥0∞)) = standardRadialWeight 0 :=
    (funext standardRadialWeight_zero).symm
  have hcongr : ∀ w : ℂ → ℝ≥0∞, ∀ [IsAdmissibleDiskWeight w], w = standardRadialWeight 0 →
      DiskMeasureHarmonicBergmanSpace.reproducingKernel w z ζ =
        DiskMeasureHarmonicBergmanSpace.reproducingKernel (standardRadialWeight 0) z ζ := by
    rintro _ _ rfl
    congr 2
  rw [hcongr _ hw, reproducingKernel_standardRadialWeight_apply 0 hz hζ,
    harmonicBergmanKernel_eq_harmonicStandardKernel_zero hz hζ]

/-- **Unweighted Harmonic Bergman Reproducing Formula in $L^1(\mathrm{d}A)$**: every function `f`
harmonic on `Metric.ball (0 : ℂ) 1` and integrable against `Complex.diskAreaMeasure` is reproduced
by `Complex.harmonicBergmanKernel` at every interior point `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem integral_harmonicBergmanKernel_mul {f : ℂ → ℂ}
    (hf : HarmonicOnNhd f (ball (0 : ℂ) 1)) (hint : Integrable f diskAreaMeasure)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∫ ζ, f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure = f z := by
  have hstep_r : ∀ r : ℝ, 0 < r → r < 1 →
      ∫ ζ in ball (0 : ℂ) r, f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure =
        ((r ^ 2 : ℝ) : ℂ) * f ((r ^ 2 : ℝ) * z) := fun r hr0 hr1 ↦ by
    have hrz : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hfr_harm : HarmonicOnNhd (fun w ↦ f ((r : ℂ) * w)) (ball (0 : ℂ) 1) := by
      have hr_cont : ∀ w ∈ ball (0 : ℂ) 1, (r : ℂ) * w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
        nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw]
      obtain ⟨F₁, hF₁, hF₁_eq⟩ := (hf.comp_CLM Complex.reCLM).exists_analyticOnNhd_ball_re_eq
      obtain ⟨F₂, hF₂, hF₂_eq⟩ := (hf.comp_CLM Complex.imCLM).exists_analyticOnNhd_ball_re_eq
      have hre : HarmonicOnNhd (fun w ↦ (f ((r : ℂ) * w)).re) (ball (0 : ℂ) 1) := fun w hw ↦ by
        have hcomp : AnalyticAt ℂ (fun u ↦ F₁ ((r : ℂ) * u)) w :=
          (hF₁ _ (hr_cont w hw)).comp (analyticAt_const.mul analyticAt_id)
        exact (harmonicAt_congr_nhds <| Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
          fun u hu ↦ hF₁_eq (hr_cont u hu)).mp hcomp.harmonicAt_re
      have him : HarmonicOnNhd (fun w ↦ (f ((r : ℂ) * w)).im) (ball (0 : ℂ) 1) := fun w hw ↦ by
        have hcomp : AnalyticAt ℂ (fun u ↦ F₂ ((r : ℂ) * u)) w :=
          (hF₂ _ (hr_cont w hw)).comp (analyticAt_const.mul analyticAt_id)
        exact (harmonicAt_congr_nhds <| Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw)
          fun u hu ↦ hF₂_eq (hr_cont u hu)).mp hcomp.harmonicAt_re
      intro w hw
      have hsum := ((hre.comp_CLM Complex.ofRealCLM).add
        (him.comp_CLM (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) Complex.I))) w hw
      exact (harmonicAt_congr_nhds (Eventually.of_forall fun u ↦ by
        simp [Function.comp_def, Complex.re_add_im])).mp hsum
    have hfr_bdd : ∃ M : ℝ, ∀ w ∈ ball (0 : ℂ) 1, ‖f ((r : ℂ) * w)‖ ≤ M := by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
        (hf.continuousOn.mono (closedBall_subset_ball hr1))
      refine ⟨M, fun w hw ↦ hM ((r : ℂ) * w) ?_⟩
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right hr0.le (mem_ball_zero_iff.mp hw).le
    obtain ⟨M, hM⟩ := hfr_bdd
    have hfr_mem : MemLp (fun w ↦ f ((r : ℂ) * w)) (ENNReal.ofReal 2)
        (diskWeightMeasure (fun _ ↦ 1)) := by
      rw [diskWeightMeasure_one]
      exact MemLp.of_bound (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        hfr_harm.continuousOn) M ((ae_mem_ball_diskAreaMeasure).mono hM)
    let fr : DiskMeasureHarmonicBergmanSpace 2 (fun _ ↦ 1) :=
      DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd 2 (fun _ ↦ 1) (fun w ↦ f ((r : ℂ) * w))
        hfr_harm hfr_mem
    have hrep := DiskMeasureHarmonicBergmanSpace.inner_reproducingKernel_left hrz fr
    rw [DiskMeasureHarmonicBergmanSpace.inner_def, diskWeightMeasure_one] at hrep
    have hrep_eq : ∫ w, f ((r : ℂ) * w) * harmonicBergmanKernel ((r : ℂ) * z) w ∂diskAreaMeasure =
        f ((r ^ 2 : ℝ) * z) := by
      have hae : (fun w ↦ f ((r : ℂ) * w) * harmonicBergmanKernel ((r : ℂ) * z) w) =ᵐ[
          diskAreaMeasure]
          fun w ↦ star (DiskMeasureHarmonicBergmanSpace.reproducingKernel (fun _ ↦ 1)
            ((r : ℂ) * z) w) * fr w :=
        ae_mem_ball_diskAreaMeasure.mono fun w hw ↦ by
          dsimp only
          rw [reproducingKernel_one_apply hrz hw, star_harmonicBergmanKernel, mul_comm,
            DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hw]
      rw [integral_congr_ae hae, hrep,
        DiskMeasureHarmonicBergmanSpace.mkOfHarmonicOnNhd_apply_of_mem _ _ _ _ _ hrz]
      congr 1; push_cast; ring
    have hcov : ∫ ζ in ball (0 : ℂ) r, f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure =
        ((r ^ 2 : ℝ) : ℂ) *
          ∫ w, f ((r : ℂ) * w) * harmonicBergmanKernel ((r : ℂ) * z) w ∂diskAreaMeasure := by
      rw [setIntegral_diskAreaMeasure_eq isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left (ball_subset_ball hr1.le), integral_diskAreaMeasure_eq]
      have hφ_img : (fun w : ℂ ↦ (r : ℂ) * w) '' ball (0 : ℂ) 1 = ball (0 : ℂ) r := by
        ext ζ; constructor
        · rintro ⟨w, hw, rfl⟩
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr0.le]
          exact mul_lt_of_lt_one_right hr0 (mem_ball_zero_iff.mp hw)
        · intro hζ
          refine ⟨((r : ℂ)⁻¹ * ζ), ?_, by field_simp [ofReal_ne_zero.mpr hr0.ne']⟩
          rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le,
            inv_mul_lt_iff₀ hr0, mul_one]
          exact mem_ball_zero_iff.mp hζ
      have hchange := TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
        (f := fun w : ℂ ↦ (r : ℂ) * w) (s := ball (0 : ℂ) 1)
        (fun w _ ↦ (differentiableAt_const _).mul differentiableAt_id) isOpen_ball.measurableSet
        (fun w₁ _ w₂ _ h ↦ mul_left_cancel₀ (ofReal_ne_zero.mpr hr0.ne') h)
        (fun ζ ↦ f ζ * harmonicBergmanKernel z ζ)
      rw [hφ_img] at hchange
      rw [hchange]
      have hderiv : ∀ w : ℂ, ‖deriv (fun u : ℂ ↦ (r : ℂ) * u) w‖ ^ 2 = r ^ 2 := fun w ↦ by
        rw [deriv_const_mul_id, Complex.norm_of_nonneg hr0.le]
      have hkern : ∀ w : ℂ, harmonicBergmanKernel z ((r : ℂ) * w) =
          harmonicBergmanKernel ((r : ℂ) * z) w := fun w ↦ by
        simp only [harmonicBergmanKernel_eq_inv_sq, star_mul', Complex.star_def, conj_ofReal]
        ring
      simp_rw [hderiv, hkern, integral_smul]
      rw [Complex.real_smul, Complex.real_smul, Complex.real_smul]; ring
    rw [hcov, hrep_eq]
  set rseq : ℕ → ℝ := fun n ↦ 1 - ((n : ℝ) + 2)⁻¹
  have hr_pos : ∀ n, 0 < rseq n := fun n ↦ by
    dsimp [rseq]; have : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); linarith
  have hr_lt : ∀ n, rseq n < 1 := fun n ↦ by
    dsimp [rseq]; have : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := inv_pos.mpr (by positivity); linarith
  have hr_mono : Monotone fun n ↦ ball (0 : ℂ) (rseq n) := fun m n hmn ↦
    ball_subset_ball (by
      dsimp [rseq]
      have hle : ((n : ℝ) + 2)⁻¹ ≤ ((m : ℝ) + 2)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
      linarith)
  have hprod_int : Integrable (fun ζ ↦ f ζ * harmonicBergmanKernel z ζ) diskAreaMeasure := by
    have hsm : AEStronglyMeasurable (fun ζ ↦ f ζ * harmonicBergmanKernel z ζ) diskAreaMeasure :=
      hint.aestronglyMeasurable.mul (aestronglyMeasurable_diskAreaMeasure_of_continuousOn
        (harmonicOnNhd_harmonicBergmanKernel hz).continuousOn)
    refine (hint.norm.const_mul (2 * (1 - ‖z‖)⁻¹ ^ 2 + 1)).mono' hsm ?_
    filter_upwards [ae_mem_ball_diskAreaMeasure] with ζ hζ
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_harmonicBergmanKernel_le hz hζ) (norm_nonneg _)
  have hUnion : (⋃ n, ball (0 : ℂ) (rseq n)) = ball (0 : ℂ) 1 := by
    ext ζ; simp only [mem_iUnion, mem_ball_zero_iff]
    constructor
    · rintro ⟨n, hn⟩; exact hn.trans (hr_lt n)
    · intro hζ
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - ‖ζ‖))
      refine ⟨n, ?_⟩
      dsimp [rseq]
      have h1ζ : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ
      have hlt : ((n : ℝ) + 2)⁻¹ < 1 - ‖ζ‖ := by
        rw [← one_div]; exact (one_div_lt h1ζ (by positivity)).mp (by linarith)
      linarith
  have htend_lhs : Tendsto (fun n ↦ ∫ ζ in ball (0 : ℂ) (rseq n),
      f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure) atTop
      (𝓝 (∫ ζ, f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure)) := by
    have h1 := MeasureTheory.tendsto_setIntegral_of_monotone
      (fun _ ↦ isOpen_ball.measurableSet) hr_mono hprod_int.integrableOn
    rw [hUnion] at h1
    have heq_all : ∫ ζ in ball (0 : ℂ) 1, f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure =
        ∫ ζ, f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure := by
      rw [← integral_indicator isOpen_ball.measurableSet]
      exact integral_congr_ae (ae_mem_ball_diskAreaMeasure.mono fun ζ hζ ↦
        Set.indicator_of_mem hζ _)
    rwa [heq_all] at h1
  have hr_lim : Tendsto rseq atTop (𝓝 (1 : ℝ)) := by
    have h0' : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rseq] using tendsto_const_nhds.sub h0'
  have htend_rhs : Tendsto (fun n ↦ ((rseq n ^ 2 : ℝ) : ℂ) * f ((rseq n ^ 2 : ℝ) * z)) atTop
      (𝓝 (f z)) := by
    have hr2 : Tendsto (fun n ↦ (rseq n ^ 2 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      simpa using hr_lim.pow 2
    have harg : Tendsto (fun n ↦ ((rseq n ^ 2 : ℝ) : ℂ) * z) atTop (𝓝 z) := by
      simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr2).mul tendsto_const_nhds
    have hf_cont : ContinuousAt f z := (hf z hz).1.continuousAt
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp hr2).mul
      (hf_cont.tendsto.comp harg)
  have heq_n : ∀ n, ∫ ζ in ball (0 : ℂ) (rseq n),
      f ζ * harmonicBergmanKernel z ζ ∂diskAreaMeasure =
      ((rseq n ^ 2 : ℝ) : ℂ) * f ((rseq n ^ 2 : ℝ) * z) := fun n ↦
    hstep_r (rseq n) (hr_pos n) (hr_lt n)
  simp_rw [heq_n] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

end ExplicitKernels

end Complex
