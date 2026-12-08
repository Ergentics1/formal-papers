/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.LogarithmicPotential.Extended
public import PaperLib.Analysis.Complex.LogarithmicPotential.SpecialMeasures
public import PaperLib.Analysis.Complex.MeasureCauchyTransform.PolynomialZero

import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Dirac

/-!
# Global Continuity, Rescaled Arcsine Envelopes, and Weak-`*` $n$-th Root Asymptotics

Global continuity and quadratic root formula for the equilibrium arcsine potential
`logPotential equilibriumArcsineMeasure`, affine pushforward rescalings `rescaledArcsineMeasure`,
their uniform logarithmic envelopes and small-scale limits, finiteness and attainment of the minimum
of extended logarithmic potentials on `[-1, 1]`, and general weak-`*` $n$-th root asymptotics for
compactly rooted polynomials on `[-1, 1]`.

## Main declarations

* `Complex.joukowskyOuterRadius`, `MeasureTheory.logPotential_equilibriumArcsineMeasure_eq`,
  `MeasureTheory.continuous_logPotential_equilibriumArcsineMeasure`,
  `MeasureTheory.instNullSingletonClassEquilibriumArcsineMeasure`,
  `MeasureTheory.integrable_neg_log_norm_sub_equilibriumArcsineMeasure`
* `MeasureTheory.rescaledArcsineMeasure`, `MeasureTheory.logPotential_rescaledArcsineMeasure`,
  `MeasureTheory.logPotential_rescaledArcsineMeasure_le`,
  `MeasureTheory.tendsto_logPotential_rescaledArcsineMeasure`,
  `MeasureTheory.neg_log_max_le_logPotential_rescaledArcsineMeasure`
* `MeasureTheory.lintegral_extLogPosKernel_le_two`,
  `MeasureTheory.exists_isMinOn_extLogPotentialℂ_Icc`,
  `MeasureTheory.exists_isMinOn_extLogPotential_Icc`,
  `MeasureTheory.tendsto_inv_mul_log_sSup_norm_eval`,
  `MeasureTheory.tendsto_inv_mul_log_sSup_abs_eval_of_real`
-/

@[expose] public section

open Filter MeasureTheory Metric PaperLib.MeasureCauchyTransform Polynomial ProbabilityTheory Set
  Topology
open scoped BigOperators ENNReal NNReal Real BoundedContinuousFunction CompactlySupported

/-! ### Part 1: Global continuity of the equilibrium arcsine logarithmic potential -/

namespace Complex

/-- The outer Joukowsky modulus $R(z) = s(z) + \sqrt{s(z)^2 - 1} \ge 1$ associated with
$s(z) = (\|z + 1\| + \|z - 1\|) / 2$, equal to $\max(|w_1|, |w_2|)$ for the roots of
$T^2 - 2 z T + 1$. -/
noncomputable def joukowskyOuterRadius (z : ℂ) : ℝ :=
  let s : ℝ := (‖z + 1‖ + ‖z - 1‖) / 2
  s + Real.sqrt (s ^ 2 - 1)

/-- Definitional unfolding of `Complex.joukowskyOuterRadius`. -/
theorem joukowskyOuterRadius_def (z : ℂ) : joukowskyOuterRadius z =
    ((‖z + 1‖ + ‖z - 1‖) / 2) + Real.sqrt (((‖z + 1‖ + ‖z - 1‖) / 2) ^ 2 - 1) := rfl

private lemma one_le_half_norm_add_norm_sub (z : ℂ) : 1 ≤ (‖z + 1‖ + ‖z - 1‖) / 2 := by
  have h2 : (2 : ℝ) ≤ ‖z + 1‖ + ‖z - 1‖ := by
    calc (2 : ℝ) = ‖(2 : ℂ)‖ := by simp
      _ = ‖(z + 1) - (z - 1)‖ := by ring_nf
      _ ≤ ‖z + 1‖ + ‖z - 1‖ := norm_sub_le _ _
  linarith

/-- Lower bound `1 ≤ joukowskyOuterRadius z` for every `z : ℂ`. -/
theorem one_le_joukowskyOuterRadius (z : ℂ) : 1 ≤ joukowskyOuterRadius z := by
  rw [joukowskyOuterRadius_def]
  linarith [one_le_half_norm_add_norm_sub z,
    Real.sqrt_nonneg (((‖z + 1‖ + ‖z - 1‖) / 2) ^ 2 - 1)]

/-- Positivity `0 < joukowskyOuterRadius z` for every `z : ℂ`. -/
theorem joukowskyOuterRadius_pos (z : ℂ) : 0 < joukowskyOuterRadius z :=
  zero_lt_one.trans_le (one_le_joukowskyOuterRadius z)

/-- Global continuity of `Complex.joukowskyOuterRadius` on `ℂ`. -/
@[fun_prop]
theorem continuous_joukowskyOuterRadius : Continuous joukowskyOuterRadius := by
  unfold joukowskyOuterRadius
  fun_prop

/-- Exact focal-distance identity `‖w‖ + ‖w‖⁻¹ = ‖z + 1‖ + ‖z - 1‖` whenever `w ≠ 0` and
`joukowsky w = z`. -/
theorem norm_add_norm_inv_eq_of_joukowsky_eq {w z : ℂ} (hw : w ≠ 0) (hz : joukowsky w = z) :
    ‖w‖ + ‖w‖⁻¹ = ‖z + 1‖ + ‖z - 1‖ := by
  let ζ : ℂ := exp (log w / 2)
  have hζ_ne : ζ ≠ 0 := exp_ne_zero _
  have hζ2 : ζ ^ 2 = w := by
    rw [sq, ← exp_add, add_halves, exp_log hw]
  have hz_eq : (w + w⁻¹) / 2 = z := by rwa [joukowsky_def] at hz
  have hp : (ζ + ζ⁻¹) ^ 2 = 2 * (z + 1) := by
    rw [← hz_eq, ← hζ2]; field_simp [hζ_ne]; ring
  have hm : (ζ - ζ⁻¹) ^ 2 = 2 * (z - 1) := by
    rw [← hz_eq, ← hζ2]; field_simp [hζ_ne]; ring
  have hpara : ‖ζ + ζ⁻¹‖ ^ 2 + ‖ζ - ζ⁻¹‖ ^ 2 = 2 * (‖ζ‖ ^ 2 + ‖ζ⁻¹‖ ^ 2) := by
    simpa only [← normSq_eq_norm_sq] using by
      rw [normSq_add, normSq_sub]; ring
  have hp_norm : ‖ζ + ζ⁻¹‖ ^ 2 = 2 * ‖z + 1‖ := by
    rw [← norm_pow, hp, norm_mul, norm_ofNat]
  have hm_norm : ‖ζ - ζ⁻¹‖ ^ 2 = 2 * ‖z - 1‖ := by
    rw [← norm_pow, hm, norm_mul, norm_ofNat]
  have hζ_norm : ‖ζ‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hζ2]
  have hζ_inv_norm : ‖ζ⁻¹‖ ^ 2 = ‖w‖⁻¹ := by rw [norm_inv, inv_pow, hζ_norm]
  linarith

/-- Whenever `1 ≤ ‖w‖` and `joukowsky w = z`, `joukowskyOuterRadius z = ‖w‖`. -/
theorem joukowskyOuterRadius_eq_norm_of_one_le {w z : ℂ} (hw : 1 ≤ ‖w‖)
    (hz : joukowsky w = z) : joukowskyOuterRadius z = ‖w‖ := by
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hne : w ≠ 0 := norm_pos_iff.mp hw0
  have hsum := norm_add_norm_inv_eq_of_joukowsky_eq hne hz
  have hs : (‖z + 1‖ + ‖z - 1‖) / 2 = (‖w‖ + ‖w‖⁻¹) / 2 := by rw [← hsum]
  have hdiff_nn : 0 ≤ (‖w‖ - ‖w‖⁻¹) / 2 := by
    have hinv_le : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw
    linarith
  have hsq : ((‖w‖ + ‖w‖⁻¹) / 2) ^ 2 - 1 = ((‖w‖ - ‖w‖⁻¹) / 2) ^ 2 := by
    field_simp [hw0.ne']; ring
  rw [joukowskyOuterRadius_def, hs, hsq, Real.sqrt_sq hdiff_nn]
  ring

private lemma joukowsky_eq_of_quadratic_root {z w : ℂ} (hw : w ^ 2 - 2 * z * w + 1 = 0) :
    w ≠ 0 ∧ joukowsky w = z := by
  have hw_ne : w ≠ 0 := by
    rintro rfl
    norm_num at hw
  refine ⟨hw_ne, ?_⟩
  rw [joukowsky_def]
  field_simp [hw_ne]
  linear_combination hw

/-- Every root `w` of $w^2 - 2 z w + 1 = 0$ satisfies `‖w‖ ≤ joukowskyOuterRadius z`. -/
theorem norm_le_joukowskyOuterRadius_of_quadratic {z w : ℂ} (hw : w ^ 2 - 2 * z * w + 1 = 0) :
    ‖w‖ ≤ joukowskyOuterRadius z := by
  obtain ⟨hw_ne, hJw⟩ := joukowsky_eq_of_quadratic_root hw
  rcases le_or_gt 1 ‖w‖ with hw1 | hw1
  · rw [joukowskyOuterRadius_eq_norm_of_one_le hw1 hJw]
  · exact hw1.le.trans (one_le_joukowskyOuterRadius z)

/-- Existence of a root $w$ of $w^2 - 2 z w + 1 = 0$ with `‖w‖ = joukowskyOuterRadius z`. -/
theorem exists_quadratic_root_norm_eq_joukowskyOuterRadius (z : ℂ) :
    ∃ w : ℂ, w ^ 2 - 2 * z * w + 1 = 0 ∧ ‖w‖ = joukowskyOuterRadius z := by
  obtain ⟨w, hw1, hJw⟩ := exists_one_le_norm_joukowsky_eq z
  have hw_ne : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw1)
  refine ⟨w, ?_, (joukowskyOuterRadius_eq_norm_of_one_le hw1 hJw).symm⟩
  rw [joukowsky_def] at hJw
  calc w ^ 2 - 2 * z * w + 1
      = w * ((w + w⁻¹) - 2 * z) := by field_simp [hw_ne]; ring
    _ = 0 := by rw [show (w + w⁻¹) - 2 * z = 2 * ((w + w⁻¹) / 2 - z) by ring, hJw, sub_self,
        mul_zero, mul_zero]

/-- If $T^2 - 2 z T + 1 = (T - w_1)(T - w_2)$, then
$\max(\|w_1\|, \|w_2\|) = \mathrm{joukowskyOuterRadius}(z)$. -/
theorem joukowskyOuterRadius_eq_max_root_norm {z w₁ w₂ : ℂ}
    (hfac : X ^ 2 - C (2 * z) * X + 1 = (X - C w₁) * (X - C w₂)) :
    max ‖w₁‖ ‖w₂‖ = joukowskyOuterRadius z := by
  have heval (u : ℂ) : u ^ 2 - 2 * z * u + 1 = (u - w₁) * (u - w₂) := by
    simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] using
      congrArg (fun P : ℂ[X] ↦ P.eval u) hfac
  have hr1 : w₁ ^ 2 - 2 * z * w₁ + 1 = 0 := by rw [heval w₁, sub_self, zero_mul]
  have hr2 : w₂ ^ 2 - 2 * z * w₂ + 1 = 0 := by rw [heval w₂, sub_self, mul_zero]
  refine le_antisymm
    (max_le (norm_le_joukowskyOuterRadius_of_quadratic hr1)
      (norm_le_joukowskyOuterRadius_of_quadratic hr2)) ?_
  obtain ⟨w, hw_root, hw_norm⟩ := exists_quadratic_root_norm_eq_joukowskyOuterRadius z
  have hprod : (w - w₁) * (w - w₂) = 0 := by rw [← heval w, hw_root]
  rcases mul_eq_zero.mp hprod with h | h
  · rw [sub_eq_zero.mp h] at hw_norm
    exact hw_norm.symm.trans_le (le_max_left _ _)
  · rw [sub_eq_zero.mp h] at hw_norm
    exact hw_norm.symm.trans_le (le_max_right _ _)

end Complex

namespace MeasureTheory

/-- Global formula $U^{\mu_{\mathrm{arcsine}}}(z) = \log 2 - \log R(z)$ valid everywhere on `ℂ`. -/
theorem logPotential_equilibriumArcsineMeasure_eq (z : ℂ) :
    logPotential equilibriumArcsineMeasure z =
      Real.log 2 - Real.log (Complex.joukowskyOuterRadius z) := by
  obtain ⟨w, hw1, hJw⟩ := Complex.exists_one_le_norm_joukowsky_eq z
  conv_lhs => rw [← hJw]
  rw [logPotential_equilibriumArcsineMeasure_joukowsky hw1,
    Complex.joukowskyOuterRadius_eq_norm_of_one_le hw1 hJw]

/-- Quadratic-root presentation: if $T^2 - 2 z T + 1 = (T - w_1)(T - w_2)$, then
$U^{\mu_{\mathrm{arcsine}}}(z) = \log 2 - \log \max(\|w_1\|, \|w_2\|)$. -/
theorem logPotential_equilibriumArcsineMeasure_eq_max_roots {z w₁ w₂ : ℂ}
    (hfac : X ^ 2 - C (2 * z) * X + 1 = (X - C w₁) * (X - C w₂)) :
    logPotential equilibriumArcsineMeasure z = Real.log 2 - Real.log (max ‖w₁‖ ‖w₂‖) := by
  rw [logPotential_equilibriumArcsineMeasure_eq, Complex.joukowskyOuterRadius_eq_max_root_norm hfac]

/-- Global continuity of $U^{\mu_{\mathrm{arcsine}}}$ on `ℂ`
(`\label{thm:arcsine-potential-continuity-rescaled}(i)`). -/
@[fun_prop]
theorem continuous_logPotential_equilibriumArcsineMeasure :
    Continuous (logPotential equilibriumArcsineMeasure) := by
  have heq : logPotential equilibriumArcsineMeasure =
      fun z : ℂ ↦ Real.log 2 - Real.log (Complex.joukowskyOuterRadius z) :=
    funext logPotential_equilibriumArcsineMeasure_eq
  rw [heq]
  refine continuous_const.sub (Continuous.log Complex.continuous_joukowskyOuterRadius fun z ↦ ?_)
  exact (Complex.joukowskyOuterRadius_pos z).ne'

/-- Singletons have `equilibriumArcsineMeasure`-measure zero. -/
theorem equilibriumArcsineMeasure_singleton (t : ℝ) : equilibriumArcsineMeasure {t} = 0 := by
  rw [equilibriumArcsineMeasure_eq_withDensity, withDensity_apply _ (measurableSet_singleton t)]
  have h0 : (volume.restrict (Set.Ioc (-1 : ℝ) 1)).restrict {t} = 0 := Measure.restrict_singleton'
  simp [h0]

/-- `ProbabilityTheory.equilibriumArcsineMeasure` assigns measure zero to every singleton. -/
instance instNullSingletonClassEquilibriumArcsineMeasure :
    NullSingletonClass equilibriumArcsineMeasure :=
  ⟨equilibriumArcsineMeasure_singleton⟩

/-- Presentation of `equilibriumArcsineMeasure` as the cosine pushforward of normalized Lebesgue
measure on `(0, π]`. -/
theorem equilibriumArcsineMeasure_eq_map_cos :
    equilibriumArcsineMeasure =
      ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).map Real.cos := by
  have hfin_src : IsFiniteMeasure
      ((ENNReal.ofReal Real.pi)⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) Real.pi)) := by
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.one_lt_top
  have hfin_map : IsFiniteMeasure
      (((ENNReal.ofReal Real.pi)⁻¹ •
        volume.restrict (Set.Ioc (0 : ℝ) Real.pi)).map Real.cos) :=
    @Measure.isFiniteMeasure_map _ _ _ _ _ hfin_src Real.cos
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  rw [integral_map Real.continuous_cos.measurable.aemeasurable
      f.continuous.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul,
    ← intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_equilibriumArcsineMeasure_eq_integral_cos]

/-- For every $z \in \mathbb{C}$, $t \mapsto -\log \|z - t\|$ is integrable against
`equilibriumArcsineMeasure`. -/
theorem integrable_neg_log_norm_sub_equilibriumArcsineMeasure (z : ℂ) :
    Integrable (fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖) equilibriumArcsineMeasure := by
  obtain ⟨w, hw1, hJw⟩ := Complex.exists_one_le_norm_joukowsky_eq z
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have hw_ne : w ≠ 0 := norm_pos_iff.mp hw0
  have hfac (θ : ℝ) : z - (Real.cos θ : ℂ) =
      (circleMap 0 1 θ - w) * (circleMap 0 1 (-θ) - w) / (2 * w) := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [← hJw, Complex.joukowsky_def,
      show circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) by simp [circleMap],
      show circleMap 0 1 (-θ) = Complex.exp (-((θ : ℂ) * Complex.I)) by simp [circleMap],
      Complex.ofReal_cos, Complex.cos, neg_mul]
    field_simp [hw_ne]
    linear_combination -hexp
  have hint_pos : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 θ - w‖)
      volume 0 (2 * Real.pi) := circleIntegrable_log_norm_sub_const 1
  have hint_neg : IntervalIntegrable (fun θ : ℝ ↦ Real.log ‖circleMap 0 1 (-θ) - w‖)
      volume 0 (2 * Real.pi) := by
    have hcomp := hint_pos.comp_sub_left (2 * Real.pi)
    rw [sub_zero, sub_self] at hcomp
    exact hcomp.symm.congr fun θ _ ↦ by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, periodic_circleMap 0 1 (-θ)]
  have hae_exp (s : ℝ → ℝ) (hs : ∀ x, s (s x) = x) :
      ∀ᵐ θ : ℝ ∂volume, circleMap 0 1 (s θ) - w ≠ 0 := by
    rw [ae_iff]
    refine measure_mono_null (t := Set.range fun k : ℤ ↦ s (w.arg + 2 * Real.pi * k))
      (fun θ hθ ↦ ?_) ((Set.countable_range _).measure_zero volume)
    have heq : Complex.exp ((s θ : ℂ) * Complex.I) = w := by
      simpa [circleMap] using sub_eq_zero.mp (not_not.mp hθ)
    have hnw : ‖w‖ = 1 := by rw [← heq, Complex.norm_exp_ofReal_mul_I]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (heq.trans (by simpa [hnw] using Complex.norm_mul_exp_arg_mul_I w :
        Complex.exp ((w.arg : ℂ) * Complex.I) = w).symm)
    have hseq : s θ = w.arg + 2 * Real.pi * k := Complex.ofReal_injective
      (mul_right_cancel₀ Complex.I_ne_zero (by push_cast; linear_combination hk))
    exact ⟨k, by dsimp only; rw [← hseq, hs]⟩
  have hae_eq : (fun θ : ℝ ↦ -Real.log ‖z - (Real.cos θ : ℂ)‖) =ᵐ[volume]
      fun θ : ℝ ↦ Real.log 2 + Real.log ‖w‖ - Real.log ‖circleMap 0 1 θ - w‖ -
        Real.log ‖circleMap 0 1 (-θ) - w‖ := by
    filter_upwards [hae_exp (fun x ↦ x) fun _ ↦ rfl, hae_exp Neg.neg neg_neg] with θ h1 h2
    rw [hfac θ, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
      Real.log_div (mul_pos (norm_pos_iff.mpr h1) (norm_pos_iff.mpr h2)).ne'
        (mul_pos two_pos hw0).ne',
      Real.log_mul (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2),
      Real.log_mul two_ne_zero hw0.ne']
    ring
  have hint_full : IntervalIntegrable
      (fun θ : ℝ ↦ -Real.log ‖z - (Real.cos θ : ℂ)‖) volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_const.sub hint_pos).sub hint_neg).congr_ae (ae_restrict_of_ae hae_eq.symm)
  have hint_pi : IntervalIntegrable
      (fun θ : ℝ ↦ -Real.log ‖z - (Real.cos θ : ℂ)‖) volume 0 Real.pi :=
    hint_full.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc_of_le Real.pi_pos.le (by linarith [Real.pi_pos])))
  have hint_on : IntegrableOn (fun θ : ℝ ↦ -Real.log ‖z - (Real.cos θ : ℂ)‖)
      (Set.Ioc (0 : ℝ) Real.pi) volume := by
    rwa [← intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  rw [equilibriumArcsineMeasure_eq_map_cos, integrable_map_measure
    (by fun_prop : Measurable fun t : ℝ ↦ -Real.log ‖z - (t : ℂ)‖).aestronglyMeasurable
    Real.continuous_cos.measurable.aemeasurable]
  exact hint_on.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')

private lemma ae_ofReal_ne_of_nullSingleton (μ : Measure ℝ) [NullSingletonClass μ] (z : ℂ) :
    ∀ᵐ t : ℝ ∂μ, z ≠ (t : ℂ) := by
  rcases eq_or_ne z.im 0 with him | him
  · have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
    filter_upwards [Measure.ae_ne μ z.re] with t ht heq
    exact ht (Complex.ofReal_injective (heq.symm.trans hz.symm))
  · exact Eventually.of_forall fun t heq ↦ him (by rw [heq]; simp)

/-- Identification of the extended and Bochner potentials for `equilibriumArcsineMeasure`
everywhere on `ℂ`. -/
theorem extLogPotential_equilibriumArcsineMeasure_eq (z : ℂ) :
    extLogPotential equilibriumArcsineMeasure z =
      (logPotential equilibriumArcsineMeasure z : EReal) :=
  extLogPotential_eq_coe_logPotential_of_integrable isCompact_Icc
    equilibriumArcsineMeasure_compl_Icc
    (ae_ofReal_ne_of_nullSingleton equilibriumArcsineMeasure z)
    (integrable_neg_log_norm_sub_equilibriumArcsineMeasure z)

/-! ### Part 2: Rescaled arcsine measures and uniform logarithmic envelopes -/

/-- The affine pushforward $\omega_{c,\delta}$ of `equilibriumArcsineMeasure` under
$t \mapsto c + \delta t$. -/
noncomputable def rescaledArcsineMeasure (c δ : ℝ) : Measure ℝ :=
  equilibriumArcsineMeasure.map (fun t : ℝ ↦ c + δ * t)

/-- Definitional unfolding of `MeasureTheory.rescaledArcsineMeasure`. -/
theorem rescaledArcsineMeasure_def (c δ : ℝ) :
    rescaledArcsineMeasure c δ = equilibriumArcsineMeasure.map (fun t : ℝ ↦ c + δ * t) := rfl

/-- `MeasureTheory.rescaledArcsineMeasure c δ` is a Borel probability measure on `ℝ`. -/
noncomputable instance instIsProbabilityMeasureRescaledArcsineMeasure (c δ : ℝ) :
    IsProbabilityMeasure (rescaledArcsineMeasure c δ) := by
  rw [rescaledArcsineMeasure_def]
  infer_instance

/-- For `0 ≤ δ`, `rescaledArcsineMeasure c δ` is supported on `[c - δ, c + δ]`. -/
theorem rescaledArcsineMeasure_compl_Icc (c : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    rescaledArcsineMeasure c δ (Set.Icc (c - δ) (c + δ))ᶜ = 0 := by
  rw [rescaledArcsineMeasure_def,
    Measure.map_apply (by fun_prop : Measurable fun t : ℝ ↦ c + δ * t)
      isClosed_Icc.isOpen_compl.measurableSet]
  refine measure_mono_null (t := (Set.Icc (-1 : ℝ) 1)ᶜ) ?_ equilibriumArcsineMeasure_compl_Icc
  intro t ht hmem
  apply ht
  simp only [Set.mem_Icc]
  exact ⟨by nlinarith [hmem.1], by nlinarith [hmem.2]⟩

/-- Singletons have `rescaledArcsineMeasure c δ`-measure zero whenever `δ ≠ 0`. -/
theorem rescaledArcsineMeasure_singleton (c : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (y : ℝ) :
    rescaledArcsineMeasure c δ {y} = 0 := by
  rw [rescaledArcsineMeasure_def,
    Measure.map_apply (by fun_prop : Measurable fun t : ℝ ↦ c + δ * t) (measurableSet_singleton y)]
  have hpre : (fun t : ℝ ↦ c + δ * t) ⁻¹' {y} = {(y - c) / δ} := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> intro h
    · field_simp [hδ]; linarith
    · rw [h]; field_simp [hδ]; ring
  rw [hpre]
  exact equilibriumArcsineMeasure_singleton _

/-- For `δ ≠ 0`, `rescaledArcsineMeasure c δ` assigns measure zero to every singleton. -/
theorem nullSingletonClass_rescaledArcsineMeasure (c : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    NullSingletonClass (rescaledArcsineMeasure c δ) :=
  ⟨rescaledArcsineMeasure_singleton c hδ⟩

/-- Integrability of `x ↦ -Real.log ‖z - (x : ℂ)‖` against `rescaledArcsineMeasure c δ`
(`0 < δ`). -/
theorem integrable_neg_log_norm_sub_rescaledArcsineMeasure (c : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (z : ℂ) :
    Integrable (fun x : ℝ ↦ -Real.log ‖z - (x : ℂ)‖) (rescaledArcsineMeasure c δ) := by
  rw [rescaledArcsineMeasure_def, integrable_map_measure
    (by fun_prop : Measurable fun x : ℝ ↦ -Real.log ‖z - (x : ℂ)‖).aestronglyMeasurable
    (by fun_prop : Measurable fun t : ℝ ↦ c + δ * t).aemeasurable]
  set w : ℂ := (z - (c : ℂ)) / (δ : ℂ)
  have hint : Integrable (fun t : ℝ ↦ -Real.log δ + -Real.log ‖w - (t : ℂ)‖)
      equilibriumArcsineMeasure :=
    (integrable_const (-Real.log δ)).add (integrable_neg_log_norm_sub_equilibriumArcsineMeasure w)
  refine hint.congr ?_
  filter_upwards [ae_ofReal_ne_of_nullSingleton equilibriumArcsineMeasure w] with t hwt
  have hsub : z - ((c + δ * t : ℝ) : ℂ) = (δ : ℂ) * (w - (t : ℂ)) := by
    dsimp only [w]
    push_cast
    field_simp [hδ.ne']
    ring
  dsimp only [Function.comp_apply]
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
    Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwt))]
  ring

/-- Affine scaling identity for `logPotential (rescaledArcsineMeasure c δ)` (`0 < δ`):
$U^{\omega_{c,\delta}}(z) = -\log\delta + U^{\mu_{\mathrm{arcsine}}}((z - c) / \delta)$
(`\label{thm:arcsine-potential-continuity-rescaled}(ii)`). -/
theorem logPotential_rescaledArcsineMeasure (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    logPotential (rescaledArcsineMeasure c δ) z =
      -Real.log δ + logPotential equilibriumArcsineMeasure ((z - (c : ℂ)) / (δ : ℂ)) := by
  set w : ℂ := (z - (c : ℂ)) / (δ : ℂ)
  rw [logPotential_def, rescaledArcsineMeasure_def,
    integral_map (by fun_prop : Measurable fun t : ℝ ↦ c + δ * t).aemeasurable
      (by fun_prop : Measurable fun x : ℝ ↦ -Real.log ‖z - (x : ℂ)‖).aestronglyMeasurable]
  have hae : (fun t : ℝ ↦ -Real.log ‖z - ((c + δ * t : ℝ) : ℂ)‖) =ᵐ[equilibriumArcsineMeasure]
      fun t : ℝ ↦ -Real.log δ + -Real.log ‖w - (t : ℂ)‖ := by
    filter_upwards [ae_ofReal_ne_of_nullSingleton equilibriumArcsineMeasure w] with t hwt
    have hsub : z - ((c + δ * t : ℝ) : ℂ) = (δ : ℂ) * (w - (t : ℂ)) := by
      dsimp only [w]; push_cast; field_simp [hδ.ne']; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
      Real.log_mul hδ.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwt))]
    ring
  rw [integral_congr_ae hae, integral_add (integrable_const _)
    (integrable_neg_log_norm_sub_equilibriumArcsineMeasure w), integral_const]
  simp [smul_eq_mul, logPotential_def]

/-- Global continuity of $U^{\omega_{c,\delta}}$ on `ℂ` (`0 < δ`). -/
@[fun_prop]
theorem continuous_logPotential_rescaledArcsineMeasure (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (logPotential (rescaledArcsineMeasure c δ)) := by
  have heq : logPotential (rescaledArcsineMeasure c δ) =
      fun z : ℂ ↦ -Real.log δ +
        logPotential equilibriumArcsineMeasure ((z - (c : ℂ)) / (δ : ℂ)) :=
    funext (logPotential_rescaledArcsineMeasure c hδ)
  rw [heq]
  exact continuous_const.add
    (continuous_logPotential_equilibriumArcsineMeasure.comp (by fun_prop))

/-- Uniform logarithmic upper envelope
$U^{\omega_{c,\delta}}(z) \le \log 4 - \log \|z - x_0\|$ whenever `0 < δ`, `|c - x₀| ≤ δ`, and
`z ≠ x₀` (`\label{thm:arcsine-potential-continuity-rescaled}(ii)`). -/
theorem logPotential_rescaledArcsineMeasure_le {c δ x₀ : ℝ} (hδ : 0 < δ)
    (hc : |c - x₀| ≤ δ) {z : ℂ} (hz : z ≠ (x₀ : ℂ)) :
    logPotential (rescaledArcsineMeasure c δ) z ≤ Real.log 4 - Real.log ‖z - (x₀ : ℂ)‖ := by
  obtain ⟨w, hw1, hJw⟩ := Complex.exists_one_le_norm_joukowsky_eq ((z - (c : ℂ)) / (δ : ℂ))
  have hw0 : 0 < ‖w‖ := zero_lt_one.trans_le hw1
  have h1 : δ ≤ δ * ‖w‖ := le_mul_of_one_le_right hδ.le hw1
  have h2 : ‖z - (c : ℂ)‖ ≤ δ * ‖w‖ := by
    have hnorm_J : ‖(z - (c : ℂ)) / (δ : ℂ)‖ ≤ ‖w‖ := by
      rw [← hJw, Complex.joukowsky_def, norm_div, Complex.norm_ofNat]
      have hinv_le : ‖w⁻¹‖ ≤ ‖w‖ := by
        rw [norm_inv]
        exact (inv_le_one_of_one_le₀ hw1).trans hw1
      linarith [norm_add_le w w⁻¹]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ,
      div_le_iff₀ hδ] at hnorm_J
    linarith
  have htri : ‖z - (x₀ : ℂ)‖ ≤ 2 * (δ * ‖w‖) := by
    have hcx : ‖(c : ℂ) - (x₀ : ℂ)‖ = |c - x₀| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc ‖z - (x₀ : ℂ)‖ = ‖(z - (c : ℂ)) + ((c : ℂ) - (x₀ : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - (x₀ : ℂ)‖ := norm_add_le _ _
      _ ≤ δ * ‖w‖ + δ := by linarith
      _ ≤ 2 * (δ * ‖w‖) := by linarith
  have hzx_pos : 0 < ‖z - (x₀ : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hdw_pos : 0 < δ * ‖w‖ := mul_pos hδ hw0
  have hlog_le : Real.log ‖z - (x₀ : ℂ)‖ - Real.log 2 ≤ Real.log (δ * ‖w‖) := by
    rw [← Real.log_div hzx_pos.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_mul hδ.ne' hw0.ne'] at hlog_le
  rw [logPotential_rescaledArcsineMeasure c hδ, ← hJw,
    logPotential_equilibriumArcsineMeasure_joukowsky hw1]
  have hlog4 : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul two_ne_zero two_ne_zero]
  linarith

/-- Pointwise limit $\lim_{\delta \to 0^+} U^{\omega_{c(\delta),\delta}}(z) = -\log\|z - x_0\|$
whenever $c(\delta) \to x_0$ and $z \neq x_0$
(`\label{thm:arcsine-potential-continuity-rescaled}(ii)`). -/
theorem tendsto_logPotential_rescaledArcsineMeasure {c : ℝ → ℝ} {x₀ : ℝ} {z : ℂ}
    (hz : z ≠ (x₀ : ℂ)) (hc : Tendsto c (𝓝[>] 0) (𝓝 x₀)) :
    Tendsto (fun δ : ℝ ↦ logPotential (rescaledArcsineMeasure (c δ) δ) z) (𝓝[>] 0)
      (𝓝 (-Real.log ‖z - (x₀ : ℂ)‖)) := by
  let a : ℝ → ℝ := fun δ ↦ (‖z - (c δ : ℂ) + (δ : ℂ)‖ + ‖z - (c δ : ℂ) - (δ : ℂ)‖) / 2
  let b : ℝ → ℝ := fun δ ↦ a δ + Real.sqrt (a δ ^ 2 - δ ^ 2)
  have hcongr : (fun δ : ℝ ↦ logPotential (rescaledArcsineMeasure (c δ) δ) z) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦ Real.log 2 - Real.log (b δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ_pos : 0 < δ := hδ
    have ha_eq : δ * ((‖(z - (c δ : ℂ)) / (δ : ℂ) + 1‖ +
        ‖(z - (c δ : ℂ)) / (δ : ℂ) - 1‖) / 2) = a δ := by
      have hp : (z - (c δ : ℂ)) / (δ : ℂ) + 1 = (z - (c δ : ℂ) + (δ : ℂ)) / (δ : ℂ) := by
        field_simp [hδ_pos.ne']
      have hm : (z - (c δ : ℂ)) / (δ : ℂ) - 1 = (z - (c δ : ℂ) - (δ : ℂ)) / (δ : ℂ) := by
        field_simp [hδ_pos.ne']
      rw [hp, hm, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ_pos]
      dsimp only [a]
      field_simp [hδ_pos.ne']
    have hb_eq : δ * Complex.joukowskyOuterRadius ((z - (c δ : ℂ)) / (δ : ℂ)) = b δ := by
      rw [Complex.joukowskyOuterRadius_def, mul_add, ha_eq]
      dsimp only [b]
      congr 1
      calc δ * Real.sqrt (((‖(z - (c δ : ℂ)) / (δ : ℂ) + 1‖ +
              ‖(z - (c δ : ℂ)) / (δ : ℂ) - 1‖) / 2) ^ 2 - 1)
          = Real.sqrt (δ ^ 2) * Real.sqrt (((‖(z - (c δ : ℂ)) / (δ : ℂ) + 1‖ +
              ‖(z - (c δ : ℂ)) / (δ : ℂ) - 1‖) / 2) ^ 2 - 1) := by
            rw [Real.sqrt_sq hδ_pos.le]
        _ = Real.sqrt (δ ^ 2 * (((‖(z - (c δ : ℂ)) / (δ : ℂ) + 1‖ +
              ‖(z - (c δ : ℂ)) / (δ : ℂ) - 1‖) / 2) ^ 2 - 1)) :=
            (Real.sqrt_mul (sq_nonneg δ) _).symm
        _ = Real.sqrt (a δ ^ 2 - δ ^ 2) := by
            rw [← ha_eq]; congr 1; ring
    have hR_pos := Complex.joukowskyOuterRadius_pos ((z - (c δ : ℂ)) / (δ : ℂ))
    rw [logPotential_rescaledArcsineMeasure (c δ) hδ_pos, logPotential_equilibriumArcsineMeasure_eq,
      ← hb_eq, Real.log_mul hδ_pos.ne' hR_pos.ne']
    ring
  have hofReal : Tendsto (fun δ : ℝ ↦ (c δ : ℂ)) (𝓝[>] 0) (𝓝 (x₀ : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hc
  have hid : Tendsto (fun δ : ℝ ↦ (δ : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_id).mono_left nhdsWithin_le_nhds
  have ha_lim : Tendsto a (𝓝[>] 0) (𝓝 ‖z - (x₀ : ℂ)‖) := by
    have h1 : Tendsto (fun δ : ℝ ↦ ‖z - (c δ : ℂ) + (δ : ℂ)‖) (𝓝[>] 0)
        (𝓝 ‖z - (x₀ : ℂ) + 0‖) := ((tendsto_const_nhds.sub hofReal).add hid).norm
    have h2 : Tendsto (fun δ : ℝ ↦ ‖z - (c δ : ℂ) - (δ : ℂ)‖) (𝓝[>] 0)
        (𝓝 ‖z - (x₀ : ℂ) - 0‖) := ((tendsto_const_nhds.sub hofReal).sub hid).norm
    simpa only [add_zero, sub_zero, a, add_self_div_two] using (h1.add h2).div_const 2
  have hb_lim : Tendsto b (𝓝[>] 0) (𝓝 (2 * ‖z - (x₀ : ℂ)‖)) := by
    have hsqrt : Tendsto (fun δ : ℝ ↦ Real.sqrt (a δ ^ 2 - δ ^ 2)) (𝓝[>] 0)
        (𝓝 (Real.sqrt (‖z - (x₀ : ℂ)‖ ^ 2 - 0 ^ 2))) :=
      (Real.continuous_sqrt.tendsto _).comp
        ((ha_lim.pow 2).sub ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2))
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_sq (norm_nonneg _)] at hsqrt
    simpa only [b, ← two_mul] using ha_lim.add hsqrt
  have hne0 : 2 * ‖z - (x₀ : ℂ)‖ ≠ 0 :=
    (mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz))).ne'
  have hlog_lim : Tendsto (fun δ : ℝ ↦ Real.log 2 - Real.log (b δ)) (𝓝[>] 0)
      (𝓝 (-Real.log ‖z - (x₀ : ℂ)‖)) := by
    have hlim := (tendsto_const_nhds (x := Real.log 2)).sub (hb_lim.log hne0)
    rwa [Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)),
      sub_add_cancel_left] at hlim
  exact hlog_lim.congr' hcongr.symm

/-- Uniform lower bound $U^{\omega_{c,\delta}}(z) \ge -\log\max(1, R + 2)$ for `‖z‖ ≤ R`,
`|c| ≤ 1`, `0 < δ ≤ 1` (`\label{thm:arcsine-potential-continuity-rescaled}(ii)`). -/
theorem neg_log_max_le_logPotential_rescaledArcsineMeasure {R c δ : ℝ} {z : ℂ}
    (hz : ‖z‖ ≤ R) (hc : |c| ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    -Real.log (max 1 (R + 2)) ≤ logPotential (rescaledArcsineMeasure c δ) z := by
  have hint := integrable_neg_log_norm_sub_rescaledArcsineMeasure c hδ0 z
  have hsupp : rescaledArcsineMeasure c δ (Set.Icc (c - δ) (c + δ))ᶜ = 0 :=
    rescaledArcsineMeasure_compl_Icc c hδ0.le
  have : NullSingletonClass (rescaledArcsineMeasure c δ) :=
    nullSingletonClass_rescaledArcsineMeasure c hδ0.ne'
  have hno : ∀ᵐ x : ℝ ∂rescaledArcsineMeasure c δ, z ≠ (x : ℂ) :=
    ae_ofReal_ne_of_nullSingleton (rescaledArcsineMeasure c δ) z
  calc -Real.log (max 1 (R + 2))
      = ∫ _x : ℝ, -Real.log (max 1 (R + 2)) ∂rescaledArcsineMeasure c δ := by
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
    _ ≤ logPotential (rescaledArcsineMeasure c δ) z := by
        rw [logPotential_def]
        refine integral_mono_ae (integrable_const _) hint ?_
        filter_upwards [mem_ae_iff.mpr hsupp, hno] with x hx hzx
        have hx_abs : |x| ≤ 2 := by
          have hca := abs_le.mp hc
          rw [abs_le]
          constructor <;> linarith [hx.1, hx.2]
        have hnorm_pos : 0 < ‖z - (x : ℂ)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
        have hnorm_le : ‖z - (x : ℂ)‖ ≤ max 1 (R + 2) := by
          have hxC : ‖(x : ℂ)‖ ≤ 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
          calc ‖z - (x : ℂ)‖ ≤ ‖z‖ + ‖(x : ℂ)‖ := norm_sub_le z (x : ℂ)
            _ ≤ R + 2 := add_le_add hz hxC
            _ ≤ max 1 (R + 2) := le_max_right _ _
        exact neg_le_neg (Real.log_le_log hnorm_pos hnorm_le)

/-! ### Part 3: Tonelli kernel bound, attainment of `m₀`, and weak-* nth-root asymptotics -/

/-- Uniform Tonelli bound on the real line:
$\int_{\mathbb{R}} K_+(x, w)\,dx \le 2$ for every $w \in \mathbb{C}$. -/
theorem lintegral_extLogPosKernel_le_two (w : ℂ) :
    ∫⁻ x : ℝ, extLogPosKernel (x : ℂ) w ∂volume ≤ 2 := by
  let u : ℝ := w.re
  let fL : ℝ → ℝ := fun x ↦ -Real.log (u - x)
  let fR : ℝ → ℝ := fun x ↦ -Real.log (x - u)
  have hmeasL : Measurable fun x : ℝ ↦ (Set.Ioo (u - 1) u).indicator
      (fun t ↦ ENNReal.ofReal (fL t)) x :=
    (ENNReal.continuous_ofReal.measurable.comp (by fun_prop)).indicator measurableSet_Ioo
  have hae : ∀ᵐ x : ℝ ∂volume, extLogPosKernel (x : ℂ) w ≤
      (Set.Ioo (u - 1) u).indicator (fun t ↦ ENNReal.ofReal (fL t)) x +
        (Set.Ioo u (u + 1)).indicator (fun t ↦ ENNReal.ofReal (fR t)) x := by
    filter_upwards [Measure.ae_ne volume u] with x hxu
    have hne : (x : ℂ) ≠ w := fun h ↦ hxu (by simpa [u] using congrArg Complex.re h)
    have hre : |x - u| ≤ ‖(x : ℂ) - w‖ := by
      simpa [u] using Complex.abs_re_le_norm ((x : ℂ) - w)
    have hxu_pos : 0 < |x - u| := abs_pos.mpr (sub_ne_zero.mpr hxu)
    have hposlog : log⁺ ‖(x : ℂ) - w‖⁻¹ ≤ log⁺ |x - u|⁻¹ :=
      Real.posLog_le_posLog (by linarith [inv_nonneg.mpr (norm_nonneg ((x : ℂ) - w))])
        (inv_anti₀ hxu_pos hre)
    rw [extLogPosKernel_of_ne hne]
    refine (ENNReal.ofReal_le_ofReal hposlog).trans ?_
    by_cases h1 : |x - u| < 1
    · rw [Real.posLog_apply, Real.log_inv,
        max_eq_right (neg_nonneg.mpr (Real.log_nonpos hxu_pos.le h1.le))]
      rcases lt_or_gt_of_ne hxu with hx_lt | hx_gt
      · have hmem : x ∈ Set.Ioo (u - 1) u := ⟨by linarith [(abs_lt.mp h1).1], hx_lt⟩
        have hnotR : x ∉ Set.Ioo u (u + 1) := fun h ↦ hx_lt.not_ge h.1.le
        rw [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnotR, add_zero,
          abs_of_neg (sub_neg.mpr hx_lt), neg_sub]
      · have hmem : x ∈ Set.Ioo u (u + 1) := ⟨hx_gt, by linarith [(abs_lt.mp h1).2]⟩
        have hnotL : x ∉ Set.Ioo (u - 1) u := fun h ↦ hx_gt.not_ge h.2.le
        rw [Set.indicator_of_notMem hnotL, Set.indicator_of_mem hmem, zero_add,
          abs_of_pos (sub_pos.mpr hx_gt)]
    · rw [(Real.posLog_eq_zero_iff |x - u|⁻¹).mpr (by
        rw [abs_of_nonneg (inv_nonneg.mpr hxu_pos.le)]
        exact inv_le_one_of_one_le₀ (not_lt.mp h1))]
      simp
  have hint_L : ∫⁻ x in Set.Ioo (u - 1) u, ENNReal.ofReal (fL x) ∂volume = 1 := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := u - 1) (b := u))]
    have hii : IntervalIntegrable fL volume (u - 1) u := by
      have h :=
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_left u).symm.neg
      rw [sub_zero] at h
      exact h
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioc (u - 1) u)), 0 ≤ fL x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [fL]
      rw [neg_nonneg]
      exact Real.log_nonpos (by linarith [hx.2]) (by linarith [hx.1])
    rw [← ofReal_integral_eq_lintegral_ofReal hii.1 hnn,
      ← intervalIntegral.integral_of_le (by linarith : u - 1 ≤ u)]
    have heq : ∫ x in (u - 1)..u, fL x = 1 := by
      simp only [fL, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_left Real.log u, sub_self, integral_log]
      norm_num
    rw [heq, ENNReal.ofReal_one]
  have hint_R : ∫⁻ x in Set.Ioo u (u + 1), ENNReal.ofReal (fR x) ∂volume = 1 := by
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := u) (b := u + 1))]
    have hii : IntervalIntegrable fR volume u (u + 1) := by
      have h :=
        ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).comp_sub_right u).neg
      rw [zero_add, add_comm 1 u] at h
      exact h
    have hnn : ∀ᵐ x ∂(volume.restrict (Set.Ioc u (u + 1))), 0 ≤ fR x := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [fR]
      rw [neg_nonneg]
      exact Real.log_nonpos (by linarith [hx.1]) (by linarith [hx.2])
    rw [← ofReal_integral_eq_lintegral_ofReal hii.1 hnn,
      ← intervalIntegral.integral_of_le (by linarith : u ≤ u + 1)]
    have heq : ∫ x in u..(u + 1), fR x = 1 := by
      simp only [fR, intervalIntegral.integral_neg,
        intervalIntegral.integral_comp_sub_right Real.log u, sub_self, add_sub_cancel_left,
        integral_log]
      norm_num
    rw [heq, ENNReal.ofReal_one]
  calc ∫⁻ x : ℝ, extLogPosKernel (x : ℂ) w ∂volume
      ≤ ∫⁻ x : ℝ, (Set.Ioo (u - 1) u).indicator (fun t ↦ ENNReal.ofReal (fL t)) x +
          (Set.Ioo u (u + 1)).indicator (fun t ↦ ENNReal.ofReal (fR t)) x ∂volume :=
        lintegral_mono_ae hae
    _ = ∫⁻ x in Set.Ioo (u - 1) u, ENNReal.ofReal (fL x) ∂volume +
          ∫⁻ x in Set.Ioo u (u + 1), ENNReal.ofReal (fR x) ∂volume := by
        rw [lintegral_add_left hmeasL, lintegral_indicator measurableSet_Ioo,
          lintegral_indicator measurableSet_Ioo]
    _ = 1 + 1 := by rw [hint_L, hint_R]
    _ = 2 := by norm_num

/-- Uniform Tonelli bound on `[-1, 1]`:
$\int_{[-1, 1]} K_+(x, w)\,dx \le 2$ for every $w \in \mathbb{C}$. -/
theorem setLIntegral_extLogPosKernel_Icc_le_two (w : ℂ) :
    ∫⁻ x in Set.Icc (-1 : ℝ) 1, extLogPosKernel (x : ℂ) w ∂volume ≤ 2 :=
  (setLIntegral_le_lintegral _ _).trans (lintegral_extLogPosKernel_le_two w)

/-- Finiteness and attainment of the minimum $m_0 = \inf_{x \in [-1, 1]} U_*^\mu(x)$ for any
compactly supported finite Borel measure $\mu$ on `ℂ`
(`\label{thm:general-nodal-nth-root-asymptotics}`). -/
theorem exists_isMinOn_extLogPotentialℂ_Icc {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ (x₀ m₀ : ℝ), x₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsMinOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀ ∧
      extLogPotentialℂ μ (x₀ : ℂ) = (m₀ : EReal) ∧
      μ {(x₀ : ℂ)} = 0 ∧
      Integrable (fun w : ℂ ↦ -Real.log ‖(x₀ : ℂ) - w‖) μ := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  have hmeas_prod : Measurable (fun p : ℝ × ℂ ↦ extLogPosKernel (p.1 : ℂ) p.2) :=
    measurable_extLogPosKernel_prod.comp
      ((Complex.continuous_ofReal.measurable.comp measurable_fst).prodMk measurable_snd)
  have hswap : ∫⁻ x : ℝ in Set.Icc (-1 : ℝ) 1, (∫⁻ w : ℂ, extLogPosKernel (x : ℂ) w ∂μ) ∂volume =
      ∫⁻ w : ℂ, (∫⁻ x : ℝ in Set.Icc (-1 : ℝ) 1, extLogPosKernel (x : ℂ) w ∂volume) ∂μ :=
    lintegral_lintegral_swap hmeas_prod.aemeasurable
  have hton_lt : ∫⁻ x : ℝ in Set.Icc (-1 : ℝ) 1,
      (∫⁻ w : ℂ, extLogPosKernel (x : ℂ) w ∂μ) ∂volume < ⊤ := by
    calc ∫⁻ x : ℝ in Set.Icc (-1 : ℝ) 1, (∫⁻ w : ℂ, extLogPosKernel (x : ℂ) w ∂μ) ∂volume
        = ∫⁻ w : ℂ, (∫⁻ x : ℝ in Set.Icc (-1 : ℝ) 1, extLogPosKernel (x : ℂ) w ∂volume) ∂μ :=
          hswap
      _ ≤ ∫⁻ _w : ℂ, (2 : ℝ≥0∞) ∂μ :=
          lintegral_mono fun w ↦ setLIntegral_extLogPosKernel_Icc_le_two w
      _ = 2 * μ Set.univ := by rw [lintegral_const]
      _ < ⊤ := ENNReal.mul_lt_top (by norm_num) (measure_lt_top μ Set.univ)
  have hae_lt : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      ∫⁻ w : ℂ, extLogPosKernel (x : ℂ) w ∂μ < ⊤ := ae_lt_top (by
    exact Measurable.lintegral_prod_right' hmeas_prod) hton_lt.ne
  have hnonnull : volume.restrict (Set.Icc (-1 : ℝ) 1) ≠ 0 := by
    intro h0
    have hvol := congrArg (fun m : Measure ℝ ↦ m Set.univ) h0
    rw [Measure.restrict_apply_univ, Real.volume_Icc, FunLike.coe_zero, Pi.zero_apply] at hvol
    norm_num at hvol
  have hne_ae : (ae (volume.restrict (Set.Icc (-1 : ℝ) 1))).NeBot := ae_neBot.mpr hnonnull
  have hae_fin : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (-1 : ℝ) 1)),
      x ∈ Set.Icc (-1 : ℝ) 1 ∧ extLogPotentialℂ μ (x : ℂ) < ⊤ := by
    filter_upwards [hae_lt, ae_restrict_mem measurableSet_Icc] with x hx_lt hx_Icc
    refine ⟨hx_Icc, ?_⟩
    rw [extLogPotentialℂ_def, sub_eq_add_neg]
    have h1 : ((∫⁻ w : ℂ, extLogPosKernel (x : ℂ) w ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ :=
      mt EReal.coe_ennreal_eq_top_iff.mp hx_lt.ne
    have h2 : -((∫⁻ w : ℂ, ENNReal.ofReal (log⁺ ‖(x : ℂ) - w‖) ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ :=
      ((EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_nonneg _)).trans_lt
        (by norm_num : -(0 : EReal) < ⊤)).ne
    exact EReal.add_lt_top h1 h2
  obtain ⟨x₁, hx₁_Icc, hx₁_lt⟩ := @Filter.Eventually.exists _ _ _ hne_ae hae_fin
  have hlsc : LowerSemicontinuousOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ))
      (Set.Icc (-1 : ℝ) 1) :=
    ((lowerSemicontinuous_extLogPotentialℂ hK hμ).comp
      Complex.continuous_ofReal).lowerSemicontinuousOn _
  obtain ⟨x₀, hx₀_Icc, hx₀_min⟩ :=
    hlsc.exists_isMinOn (⟨(0 : ℝ), by norm_num, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
      isCompact_Icc
  have hx₀_lt : extLogPotentialℂ μ (x₀ : ℂ) < ⊤ := (hx₀_min hx₁_Icc).trans_lt hx₁_lt
  have hx₀_bot : ⊥ < extLogPotentialℂ μ (x₀ : ℂ) :=
    bot_lt_extLogPotentialℂ_of_compact hK hμ (x₀ : ℂ)
  obtain ⟨hzero, hint⟩ := (extLogPotentialℂ_lt_top_iff hK hμ (x₀ : ℂ)).mp hx₀_lt
  refine ⟨x₀, (extLogPotentialℂ μ (x₀ : ℂ)).toReal, hx₀_Icc, hx₀_min, ?_, hzero, hint⟩
  exact (EReal.coe_toReal hx₀_lt.ne hx₀_bot.ne').symm

/-- Equality between the minimum attained value `m₀` and `sInf` of `extLogPotentialℂ μ` on
`[-1, 1]`. -/
theorem sInf_extLogPotentialℂ_Icc_eq {μ : Measure ℂ} {x₀ m₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmin : IsMinOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀)
    (hm₀ : extLogPotentialℂ μ (x₀ : ℂ) = (m₀ : EReal)) :
    sInf ((fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1) = (m₀ : EReal) := by
  refine le_antisymm ?_ ?_
  · exact csInf_le (OrderBot.bddBelow _) ⟨x₀, hx₀, hm₀⟩
  · refine le_csInf ⟨(m₀ : EReal), x₀, hx₀, hm₀⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hm₀ ▸ hmin hx

/-- Real-measure version of `exists_isMinOn_extLogPotentialℂ_Icc`. -/
theorem exists_isMinOn_extLogPotential_Icc {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ Kᶜ = 0) :
    ∃ (x₀ m₀ : ℝ), x₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsMinOn (fun x : ℝ ↦ extLogPotential μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀ ∧
      extLogPotential μ (x₀ : ℂ) = (m₀ : EReal) ∧
      μ {x₀} = 0 ∧
      Integrable (fun t : ℝ ↦ -Real.log ‖(x₀ : ℂ) - (t : ℂ)‖) μ := by
  have hKC : IsCompact (Complex.ofReal '' K) := hK.image Complex.continuous_ofReal
  have hmap : (μ.map Complex.ofReal) (Complex.ofReal '' K)ᶜ = 0 := by
    rw [Measure.map_apply Complex.measurable_ofReal hKC.isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (t := Kᶜ) (fun t ht hmem ↦ ht ⟨t, hmem, rfl⟩) hμ
  obtain ⟨x₀, m₀, hx₀_Icc, hmin, hm₀, hzeroC, hintC⟩ :=
    exists_isMinOn_extLogPotentialℂ_Icc hKC hmap
  have hzero : μ {x₀} = 0 := by
    have hpre : Complex.ofReal ⁻¹' ({(x₀ : ℂ)} : Set ℂ) = {x₀} := by ext t; simp
    rwa [Measure.map_apply Complex.measurable_ofReal (measurableSet_singleton _), hpre] at hzeroC
  have hint : Integrable (fun t : ℝ ↦ -Real.log ‖(x₀ : ℂ) - (t : ℂ)‖) μ := by
    rwa [integrable_map_measure
      (by fun_prop : Measurable fun w : ℂ ↦ -Real.log ‖(x₀ : ℂ) - w‖).aestronglyMeasurable
      Complex.measurable_ofReal.aemeasurable] at hintC
  exact ⟨x₀, m₀, hx₀_Icc, hmin, hm₀, hzero, hint⟩

private lemma exists_cutoff_cc_one_on_compact (K : Set ℂ) (hK : IsCompact K) :
    ∃ χ : C_c(ℂ, ℝ), Set.EqOn χ 1 K := by
  obtain ⟨r, hr⟩ := hK.isBounded.exists_norm_le
  obtain ⟨g, h1, hcomp, _, _⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK
    isOpen_ball fun w hw ↦ by
      rw [mem_ball_zero_iff]
      exact (hr w hw).trans_lt ((le_max_left r 0).trans_lt (lt_add_one _))
  exact ⟨⟨g, hasCompactSupport_def.mpr hcomp⟩, h1⟩

private lemma bddAbove_norm_eval_Icc (P : ℂ[X]) :
    BddAbove ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn
    (P.continuous.norm.comp Complex.continuous_ofReal).continuousOn).bddAbove

private lemma exists_max_norm_eval_Icc (P : ℂ[X]) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      sSup ((fun t : ℝ ↦ ‖P.eval (t : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) = ‖P.eval (x : ℂ)‖ := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨(0 : ℝ), by norm_num, by norm_num⟩
    (P.continuous.norm.comp Complex.continuous_ofReal).continuousOn
  exact ⟨x, hx, le_antisymm
    (Real.sSup_le (by rintro _ ⟨t, ht, rfl⟩; exact hmax ht) (norm_nonneg _))
    (le_csSup (bddAbove_norm_eval_Icc P) ⟨x, hx, rfl⟩)⟩

private lemma pos_sSup_norm_eval_Icc_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    0 < sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) := by
  have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)
  have hfin : (Complex.ofReal ⁻¹' (P.roots.toFinset : Set ℂ)).Finite :=
    P.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn
  obtain ⟨x, hx_Icc, hx_not⟩ := (hinf.sdiff hfin).nonempty
  have hne : P.eval (x : ℂ) ≠ 0 :=
    fun hev ↦ hx_not (Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hev))
  exact (norm_pos_iff.mpr hne).trans_le (le_csSup (bddAbove_norm_eval_Icc P) ⟨x, hx_Icc, rfl⟩)

private lemma log_norm_eval_eq_neg_extLogPotentialℂ_zeroCounting {P : ℂ[X]} (hP : P.Monic)
    {s : ℝ} (hs : 0 < s) {z : ℂ} (hz : P.eval z ≠ 0) :
    ((s⁻¹ * Real.log ‖P.eval z‖ : ℝ) : EReal) =
      -extLogPotentialℂ ((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) z := by
  have hfin : IsFiniteMeasure ((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) := by
    rw [zeroCountingMeasure_def]
    refine ⟨?_⟩
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have hK : IsCompact (P.roots.toFinset : Set ℂ) := P.roots.toFinset.finite_toSet.isCompact
  have hsupp : ((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) (P.roots.toFinset : Set ℂ)ᶜ = 0 := by
    rw [smul_apply, smul_eq_mul]
    have h0 : zeroCountingMeasure P (P.roots.toFinset : Set ℂ)ᶜ = 0 := by
      rw [zeroCountingMeasure_def, Multiset.sum_map_dirac_apply_eq_zero
        hK.isClosed.isOpen_compl.measurableSet fun r hr ↦ notMem_compl_iff.mpr
          (Multiset.mem_toFinset.mpr hr)]
    rw [h0, mul_zero]
  have hzero : ((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) {z} = 0 := by
    rw [smul_apply, smul_eq_mul, zeroCountingMeasure_def]
    have h0 : (P.roots.map Measure.dirac).sum {z} = 0 := by
      refine Multiset.sum_map_dirac_apply_eq_zero (measurableSet_singleton z) fun r hr heq ↦ ?_
      rw [Set.mem_singleton_iff.mp heq, mem_roots hP.ne_zero] at hr
      exact hz hr
    rw [h0, mul_zero]
  have hint : Integrable (fun w : ℂ ↦ -Real.log ‖z - w‖)
      ((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) := by
    rw [zeroCountingMeasure_def]
    exact (Multiset.integrable_sum_map_dirac _ _).smul_measure ENNReal.ofReal_lt_top.ne
  rw [extLogPotentialℂ_eq_bochner_of_integrable hK hsupp hzero hint, ← EReal.coe_neg,
    bochnerComplexLogPotential_def, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le), smul_eq_mul,
    integral_zeroCountingMeasure]
  have hP_prod : P = (P.roots.map fun r : ℂ ↦ X - C r).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
  have hP_eval : P.eval z = (P.roots.map fun r : ℂ ↦ z - r).prod := by
    conv_lhs => rw [hP_prod, eval_multiset_prod, Multiset.map_map]
    simp
  have hlog : Real.log ‖(P.roots.map fun r : ℂ ↦ z - r).prod‖ =
      (P.roots.map fun r : ℂ ↦ Real.log ‖z - r‖).sum := by
    have hzr : ∀ r ∈ P.roots, z ≠ r := fun r hr heq ↦
      hz ((mem_roots hP.ne_zero).mp (heq ▸ hr))
    have hind (m : Multiset ℂ) (hm : ∀ r ∈ m, z ≠ r) :
        Real.log ‖(m.map fun r : ℂ ↦ z - r).prod‖ =
          (m.map fun r : ℂ ↦ Real.log ‖z - r‖).sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        have ha : z - a ≠ 0 := sub_ne_zero.mpr (hm a (Multiset.mem_cons_self a m))
        have hm0 : (m.map fun r : ℂ ↦ z - r).prod ≠ 0 := by
          intro h0
          obtain ⟨r, hr, hzr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
          exact hm r (Multiset.mem_cons_of_mem hr) (sub_eq_zero.mp hzr)
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hm0),
          ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr), Multiset.map_cons, Multiset.sum_cons]
    exact hind P.roots hzr
  have hneg : (P.roots.map fun r : ℂ ↦ -Real.log ‖z - r‖).sum =
      -(P.roots.map fun r : ℂ ↦ Real.log ‖z - r‖).sum := by
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  rw [hP_eval, hlog, hneg]
  congr 1
  ring

private lemma inv_mul_log_norm_eval_eq_integral_rescaled {P : ℂ[X]} (hP : P.Monic)
    {s c δ : ℝ} (hs : 0 < s) (hδ : 0 < δ)
    (hc_lo : -1 ≤ c - δ) (hc_hi : c + δ ≤ 1) :
    -∫ w : ℂ, logPotential (rescaledArcsineMeasure c δ) w ∂
        ((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) ≤
      s⁻¹ * Real.log (sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)) := by
  let ω := rescaledArcsineMeasure c δ
  have hω_supp : ω (Set.Icc (-1 : ℝ) 1)ᶜ = 0 :=
    measure_mono_null (s := (Set.Icc (-1 : ℝ) 1)ᶜ) (t := (Set.Icc (c - δ) (c + δ))ᶜ)
      (Set.compl_subset_compl.mpr fun x hx ↦ ⟨hc_lo.trans hx.1, hx.2.trans hc_hi⟩)
      (rescaledArcsineMeasure_compl_Icc c hδ.le)
  let M : ℝ := sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)
  have hM_pos : 0 < M := pos_sSup_norm_eval_Icc_of_ne_zero hP.ne_zero
  have hno_roots : ∀ᵐ x : ℝ ∂ω, ∀ r ∈ P.roots, (x : ℂ) ≠ r := by
    have : NullSingletonClass ω := nullSingletonClass_rescaledArcsineMeasure c hδ.ne'
    have hfin : (Complex.ofReal ⁻¹' (P.roots.toFinset : Set ℂ)).Finite :=
      P.roots.toFinset.finite_toSet.preimage Complex.ofReal_injective.injOn
    filter_upwards [hfin.countable.ae_notMem ω] with x hx r hr hxr
    exact hx (Multiset.mem_toFinset.mpr (hxr ▸ hr))
  have hlog_int_term (r : ℂ) : Integrable (fun x : ℝ ↦ Real.log ‖(x : ℂ) - r‖) ω := by
    have h := (integrable_neg_log_norm_sub_rescaledArcsineMeasure c hδ r).neg
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.neg_apply, neg_neg, norm_sub_rev]
  have hsum_int : Integrable (fun x : ℝ ↦ (P.roots.map fun r : ℂ ↦ Real.log ‖(x : ℂ) - r‖).sum)
      ω := by
    clear hno_roots
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hlog_int_term a).add ih
  have hP_prod : P = (P.roots.map fun r : ℂ ↦ X - C r).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP
      (IsAlgClosed.splits P).natDegree_eq_card_roots.symm).symm
  have hae_log : (fun x : ℝ ↦ Real.log ‖P.eval (x : ℂ)‖) =ᵐ[ω]
      fun x : ℝ ↦ (P.roots.map fun r : ℂ ↦ Real.log ‖(x : ℂ) - r‖).sum := by
    filter_upwards [hno_roots] with x hx
    have hP_eval : P.eval (x : ℂ) = (P.roots.map fun r : ℂ ↦ (x : ℂ) - r).prod := by
      conv_lhs => rw [hP_prod, eval_multiset_prod, Multiset.map_map]
      simp
    have hind_eval (m : Multiset ℂ) (hm : ∀ r ∈ m, (x : ℂ) ≠ r) :
        Real.log ‖(m.map fun r : ℂ ↦ (x : ℂ) - r).prod‖ =
          (m.map fun r : ℂ ↦ Real.log ‖(x : ℂ) - r‖).sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        have ha : (x : ℂ) - a ≠ 0 := sub_ne_zero.mpr (hm a (Multiset.mem_cons_self a m))
        have hm0 : (m.map fun r : ℂ ↦ (x : ℂ) - r).prod ≠ 0 := by
          intro h0
          obtain ⟨r, hr, hxr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0)
          exact hm r (Multiset.mem_cons_of_mem hr) (sub_eq_zero.mp hxr)
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul,
          Real.log_mul (norm_ne_zero_iff.mpr ha) (norm_ne_zero_iff.mpr hm0),
          ih fun r hr ↦ hm r (Multiset.mem_cons_of_mem hr), Multiset.map_cons, Multiset.sum_cons]
    rw [hP_eval]
    exact hind_eval P.roots hx
  have hint_log : Integrable (fun x : ℝ ↦ Real.log ‖P.eval (x : ℂ)‖) ω :=
    hsum_int.congr hae_log.symm
  have hint_eq : ∫ x : ℝ, Real.log ‖P.eval (x : ℂ)‖ ∂ω =
      (P.roots.map fun r : ℂ ↦ -logPotential ω r).sum := by
    rw [integral_congr_ae hae_log]
    have hind (m : Multiset ℂ) :
        ∫ x : ℝ, (m.map fun r : ℂ ↦ Real.log ‖(x : ℂ) - r‖).sum ∂ω =
          (m.map fun r : ℂ ↦ -logPotential ω r).sum := by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        have hm_int : Integrable (fun x : ℝ ↦ (m.map fun r : ℂ ↦ Real.log ‖(x : ℂ) - r‖).sum)
            ω := by
          clear ih
          induction m using Multiset.induction_on with
          | empty => simp
          | cons b m' ih' =>
            simp only [Multiset.map_cons, Multiset.sum_cons]
            exact (hlog_int_term b).add ih'
        simp only [Multiset.map_cons, Multiset.sum_cons]
        rw [integral_add (hlog_int_term a) hm_int, ih]
        congr 1
        rw [logPotential_def, ← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by
          simp only [neg_neg, norm_sub_rev])
    exact hind P.roots
  have hRHS : ∫ w : ℂ, logPotential ω w ∂((ENNReal.ofReal s⁻¹) • zeroCountingMeasure P) =
      s⁻¹ * (P.roots.map fun r : ℂ ↦ logPotential ω r).sum := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le),
      integral_zeroCountingMeasure, smul_eq_mul]
  have hneg_sum : (P.roots.map fun r : ℂ ↦ -logPotential ω r).sum =
      -(P.roots.map fun r : ℂ ↦ logPotential ω r).sum := by
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a m ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring
  have hle_M : ∫ x : ℝ, Real.log ‖P.eval (x : ℂ)‖ ∂ω ≤ Real.log M := by
    calc ∫ x : ℝ, Real.log ‖P.eval (x : ℂ)‖ ∂ω
        ≤ ∫ _x : ℝ, Real.log M ∂ω := by
          refine integral_mono_ae hint_log (integrable_const _) ?_
          filter_upwards [mem_ae_iff.mpr hω_supp, hno_roots] with x hx_Icc hx_no
          have hP_pos : 0 < ‖P.eval (x : ℂ)‖ := norm_pos_iff.mpr fun h0 ↦ by
            have hmem : (x : ℂ) ∈ P.roots := (mem_roots hP.ne_zero).mpr h0
            exact hx_no (x : ℂ) hmem rfl
          exact Real.log_le_log hP_pos (le_csSup (bddAbove_norm_eval_Icc P) ⟨x, hx_Icc, rfl⟩)
      _ = Real.log M := by simp [ω]
  rw [hRHS, ← mul_neg, ← hneg_sum, ← hint_eq]
  exact mul_le_mul_of_nonneg_left hle_M (inv_nonneg.mpr hs.le)

private lemma eventually_inv_mul_log_sSup_norm_eval_lt {ι : Type*} {l : Filter ι}
    {P : ι → ℂ[X]} {s : ι → ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K)
    (hP_mon : ∀ᶠ i in l, (P i).Monic)
    (hP_roots : ∀ᶠ i in l, ∀ w ∈ (P i).roots, w ∈ K)
    (hs_pos : ∀ᶠ i in l, 0 < s i)
    (htend : ∀ f : C_c(ℂ, ℝ),
      Tendsto (fun i ↦ ∫ w, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)))
        l (𝓝 (∫ w, f w ∂μ)))
    {x₀ m₀ : ℝ}
    (hmin : IsMinOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀)
    (hm₀ : extLogPotentialℂ μ (x₀ : ℂ) = (m₀ : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, (s i)⁻¹ *
      Real.log (sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)) < -m₀ + ε := by
  let ν : ι → Measure ℂ := fun i ↦ (ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)
  have hν_fin : ∀ᶠ i in l, IsFiniteMeasure (ν i) := Eventually.of_forall fun i ↦ ⟨by
    dsimp only [ν]
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hν_supp : ∀ᶠ i in l, (ν i) Kᶜ = 0 := by
    filter_upwards [hP_roots] with i hi
    dsimp only [ν]
    rw [smul_apply, smul_eq_mul, zeroCountingMeasure_def,
      Multiset.sum_map_dirac_apply_eq_zero hK.isClosed.isOpen_compl.measurableSet
        fun r hr ↦ notMem_compl_iff.mpr (hi r hr), mul_zero]
  by_contra hnot
  let S : Set ι := {i | -m₀ + ε ≤ (s i)⁻¹ *
    Real.log (sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1))}
  have hfreq : ∃ᶠ i in l, i ∈ S := by
    rw [Filter.not_eventually] at hnot
    simpa [S] using hnot
  have hne : (l ⊓ 𝓟 S).NeBot :=
    Filter.inf_principal_neBot_iff.mpr fun _ hU ↦
      let ⟨i, hiS, hiU⟩ := (hfreq.and_eventually hU).exists
      ⟨i, hiU, hiS⟩
  let U : Ultrafilter ι := Ultrafilter.of (l ⊓ 𝓟 S)
  have hUl : (U : Filter ι) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
  have hUS : S ∈ (U : Filter ι) :=
    (Ultrafilter.of_le _) (Filter.mem_inf_of_right (Filter.mem_principal_self S))
  let xMax : ι → ℝ := fun i ↦ (exists_max_norm_eval_Icc (P i)).choose
  have hxMax_Icc : ∀ i, xMax i ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦
    (exists_max_norm_eval_Icc (P i)).choose_spec.1
  have hxMax_eq : ∀ i, sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1) =
      ‖(P i).eval (xMax i : ℂ)‖ := fun i ↦ (exists_max_norm_eval_Icc (P i)).choose_spec.2
  obtain ⟨xStar, hxStar_Icc, hxStar_tend⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map xMax)
    (Filter.eventually_map.mpr (Filter.Eventually.of_forall hxMax_Icc))
  have htendU : ∀ f : C_c(ℂ, ℝ),
      Tendsto (fun i ↦ ∫ w, f w ∂ν i) (U : Filter ι) (𝓝 (∫ w, f w ∂μ)) :=
    fun f ↦ (htend f).mono_left hUl
  have hzStar_tend : Tendsto (fun i ↦ (xMax i : ℂ)) (U : Filter ι) (𝓝 (xStar : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hxStar_tend
  have hdesc := extLogPotentialℂ_le_liminf_of_tendsto hK (hν_fin.filter_mono hUl)
    (hν_supp.filter_mono hUl) htendU hzStar_tend
  have hev_E : ∀ᶠ i in (U : Filter ι), extLogPotentialℂ (ν i) (xMax i : ℂ) ≤
      ((m₀ - ε : ℝ) : EReal) := by
    filter_upwards [hP_mon.filter_mono hUl, hs_pos.filter_mono hUl, hUS] with i hi_mon hi_s hi_S
    have hM_pos : 0 < ‖(P i).eval (xMax i : ℂ)‖ := by
      rw [← hxMax_eq i]
      exact pos_sSup_norm_eval_Icc_of_ne_zero hi_mon.ne_zero
    have hne_eval : (P i).eval (xMax i : ℂ) ≠ 0 := norm_pos_iff.mp hM_pos
    have hid := log_norm_eval_eq_neg_extLogPotentialℂ_zeroCounting hi_mon hi_s hne_eval
    have hi_S' : -m₀ + ε ≤ (s i)⁻¹ * Real.log ‖(P i).eval (xMax i : ℂ)‖ := by
      simpa only [S, Set.mem_ofPred_eq, hxMax_eq i] using hi_S
    have hneg_le : -(((s i)⁻¹ * Real.log ‖(P i).eval (xMax i : ℂ)‖ : ℝ) : EReal) ≤
        ((m₀ - ε : ℝ) : EReal) := by
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
      linarith
    rw [hid, neg_neg] at hneg_le
    exact hneg_le
  have hliminf_le : Filter.liminf (fun i ↦ extLogPotentialℂ (ν i) (xMax i : ℂ)) (U : Filter ι) ≤
      ((m₀ - ε : ℝ) : EReal) := Filter.liminf_le_of_frequently_le' hev_E.frequently
  have hm₀_le : (m₀ : EReal) ≤ ((m₀ - ε : ℝ) : EReal) :=
    calc (m₀ : EReal) = extLogPotentialℂ μ (x₀ : ℂ) := hm₀.symm
      _ ≤ extLogPotentialℂ μ (xStar : ℂ) := hmin hxStar_Icc
      _ ≤ Filter.liminf (fun i ↦ extLogPotentialℂ (ν i) (xMax i : ℂ)) (U : Filter ι) := hdesc
      _ ≤ ((m₀ - ε : ℝ) : EReal) := hliminf_le
  have hcontra : m₀ ≤ m₀ - ε := EReal.coe_le_coe_iff.mp hm₀_le
  linarith

/-- **General weak-`*` $n$-th root asymptotics on `[-1, 1]`** with an explicit minimizer
`(x₀, m₀)` (`\label{thm:general-nodal-nth-root-asymptotics}`). -/
theorem tendsto_inv_mul_log_sSup_norm_eval_of_isMinOn {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → ℂ[X]} {s : ι → ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K)
    (hP_mon : ∀ᶠ i in l, (P i).Monic)
    (hP_roots : ∀ᶠ i in l, ∀ w ∈ (P i).roots, w ∈ K)
    (hs_pos : ∀ᶠ i in l, 0 < s i)
    (htend : ∀ f : C_c(ℂ, ℝ),
      Tendsto (fun i ↦ ∫ w, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)))
        l (𝓝 (∫ w, f w ∂μ)))
    {x₀ m₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmin : IsMinOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀)
    (hm₀ : extLogPotentialℂ μ (x₀ : ℂ) = (m₀ : EReal)) :
    Tendsto (fun i ↦ (s i)⁻¹ *
        Real.log (sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)))
      l (𝓝 (-m₀)) := by
  let ν : ι → Measure ℂ := fun i ↦ (ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)
  have hν_supp : ∀ᶠ i in l, (ν i) Kᶜ = 0 := by
    filter_upwards [hP_roots] with i hi
    dsimp only [ν]
    rw [smul_apply, smul_eq_mul, zeroCountingMeasure_def,
      Multiset.sum_map_dirac_apply_eq_zero hK.isClosed.isOpen_compl.measurableSet
        fun r hr ↦ notMem_compl_iff.mpr (hi r hr), mul_zero]
  have hμK : μ Kᶜ = 0 := measure_compl_eq_zero_of_tendsto_compactlySupported hK hν_supp htend
  obtain ⟨hzero, hint⟩ := (extLogPotentialℂ_lt_top_iff hK hμK (x₀ : ℂ)).mp
    (hm₀ ▸ EReal.coe_lt_top m₀)
  have hm₀_int : m₀ = ∫ w : ℂ, -Real.log ‖(x₀ : ℂ) - w‖ ∂μ := by
    have hEq := extLogPotentialℂ_eq_bochner_of_integrable hK hμK hzero hint
    rw [hm₀, bochnerComplexLogPotential_def] at hEq
    exact EReal.coe_injective hEq
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hupper := eventually_inv_mul_log_sSup_norm_eval_lt hK hP_mon hP_roots hs_pos htend
    hmin hm₀ hε
  have hlower : ∀ᶠ i in l, -m₀ - ε < (s i)⁻¹ *
      Real.log (sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)) := by
    let c : ℝ → ℝ := fun δ ↦ if x₀ ≤ 0 then x₀ + δ else x₀ - δ
    have hc_dist (δ : ℝ) (hδ : 0 ≤ δ) : |c δ - x₀| ≤ δ := by
      dsimp only [c]
      split_ifs <;> simp [abs_of_nonneg hδ]
    have hc_Icc (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
        -1 ≤ c δ - δ ∧ c δ + δ ≤ 1 := by
      dsimp only [c]
      split_ifs with hx0 <;> constructor <;> linarith [hx₀.1, hx₀.2]
    have hc_abs (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) : |c δ| ≤ 1 := by
      obtain ⟨h1, h2⟩ := hc_Icc δ hδ0 hδ1
      rw [abs_le]
      constructor <;> linarith
    have hc_tend : Tendsto c (𝓝[>] 0) (𝓝 x₀) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [Ioc_mem_nhdsGT (half_pos hr)] with δ hδ
      rw [Real.dist_eq]
      exact (hc_dist δ hδ.1.le).trans_lt (hδ.2.trans_lt (half_lt_self hr))
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    let C : ℝ := Real.log 4 + |Real.log (max 1 (R + 2))|
    let bound : ℂ → ℝ := fun w ↦ |-Real.log ‖(x₀ : ℂ) - w‖| + C
    have hbound_int : Integrable bound μ := hint.abs.add (integrable_const C)
    have hF_meas : ∀ᶠ δ in (𝓝[>] (0 : ℝ)),
        AEStronglyMeasurable (fun w : ℂ ↦ logPotential (rescaledArcsineMeasure (c δ) δ) w) μ := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact (continuous_logPotential_rescaledArcsineMeasure (c δ) hδ).aestronglyMeasurable
    have hF_bound : ∀ᶠ δ in (𝓝[>] (0 : ℝ)), ∀ᵐ w ∂μ,
        ‖logPotential (rescaledArcsineMeasure (c δ) δ) w‖ ≤ bound w := by
      filter_upwards [Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2)] with δ hδ
      have hzero_ae : ∀ᵐ w : ℂ ∂μ, w ≠ (x₀ : ℂ) := by simpa [ae_iff] using hzero
      filter_upwards [mem_ae_iff.mpr hμK, hzero_ae] with w hwK hw_ne
      have hup := logPotential_rescaledArcsineMeasure_le hδ.1 (hc_dist δ hδ.1.le) hw_ne
      have hlo := neg_log_max_le_logPotential_rescaledArcsineMeasure (hR w hwK)
        (hc_abs δ hδ.1 hδ.2) hδ.1 (hδ.2.trans (by norm_num))
      rw [Real.norm_eq_abs, abs_le]
      have hsym : ‖w - (x₀ : ℂ)‖ = ‖(x₀ : ℂ) - w‖ := norm_sub_rev w (x₀ : ℂ)
      rw [hsym] at hup
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      dsimp only [bound, C]
      constructor
      · linarith [abs_nonneg (-Real.log ‖(x₀ : ℂ) - w‖), le_abs_self (Real.log (max 1 (R + 2)))]
      · linarith [le_abs_self (-Real.log ‖(x₀ : ℂ) - w‖), abs_nonneg (Real.log (max 1 (R + 2)))]
    have hF_lim : ∀ᵐ w ∂μ, Tendsto
        (fun δ : ℝ ↦ logPotential (rescaledArcsineMeasure (c δ) δ) w) (𝓝[>] 0)
        (𝓝 (-Real.log ‖(x₀ : ℂ) - w‖)) := by
      have hzero_ae : ∀ᵐ w : ℂ ∂μ, w ≠ (x₀ : ℂ) := by simpa [ae_iff] using hzero
      filter_upwards [hzero_ae] with w hw_ne
      simpa only [norm_sub_rev w (x₀ : ℂ)] using
        tendsto_logPotential_rescaledArcsineMeasure hw_ne hc_tend
    have hdom : Tendsto (fun δ : ℝ ↦
        ∫ w : ℂ, logPotential (rescaledArcsineMeasure (c δ) δ) w ∂μ) (𝓝[>] 0) (𝓝 m₀) := by
      rw [hm₀_int]
      exact tendsto_integral_filter_of_dominated_convergence
        bound hF_meas hF_bound hbound_int hF_lim
    obtain ⟨δ, hδ_lt, hδ_Ioc⟩ :=
      ((hdom.eventually (gt_mem_nhds (by linarith : m₀ < m₀ + ε / 2))).and
        (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < 1 / 2))).exists
    obtain ⟨χ, hχ1⟩ := exists_cutoff_cc_one_on_compact K hK
    let φ : C_c(ℂ, ℝ) :=
      { toFun := fun w ↦ χ w * logPotential (rescaledArcsineMeasure (c δ) δ) w
        continuous_toFun :=
          χ.continuous.mul (continuous_logPotential_rescaledArcsineMeasure (c δ) hδ_Ioc.1)
        hasCompactSupport' := χ.hasCompactSupport.mul_right }
    have hφ_μ : ∫ w : ℂ, φ w ∂μ = ∫ w : ℂ, logPotential (rescaledArcsineMeasure (c δ) δ) w ∂μ :=
      integral_congr_ae (by filter_upwards [mem_ae_iff.mpr hμK] with w hw; simp [φ, hχ1 hw])
    have hφ_ν : ∀ᶠ i in l,
        ∫ w : ℂ, φ w ∂(ν i) = ∫ w : ℂ, logPotential (rescaledArcsineMeasure (c δ) δ) w ∂(ν i) := by
      filter_upwards [hν_supp] with i hi
      exact integral_congr_ae (by filter_upwards [mem_ae_iff.mpr hi] with w hw; simp [φ, hχ1 hw])
    have hφ_tend : Tendsto
        (fun i ↦ ∫ w : ℂ, logPotential (rescaledArcsineMeasure (c δ) δ) w ∂(ν i))
        l (𝓝 (∫ w : ℂ, logPotential (rescaledArcsineMeasure (c δ) δ) w ∂μ)) := by
      rw [← hφ_μ]
      exact (htend φ).congr' hφ_ν
    have hev_int := hφ_tend.eventually (gt_mem_nhds (by linarith :
      (∫ w : ℂ, logPotential (rescaledArcsineMeasure (c δ) δ) w ∂μ) < m₀ + ε))
    obtain ⟨hc_lo, hc_hi⟩ := hc_Icc δ hδ_Ioc.1 hδ_Ioc.2
    filter_upwards [hP_mon, hs_pos, hev_int] with i hi_mon hi_s hi_int
    have hbound := inv_mul_log_norm_eval_eq_integral_rescaled hi_mon hi_s hδ_Ioc.1 hc_lo hc_hi
    linarith
  filter_upwards [hupper, hlower] with i h1 h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **General weak-`*` $n$-th root asymptotics on `[-1, 1]`**
(`\label{thm:general-nodal-nth-root-asymptotics}`):
$\inf_{x \in [-1, 1]} U_*^\mu(x)$ is finite, attained at some $x_0 \in [-1, 1]$, and
$s_i^{-1} \log \|P_i\|_{[-1, 1]} \to -\inf_{[-1, 1]} U_*^\mu$. -/
theorem tendsto_inv_mul_log_sSup_norm_eval {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → ℂ[X]} {s : ι → ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K)
    (hP_mon : ∀ᶠ i in l, (P i).Monic)
    (hP_roots : ∀ᶠ i in l, ∀ w ∈ (P i).roots, w ∈ K)
    (hs_pos : ∀ᶠ i in l, 0 < s i)
    (htend : ∀ f : C_c(ℂ, ℝ),
      Tendsto (fun i ↦ ∫ w, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)))
        l (𝓝 (∫ w, f w ∂μ))) :
    ∃ (x₀ : ℝ) (m₀ : ℝ), x₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsMinOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀ ∧
      extLogPotentialℂ μ (x₀ : ℂ) = (m₀ : EReal) ∧
      Tendsto (fun i ↦ (s i)⁻¹ *
          Real.log (sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)))
        l (𝓝 (-m₀)) := by
  have hν_supp : ∀ᶠ i in l, ((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)) Kᶜ = 0 := by
    filter_upwards [hP_roots] with i hi
    rw [smul_apply, smul_eq_mul, zeroCountingMeasure_def,
      Multiset.sum_map_dirac_apply_eq_zero hK.isClosed.isOpen_compl.measurableSet
        fun r hr ↦ notMem_compl_iff.mpr (hi r hr), mul_zero]
  have hμK : μ Kᶜ = 0 := measure_compl_eq_zero_of_tendsto_compactlySupported hK hν_supp htend
  obtain ⟨x₀, m₀, hx₀, hmin, hm₀, _, _⟩ := exists_isMinOn_extLogPotentialℂ_Icc hK hμK
  exact ⟨x₀, m₀, hx₀, hmin, hm₀,
    tendsto_inv_mul_log_sSup_norm_eval_of_isMinOn hK hP_mon hP_roots hs_pos htend hx₀ hmin hm₀⟩

/-- Bounded-continuous-function (`ℂ →ᵇ ℝ`) wrapper for `tendsto_inv_mul_log_sSup_norm_eval`. -/
theorem tendsto_inv_mul_log_sSup_norm_eval_bcf {ι : Type*} {l : Filter ι} [l.NeBot]
    {P : ι → ℂ[X]} {s : ι → ℝ} {μ : Measure ℂ} [IsFiniteMeasure μ]
    {K : Set ℂ} (hK : IsCompact K)
    (hP_mon : ∀ᶠ i in l, (P i).Monic)
    (hP_roots : ∀ᶠ i in l, ∀ w ∈ (P i).roots, w ∈ K)
    (hs_pos : ∀ᶠ i in l, 0 < s i)
    (htend : ∀ f : ℂ →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ w, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)))
        l (𝓝 (∫ w, f w ∂μ))) :
    ∃ (x₀ : ℝ) (m₀ : ℝ), x₀ ∈ Set.Icc (-1 : ℝ) 1 ∧
      IsMinOn (fun x : ℝ ↦ extLogPotentialℂ μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀ ∧
      extLogPotentialℂ μ (x₀ : ℂ) = (m₀ : EReal) ∧
      Tendsto (fun i ↦ (s i)⁻¹ *
          Real.log (sSup ((fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1)))
        l (𝓝 (-m₀)) :=
  tendsto_inv_mul_log_sSup_norm_eval hK hP_mon hP_roots hs_pos
    fun f ↦ htend f.toBoundedContinuousFunction

/-- Real-polynomial weak-`*` $n$-th root asymptotics on `[-1, 1]` with an explicit minimizer
`(x₀, m₀)` of `extLogPotential μ` on `[-1, 1]`. -/
theorem tendsto_inv_mul_log_sSup_abs_eval_of_real {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : ι → ℝ[X]} {s : ι → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {K : Set ℝ} (hK : IsCompact K)
    (hp_mon : ∀ᶠ i in l, (p i).Monic)
    (hp_splits : ∀ᶠ i in l, (p i).Splits)
    (hp_roots : ∀ᶠ i in l, ∀ r ∈ (p i).roots, r ∈ K)
    (hs_pos : ∀ᶠ i in l, 0 < s i)
    (htend : ∀ f : ℝ →ᵇ ℝ,
      Tendsto (fun i ↦ ∫ x, f x ∂((ENNReal.ofReal (s i)⁻¹) • ((p i).roots.map Measure.dirac).sum))
        l (𝓝 (∫ x, f x ∂μ)))
    {x₀ m₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1 : ℝ) 1)
    (hmin : IsMinOn (fun x : ℝ ↦ extLogPotential μ (x : ℂ)) (Set.Icc (-1 : ℝ) 1) x₀)
    (hm₀ : extLogPotential μ (x₀ : ℂ) = (m₀ : EReal)) :
    Tendsto (fun i ↦ (s i)⁻¹ *
        Real.log (sSup ((fun x : ℝ ↦ |(p i).eval x|) '' Set.Icc (-1 : ℝ) 1)))
      l (𝓝 (-m₀)) := by
  let P : ι → ℂ[X] := fun i ↦ (p i).map (algebraMap ℝ ℂ)
  let KC : Set ℂ := Complex.ofReal '' K
  have hKC : IsCompact KC := hK.image Complex.continuous_ofReal
  have hP_mon : ∀ᶠ i in l, (P i).Monic := hp_mon.mono fun _ h ↦ h.map _
  have hP_roots : ∀ᶠ i in l, ∀ w ∈ (P i).roots, w ∈ KC := by
    filter_upwards [hp_splits, hp_roots] with i hsp hrt w hw
    rw [show (P i).roots = (p i).roots.map Complex.ofReal from hsp.roots_map (algebraMap ℝ ℂ)]
      at hw
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hw
    exact ⟨r, hrt r hr, rfl⟩
  have htendC : ∀ f : C_c(ℂ, ℝ),
      Tendsto (fun i ↦ ∫ w, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)))
        l (𝓝 (∫ w, f w ∂(μ.map Complex.ofReal))) := by
    intro f
    let fR : ℝ →ᵇ ℝ := f.toBoundedContinuousFunction.compContinuous
      { toFun := Complex.ofReal, continuous_toFun := Complex.continuous_ofReal }
    have hmap_μ : ∫ w : ℂ, f w ∂(μ.map Complex.ofReal) = ∫ x : ℝ, fR x ∂μ :=
      integral_map Complex.measurable_ofReal.aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hmap_ν (i : ι) (hsp : (p i).Splits) :
        ∫ w : ℂ, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)) =
          ∫ x : ℝ, fR x ∂((ENNReal.ofReal (s i)⁻¹) • ((p i).roots.map Measure.dirac).sum) := by
      have hpush : ((ENNReal.ofReal (s i)⁻¹) • ((p i).roots.map Measure.dirac).sum).map
          Complex.ofReal = (ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i) := by
        rw [Measure.map_smul _ Complex.measurable_ofReal.aemeasurable,
          zeroCountingMeasure_def, hsp.roots_map (algebraMap ℝ ℂ), Multiset.map_map]
        congr 1
        induction (p i).roots using Multiset.induction_on with
        | empty => simp
        | cons a m ih =>
          rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
            Measure.map_add _ _ Complex.measurable_ofReal, ih,
            Measure.map_dirac' Complex.measurable_ofReal]
          rfl
      change ∫ w : ℂ, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i)) =
        ∫ x : ℝ, f (x : ℂ) ∂((ENNReal.ofReal (s i)⁻¹) • ((p i).roots.map Measure.dirac).sum)
      rw [← hpush]
      exact integral_map Complex.measurable_ofReal.aemeasurable
        f.continuous.measurable.aestronglyMeasurable
    have hev :
        (fun i ↦ ∫ w : ℂ, f w ∂((ENNReal.ofReal (s i)⁻¹) • zeroCountingMeasure (P i))) =ᶠ[l]
        fun i ↦ ∫ x : ℝ, fR x ∂((ENNReal.ofReal (s i)⁻¹) •
          ((p i).roots.map Measure.dirac).sum) :=
      hp_splits.mono fun i hsp ↦ hmap_ν i hsp
    rw [hmap_μ]
    exact (htend fR).congr' hev.symm
  have hmain := tendsto_inv_mul_log_sSup_norm_eval_of_isMinOn hKC hP_mon hP_roots hs_pos htendC
    hx₀ hmin hm₀
  refine hmain.congr' (Eventually.of_forall fun i ↦ ?_)
  have himg : (fun x : ℝ ↦ ‖(P i).eval (x : ℂ)‖) '' Set.Icc (-1 : ℝ) 1 =
      (fun x : ℝ ↦ |(p i).eval x|) '' Set.Icc (-1 : ℝ) 1 := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [P]
      rw [← Complex.coe_algebraMap, Polynomial.eval_map_apply, Complex.coe_algebraMap,
        Complex.norm_real, Real.norm_eq_abs]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      dsimp only [P]
      rw [← Complex.coe_algebraMap, Polynomial.eval_map_apply, Complex.coe_algebraMap,
        Complex.norm_real, Real.norm_eq_abs]
  rw [himg]

end MeasureTheory
