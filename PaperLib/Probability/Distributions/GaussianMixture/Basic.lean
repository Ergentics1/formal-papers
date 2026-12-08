/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import TauCeti.Probability.Distributions.GeneralizedGamma.Basic

import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Probability.Distributions.GeneralizedGamma.Moments
import TauCeti.Probability.Distributions.GeneralizedGamma.PDF
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Scale Mixtures of Centered Gaussians and Symmetric Generalized-Gamma Projection Laws

This module develops the measure-theoretic foundations of scale mixtures of centered real Gaussian
distributions, exact real-order absolute moments and linear-combination laws of i.i.d. mixtures,
and the symmetric generalized-Gamma projection laws $X_q$ ($1 < q < \infty$), including their
unconditional Hausdorff–Bernstein–Widder Gaussian-mixture representation and non-Gaussianity for
$q > 2$.

## Main declarations

- `ProbabilityTheory.gaussianScaleMixture`, `ProbabilityTheory.IsGaussianMixture`,
  `ProbabilityTheory.isProbabilityMeasure_gaussianScaleMixture`,
  `ProbabilityTheory.gaussianScaleMixture_dirac`,
  `ProbabilityTheory.gaussianScaleMixture_eq_map_mul`,
  `ProbabilityTheory.gaussianScaleMixture_map_neg`,
  `ProbabilityTheory.integral_gaussianScaleMixture`,
  `ProbabilityTheory.charFun_gaussianScaleMixture`,
  `ProbabilityTheory.gaussianScaleMixture_eq_withDensity`,
  `ProbabilityTheory.gaussianScaleMixture_eq_gaussianReal_iff`:
  scale-mixture kernel, multiplicative representation, characteristic function, Lebesgue density,
  and Gaussianity characterization.
- `ProbabilityTheory.integrable_rpow_abs_gaussianReal`,
  `ProbabilityTheory.integral_rpow_abs_gaussianReal`,
  `ProbabilityTheory.integrable_rpow_abs_gaussianScaleMixture_iff`,
  `ProbabilityTheory.integral_rpow_abs_gaussianScaleMixture`,
  `ProbabilityTheory.map_linearCombination_pi_gaussianScaleMixture`,
  `ProbabilityTheory.hasLaw_sum_mul_of_iIndepFun_gaussianScaleMixture`,
  `ProbabilityTheory.integral_rpow_abs_sum_mul_gaussianScaleMixture`:
  exact real-order moments and linear-combination laws of i.i.d. Gaussian mixtures.
- `ProbabilityTheory.symGenGammaPDFReal`, `ProbabilityTheory.symGenGammaLaw`,
  `ProbabilityTheory.isProbabilityMeasure_symGenGammaLaw`,
  `ProbabilityTheory.symGenGammaLaw_map_neg`,
  `ProbabilityTheory.integrable_rpow_abs_symGenGammaLaw`,
  `ProbabilityTheory.integral_rpow_abs_symGenGammaLaw`,
  `ProbabilityTheory.isGaussianMixture_symGenGammaLaw`,
  `ProbabilityTheory.not_isGaussian_symGenGammaLaw`:
  symmetric generalized-Gamma projection laws $X_q$ ($1 < q < \infty$) and their
  Hausdorff–Bernstein–Widder Gaussian-mixture representation for $q > 2$.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Scale mixtures of centered Gaussians -/

section ScaleMixture

private lemma measurable_gaussianReal_zero_sq :
    Measurable fun t : ℝ ↦ gaussianReal 0 (Real.toNNReal (t ^ 2)) :=
  measurable_gaussianReal.comp (measurable_const.prodMk (by fun_prop))

/-- The scale mixture of centered real Gaussian distributions with scale distribution `ν`,
defined as the kernel bind `ν.bind (fun t ↦ gaussianReal 0 (Real.toNNReal (t ^ 2)))`. -/
noncomputable def gaussianScaleMixture (ν : Measure ℝ) : Measure ℝ :=
  ν.bind fun t ↦ gaussianReal 0 (Real.toNNReal (t ^ 2))

lemma gaussianScaleMixture_def (ν : Measure ℝ) :
    gaussianScaleMixture ν = ν.bind fun t ↦ gaussianReal 0 (Real.toNNReal (t ^ 2)) := rfl

/-- A probability measure on `ℝ` is a *Gaussian scale mixture* (`IsGaussianMixture μ`) if it is
the scale mixture of centered Gaussians with respect to an almost surely positive scale
probability measure `ν`. -/
def IsGaussianMixture (μ : Measure ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧ μ = gaussianScaleMixture ν

@[simp, grind =]
lemma isGaussianMixture_iff {μ : Measure ℝ} :
    IsGaussianMixture μ ↔
      ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν (Iic 0) = 0 ∧ μ = gaussianScaleMixture ν :=
  Iff.rfl

/-- Every scale mixture with respect to a probability measure is a probability measure. -/
instance isProbabilityMeasure_gaussianScaleMixture (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (gaussianScaleMixture ν) where
  measure_univ := by
    rw [gaussianScaleMixture_def,
      Measure.bind_apply MeasurableSet.univ measurable_gaussianReal_zero_sq.aemeasurable]
    simp

@[simp]
lemma gaussianScaleMixture_dirac (σ : ℝ) :
    gaussianScaleMixture (Measure.dirac σ) = gaussianReal 0 (Real.toNNReal (σ ^ 2)) :=
  Measure.dirac_bind measurable_gaussianReal_zero_sq σ

/-- Multiplicative representation: for any measure `ν` on `ℝ`, `gaussianScaleMixture ν` is
the pushforward of `ν.prod (gaussianReal 0 1)` under multiplication `(y, z) ↦ y * z`. -/
theorem gaussianScaleMixture_eq_map_mul (ν : Measure ℝ) :
    gaussianScaleMixture ν = (ν.prod (gaussianReal 0 1)).map fun p : ℝ × ℝ ↦ p.1 * p.2 := by
  ext s hs
  rw [gaussianScaleMixture_def,
    Measure.bind_apply hs measurable_gaussianReal_zero_sq.aemeasurable,
    Measure.map_apply (by fun_prop) hs, Measure.prod_apply ((by fun_prop : Measurable _ ) hs)]
  refine lintegral_congr fun t ↦ ?_
  have hmap := gaussianReal_map_const_mul (μ := 0) (v := 1) t
  have hv : NNReal.mk (t ^ 2) (sq_nonneg t) * 1 = Real.toNNReal (t ^ 2) := by
    ext; simp [Real.coe_toNNReal _ (sq_nonneg t)]
  rw [mul_zero, hv] at hmap
  rw [← hmap, Measure.map_apply (by fun_prop) hs]
  rfl

/-- Every centered Gaussian scale mixture is symmetric under negation. -/
@[simp]
theorem gaussianScaleMixture_map_neg (ν : Measure ℝ) :
    (gaussianScaleMixture ν).map Neg.neg = gaussianScaleMixture ν := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, gaussianScaleMixture_def,
    Measure.bind_apply (measurable_neg hs) measurable_gaussianReal_zero_sq.aemeasurable,
    Measure.bind_apply hs measurable_gaussianReal_zero_sq.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hneg : (gaussianReal 0 (Real.toNNReal (t ^ 2))).map Neg.neg =
      gaussianReal 0 (Real.toNNReal (t ^ 2)) := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := Real.toNNReal (t ^ 2))
  conv_rhs => rw [← hneg, Measure.map_apply measurable_neg hs]

/-- Expectation against a Gaussian scale mixture equals the iterated expectation over the scale
and the centered Gaussian fiber. -/
theorem integral_gaussianScaleMixture {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ν : Measure ℝ} {f : ℝ → E} (hf : Integrable f (gaussianScaleMixture ν)) :
    ∫ x, f x ∂gaussianScaleMixture ν =
      ∫ t, ∫ x, f x ∂gaussianReal 0 (Real.toNNReal (t ^ 2)) ∂ν :=
  Measure.integral_bind measurable_gaussianReal_zero_sq.aemeasurable hf

/-- The characteristic function of `gaussianScaleMixture ν` is
`ξ ↦ ∫ t, exp (-(t^2 * ξ^2 / 2)) ∂ν`. -/
@[simp]
theorem charFun_gaussianScaleMixture (ν : Measure ℝ) [IsProbabilityMeasure ν] (ξ : ℝ) :
    charFun (gaussianScaleMixture ν) ξ =
      ∫ t, Complex.exp (-((t ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) ∂ν := by
  have _ : IsProbabilityMeasure (ν.bind fun t ↦ gaussianReal 0 (Real.toNNReal (t ^ 2))) :=
    isProbabilityMeasure_gaussianScaleMixture ν
  rw [gaussianScaleMixture_def,
    Measure.charFun_bind ν measurable_gaussianReal_zero_sq.aemeasurable]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ (sq_nonneg t)]
  push_cast
  ring_nf

private lemma gaussianPDFReal_zero_sq_le_inv_abs {t x : ℝ} (ht : 0 < t) (hx : x ≠ 0) :
    gaussianPDFReal 0 (Real.toNNReal (t ^ 2)) x ≤ (Real.sqrt (2 * π) * |x|)⁻¹ := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ (sq_nonneg t)]
  have hsq : Real.sqrt (2 * π * t ^ 2) = Real.sqrt (2 * π) * t := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  have hexp_ge : |x| / t ≤ Real.exp (x ^ 2 / (2 * t ^ 2)) := by
    have h1 : x ^ 2 / t ^ 2 ≤ Real.exp (x ^ 2 / t ^ 2) := by
      linarith [Real.add_one_le_exp (x ^ 2 / t ^ 2)]
    have h2 : Real.sqrt (x ^ 2 / t ^ 2) ≤ Real.sqrt (Real.exp (x ^ 2 / t ^ 2)) :=
      Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq_eq_abs, Real.sqrt_sq ht.le,
      ← Real.exp_half] at h2
    have hdiv : x ^ 2 / t ^ 2 / 2 = x ^ 2 / (2 * t ^ 2) := by ring
    rwa [hdiv] at h2
  have hexp_le : Real.exp (-x ^ 2 / (2 * t ^ 2)) ≤ t / |x| := by
    rw [neg_div, Real.exp_neg]
    have hxpos : 0 < |x| / t := div_pos (abs_pos.mpr hx) ht
    simpa [inv_div] using inv_anti₀ hxpos hexp_ge
  rw [hsq]
  calc (Real.sqrt (2 * π) * t)⁻¹ * Real.exp (-x ^ 2 / (2 * t ^ 2))
      ≤ (Real.sqrt (2 * π) * t)⁻¹ * (t / |x|) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (Real.sqrt (2 * π) * |x|)⁻¹ := by
        have hpi : Real.sqrt (2 * π) ≠ 0 := by positivity
        have habs : |x| ≠ 0 := abs_ne_zero.mpr hx
        field_simp [ht.ne', hpi, habs]

/-- For an almost surely positive probability measure `ν`, `gaussianScaleMixture ν` is
absolutely continuous with respect to Lebesgue measure with density
`x ↦ ∫ t, gaussianPDFReal 0 (Real.toNNReal (t ^ 2)) x ∂ν`. -/
theorem gaussianScaleMixture_eq_withDensity {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iic 0) = 0) :
    gaussianScaleMixture ν =
      volume.withDensity fun x ↦ ENNReal.ofReal
        (∫ t, gaussianPDFReal 0 (Real.toNNReal (t ^ 2)) x ∂ν) := by
  have hae_pos : ∀ᵐ t ∂ν, 0 < t := by
    rw [ae_iff]; convert hν using 2; ext t; simp
  have hmeas_pdf : Measurable fun p : ℝ × ℝ ↦ gaussianPDF 0 (Real.toNNReal (p.1 ^ 2)) p.2 :=
    measurable_uncurry_gaussianPDF.comp
      (measurable_const.prodMk ((continuous_real_toNNReal.comp (continuous_pow 2)).measurable.comp
        measurable_fst |>.prodMk measurable_snd))
  have h1 : gaussianScaleMixture ν =
      volume.withDensity fun x ↦ ∫⁻ t, gaussianPDF 0 (Real.toNNReal (t ^ 2)) x ∂ν := by
    ext s hs
    rw [gaussianScaleMixture_def,
      Measure.bind_apply hs measurable_gaussianReal_zero_sq.aemeasurable,
      withDensity_apply _ hs]
    have hcongr : (∫⁻ t, gaussianReal 0 (Real.toNNReal (t ^ 2)) s ∂ν) =
        ∫⁻ t, ∫⁻ x in s, gaussianPDF 0 (Real.toNNReal (t ^ 2)) x ∂volume ∂ν := by
      refine lintegral_congr_ae (hae_pos.mono fun t ht ↦ ?_)
      have hv : Real.toNNReal (t ^ 2) ≠ 0 := by
        intro h0
        have := congrArg NNReal.toReal h0
        simp only [Real.coe_toNNReal _ (sq_nonneg t), NNReal.coe_zero] at this
        exact (pow_pos ht 2).ne' this
      exact gaussianReal_apply 0 hv s
    rw [hcongr]
    exact lintegral_lintegral_swap hmeas_pdf.aemeasurable
  rw [h1]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hne0] with x hx
  have hint : Integrable (fun t ↦ gaussianPDFReal 0 (Real.toNNReal (t ^ 2)) x) ν := by
    refine (integrable_const (Real.sqrt (2 * π) * |x|)⁻¹).mono' ?_ ?_
    · exact (measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk
          ((continuous_real_toNNReal.comp (continuous_pow 2)).measurable.prodMk
            measurable_const))).aestronglyMeasurable
    · filter_upwards [hae_pos] with t ht
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussianPDFReal_zero_sq_le_inv_abs ht hx
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg _ _ _)]
  rfl

/-- Every Gaussian scale mixture (`IsGaussianMixture μ`) has no atoms. -/
theorem nullSingletonClass_of_isGaussianMixture {μ : Measure ℝ} (hμ : IsGaussianMixture μ) :
    NullSingletonClass μ := by
  obtain ⟨ν, hprob, hν, rfl⟩ := hμ
  rw [gaussianScaleMixture_eq_withDensity hν]
  infer_instance

/-- Every nondegenerate centered Gaussian distribution is a Gaussian scale mixture. -/
theorem isGaussianMixture_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    IsGaussianMixture (gaussianReal 0 v) := by
  refine ⟨Measure.dirac (Real.sqrt (v : ℝ)), inferInstance, ?_, ?_⟩
  · have hpos : 0 < Real.sqrt (v : ℝ) :=
      Real.sqrt_pos.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))
    simp [not_le.mpr hpos]
  · rw [gaussianScaleMixture_dirac]
    congr 1; ext
    simp [Real.sq_sqrt (NNReal.coe_nonneg v)]

/-- For an almost surely positive probability measure `ν`, `gaussianScaleMixture ν` is a Gaussian
distribution if and only if `ν` is a Dirac point mass. -/
theorem gaussianScaleMixture_eq_gaussianReal_iff {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Iic 0) = 0) :
    (∃ (m : ℝ) (v : ℝ≥0), gaussianScaleMixture ν = gaussianReal m v) ↔
      ∃ c : ℝ, ν = Measure.dirac c := by
  constructor
  · rintro ⟨m, v, hmv⟩
    have hm : m = 0 := by
      have hsym : (gaussianReal m v).map Neg.neg = gaussianReal m v := by
        rw [← hmv, gaussianScaleMixture_map_neg]
      have hneg := gaussianReal_map_neg (μ := m) (v := v)
      change (gaussianReal m v).map Neg.neg = gaussianReal (-m) v at hneg
      rw [hneg] at hsym
      have := (gaussianReal_ext_iff.mp hsym).1
      linarith
    subst hm
    let g : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (t ^ 2)
    have hg : Measurable g := continuous_real_toNNReal.measurable.comp (measurable_id.pow_const 2)
    let ν₂ : Measure ℝ≥0 := ν.map g
    have _ : IsProbabilityMeasure ν₂ :=
      ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hrep₁ : TauCeti.RepresentsLaplace ν₂ (fun s ↦ Real.exp (-(s * (v : ℝ)))) := by
      refine TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun s hs ↦ ?_⟩
      have hcf := congrArg (fun μ ↦ (charFun μ (Real.sqrt (2 * s))).re) hmv
      simp only [charFun_gaussianScaleMixture, charFun_gaussianReal, Complex.ofReal_zero,
        mul_zero, zero_mul, zero_sub] at hcf
      have hsq : Real.sqrt (2 * s) ^ 2 = 2 * s := Real.sq_sqrt (by linarith)
      have hre_rhs : (Complex.exp (-(↑(v : ℝ) * (↑(Real.sqrt (2 * s)) : ℂ) ^ 2 / 2))).re =
          Real.exp (-(s * (v : ℝ))) := by
        have harg : -(↑(v : ℝ) * (↑(Real.sqrt (2 * s)) : ℂ) ^ 2 / 2) =
            ((-(s * (v : ℝ)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_pow, hsq]; push_cast; ring
        rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
      have hint_c : Integrable
          (fun t : ℝ ↦ Complex.exp (-((t ^ 2 * Real.sqrt (2 * s) ^ 2 / 2 : ℝ) : ℂ))) ν := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
        rw [Complex.norm_exp]
        have hle : (-((t ^ 2 * Real.sqrt (2 * s) ^ 2 / 2 : ℝ) : ℂ)).re ≤ 0 := by
          simp only [Complex.neg_re, Complex.ofReal_re, neg_nonpos]; positivity
        exact Real.exp_le_one_iff.mpr hle
      have hre_lhs :
          (∫ t, Complex.exp (-((t ^ 2 * Real.sqrt (2 * s) ^ 2 / 2 : ℝ) : ℂ)) ∂ν).re =
            TauCeti.laplaceTransform ν₂ s := by
        have hre : (∫ t, Complex.exp (-((t ^ 2 * Real.sqrt (2 * s) ^ 2 / 2 : ℝ) : ℂ)) ∂ν).re =
            ∫ t, (Complex.exp (-((t ^ 2 * Real.sqrt (2 * s) ^ 2 / 2 : ℝ) : ℂ))).re ∂ν := by
          simpa only [RCLike.re_eq_complex_re] using (integral_re hint_c).symm
        rw [hre, TauCeti.laplaceTransform_apply, integral_map hg.aemeasurable (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        have harg : -((t ^ 2 * Real.sqrt (2 * s) ^ 2 / 2 : ℝ) : ℂ) =
            ((-(s * (g t : ℝ)) : ℝ) : ℂ) := by
          simp only [g, Real.coe_toNNReal _ (sq_nonneg t), hsq]; push_cast; ring
        rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
      rw [hre_lhs, hre_rhs] at hcf
      exact hcf.symm
    have hrep₂ : TauCeti.RepresentsLaplace (Measure.dirac v) (fun s ↦ Real.exp (-(s * (v : ℝ)))) :=
      TauCeti.representsLaplace_dirac v
    have hν₂ : ν₂ = Measure.dirac v := hrep₁.unique hrep₂
    refine ⟨Real.sqrt (v : ℝ), ?_⟩
    have hmass : ν {Real.sqrt (v : ℝ)}ᶜ = 0 := by
      have hpre : ν (g ⁻¹' {v}ᶜ) = 0 := by
        rw [← Measure.map_apply hg (measurableSet_singleton v).compl]
        change ν₂ {v}ᶜ = 0
        rw [hν₂]; simp
      have hsub : {Real.sqrt (v : ℝ)}ᶜ ⊆ Iic (0 : ℝ) ∪ g ⁻¹' {v}ᶜ := by
        intro t ht
        by_cases ht0 : t ≤ 0
        · exact Or.inl ht0
        · refine Or.inr fun hgt ↦ ht ?_
          simp only [mem_singleton_iff] at hgt ⊢
          have hsq : t ^ 2 = (v : ℝ) := by
            have := congrArg NNReal.toReal hgt
            simpa [g, Real.coe_toNNReal _ (sq_nonneg t)] using this
          rw [← hsq, Real.sqrt_sq (not_le.mp ht0).le]
      exact measure_mono_null hsub (measure_union_null hν hpre)
    ext s hs
    by_cases hmem : Real.sqrt (v : ℝ) ∈ s
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem hmem]
      have hscompl : ν sᶜ = 0 := by
        refine measure_mono_null ?_ hmass
        intro t ht hts
        exact ht (by rwa [mem_singleton_iff.mp hts])
      have := measure_add_measure_compl hs (μ := ν)
      rw [hscompl, add_zero, measure_univ] at this
      exact this
    · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem hmem]
      refine measure_mono_null ?_ hmass
      intro t ht hts
      exact hmem (by rwa [← mem_singleton_iff.mp hts])
  · rintro ⟨c, rfl⟩
    exact ⟨0, Real.toNNReal (c ^ 2), gaussianScaleMixture_dirac c⟩

end ScaleMixture

/-! ### 2. Real-order moments and linear combinations of i.i.d. Gaussian mixtures -/

section MomentsAndLinearCombinations

/-- Every nonnegative real power `|x| ^ p` is integrable under `gaussianReal μ v`. -/
theorem integrable_rpow_abs_gaussianReal (μ : ℝ) (v : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianReal μ v) := by
  let k : ℕ := Nat.ceil p
  have hpk : p ≤ (k : ℝ) := Nat.le_ceil p
  have hk_int : Integrable (fun x : ℝ ↦ 1 + |x| ^ k) (gaussianReal μ v) := by
    refine (integrable_const (1 : ℝ)).add ?_
    have hmem := memLp_id_gaussianReal (μ := μ) (v := v) k
    by_cases hk0 : k = 0
    · simp [hk0]
    · have h1 := hmem.integrable_norm_rpow (by exact_mod_cast hk0) (by simp)
      simpa [Real.rpow_natCast] using h1
  refine hk_int.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg x) p)]
  rcases le_or_gt |x| 1 with hx1 | hx1
  · have : |x| ^ p ≤ 1 := Real.rpow_le_one (abs_nonneg x) hx1 hp
    linarith [pow_nonneg (abs_nonneg x) k]
  · have : |x| ^ p ≤ |x| ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hpk
    rw [Real.rpow_natCast] at this
    linarith

/-- Scaling formula for real-order absolute moments of centered real Gaussians. -/
theorem integral_rpow_abs_gaussianReal (v : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) :
    ∫ x, |x| ^ p ∂gaussianReal 0 v = (v : ℝ) ^ (p / 2) * stdGaussianAbsMoment p := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [gaussianReal_zero_var, integral_dirac, abs_zero, NNReal.coe_zero]
    rcases hp.eq_or_lt with rfl | hp'
    · simp [stdGaussianAbsMoment_def]
    · rw [Real.zero_rpow hp'.ne', Real.zero_rpow (by linarith : p / 2 ≠ 0), zero_mul]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z ↦ Real.sqrt (v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul, mul_zero]
      congr 1; ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hcongr : (fun z : ℝ ↦ |Real.sqrt (v : ℝ) * z| ^ p) =
        fun z : ℝ ↦ (v : ℝ) ^ (p / 2) * |z| ^ p := by
      ext z
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg z), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (NNReal.coe_nonneg v)]
      congr 2; ring
    rw [hcongr, integral_const_mul, stdGaussianAbsMoment_def]

private lemma lintegral_rpow_abs_gaussianScaleMixture (ν : Measure ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ p) ∂gaussianScaleMixture ν =
      ENNReal.ofReal (stdGaussianAbsMoment p) * ∫⁻ t, ENNReal.ofReal (|t| ^ p) ∂ν := by
  rw [gaussianScaleMixture_def,
    Measure.lintegral_bind measurable_gaussianReal_zero_sq.aemeasurable (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun t ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_rpow_abs_gaussianReal 0 _ hp)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p),
    integral_rpow_abs_gaussianReal _ hp, Real.coe_toNNReal _ (sq_nonneg t),
    mul_comm, ENNReal.ofReal_mul (stdGaussianAbsMoment_pos (by linarith)).le]
  congr 2
  rw [← sq_abs t, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
  congr 1; ring

/-- A centered Gaussian scale mixture has a finite `p`-th absolute moment (`p ≥ 0`) if and only
if its mixing scale measure `ν` does. -/
theorem integrable_rpow_abs_gaussianScaleMixture_iff {ν : Measure ℝ}
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun x ↦ |x| ^ p) (gaussianScaleMixture ν) ↔
      Integrable (fun t ↦ |t| ^ p) ν := by
  have hmeas₁ : AEStronglyMeasurable (fun x : ℝ ↦ |x| ^ p) (gaussianScaleMixture ν) := by fun_prop
  have hmeas₂ : AEStronglyMeasurable (fun t : ℝ ↦ |t| ^ p) ν := by fun_prop
  have hpos : ENNReal.ofReal (stdGaussianAbsMoment p) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (stdGaussianAbsMoment_pos (by linarith))).ne'
  simp only [Integrable, hmeas₁, hmeas₂, true_and, hasFiniteIntegral_iff_eNorm]
  have h1 : ∀ x : ℝ, ‖|x| ^ p‖ₑ = ENNReal.ofReal (|x| ^ p) := fun x ↦
    Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg x) p)
  simp_rw [h1, lintegral_rpow_abs_gaussianScaleMixture ν hp,
    ENNReal.mul_lt_top_iff]
  constructor
  · rintro (⟨_, h⟩ | h | h)
    · exact h
    · exact absurd h hpos
    · rw [h]; exact ENNReal.zero_lt_top
  · intro h
    exact Or.inl ⟨ENNReal.ofReal_lt_top, h⟩

/-- Exact `p`-th absolute moment identity for a Gaussian scale mixture (`p ≥ 0`). -/
theorem integral_rpow_abs_gaussianScaleMixture (ν : Measure ℝ)
    {p : ℝ} (hp : 0 ≤ p) :
    ∫ x, |x| ^ p ∂gaussianScaleMixture ν =
      stdGaussianAbsMoment p * ∫ t, |t| ^ p ∂ν := by
  by_cases h : Integrable (fun t : ℝ ↦ |t| ^ p) ν
  · have h' : Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianScaleMixture ν) :=
      (integrable_rpow_abs_gaussianScaleMixture_iff hp).mpr h
    rw [integral_gaussianScaleMixture h', ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [integral_rpow_abs_gaussianReal _ hp, Real.coe_toNNReal _ (sq_nonneg t), mul_comm]
    congr 1
    rw [← sq_abs t, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg t)]
    congr 1; ring
  · have h' : ¬ Integrable (fun x : ℝ ↦ |x| ^ p) (gaussianScaleMixture ν) := by
      rwa [integrable_rpow_abs_gaussianScaleMixture_iff hp]
    rw [integral_undef h, integral_undef h', mul_zero]

/-- Any linear combination `∑ i, a i * X i` of independent coordinates distributed as
`gaussianScaleMixture ν` is again a Gaussian scale mixture with scale distribution equal to the
law of `√(∑ i, a i ^ 2 * Y i ^ 2)` for i.i.d. `Y i ∼ ν`. -/
theorem map_linearCombination_pi_gaussianScaleMixture {n : ℕ} (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (a : Fin n → ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianScaleMixture ν).map (fun x ↦ ∑ i, a i * x i) =
      gaussianScaleMixture
        ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2)) := by
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, a i * x i) := by fun_prop
  have hmeas_sqrt : Measurable (fun y : Fin n → ℝ ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2)) := by
    fun_prop
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2)) :=
    ⟨by rw [Measure.map_apply hmeas_sqrt MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_apply, integral_map hmeas_sum.aemeasurable (by fun_prop),
    charFun_gaussianScaleMixture, integral_map hmeas_sqrt.aemeasurable (by fun_prop)]
  have hmul : (fun x : Fin n → ℝ ↦ Complex.exp ((inner ℝ (∑ i, a i * x i) ξ : ℂ) * Complex.I)) =
      fun x ↦ ∏ i : Fin n, Complex.exp ((inner ℝ (x i) (a i * ξ) : ℂ) * Complex.I) := by
    ext x
    rw [← Complex.exp_sum]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hmul, integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ gaussianScaleMixture ν)
    (f := fun i u ↦ Complex.exp ((inner ℝ u (a i * ξ) : ℂ) * Complex.I))]
  have hcf_i : ∀ i : Fin n,
      (∫ u, Complex.exp ((inner ℝ u (a i * ξ) : ℂ) * Complex.I) ∂gaussianScaleMixture ν) =
        ∫ y, Complex.exp (-((a i ^ 2 * y ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)) ∂ν := fun i ↦ by
    have := charFun_gaussianScaleMixture ν (a i * ξ)
    rw [charFun_apply] at this
    rw [this]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only; congr 2; push_cast; ring
  simp_rw [hcf_i]
  rw [← integral_fintype_prod_eq_prod (μ := fun _ : Fin n ↦ ν)
    (f := fun i y ↦ Complex.exp (-((a i ^ 2 * y ^ 2 * ξ ^ 2 / 2 : ℝ) : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [← Complex.exp_sum, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
  congr 1
  simp only [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.sum_mul]

/-- Random-variable form of `map_linearCombination_pi_gaussianScaleMixture`: for i.i.d. random
variables `X i ∼ gaussianScaleMixture ν`, `∑ i, a i * X i` has law equal to the Gaussian scale
mixture with mixing variable `√(∑ i, a i ^ 2 * Y i ^ 2)`. -/
theorem hasLaw_sum_mul_of_iIndepFun_gaussianScaleMixture {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianScaleMixture ν) P)
    (a : Fin n → ℝ) :
    HasLaw (fun ω ↦ ∑ i, a i * X i ω)
      (gaussianScaleMixture
        ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2))) P := by
  have hpi : P.map (fun ω i ↦ X i ω) = Measure.pi fun _ : Fin n ↦ gaussianScaleMixture ν := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hlaw i).aemeasurable).mp hindep]
    congr 1; funext i; exact (hlaw i).map_eq
  have hmeas_sum : Measurable (fun x : Fin n → ℝ ↦ ∑ i, a i * x i) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  have hcomp : (fun ω ↦ ∑ i, a i * X i ω) = (fun x : Fin n → ℝ ↦ ∑ i, a i * x i) ∘
      (fun ω i ↦ X i ω) := rfl
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_sum.aemeasurable
    (AEMeasurable.of_eval fun i ↦ (hlaw i).aemeasurable), hpi]
  exact map_linearCombination_pi_gaussianScaleMixture ν a

/-- Moment factorization for linear combinations of i.i.d. Gaussian mixtures: for all `p ≥ 0`,
`E |∑ i, a i * X i|^p = E |G|^p * E [(∑ i, a i^2 * Y i^2)^(p/2)]`. -/
theorem integral_rpow_abs_sum_mul_gaussianScaleMixture {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure ℝ}
    [IsProbabilityMeasure ν] {X : Fin n → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (gaussianScaleMixture ν) P)
    (a : Fin n → ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ∫ ω, |∑ i, a i * X i ω| ^ p ∂P =
      stdGaussianAbsMoment p *
        ∫ y, (∑ i, a i ^ 2 * y i ^ 2) ^ (p / 2) ∂Measure.pi fun _ : Fin n ↦ ν := by
  have hsum := hasLaw_sum_mul_of_iIndepFun_gaussianScaleMixture hindep hlaw a
  have hmeas_sqrt : Measurable (fun y : Fin n → ℝ ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2)) := by
    fun_prop
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2)) :=
    ⟨by rw [Measure.map_apply hmeas_sqrt MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hlhs : ∫ ω, |∑ i, a i * X i ω| ^ p ∂P =
      ∫ x, |x| ^ p ∂gaussianScaleMixture
        ((Measure.pi fun _ : Fin n ↦ ν).map fun y ↦ Real.sqrt (∑ i, a i ^ 2 * y i ^ 2)) := by
    rw [← hsum.map_eq, integral_map hsum.aemeasurable (by fun_prop)]
  rw [hlhs, integral_rpow_abs_gaussianScaleMixture _ hp,
    integral_map hmeas_sqrt.aemeasurable (by fun_prop)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hnn : 0 ≤ ∑ i, a i ^ 2 * y i ^ 2 := Finset.sum_nonneg fun i _ ↦ by positivity
  rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
  congr 1; ring

end MomentsAndLinearCombinations

/-! ### 3. Symmetric generalized-Gamma projection laws `X_q` (`1 < q < ∞`) -/

section SymGenGamma

/-- Real probability density of the symmetric generalized-Gamma projection law `X_q` for `q > 1`,
proportional to `|t|^((2 - q) / (q - 1)) * exp (-|t|^(q / (q - 1)))`, and `0` at `t = 0` or
`q ≤ 1`. -/
noncomputable def symGenGammaPDFReal (q t : ℝ) : ℝ :=
  if 1 < q ∧ t ≠ 0 then
    q / (2 * (q - 1) * Real.Gamma (1 / q)) *
      |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1)))
  else 0

lemma symGenGammaPDFReal_def (q t : ℝ) :
    symGenGammaPDFReal q t =
      if 1 < q ∧ t ≠ 0 then
        q / (2 * (q - 1) * Real.Gamma (1 / q)) *
          |t| ^ ((2 - q) / (q - 1)) * Real.exp (-|t| ^ (q / (q - 1)))
      else 0 := rfl

lemma symGenGammaPDFReal_nonneg (q t : ℝ) : 0 ≤ symGenGammaPDFReal q t := by
  rw [symGenGammaPDFReal_def]
  split_ifs with h
  · have hq : 0 < q := by linarith [h.1]
    have hq1 : 0 < q - 1 := by linarith [h.1]
    have hΓ : 0 < Real.Gamma (1 / q) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  · exact le_rfl

@[simp]
lemma symGenGammaPDFReal_neg (q t : ℝ) : symGenGammaPDFReal q (-t) = symGenGammaPDFReal q t := by
  simp only [symGenGammaPDFReal_def, neg_ne_zero, abs_neg]

@[fun_prop]
lemma measurable_symGenGammaPDFReal (q : ℝ) : Measurable (symGenGammaPDFReal q) := by
  unfold symGenGammaPDFReal
  have hset : MeasurableSet {t : ℝ | 1 < q ∧ t ≠ 0} :=
    (MeasurableSet.const (1 < q)).inter (measurableSet_singleton (0 : ℝ)).compl
  exact Measurable.ite hset (by fun_prop) measurable_const

/-- The symmetric generalized-Gamma projection law `X_q` on `ℝ`, with Lebesgue density
`symGenGammaPDFReal q`. -/
noncomputable def symGenGammaLaw (q : ℝ) : Measure ℝ :=
  volume.withDensity fun t ↦ ENNReal.ofReal (symGenGammaPDFReal q t)

lemma symGenGammaLaw_def (q : ℝ) :
    symGenGammaLaw q = volume.withDensity fun t ↦ ENNReal.ofReal (symGenGammaPDFReal q t) := rfl

private lemma withDensity_volume_map_neg {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity f).map Neg.neg = volume.withDensity fun t ↦ f (-t) := by
  ext s hs
  rw [Measure.map_apply measurable_neg hs, withDensity_apply _ (measurable_neg hs),
    withDensity_apply _ hs]
  have h : ∫⁻ x in s, f (-x) ∂volume = ∫⁻ x in s, (f ∘ Neg.neg) x ∂(volume.map Neg.neg) := by
    rw [Measure.map_neg_eq_self]; rfl
  rw [h, setLIntegral_map hs (hf.comp measurable_neg) measurable_neg]
  simp only [Function.comp_apply, neg_neg]

/-- Symmetrization bridge: for `q > 1`, `symGenGammaLaw q` is the equal-weight symmetrization of
`TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1`. -/
theorem symGenGammaLaw_eq_half_add_map_neg {q : ℝ} (hq : 1 < q) :
    symGenGammaLaw q =
      (2⁻¹ : ℝ≥0∞) • TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1 +
        (2⁻¹ : ℝ≥0∞) •
          (TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1).map Neg.neg := by
  have ha : 0 < 1 / q := by positivity
  have hq1 : 0 < q - 1 := by linarith
  have hc : q / (q - 1) ≠ 0 := by positivity
  have hpdf := TauCeti.Probability.generalizedGammaMeasure_eq_withDensity (1 / q) (q / (q - 1)) 1
  set f := TauCeti.Probability.generalizedGammaPDF (1 / q) (q / (q - 1)) 1
  have hf : Measurable f := TauCeti.Probability.measurable_generalizedGammaPDF _ _ _
  have h2ne : (2⁻¹ : ℝ≥0∞) ≠ ∞ := by simp
  rw [symGenGammaLaw_def, hpdf, withDensity_volume_map_neg hf,
    ← withDensity_smul' (2⁻¹ : ℝ≥0∞) f h2ne,
    ← withDensity_smul' (2⁻¹ : ℝ≥0∞) (fun t ↦ f (-t)) h2ne,
    ← withDensity_add_left (hf.const_smul _)]
  refine withDensity_congr_ae ?_
  have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne0] with t ht
  have hexp : (1 / q) * (q / (q - 1)) - 1 = (2 - q) / (q - 1) := by
    field_simp [hq1.ne', (show q ≠ 0 by linarith)]; ring
  have hcoeff : |q / (q - 1)| / (1 * Real.Gamma (1 / q)) = q / ((q - 1) * Real.Gamma (1 / q)) := by
    rw [abs_of_pos (by positivity : 0 < q / (q - 1)), one_mul, div_div]
  have h2 : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hΓne : Real.Gamma (1 / q) ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
  rcases lt_or_gt_of_ne ht with hneg | hpos
  · have hft : f t = 0 := TauCeti.Probability.generalizedGammaPDF_of_nonpos hneg.le
    have hfmt : f (-t) = ENNReal.ofReal
        (q / ((q - 1) * Real.Gamma (1 / q)) * (-t) ^ ((2 - q) / (q - 1)) *
          Real.exp (-(-t) ^ (q / (q - 1)))) := by
      simp only [f, TauCeti.Probability.generalizedGammaPDF_of_pos ha hc one_pos (neg_pos.mpr hneg),
        div_one, hcoeff, hexp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hft, mul_zero, zero_add, hfmt, h2,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    congr 1
    rw [symGenGammaPDFReal_def, ite_eq_left ⟨hq, ht⟩, abs_of_neg hneg]
    field_simp [hq1.ne', hΓne]
  · have hfmt : f (-t) = 0 := TauCeti.Probability.generalizedGammaPDF_of_nonpos (by linarith)
    have hft : f t = ENNReal.ofReal
        (q / ((q - 1) * Real.Gamma (1 / q)) * t ^ ((2 - q) / (q - 1)) *
          Real.exp (-t ^ (q / (q - 1)))) := by
      simp only [f, TauCeti.Probability.generalizedGammaPDF_of_pos ha hc one_pos hpos,
        div_one, hcoeff, hexp]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hfmt, mul_zero, add_zero, hft, h2,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    congr 1
    rw [symGenGammaPDFReal_def, ite_eq_left ⟨hq, ht⟩, abs_of_pos hpos]
    field_simp [hq1.ne', hΓne]

/-- For `q > 1`, `symGenGammaLaw q` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_symGenGammaLaw {q : ℝ} (hq : 1 < q) :
    IsProbabilityMeasure (symGenGammaLaw q) := by
  have hq1 : 0 < q - 1 := by linarith
  have hprob := TauCeti.Probability.isProbabilityMeasure_generalizedGammaMeasure
    (a := 1 / q) (c := q / (q - 1)) (s := 1) (by positivity) (by positivity) one_pos
  refine ⟨?_⟩
  rw [symGenGammaLaw_eq_half_add_map_neg hq]
  simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ,
    hprob.measure_univ, mul_one, ENNReal.inv_two_add_inv_two]

/-- `symGenGammaLaw q` is symmetric under negation for every `q : ℝ`. -/
@[simp]
theorem symGenGammaLaw_map_neg (q : ℝ) :
    (symGenGammaLaw q).map Neg.neg = symGenGammaLaw q := by
  rw [symGenGammaLaw_def,
    withDensity_volume_map_neg (measurable_symGenGammaPDFReal q).ennreal_ofReal]
  congr 1; funext t; rw [symGenGammaPDFReal_neg]

private lemma symGenGamma_moment_aux {q p : ℝ} (hq : 1 < q) (hp : -(1 / (q - 1)) < p) :
    0 < 1 / q + p / (q / (q - 1)) ∧
      Integrable (fun t : ℝ ↦ |t| ^ p)
        (TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1) ∧
      Integrable (fun t : ℝ ↦ |t| ^ p)
        ((TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1).map Neg.neg) := by
  have ha : 0 < 1 / q := by positivity
  have hq1 : 0 < q - 1 := by linarith
  have hcond : 0 < 1 / q + p / (q / (q - 1)) := by
    have h1 : 0 < 1 + p * (q - 1) := by
      have := mul_lt_mul_of_pos_right hp hq1
      field_simp [hq1.ne'] at this; linarith
    have h2 : 1 / q + p / (q / (q - 1)) = (1 + p * (q - 1)) / q := by
      field_simp [hq1.ne', (show q ≠ 0 by linarith)]
    rw [h2]; positivity
  have hpos_int : Integrable (fun t : ℝ ↦ |t| ^ p)
      (TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1) := by
    refine ((TauCeti.Probability.integrable_rpow_generalizedGammaMeasure_iff ha one_pos p).mpr
      hcond).congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_generalizedGammaMeasure (1 / q) (q / (q - 1)) 1]
      with t ht
    rw [abs_of_pos ht]
  have hneg_int : Integrable (fun t : ℝ ↦ |t| ^ p)
      ((TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1).map Neg.neg) := by
    rw [integrable_map_measure (continuous_abs.measurable.pow_const p).aestronglyMeasurable
      measurable_neg.aemeasurable]
    simpa [Function.comp_def, abs_neg] using hpos_int
  exact ⟨hcond, hpos_int, hneg_int⟩

/-- For `q > 1` and `p > -(1 / (q - 1))` (in particular all `p ≥ 0`), `|t|^p` is integrable under
`symGenGammaLaw q`. -/
theorem integrable_rpow_abs_symGenGammaLaw {q p : ℝ} (hq : 1 < q) (hp : -(1 / (q - 1)) < p) :
    Integrable (fun t : ℝ ↦ |t| ^ p) (symGenGammaLaw q) := by
  obtain ⟨_, hpos_int, hneg_int⟩ := symGenGamma_moment_aux hq hp
  rw [symGenGammaLaw_eq_half_add_map_neg hq]
  exact (hpos_int.smul_measure (by norm_num)).add_measure (hneg_int.smul_measure (by norm_num))

/-- Exact closed-form Gamma moment formula for `symGenGammaLaw q` (`q > 1`, `p > -1 / (q - 1)`). -/
theorem integral_rpow_abs_symGenGammaLaw {q p : ℝ} (hq : 1 < q) (hp : -(1 / (q - 1)) < p) :
    ∫ t, |t| ^ p ∂symGenGammaLaw q =
      Real.Gamma (1 / q + p * (q - 1) / q) / Real.Gamma (1 / q) := by
  have ha : 0 < 1 / q := by positivity
  have hq1 : 0 < q - 1 := by linarith
  have hc : q / (q - 1) ≠ 0 := by positivity
  obtain ⟨hcond, hpos_int, hneg_int⟩ := symGenGamma_moment_aux hq hp
  set μpos := TauCeti.Probability.generalizedGammaMeasure (1 / q) (q / (q - 1)) 1
  have hval : ∫ t, |t| ^ p ∂μpos = Real.Gamma (1 / q + p * (q - 1) / q) / Real.Gamma (1 / q) := by
    have hcongr : ∫ t, |t| ^ p ∂μpos = ∫ t, t ^ p ∂μpos := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.Probability.ae_pos_generalizedGammaMeasure (1 / q) (q / (q - 1)) 1]
        with t ht
      rw [abs_of_pos ht]
    rw [hcongr, TauCeti.Probability.integral_rpow_generalizedGammaMeasure ha hc one_pos hcond,
      Real.one_rpow, one_mul]
    congr 2; field_simp [hq1.ne', (show q ≠ 0 by linarith)]
  rw [symGenGammaLaw_eq_half_add_map_neg hq,
    integral_add_measure (hpos_int.smul_measure (by norm_num))
      (hneg_int.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable
      (continuous_abs.measurable.pow_const p).aestronglyMeasurable]
  simp only [abs_neg, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, hval]
  ring

/-- For every `q > 2`, the symmetric generalized-Gamma projection law `symGenGammaLaw q` is a
scale mixture of centered Gaussians (proved unconditionally via the open-half-line
Hausdorff–Bernstein–Widder theorem). -/
theorem isGaussianMixture_symGenGammaLaw {q : ℝ} (hq : 2 < q) :
    IsGaussianMixture (symGenGammaLaw q) := by
  have hq1 : 1 < q := by linarith
  have hqsub : 0 < q - 1 := by linarith
  have hC_pos : 0 < q / (2 * (q - 1) * Real.Gamma (1 / q)) := by
    have hΓ : 0 < Real.Gamma (1 / q) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  set C : ℝ := q / (2 * (q - 1) * Real.Gamma (1 / q))
  set α : ℝ := (q - 2) / (2 * (q - 1))
  set β : ℝ := q / (2 * (q - 1))
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hβ_le : β ≤ 1 := by
    rw [div_le_one (by linarith : (0 : ℝ) < 2 * (q - 1))]; linarith
  let g : ℝ → ℝ := fun s ↦ C * 2 ^ (-α) * s ^ (-α) * Real.exp (-(2 ^ β) * s ^ β)
  have hcm : TauCeti.IsCompletelyMonotoneOnIoi g := by
    have h1 : TauCeti.IsCompletelyMonotoneOnIoi fun s : ℝ ↦ s ^ (-α) :=
      TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hα_pos.le
    have h2 : TauCeti.IsCompletelyMonotoneOnIoi fun s : ℝ ↦ Real.exp (-(2 ^ β) * s ^ β) :=
      (TauCeti.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul_rpow
        (by positivity : (0 : ℝ) ≤ 2 ^ β) hβ_pos.le hβ_le).isCompletelyMonotoneOnIoi
    refine ((h1.mul h2).smul (c := C * 2 ^ (-α)) (by positivity)).congr fun s _ ↦ ?_
    simp only [g, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
  obtain ⟨μ, hμ⟩ := TauCeti.exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  have _ : SigmaFinite μ := hμ.sigmaFinite
  have hg_pdf : ∀ x : ℝ, x ≠ 0 → g (x ^ 2 / 2) = symGenGammaPDFReal q x := fun x hx ↦ by
    have hmul : 2 ^ (-α) * (x ^ 2 / 2) ^ (-α) = |x| ^ ((2 - q) / (q - 1)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ two_ne_zero,
        ← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      congr 1; simp only [α, Nat.cast_ofNat]; field_simp [hqsub.ne']; ring
    have hexp : 2 ^ β * (x ^ 2 / 2) ^ β = |x| ^ (q / (q - 1)) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), mul_div_cancel₀ _ two_ne_zero,
        ← sq_abs x, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
      congr 1; simp only [β, Nat.cast_ofNat]; field_simp [hqsub.ne']
    rw [symGenGammaPDFReal_def, ite_eq_left ⟨hq1, hx⟩]
    dsimp only [g]
    rw [mul_assoc C, hmul, neg_mul, hexp]
  have hof_lap : ∀ s : ℝ, 0 < s →
      ENNReal.ofReal (g s) = ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(s * (u : ℝ)))) ∂μ := by
    intro s hs
    rw [hμ.eq_laplaceTransform hs, TauCeti.laplaceTransform_apply,
      ofReal_integral_eq_lintegral_ofReal (hμ.integrable hs)
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hμ0 : μ {0} = 0 := by
    have hle_n : ∀ n : ℕ, μ {0} ≤ ENNReal.ofReal (g ((n : ℝ) + 1)) := fun n ↦ by
      have hs : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [hof_lap ((n : ℝ) + 1) hs]
      calc μ {0}
          = ∫⁻ u in ({0} : Set ℝ≥0),
              ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1) * (u : ℝ)))) ∂μ := by simp
        _ ≤ ∫⁻ u : ℝ≥0, ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1) * (u : ℝ)))) ∂μ :=
            setLIntegral_le_lintegral _ _
    have htend_g : Tendsto (fun n : ℕ ↦ g ((n : ℝ) + 1)) atTop (nhds 0) := by
      refine squeeze_zero (g := fun n : ℕ ↦ C * 2 ^ (-α) * ((n : ℝ) + 1) ^ (-α))
        (fun n ↦ ?_) (fun n ↦ ?_) ?_
      · simp only [g]; positivity
      · simp only [g]
        have hexp1 : Real.exp (-(2 ^ β) * ((n : ℝ) + 1) ^ β) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have : 0 ≤ 2 ^ β * ((n : ℝ) + 1) ^ β := by positivity
            linarith)
        calc C * 2 ^ (-α) * ((n : ℝ) + 1) ^ (-α) * Real.exp (-(2 ^ β) * ((n : ℝ) + 1) ^ β)
            ≤ C * 2 ^ (-α) * ((n : ℝ) + 1) ^ (-α) * 1 :=
              mul_le_mul_of_nonneg_left hexp1 (by positivity)
          _ = C * 2 ^ (-α) * ((n : ℝ) + 1) ^ (-α) := mul_one _
      · have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-α)) atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop hα_pos).comp
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using h1.const_mul (C * 2 ^ (-α))
    have htend_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (g ((n : ℝ) + 1))) atTop (nhds 0) := by
      simpa [ENNReal.ofReal_zero, Function.comp_def] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htend_g
    exact le_antisymm (ge_of_tendsto htend_enn (Eventually.of_forall hle_n)) bot_le
  let w : ℝ≥0 → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (Real.sqrt (2 * π / (u : ℝ)))
  let μ' : Measure ℝ≥0 := μ.withDensity w
  let ϕ : ℝ≥0 → ℝ := fun u ↦ (Real.sqrt (u : ℝ))⁻¹
  have hϕ : Measurable ϕ :=
    (Real.continuous_sqrt.measurable.comp NNReal.continuous_coe.measurable).inv
  have hw : Measurable w :=
    (Real.continuous_sqrt.measurable.comp
      (measurable_const.div NNReal.continuous_coe.measurable)).ennreal_ofReal
  let ν : Measure ℝ := μ'.map ϕ
  have hae_u : ∀ᵐ u : ℝ≥0 ∂μ, 0 < (u : ℝ) := by
    rw [ae_iff]
    convert hμ0 using 2
    ext u; simp
  have hkernel : ∀ (x : ℝ), x ≠ 0 → ∀ (u : ℝ≥0), 0 < (u : ℝ) →
      w u * gaussianPDF 0 (Real.toNNReal ((ϕ u) ^ 2)) x =
        ENNReal.ofReal (Real.exp (-((x ^ 2 / 2) * (u : ℝ)))) := fun x _ u hu ↦ by
    simp only [w, gaussianPDF_def, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      gaussianPDFReal_def, sub_zero, ϕ]
    congr 1
    have hϕsq : (Real.sqrt (u : ℝ))⁻¹ ^ 2 = (u : ℝ)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hu.le]
    rw [hϕsq, Real.coe_toNNReal _ (inv_nonneg.mpr hu.le), ← div_eq_mul_inv]
    have hsq_pos : 0 < Real.sqrt (2 * π / (u : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    rw [mul_inv_cancel_left₀ hsq_pos.ne']
    congr 1; field_simp [hu.ne']
  have hslice : ∀ x : ℝ, x ≠ 0 →
      ∫⁻ u : ℝ≥0, w u * gaussianPDF 0 (Real.toNNReal ((ϕ u) ^ 2)) x ∂μ =
        ENNReal.ofReal (symGenGammaPDFReal q x) := fun x hx ↦ by
    rw [lintegral_congr_ae (hae_u.mono fun u hu ↦ hkernel x hx u hu),
      ← hof_lap (x ^ 2 / 2) (by positivity), hg_pdf x hx]
  have hmeas_prod : Measurable fun p : ℝ × ℝ≥0 ↦
      w p.2 * gaussianPDF 0 (Real.toNNReal ((ϕ p.2) ^ 2)) p.1 :=
    (hw.comp measurable_snd).mul (measurable_uncurry_gaussianPDF.comp
      (measurable_const.prodMk
        (((continuous_real_toNNReal.comp (continuous_pow 2)).measurable.comp
          (hϕ.comp measurable_snd)).prodMk measurable_fst)))
  have hμ'_univ : μ' univ = 1 := by
    have hprob_q := isProbabilityMeasure_symGenGammaLaw hq1
    have h1 : (1 : ℝ≥0∞) = ∫⁻ x, ENNReal.ofReal (symGenGammaPDFReal q x) ∂volume := by
      have := hprob_q.measure_univ
      rw [symGenGammaLaw_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      exact this.symm
    have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    have hinner : ∀ᵐ u : ℝ≥0 ∂μ,
        (∫⁻ x, w u * gaussianPDF 0 (Real.toNNReal ((ϕ u) ^ 2)) x ∂volume) = w u :=
      hae_u.mono fun u hu ↦ by
        rw [lintegral_const_mul _ (measurable_gaussianPDF _ _)]
        have hv : Real.toNNReal ((ϕ u) ^ 2) ≠ 0 := by
          intro h0
          have := congrArg NNReal.toReal h0
          simp only [NNReal.coe_zero, ϕ, inv_pow, Real.sq_sqrt hu.le] at this
          rw [Real.coe_toNNReal _ (inv_nonneg.mpr hu.le)] at this
          exact (inv_pos.mpr hu).ne' this
        rw [lintegral_gaussianPDF_eq_one 0 hv, mul_one]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_congr_ae hinner, ← lintegral_lintegral_swap hmeas_prod.aemeasurable,
      lintegral_congr_ae (hne0.mono fun x hx ↦ hslice x hx), ← h1]
  have hprob_ν : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply hϕ MeasurableSet.univ, preimage_univ]; exact hμ'_univ⟩
  have hν_pos : ν (Iic 0) = 0 := by
    rw [Measure.map_apply hϕ measurableSet_Iic, withDensity_apply _ (hϕ measurableSet_Iic)]
    have hsub : ϕ ⁻¹' Iic 0 ⊆ ({0} : Set ℝ≥0) := fun u hu ↦ by
      simp only [mem_preimage, mem_Iic, ϕ] at hu
      by_contra hne
      have hupos : 0 < (u : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)
      exact not_lt.mpr hu (by positivity)
    exact le_antisymm ((lintegral_mono_set hsub).trans (by simp [hμ0])) bot_le
  refine ⟨ν, hprob_ν, hν_pos, ?_⟩
  ext s hs
  rw [symGenGammaLaw_def, withDensity_apply _ hs, gaussianScaleMixture_def,
    Measure.bind_apply hs measurable_gaussianReal_zero_sq.aemeasurable]
  have hmap_l : (∫⁻ t, gaussianReal 0 (Real.toNNReal (t ^ 2)) s ∂ν) =
      ∫⁻ u, w u * gaussianReal 0 (Real.toNNReal ((ϕ u) ^ 2)) s ∂μ := by
    change ∫⁻ t, ((fun m : Measure ℝ ↦ m s) ∘ fun t ↦ gaussianReal 0 (Real.toNNReal (t ^ 2))) t
      ∂(μ'.map ϕ) = _
    rw [lintegral_map ((Measure.measurable_coe hs).comp measurable_gaussianReal_zero_sq) hϕ]
    change ∫⁻ u, ((fun m : Measure ℝ ↦ m s) ∘ (fun t ↦ gaussianReal 0 (Real.toNNReal (t ^ 2))) ∘ ϕ)
      u ∂(μ.withDensity w) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hw
      ((Measure.measurable_coe hs).comp (measurable_gaussianReal_zero_sq.comp hϕ))]
    rfl
  rw [hmap_l]
  have hcongr_u :
      (∫⁻ u : ℝ≥0, w u * gaussianReal 0 (Real.toNNReal ((ϕ u) ^ 2)) s ∂μ) =
        ∫⁻ u : ℝ≥0, ∫⁻ x in s, w u * gaussianPDF 0 (Real.toNNReal ((ϕ u) ^ 2)) x ∂volume ∂μ := by
    refine lintegral_congr_ae (hae_u.mono fun u hu ↦ ?_)
    dsimp only
    have hv : Real.toNNReal ((ϕ u) ^ 2) ≠ 0 := by
      intro h0
      have := congrArg NNReal.toReal h0
      simp only [NNReal.coe_zero, ϕ, inv_pow, Real.sq_sqrt hu.le] at this
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hu.le)] at this
      exact (inv_pos.mpr hu).ne' this
    rw [gaussianReal_apply 0 hv s, ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  rw [hcongr_u, ← lintegral_lintegral_swap hmeas_prod.aemeasurable]
  have hne0 : ∀ᵐ x : ℝ ∂(volume.restrict s), x ≠ 0 :=
    ae_restrict_of_ae (by rw [ae_iff]; simp)
  exact (lintegral_congr_ae (hne0.mono fun x hx ↦ hslice x hx)).symm

/-- For every `q > 2`, `symGenGammaLaw q` is not a real Gaussian distribution. -/
theorem not_isGaussian_symGenGammaLaw {q : ℝ} (hq : 2 < q) :
    ¬ ∃ (m : ℝ) (v : ℝ≥0), symGenGammaLaw q = gaussianReal m v := by
  rintro ⟨m, v, hmv⟩
  have hq1 : 1 < q := by linarith
  have hv : v ≠ 0 := by
    rintro rfl
    have h0 : symGenGammaLaw q {m} = 0 := by
      rw [symGenGammaLaw_def]; exact measure_singleton m
    rw [hmv, gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton m)] at h0
    simp at h0
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (symGenGammaPDFReal q x)) =ᵐ[volume]
      gaussianPDF m v := by
    have h1 := Measure.rnDeriv_withDensity (volume : Measure ℝ)
      (measurable_symGenGammaPDFReal q).ennreal_ofReal
    have h2 := Measure.rnDeriv_withDensity (volume : Measure ℝ) (measurable_gaussianPDF m v)
    rw [← symGenGammaLaw_def, hmv, gaussianReal_of_var_ne_zero m hv] at h1
    exact h1.symm.trans h2
  have hcont₁ : ContinuousOn (symGenGammaPDFReal q) (Ioi 0) := by
    have heq : EqOn (symGenGammaPDFReal q)
        (fun x ↦ q / (2 * (q - 1) * Real.Gamma (1 / q)) *
          x ^ ((2 - q) / (q - 1)) * Real.exp (-x ^ (q / (q - 1)))) (Ioi 0) := fun x hx ↦ by
      rw [symGenGammaPDFReal_def, ite_eq_left ⟨hq1, hx.ne'⟩, abs_of_pos hx]
    refine ContinuousOn.congr ?_ heq
    refine (continuousOn_const.mul ?_).mul ?_
    · exact fun x hx ↦ (Real.continuousAt_rpow_const x _ (Or.inl hx.ne')).continuousWithinAt
    · exact ContinuousOn.rexp (ContinuousOn.neg fun x hx ↦
        (Real.continuousAt_rpow_const x _ (Or.inl hx.ne')).continuousWithinAt)
  have hcont₂ : Continuous (gaussianPDFReal m v) := by
    rw [gaussianPDFReal_def]; fun_prop
  have heq_pos : ∀ x : ℝ, 0 < x → symGenGammaPDFReal q x = gaussianPDFReal m v x := by
    intro x hx
    by_contra hne
    have hopen : IsOpen {y : ℝ | 0 < y ∧ symGenGammaPDFReal q y ≠ gaussianPDFReal m v y} := by
      have hcont_sub : ContinuousOn (fun y ↦ symGenGammaPDFReal q y - gaussianPDFReal m v y)
          (Ioi 0) := hcont₁.sub hcont₂.continuousOn
      have hpre := hcont_sub.isOpen_inter_preimage isOpen_Ioi
        (isOpen_compl_singleton (x := (0 : ℝ)))
      convert hpre using 1
      ext y; simp [sub_eq_zero]
    have hpos_vol : 0 < volume {y : ℝ | 0 < y ∧ symGenGammaPDFReal q y ≠ gaussianPDFReal m v y} :=
      hopen.measure_pos volume ⟨x, hx, hne⟩
    have hnull : volume {y : ℝ | 0 < y ∧ symGenGammaPDFReal q y ≠ gaussianPDFReal m v y} = 0 := by
      refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.mp hae)
      intro heq_enn
      have := congrArg ENNReal.toReal heq_enn
      simp only [ENNReal.toReal_ofReal (symGenGammaPDFReal_nonneg q y),
        toReal_gaussianPDF] at this
      exact hy.2 this
    exact hpos_vol.ne' hnull
  have hvpos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hqsub : 0 < q - 1 := by linarith
  have hC_pos : 0 < q / (2 * (q - 1) * Real.Gamma (1 / q)) := by
    have hΓ : 0 < Real.Gamma (1 / q) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have htend_lhs : Tendsto (fun x : ℝ ↦ Real.log (symGenGammaPDFReal q x) / x ^ 2)
      atTop (nhds 0) := by
    have hev : (fun x : ℝ ↦ Real.log (symGenGammaPDFReal q x) / x ^ 2) =ᶠ[atTop]
        fun x : ℝ ↦ Real.log (q / (2 * (q - 1) * Real.Gamma (1 / q))) / x ^ 2 +
          ((2 - q) / (q - 1)) * (Real.log x / x ^ 2) - x ^ (q / (q - 1) - 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [symGenGammaPDFReal_def, ite_eq_left ⟨hq1, hx.ne'⟩, abs_of_pos hx,
        Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_mul hC_pos.ne' (Real.rpow_pos_of_pos hx _).ne',
        Real.log_rpow hx, Real.log_exp]
      have hdiv : x ^ (q / (q - 1)) / x ^ 2 = x ^ (q / (q - 1) - 2) := by
        rw [← Real.rpow_two x, ← Real.rpow_sub hx]
      have : (Real.log (q / (2 * (q - 1) * Real.Gamma (1 / q))) +
            (2 - q) / (q - 1) * Real.log x + -x ^ (q / (q - 1))) / x ^ 2 =
          Real.log (q / (2 * (q - 1) * Real.Gamma (1 / q))) / x ^ 2 +
            (2 - q) / (q - 1) * (Real.log x / x ^ 2) - x ^ (q / (q - 1)) / x ^ 2 := by ring
      rw [this, hdiv]
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (q / (2 * (q - 1) * Real.Gamma (1 / q))) / x ^ 2)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h2 : Tendsto (fun x : ℝ ↦ Real.log x / x ^ 2) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 2)).tendsto_div_nhds_zero
      refine hlo.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
      rw [Real.rpow_two]
    have h3 : Tendsto (fun x : ℝ ↦ x ^ (q / (q - 1) - 2)) atTop (nhds 0) := by
      have hexp_neg : 0 < -(q / (q - 1) - 2) := by
        have : q / (q - 1) < 2 := (div_lt_iff₀ hqsub).mpr (by linarith)
        linarith
      simpa [neg_neg] using tendsto_rpow_neg_atTop hexp_neg
    simpa using (h1.add (h2.const_mul ((2 - q) / (q - 1)))).sub h3
  have htend_rhs : Tendsto (fun x : ℝ ↦ Real.log (gaussianPDFReal m v x) / x ^ 2)
      atTop (nhds (-(1 / (2 * (v : ℝ))))) := by
    have hev : (fun x : ℝ ↦ Real.log (gaussianPDFReal m v x) / x ^ 2) =ᶠ[atTop]
        fun x : ℝ ↦ Real.log (Real.sqrt (2 * π * (v : ℝ)))⁻¹ / x ^ 2 -
          (1 - m / x) ^ 2 / (2 * (v : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [gaussianPDFReal_def, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      field_simp [hx.ne', hvpos.ne']; ring
    rw [tendsto_congr' hev]
    have h1 : Tendsto (fun x : ℝ ↦ Real.log (Real.sqrt (2 * π * (v : ℝ)))⁻¹ / x ^ 2)
        atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    have h2 : Tendsto (fun x : ℝ ↦ (1 - m / x) ^ 2 / (2 * (v : ℝ))) atTop
        (nhds (1 / (2 * (v : ℝ)))) := by
      have hmx : Tendsto (fun x : ℝ ↦ m / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hsub : Tendsto (fun x : ℝ ↦ (1 - m / x) ^ 2) atTop (nhds ((1 - 0) ^ 2)) :=
        (tendsto_const_nhds.sub hmx).pow 2
      simpa using hsub.div_const (2 * (v : ℝ))
    simpa using h1.sub h2
  have hev_eq : (fun x : ℝ ↦ Real.log (symGenGammaPDFReal q x) / x ^ 2) =ᶠ[atTop]
      fun x : ℝ ↦ Real.log (gaussianPDFReal m v x) / x ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [heq_pos x hx]
  have hzero := tendsto_nhds_unique (htend_lhs.congr' hev_eq) htend_rhs
  have hneg : -(1 / (2 * (v : ℝ))) < 0 := by
    have : 0 < 1 / (2 * (v : ℝ)) := by positivity
    linarith
  linarith

end SymGenGamma

end ProbabilityTheory
