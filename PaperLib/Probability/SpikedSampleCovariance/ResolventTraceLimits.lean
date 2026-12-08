/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SpikedSampleCovariance.AsymptoticLimits
public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.AnisotropicResolvent
public import PaperLib.Probability.SpikedSampleCovariance.StieltjesConcentration
public import TauCeti.Analysis.Complex.Conformal.Vitali

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import PaperLib.Probability.SpikedSampleCovariance.MarchenkoPasturProof
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence

/-!
# Real Negative-Axis Silverstein Transforms and Resolvent-Trace Limits

This module establishes the real negative-axis Silverstein transforms of the generalized
Marchenko–Pastur and companion distributions, a reusable Vitali holomorphic-extension transfer from
the open upper half-plane to the negative real axis, and almost-sure real-axis resolvent-trace
limits for anisotropic sample covariance matrices `S_k(ω) = A_k^{1/2} S(Z_k(ω)) A_k^{1/2}` under
bounded fourth moments:

1. **Real negative-axis Silverstein transforms**:
   `ProbabilityTheory.realCompanionMPStieltjes`, `ProbabilityTheory.realGeneralizedMPStieltjes`,
   and `ProbabilityTheory.realCompanionMPStieltjesDeriv`, together with boundary convergence from
   `ℂ⁺`, strict positivity, the real Silverstein self-consistency equation, the companion-to-MP
   relation, and the derivative identity.
2. **Almost-sure Marchenko–Pastur–Silverstein real-axis Stieltjes limit**:
   `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_stieltjesTransform_real`, deduced
   directly from weak a.s. empirical spectral measure convergence.
3. **Vitali real-axis transfer**:
   `ProbabilityTheory.leftOrUpperHalfPlane`, PSD resolvent holomorphy and uniform bounds on
   `leftOrUpperHalfPlane`, and `ProbabilityTheory.vitali_transfer_to_negRealAxis`, upgrading
   pointwise convergence along a countable sequence in `ℂ⁺` to convergence at every `-(lam : ℂ)`
   (`lam > 0`).
4. **Almost-sure Ledoit–Péché weighted resolvent-trace limit**:
   McDiarmid exponential concentration for `weightedTraceOfCols`, a.s. upper-half-plane
   convergence `anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_uhp`, and Vitali
   continuation to the negative real axis
   `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_real`.

## Main declarations

- `ProbabilityTheory.realCompanionMPStieltjes`, `ProbabilityTheory.realGeneralizedMPStieltjes`,
  `ProbabilityTheory.realCompanionMPStieltjesDeriv`,
  `ProbabilityTheory.tendsto_generalizedCompanionMPStieltjes_neg_add_I_nhdsGT_zero`,
  `ProbabilityTheory.realCompanionMPStieltjes_pos`,
  `ProbabilityTheory.inv_realCompanionMPStieltjes_eq`,
  `ProbabilityTheory.realGeneralizedMPStieltjes_eq`,
  `ProbabilityTheory.realCompanionMPStieltjesDeriv_eq`.
- `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_stieltjesTransform_real`.
- `ProbabilityTheory.leftOrUpperHalfPlane`, `ProbabilityTheory.vitaliTestPt`,
  `ProbabilityTheory.vitali_transfer_to_negRealAxis`.
- `ProbabilityTheory.measureReal_norm_weightedTraceOfCols_sub_mean_ge_le`,
  `ProbabilityTheory.ae_tendsto_weightedTraceOfCols_sub_mean`,
  `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_uhp`,
  `ProbabilityTheory.anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_real`.
-/

public section

noncomputable section

open BoundedContinuousFunction Complex Filter MeasureTheory Set Topology
open scoped ComplexOrder ENNReal NNReal Real Matrix MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

/-! ### Real negative-axis Silverstein transforms -/

section RealSilverstein

/-- Real negative-axis companion Marchenko–Pastur Stieltjes transform
`v_{c, H}(λ) = ∫ (s + λ)⁻¹ dμ_{comp}(s)` (`λ > 0`). -/
def realCompanionMPStieltjes (c : ℝ) (H : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ s, (s + lam)⁻¹ ∂(generalizedCompanionMPMeasure c H)

/-- Definitional formula for `realCompanionMPStieltjes`. -/
theorem realCompanionMPStieltjes_def (c : ℝ) (H : Measure ℝ) (lam : ℝ) :
    realCompanionMPStieltjes c H lam =
      ∫ s, (s + lam)⁻¹ ∂(generalizedCompanionMPMeasure c H) := by rfl

/-- Real negative-axis generalized Marchenko–Pastur Stieltjes transform
`m_{c, H}(λ) = ∫ (s + λ)⁻¹ dμ_{GMP}(s)` (`λ > 0`). -/
def realGeneralizedMPStieltjes (c : ℝ) (H : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ s, (s + lam)⁻¹ ∂(generalizedMarchenkoPasturMeasure c H)

/-- Definitional formula for `realGeneralizedMPStieltjes`. -/
theorem realGeneralizedMPStieltjes_def (c : ℝ) (H : Measure ℝ) (lam : ℝ) :
    realGeneralizedMPStieltjes c H lam =
      ∫ s, (s + lam)⁻¹ ∂(generalizedMarchenkoPasturMeasure c H) := by rfl

/-- Negative derivative of `realCompanionMPStieltjes` with respect to `λ`:
`v'_{c, H}(λ) = ∫ ((s + λ)²)⁻¹ dμ_{comp}(s)` (`λ > 0`). -/
def realCompanionMPStieltjesDeriv (c : ℝ) (H : Measure ℝ) (lam : ℝ) : ℝ :=
  ∫ s, ((s + lam) ^ 2)⁻¹ ∂(generalizedCompanionMPMeasure c H)

/-- Definitional formula for `realCompanionMPStieltjesDeriv`. -/
theorem realCompanionMPStieltjesDeriv_def (c : ℝ) (H : Measure ℝ) (lam : ℝ) :
    realCompanionMPStieltjesDeriv c H lam =
      ∫ s, ((s + lam) ^ 2)⁻¹ ∂(generalizedCompanionMPMeasure c H) := by rfl

/-- At `H = Measure.dirac 0` (`0 < c`), `realGeneralizedMPStieltjes c (dirac 0) lam = lam⁻¹`. -/
@[simp]
theorem realGeneralizedMPStieltjes_dirac_zero {c : ℝ} (hc : 0 < c) (lam : ℝ) :
    realGeneralizedMPStieltjes c (Measure.dirac 0) lam = lam⁻¹ := by
  rw [realGeneralizedMPStieltjes_def, generalizedMarchenkoPasturMeasure_dirac_zero hc,
    integral_dirac, zero_add]

private theorem tendsto_resolventTransform_neg_add_I_of_compactNonneg {μ : Measure ℝ}
    (hμ : IsCompactNonnegProbMeasure μ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun η : ℝ ↦ resolventTransform μ (-(lam : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((∫ s, (s + lam)⁻¹ ∂μ : ℝ) : ℂ)) := by
  have := hμ.isProbabilityMeasure
  have hrew : ((∫ s, (s + lam)⁻¹ ∂μ : ℝ) : ℂ) = ∫ s, (((s + lam)⁻¹ : ℝ) : ℂ) ∂μ :=
    (integral_complex_ofReal (μ := μ) (f := fun s ↦ (s + lam)⁻¹)).symm
  rw [hrew]
  simp_rw [resolventTransform_apply]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ lam⁻¹) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with η hη
    have hη_pos : 0 < η := hη
    have him : (-(lam : ℂ) + (η : ℂ) * I).im ≠ 0 := by simpa using hη_pos.ne'
    exact (Complex.continuous_resolvent_real him).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with η _
    filter_upwards [hμ.ae_mem_Icc_upperSupportEdge] with s hs
    rw [resolvent, Ring.inverse_eq_inv', Complex.coe_algebraMap, norm_inv]
    refine inv_anti₀ hlam ?_
    have hre_ge : lam ≤ ((s : ℂ) - (-(lam : ℂ) + (η : ℂ) * I)).re := by
      simp only [sub_re, ofReal_re, add_re, neg_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        zero_mul, sub_zero, add_zero, sub_neg_eq_add]
      linarith [hs.1]
    exact hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · filter_upwards [hμ.ae_mem_Icc_upperSupportEdge] with s hs
    have hslam : 0 < s + lam := by linarith [hs.1]
    have hpt : Tendsto (fun η : ℝ ↦ ((s : ℂ) - (-(lam : ℂ) + (η : ℂ) * I))⁻¹) (𝓝[>] 0)
        (𝓝 (((s + lam : ℝ) : ℂ)⁻¹)) := by
      have hsub : Tendsto (fun η : ℝ ↦ (s : ℂ) - (-(lam : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
          (𝓝 ((s + lam : ℝ) : ℂ)) := by
        have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        simpa [sub_neg_eq_add, Complex.ofReal_add] using
          (tendsto_const_nhds (x := (s : ℂ))).sub
            ((tendsto_const_nhds (x := -(lam : ℂ))).add (h0.mul tendsto_const_nhds))
      exact hsub.inv₀ (Complex.ofReal_ne_zero.mpr hslam.ne')
    refine hpt.congr' (Eventually.of_forall fun η ↦ ?_) |>.trans (by simp)
    simp [resolvent, Ring.inverse_eq_inv']

/-- Boundary convergence from `ℂ⁺` to the negative real axis for the companion Stieltjes transform:
`generalizedCompanionMPStieltjes c H (-λ + i η) → realCompanionMPStieltjes c H λ` as `η ↓ 0`. -/
theorem tendsto_generalizedCompanionMPStieltjes_neg_add_I_nhdsGT_zero {c : ℝ} {H : Measure ℝ}
    {lam : ℝ} (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    Tendsto (fun η : ℝ ↦ generalizedCompanionMPStieltjes c H (-(lam : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 (realCompanionMPStieltjes c H lam : ℂ)) := by
  have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  refine (tendsto_resolventTransform_neg_add_I_of_compactNonneg hμ hlam).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hz : 0 < (-(lam : ℂ) + (η : ℂ) * I).im := by simpa using (hη : 0 < η)
  exact resolventTransform_generalizedCompanionMPMeasure hc.le hH hz

/-- Strict positivity of `realCompanionMPStieltjes c H lam` for `0 < c`, compactly supported
nonnegative probability measure `H`, and `0 < lam`. -/
theorem realCompanionMPStieltjes_pos {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    0 < realCompanionMPStieltjes c H lam := by
  set μ := generalizedCompanionMPMeasure c H
  have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμ.isProbabilityMeasure
  have hu : 0 ≤ upperSupportEdge μ := hμ.upperSupportEdge_nonneg
  have hpos : 0 < (upperSupportEdge μ + lam)⁻¹ := inv_pos.mpr (by linarith)
  have hint : Integrable (fun s : ℝ ↦ (s + lam)⁻¹) μ :=
    hμ.integrable_of_continuousOn <| ContinuousOn.inv₀
      (continuousOn_id.add continuousOn_const) fun s hs ↦ by linarith [hs.1]
  have hle : (upperSupportEdge μ + lam)⁻¹ ≤ ∫ s, (s + lam)⁻¹ ∂μ := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const _) hint <|
      hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦
        inv_anti₀ (by linarith [hs.1]) (by linarith [hs.2])
  exact hpos.trans_le hle

/-- Strict positivity of `realCompanionMPStieltjesDeriv c H lam` for `0 < c`, compactly supported
nonnegative probability measure `H`, and `0 < lam`. -/
theorem realCompanionMPStieltjesDeriv_pos {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    0 < realCompanionMPStieltjesDeriv c H lam := by
  set μ := generalizedCompanionMPMeasure c H
  have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμ.isProbabilityMeasure
  have hu : 0 ≤ upperSupportEdge μ := hμ.upperSupportEdge_nonneg
  have hpos : 0 < ((upperSupportEdge μ + lam) ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (by linarith))
  have hint : Integrable (fun s : ℝ ↦ ((s + lam) ^ 2)⁻¹) μ :=
    hμ.integrable_of_continuousOn <| ContinuousOn.inv₀
      ((continuousOn_id.add continuousOn_const).pow 2) fun s hs ↦ by
        have h1 : 0 < s + lam := by linarith [hs.1]
        positivity
  have hle : ((upperSupportEdge μ + lam) ^ 2)⁻¹ ≤ ∫ s, ((s + lam) ^ 2)⁻¹ ∂μ := by
    simpa [probReal_univ] using integral_mono_ae (integrable_const _) hint <|
      hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦ by
        have h1 : 0 < s + lam := by linarith [hs.1]
        exact inv_anti₀ (sq_pos_of_pos h1) (pow_le_pow_left₀ h1.le (by linarith [hs.2]) 2)
  exact hpos.trans_le hle

/-- **Real Silverstein equation** on the negative real axis:
`(v(λ))⁻¹ = λ + c ∫ t / (1 + t v(λ)) dH(t)` for `0 < c`, `hH`, and `0 < λ`. -/
theorem inv_realCompanionMPStieltjes_eq {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    (realCompanionMPStieltjes c H lam)⁻¹ =
      lam + c * ∫ t, t / (1 + t * realCompanionMPStieltjes c H lam) ∂H := by
  have := hH.isProbabilityMeasure
  set v₀ := realCompanionMPStieltjes c H lam
  have hv₀_pos : 0 < v₀ := realCompanionMPStieltjes_pos hc hH hlam
  let v : ℝ → ℂ := fun η ↦ generalizedCompanionMPStieltjes c H (-(lam : ℂ) + (η : ℂ) * I)
  have hv_tend : Tendsto v (𝓝[>] 0) (𝓝 (v₀ : ℂ)) :=
    tendsto_generalizedCompanionMPStieltjes_neg_add_I_nhdsGT_zero hc hH hlam
  have hre_pos : ∀ᶠ η in 𝓝[>] 0, v₀ / 2 < (v η).re :=
    (Complex.continuous_re.continuousAt.tendsto.comp hv_tend).eventually
      (lt_mem_nhds (by simpa using half_lt_self hv₀_pos))
  have hlhs_tend : Tendsto (fun η : ℝ ↦ -(v η)⁻¹) (𝓝[>] 0) (𝓝 (-((v₀ : ℂ)⁻¹))) :=
    (hv_tend.inv₀ (Complex.ofReal_ne_zero.mpr hv₀_pos.ne')).neg
  have hint_tend : Tendsto (fun η : ℝ ↦ ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * v η) ∂H) (𝓝[>] 0)
      (𝓝 ((∫ t : ℝ, t / (1 + t * v₀) ∂H : ℝ) : ℂ)) := by
    rw [← integral_complex_ofReal]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ upperSupportEdge H) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with η hη
      have hz : 0 < (-(lam : ℂ) + (η : ℂ) * I).im := by simpa using (hη : 0 < η)
      have hvim := im_generalizedCompanionMPStieltjes_pos hc.le hH hz
      have hcont : Continuous (fun t : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * v η)) :=
        Complex.continuous_ofReal.div
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) fun t ht ↦ by
            have him := congrArg Complex.im ht
            have hre := congrArg Complex.re ht
            simp only [add_im, one_im, zero_add, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
              zero_im] at him
            rcases mul_eq_zero.mp him with rfl | h0
            · simp at hre
            · exact hvim.ne' h0
      exact hcont.aestronglyMeasurable
    · filter_upwards [hre_pos] with η hη
      filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
      have hre1 : (1 : ℝ) ≤ (1 + (t : ℂ) * v η).re := by
        simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        nlinarith [ht.1, half_pos hv₀_pos]
      have hnorm1 : (1 : ℝ) ≤ ‖1 + (t : ℂ) * v η‖ :=
        hre1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (div_le_self ht.1 hnorm1).trans ht.2
    · filter_upwards [hH.ae_mem_Icc_upperSupportEdge] with t ht
      have hden_pos : 0 < 1 + t * v₀ := by nlinarith [ht.1]
      have hden_ne : (1 : ℂ) + (t : ℂ) * (v₀ : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_add]
        exact Complex.ofReal_ne_zero.mpr hden_pos.ne'
      have hlim : Tendsto (fun η : ℝ ↦ (t : ℂ) / (1 + (t : ℂ) * v η)) (𝓝[>] 0)
          (𝓝 ((t : ℂ) / (1 + (t : ℂ) * (v₀ : ℂ)))) :=
        (tendsto_const_nhds (x := (t : ℂ))).div
          (tendsto_const_nhds.add (hv_tend.const_mul (t : ℂ))) hden_ne
      simpa [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul] using hlim
  have hrhs_tend : Tendsto
      (fun η : ℝ ↦ (-(lam : ℂ) + (η : ℂ) * I) -
        (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * v η) ∂H)
      (𝓝[>] 0)
      (𝓝 (-(lam : ℂ) - (c : ℂ) * ((∫ t : ℝ, t / (1 + t * v₀) ∂H : ℝ) : ℂ))) := by
    have hz_tend : Tendsto (fun η : ℝ ↦ -(lam : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (-(lam : ℂ))) := by
      have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := -(lam : ℂ))).add (h0.mul tendsto_const_nhds)
    exact hz_tend.sub (hint_tend.const_mul (c : ℂ))
  have hev_eq : (fun η : ℝ ↦ -(v η)⁻¹) =ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦ (-(lam : ℂ) + (η : ℂ) * I) -
        (c : ℂ) * ∫ t : ℝ, (t : ℂ) / (1 + (t : ℂ) * v η) ∂H) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    have hz : 0 < (-(lam : ℂ) + (η : ℂ) * I).im := by simpa using (hη : 0 < η)
    exact neg_inv_generalizedCompanionMPStieltjes_eq hc.le hH hz
  have hceq := tendsto_nhds_unique (hlhs_tend.congr' hev_eq) hrhs_tend
  have hre := congrArg Complex.re hceq
  simp only [neg_re, inv_re, ofReal_re, ofReal_im, Complex.normSq_ofReal, sub_re, mul_re, zero_mul,
    sub_zero] at hre
  have hinv_eq : v₀ / (v₀ * v₀) = v₀⁻¹ := by field_simp [hv₀_pos.ne']
  rw [hinv_eq] at hre
  linarith

/-- **Real companion-to-generalized-MP relation** on the negative real axis:
`m_{c, H}(λ) = (v_{c, H}(λ) - (1 - c) / λ) / c`. -/
theorem realGeneralizedMPStieltjes_eq {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    realGeneralizedMPStieltjes c H lam =
      (realCompanionMPStieltjes c H lam - (1 - c) / lam) / c := by
  have hμc := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have hμg := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hc hH
  have h1 := tendsto_resolventTransform_neg_add_I_of_compactNonneg hμc hlam
  have h2 := tendsto_resolventTransform_neg_add_I_of_compactNonneg hμg hlam
  have hz_tend : Tendsto (fun η : ℝ ↦ -(lam : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (-(lam : ℂ))) := by
    have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := -(lam : ℂ))).add (h0.mul tendsto_const_nhds)
  have hdiv_tend : Tendsto (fun η : ℝ ↦ ((c : ℂ) - 1) / (-(lam : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (((c : ℂ) - 1) / (-(lam : ℂ)))) :=
    tendsto_const_nhds.div hz_tend (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne'))
  have hev : (fun η : ℝ ↦ resolventTransform (generalizedCompanionMPMeasure c H)
        (-(lam : ℂ) + (η : ℂ) * I)) =ᶠ[𝓝[>] 0]
      (fun η : ℝ ↦ (c : ℂ) * resolventTransform (generalizedMarchenkoPasturMeasure c H)
        (-(lam : ℂ) + (η : ℂ) * I) + ((c : ℂ) - 1) / (-(lam : ℂ) + (η : ℂ) * I)) := by
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact resolventTransform_generalizedCompanionMPMeasure_eq_add_div hc hH
      (by simpa using (hη : 0 < η))
  have hceq := tendsto_nhds_unique (h1.congr' hev) ((h2.const_mul (c : ℂ)).add hdiv_tend)
  have hre := congrArg Complex.re hceq
  have hdiv_re : (((c : ℂ) - 1) / (-(lam : ℂ))).re = (1 - c) / lam := by
    have hrew : ((c : ℂ) - 1) / (-(lam : ℂ)) = (((1 - c) / lam : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hlam.ne']; ring
    rw [hrew, Complex.ofReal_re]
  simp only [ofReal_re, add_re, mul_re, ofReal_im, zero_mul, sub_zero, hdiv_re] at hre
  rw [realGeneralizedMPStieltjes_def, realCompanionMPStieltjes_def, hre, add_sub_cancel_right,
    mul_div_cancel_left₀ _ hc.ne']

/-- Differentiability of `realCompanionMPStieltjes c H` on `(0, ∞)` with derivative
`-realCompanionMPStieltjesDeriv c H lam`. -/
theorem hasDerivAt_realCompanionMPStieltjes {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    HasDerivAt (realCompanionMPStieltjes c H) (-realCompanionMPStieltjesDeriv c H lam) lam := by
  set μ := generalizedCompanionMPMeasure c H
  have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
  have := hμ.isProbabilityMeasure
  let δ := lam / 2
  have hδ : 0 < δ := half_pos hlam
  have hmem : ∀ x ∈ Metric.ball lam δ, δ < x := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    dsimp only [δ] at hx ⊢
    linarith [(abs_lt.mp hx).1]
  have hF_meas : ∀ᶠ x in 𝓝 lam, AEStronglyMeasurable (fun s : ℝ ↦ (s + x)⁻¹) μ := by
    filter_upwards [Metric.ball_mem_nhds lam hδ] with x _
    exact ((continuous_id.add continuous_const).measurable.inv).aestronglyMeasurable
  have hF_int : Integrable (fun s : ℝ ↦ (s + lam)⁻¹) μ :=
    hμ.integrable_of_continuousOn <| ContinuousOn.inv₀
      (continuousOn_id.add continuousOn_const) fun s hs ↦ by linarith [hs.1]
  have hF'_meas : AEStronglyMeasurable (fun s : ℝ ↦ -((s + lam) ^ 2)⁻¹) μ :=
    ((((continuous_id.add continuous_const).measurable.pow_const 2).inv).neg).aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂μ, ∀ x ∈ Metric.ball lam δ, ‖-((s + x) ^ 2)⁻¹‖ ≤ (δ ^ 2)⁻¹ :=
    hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs x hx ↦ by
      have hx' := hmem x hx
      rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (by linarith [hs.1]) 2)
  have h_diff : ∀ᵐ s ∂μ, ∀ x ∈ Metric.ball lam δ,
      HasDerivAt (fun y : ℝ ↦ (s + y)⁻¹) (-((s + x) ^ 2)⁻¹) x :=
    hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs x hx ↦ by
      have hpos : 0 < s + x := by linarith [hs.1, hmem x hx]
      have hd := ((hasDerivAt_id x).const_add s).fun_inv hpos.ne'
      simpa [neg_div, one_div] using hd
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds lam hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  rw [integral_neg] at h
  exact h

/-- **Derivative identity for `realCompanionMPStieltjes`** on the negative real axis:
`v'(λ) = (v(λ)⁻² - c ∫ t² / (1 + t v(λ))² dH(t))⁻¹`. -/
theorem realCompanionMPStieltjesDeriv_eq {c : ℝ} {H : Measure ℝ} {lam : ℝ}
    (hc : 0 < c) (hH : IsCompactNonnegProbMeasure H) (hlam : 0 < lam) :
    realCompanionMPStieltjesDeriv c H lam =
      ((realCompanionMPStieltjes c H lam ^ 2)⁻¹ -
        c * ∫ t, t ^ 2 / (1 + t * realCompanionMPStieltjes c H lam) ^ 2 ∂H)⁻¹ := by
  have := hH.isProbabilityMeasure
  let v := realCompanionMPStieltjes c H
  let v' := realCompanionMPStieltjesDeriv c H
  have hv_deriv : ∀ x > 0, HasDerivAt v (-v' x) x := fun x hx ↦
    hasDerivAt_realCompanionMPStieltjes hc hH hx
  have hv_pos : ∀ x > 0, 0 < v x := fun x hx ↦ realCompanionMPStieltjes_pos hc hH hx
  have hlhs_deriv : HasDerivAt (fun x ↦ (v x)⁻¹) (v' lam * (v lam ^ 2)⁻¹) lam := by
    have h1 := (hv_deriv lam hlam).fun_inv (hv_pos lam hlam).ne'
    simpa [neg_neg, div_eq_mul_inv] using h1
  let δ := lam / 2
  have hδ : 0 < δ := half_pos hlam
  have hmem : ∀ x ∈ Metric.ball lam δ, δ < x := fun x hx ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hx
    dsimp only [δ] at hx ⊢
    linarith [(abs_lt.mp hx).1]
  have hv'_le : ∀ x ∈ Metric.ball lam δ, v' x ≤ (δ ^ 2)⁻¹ := fun x hx ↦ by
    have hμ := isCompactNonnegProbMeasure_generalizedCompanionMPMeasure hc.le hH
    have := hμ.isProbabilityMeasure
    have hx' := hmem x hx
    have hint : Integrable (fun s : ℝ ↦ ((s + x) ^ 2)⁻¹) (generalizedCompanionMPMeasure c H) :=
      hμ.integrable_of_continuousOn <| ContinuousOn.inv₀
        ((continuousOn_id.add continuousOn_const).pow 2) fun s hs ↦ by
          have : 0 < s + x := by linarith [hs.1]
          positivity
    simpa [v', realCompanionMPStieltjesDeriv_def, probReal_univ] using
      integral_mono_ae hint (integrable_const ((δ ^ 2)⁻¹)) <|
        hμ.ae_mem_Icc_upperSupportEdge.mono fun s hs ↦
          inv_anti₀ (sq_pos_of_pos hδ) (pow_le_pow_left₀ hδ.le (by linarith [hs.1]) 2)
  have hF_meas : ∀ᶠ x in 𝓝 lam, AEStronglyMeasurable (fun t : ℝ ↦ t / (1 + t * v x)) H := by
    filter_upwards [Metric.ball_mem_nhds lam hδ] with x _
    exact (measurable_id.div (measurable_const.add (measurable_id.mul measurable_const)))
      |>.aestronglyMeasurable
  have hF_int : Integrable (fun t : ℝ ↦ t / (1 + t * v lam)) H :=
    hH.integrable_of_continuousOn <| continuousOn_id.div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ by nlinarith [ht.1, hv_pos lam hlam]
  have hF'_meas : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ 2 * v' lam / (1 + t * v lam) ^ 2) H :=
    (((measurable_id.pow_const 2).mul measurable_const).div
      ((measurable_const.add (measurable_id.mul measurable_const)).pow_const 2))
      |>.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂H, ∀ x ∈ Metric.ball lam δ,
      ‖t ^ 2 * v' x / (1 + t * v x) ^ 2‖ ≤ upperSupportEdge H ^ 2 * (δ ^ 2)⁻¹ :=
    hH.ae_mem_Icc_upperSupportEdge.mono fun t ht x hx ↦ by
      have hx_pos : 0 < x := hδ.trans (hmem x hx)
      have hvx_pos : 0 < v x := hv_pos x hx_pos
      have hv'x_pos : 0 < v' x := realCompanionMPStieltjesDeriv_pos hc hH hx_pos
      have h1 : (1 : ℝ) ≤ 1 + t * v x := by nlinarith [ht.1]
      have hden1 : (1 : ℝ) ≤ (1 + t * v x) ^ 2 := by nlinarith
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (div_le_self (by positivity) hden1).trans <|
        mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) (hv'_le x hx) hv'x_pos.le (sq_nonneg _)
  have h_diff : ∀ᵐ t ∂H, ∀ x ∈ Metric.ball lam δ,
      HasDerivAt (fun y : ℝ ↦ t / (1 + t * v y)) (t ^ 2 * v' x / (1 + t * v x) ^ 2) x :=
    hH.ae_mem_Icc_upperSupportEdge.mono fun t ht x hx ↦ by
      have hx_pos : 0 < x := hδ.trans (hmem x hx)
      have hden : 1 + t * v x ≠ 0 := by nlinarith [ht.1, hv_pos x hx_pos]
      have h1 : HasDerivAt (fun y : ℝ ↦ 1 + t * v y) (t * (-v' x)) x :=
        ((hv_deriv x hx_pos).const_mul t).const_add 1
      have h2 := (h1.fun_inv hden).const_mul t
      convert h2 using 1
      · ext y; rw [div_eq_mul_inv]
      · ring
  have hint_deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds lam hδ)
    hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff).2
  have hpull : ∫ t : ℝ, t ^ 2 * v' lam / (1 + t * v lam) ^ 2 ∂H =
      v' lam * ∫ t : ℝ, t ^ 2 / (1 + t * v lam) ^ 2 ∂H := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ by ring)
  rw [hpull] at hint_deriv
  have hrhs_deriv : HasDerivAt (fun x ↦ x + c * ∫ t : ℝ, t / (1 + t * v x) ∂H)
      (1 + c * (v' lam * ∫ t : ℝ, t ^ 2 / (1 + t * v lam) ^ 2 ∂H)) lam :=
    (hasDerivAt_id lam).add (hint_deriv.const_mul c)
  have hev_eq : (fun x ↦ x + c * ∫ t : ℝ, t / (1 + t * v x) ∂H) =ᶠ[𝓝 lam]
      fun x ↦ (v x)⁻¹ := by
    filter_upwards [Ioi_mem_nhds hlam] with x hx
    exact (inv_realCompanionMPStieltjes_eq hc hH hx).symm
  have hderiv_eq : v' lam * (v lam ^ 2)⁻¹ =
      1 + c * (v' lam * ∫ t : ℝ, t ^ 2 / (1 + t * v lam) ^ 2 ∂H) :=
    (hlhs_deriv.congr_of_eventuallyEq hev_eq).unique hrhs_deriv
  have hprod_one : v' lam * ((v lam ^ 2)⁻¹ - c * ∫ t, t ^ 2 / (1 + t * v lam) ^ 2 ∂H) = 1 := by
    linarith
  exact eq_inv_of_mul_eq_one_left hprod_one

end RealSilverstein

/-! ### Real negative-axis Marchenko–Pastur–Silverstein Stieltjes limit -/

section RealMPLimit

/-- **Almost-sure real negative-axis Marchenko–Pastur–Silverstein Stieltjes limit**:
under a Marchenko–Pastur schedule with `∑_k (n k)⁻² < ∞`, anisotropic population `A k`, and
standardized fourth-moment arrays `Z k`, on a single full-measure event, for every `lam > 0`,
`p_k⁻¹ tr((S_k(ω) + lam • 1)⁻¹) → realGeneralizedMPStieltjes c H lam`. -/
theorem anisotropic_sampleCovariance_tendsto_ae_stieltjesTransform_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, ∀ lam > 0,
      Tendsto
        (fun k ↦ (p k : ℝ)⁻¹ *
          ((Matrix.anisotropicSampleCovariance (A k) (Z k ω) + lam • 1)⁻¹).trace)
        atTop (𝓝 (realGeneralizedMPStieltjes c H lam)) := by
  have hH := hA.isCompactNonnegProbMeasure
  have hμ := isCompactNonnegProbMeasure_generalizedMarchenkoPasturMeasure hS.aspectRatio_pos hH
  filter_upwards [anisotropic_sampleCovariance_tendsto_ae_generalizedMarchenkoPastur
    hS hsum hM₄ hA hZ] with ω hω lam hlam
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t : ℝ ↦ (max t 0 + lam)⁻¹,
      Continuous.inv₀ ((continuous_id.max continuous_const).add continuous_const) fun t ↦ by
        linarith [le_max_right t 0]⟩
    lam⁻¹ fun t₁ t₂ ↦ by
      have hbd (t : ℝ) : 0 ≤ (max t 0 + lam)⁻¹ ∧ (max t 0 + lam)⁻¹ ≤ lam⁻¹ :=
        ⟨inv_nonneg.mpr (by linarith [le_max_right t 0]),
          inv_anti₀ hlam (by linarith [le_max_right t 0])⟩
      dsimp only [ContinuousMap.coe_mk]
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(hbd t₁).1, (hbd t₁).2, (hbd t₂).1, (hbd t₂).2]
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hω) f
  have hlim_eq : ∫ t : ℝ, f t ∂(generalizedMarchenkoPasturMeasure c H) =
      realGeneralizedMPStieltjes c H lam := by
    rw [realGeneralizedMPStieltjes_def]
    refine integral_congr_ae <| hμ.ae_mem_Icc_upperSupportEdge.mono fun t ht ↦ ?_
    change (max t 0 + lam)⁻¹ = (t + lam)⁻¹
    rw [max_eq_left ht.1]
  rw [ProbabilityMeasure.coe_mk, hlim_eq] at hlim
  refine hlim.congr fun k ↦ ?_
  set S := Matrix.anisotropicSampleCovariance (A k) (Z k ω)
  have hS_psd : S.PosSemidef := Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω)
  have hnot : -lam ∉ spectrum ℝ S := by
    rw [hS_psd.isHermitian.spectrum_eq_image_range]
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hi
    linarith [hS_psd.eigenvalues_nonneg i]
  have htr : ((S + lam • 1)⁻¹).trace =
      ∑ i : Fin (p k), (hS_psd.isHermitian.eigenvalues i + lam)⁻¹ := by
    rw [show S + lam • (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ) = S - (-lam) • 1 by
        rw [neg_smul, sub_neg_eq_add],
      hS_psd.isHermitian.trace_inv_sub_smul_one hnot]
    refine Finset.sum_congr rfl fun i _ ↦ by
      simp only [RCLike.ofReal_real_eq_id, id_eq, sub_neg_eq_add]
  rw [Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul, htr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (max (hS_psd.isHermitian.eigenvalues i) 0 + lam)⁻¹ = _
  rw [max_eq_left (hS_psd.eigenvalues_nonneg i)]

end RealMPLimit

/-! ### Vitali holomorphic transfer to the negative real axis -/

section VitaliTransfer

/-- The open left-or-upper complex domain `{z : ℂ | z.re < 0 ∨ 0 < z.im}`, avoiding `[0, ∞)`. -/
def leftOrUpperHalfPlane : Set ℂ := {z : ℂ | z.re < 0 ∨ 0 < z.im}

/-- Definitional characterization of `leftOrUpperHalfPlane`. -/
theorem leftOrUpperHalfPlane_def :
    leftOrUpperHalfPlane = {z : ℂ | z.re < 0 ∨ 0 < z.im} := by rfl

/-- Membership characterization for `leftOrUpperHalfPlane`. -/
@[simp]
theorem mem_leftOrUpperHalfPlane_iff {z : ℂ} :
    z ∈ leftOrUpperHalfPlane ↔ z.re < 0 ∨ 0 < z.im := by rfl

/-- `leftOrUpperHalfPlane` is open. -/
theorem isOpen_leftOrUpperHalfPlane : IsOpen leftOrUpperHalfPlane := by
  have hrew : leftOrUpperHalfPlane = {z : ℂ | z.re < 0} ∪ {z : ℂ | 0 < z.im} := by
    rw [leftOrUpperHalfPlane_def]; rfl
  rw [hrew]
  exact (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_lt continuous_const Complex.continuous_im)

/-- `leftOrUpperHalfPlane` is preconnected. -/
theorem isPreconnected_leftOrUpperHalfPlane : IsPreconnected leftOrUpperHalfPlane := by
  have hrew : leftOrUpperHalfPlane = {z : ℂ | z.re < 0} ∪ {z : ℂ | 0 < z.im} := by
    rw [leftOrUpperHalfPlane_def]; rfl
  rw [hrew]
  have hc1 : Convex ℝ {z : ℂ | z.re < 0} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hc2 : Convex ℝ {z : ℂ | 0 < z.im} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, add_im, real_smul, mul_im, ofReal_re, ofReal_im, zero_mul,
      add_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  exact hc1.isPreconnected.union (-1 + I) (by simp) (by simp) hc2.isPreconnected

/-- Canonical countable sequence `i (1 + (m + 2)⁻¹)` in `ℂ⁺` accumulating at `I`. -/
def vitaliTestPt (m : ℕ) : ℂ := (((1 + ((m : ℝ) + 2)⁻¹) : ℝ) : ℂ) * I

/-- Definitional formula for `vitaliTestPt`. -/
theorem vitaliTestPt_def (m : ℕ) :
    vitaliTestPt m = (((1 + ((m : ℝ) + 2)⁻¹) : ℝ) : ℂ) * I := by rfl

/-- Real part of `vitaliTestPt m`. -/
@[simp]
theorem vitaliTestPt_re (m : ℕ) : (vitaliTestPt m).re = 0 := by
  rw [vitaliTestPt_def]; simp

/-- Imaginary part of `vitaliTestPt m`. -/
@[simp]
theorem vitaliTestPt_im (m : ℕ) : (vitaliTestPt m).im = 1 + ((m : ℝ) + 2)⁻¹ := by
  rw [vitaliTestPt_def]
  simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero]

/-- Every `vitaliTestPt m` lies in the open upper half-plane. -/
theorem im_vitaliTestPt_pos (m : ℕ) : 0 < (vitaliTestPt m).im := by
  rw [vitaliTestPt_im]; positivity

private theorem accPt_I_range_vitaliTestPt : AccPt I (𝓟 (Set.range vitaliTestPt)) := by
  rw [accPt_iff_frequently_nhdsNE]
  have hne : ∀ m : ℕ, vitaliTestPt m ≠ I := fun m h ↦ by
    have him := congrArg Complex.im h
    rw [vitaliTestPt_def] at him
    simp only [mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, add_zero] at him
    have hpos : (0 : ℝ) < ((m : ℝ) + 2)⁻¹ := by positivity
    linarith
  have htend : Tendsto vitaliTestPt atTop (𝓝[≠] I) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hne⟩
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + ((m : ℝ) + 2)⁻¹) atTop (𝓝 1) := by
      simpa using hinv.const_add 1
    have h2 : Tendsto (fun m : ℕ ↦ (((1 + ((m : ℝ) + 2)⁻¹) : ℝ) : ℂ) * I) atTop (𝓝 I) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp h1).mul_const I
    exact h2.congr fun m ↦ (vitaliTestPt_def m).symm
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨m, hm⟩ := (htend.eventually hU).exists
  exact ⟨vitaliTestPt m, hm, ⟨m, rfl⟩⟩

/-- **Vitali real-axis transfer lemma**: if a sequence `F k` of holomorphic functions on
`leftOrUpperHalfPlane` is locally bounded there, converges pointwise along `vitaliTestPt m` to a
function `g` holomorphic on `ℂ⁺`, and `g(-λ + i η) → limReal λ` as `η ↓ 0` for every `λ > 0`,
then `F k (-λ) → limReal λ` for every `λ > 0`. -/
theorem vitali_transfer_to_negRealAxis {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {limReal : ℝ → ℂ}
    (hF_diff : ∀ k, DifferentiableOn ℂ (F k) leftOrUpperHalfPlane)
    (hF_bdd : TauCeti.IsLocallyBoundedOn F leftOrUpperHalfPlane)
    (hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet)
    (hconv : ∀ m : ℕ, Tendsto (fun k ↦ F k (vitaliTestPt m)) atTop (𝓝 (g (vitaliTestPt m))))
    (hlim : ∀ lam : ℝ, 0 < lam → Tendsto (fun η : ℝ ↦ g (-(lam : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 (limReal lam))) :
    ∀ lam : ℝ, 0 < lam → Tendsto (fun k ↦ F k (-(lam : ℂ))) atTop (𝓝 (limReal lam)) := by
  have hA_uhp : Set.range vitaliTestPt ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    rintro _ ⟨m, rfl⟩; exact im_vitaliTestPt_pos m
  have hA_sub : Set.range vitaliTestPt ⊆ leftOrUpperHalfPlane :=
    hA_uhp.trans fun _ hz ↦ Or.inr hz
  have hI_uhp : I ∈ UpperHalfPlane.upperHalfPlaneSet := by simp [UpperHalfPlane.upperHalfPlaneSet]
  have hI_mem : I ∈ leftOrUpperHalfPlane := Or.inr hI_uhp
  obtain ⟨q, hq_diff, hqA, hF_unif⟩ := TauCeti.vitali_of_tendsto
    isOpen_leftOrUpperHalfPlane isPreconnected_leftOrUpperHalfPlane hF_diff hF_bdd
    hA_sub hI_mem accPt_I_range_vitaliTestPt
    (by rintro _ ⟨m, rfl⟩; exact hconv m)
  have hpre_uhp : IsPreconnected UpperHalfPlane.upperHalfPlaneSet := by
    have hconv_uhp : Convex ℝ UpperHalfPlane.upperHalfPlaneSet := fun x hx y hy a b ha hb hab ↦ by
      simp only [UpperHalfPlane.upperHalfPlaneSet, Set.mem_ofPred_eq, add_im, real_smul, mul_im,
        ofReal_re, ofReal_im, zero_mul, add_zero] at hx hy ⊢
      rcases ha.eq_or_lt with rfl | ha'
      · have hb1 : b = 1 := by linarith
        rw [hb1]; linarith
      · nlinarith
    exact hconv_uhp.isPreconnected
  have hqg : UpperHalfPlane.upperHalfPlaneSet.EqOn q g :=
    ((hq_diff.mono fun _ hz ↦ Or.inr hz).analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet).eqOn_of_preconnected_of_frequently_eq
      (hg_diff.analyticOnNhd UpperHalfPlane.isOpen_upperHalfPlaneSet) hpre_uhp hI_uhp
      ((accPt_iff_frequently_nhdsNE.mp accPt_I_range_vitaliTestPt).mono fun z hz ↦ hqA hz)
  intro lam hlam
  have hmem_lam : -(lam : ℂ) ∈ leftOrUpperHalfPlane := Or.inl (by simpa using hlam)
  have hq_cont : ContinuousAt q (-(lam : ℂ)) :=
    (hq_diff.continuousOn).continuousAt (isOpen_leftOrUpperHalfPlane.mem_nhds hmem_lam)
  have hz_tend : Tendsto (fun η : ℝ ↦ -(lam : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (-(lam : ℂ))) := by
    have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := -(lam : ℂ))).add (h0.mul tendsto_const_nhds)
  have hq_lim1 : Tendsto (fun η : ℝ ↦ q (-(lam : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (q (-(lam : ℂ)))) := hq_cont.tendsto.comp hz_tend
  have hq_lim2 : Tendsto (fun η : ℝ ↦ q (-(lam : ℂ) + (η : ℂ) * I)) (𝓝[>] 0)
      (𝓝 (limReal lam)) := by
    refine (hlim lam hlam).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η hη
    exact (hqg (by simpa [UpperHalfPlane.upperHalfPlaneSet] using (hη : 0 < η))).symm
  have hq_val : q (-(lam : ℂ)) = limReal lam := tendsto_nhds_unique hq_lim1 hq_lim2
  rw [← hq_val]
  exact hF_unif.tendsto_at hmem_lam

/-- Every element of `leftOrUpperHalfPlane` lies outside the complex spectrum of a complex PSD
matrix. -/
theorem posSemidef_notMem_spectrum_of_mem_leftOrUpperHalfPlane {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {z : ℂ} (hz : z ∈ leftOrUpperHalfPlane) :
    z ∉ spectrum ℂ S := by
  rw [hS.isHermitian.spectrum_eq_image_range]
  rintro ⟨_, ⟨i, rfl⟩, hi⟩
  rcases hz with hre | him
  · have h := congrArg Complex.re hi
    simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_re] at h
    linarith [hS.eigenvalues_nonneg i]
  · have h := congrArg Complex.im hi
    simp only [RCLike.ofReal_eq_complex_ofReal, ofReal_im] at h
    linarith

/-- On `leftOrUpperHalfPlane`, the resolvent of a complex PSD matrix satisfies
`‖(S - z • 1)⁻¹‖ ≤ (max (-z.re) z.im)⁻¹`. -/
theorem l2_opNorm_inv_sub_smul_one_le_of_mem_leftOrUpperHalfPlane {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) {z : ℂ} (hz : z ∈ leftOrUpperHalfPlane) :
    ‖(S - z • 1)⁻¹‖ ≤ (max (-z.re) z.im)⁻¹ := by
  have hd_pos : 0 < max (-z.re) z.im := by
    rcases hz with hre | him
    · exact lt_of_lt_of_le (neg_pos.mpr hre) (le_max_left _ _)
    · exact lt_of_lt_of_le him (le_max_right _ _)
  rw [hS.isHermitian.l2_opNorm_inv_sub_smul_one
    (posSemidef_notMem_spectrum_of_mem_leftOrUpperHalfPlane hS hz)]
  refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hd_pos.le)).2 fun i ↦ ?_
  rw [norm_inv]
  refine inv_anti₀ hd_pos ?_
  refine max_le ?_ ?_
  · have hre : -z.re ≤ ((hS.isHermitian.eigenvalues i : ℂ) - z).re := by
      simp only [sub_re, ofReal_re]; linarith [hS.eigenvalues_nonneg i]
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  · have him : z.im = -((hS.isHermitian.eigenvalues i : ℂ) - z).im := by
      simp only [sub_im, ofReal_im, zero_sub, neg_neg]
    rw [him]
    exact (neg_le_abs _).trans (Complex.abs_im_le_norm _)

/-- Every matrix entry `z ↦ (S - z • 1)⁻¹ i j` of the resolvent of a complex PSD matrix is
holomorphic on `leftOrUpperHalfPlane`. -/
theorem differentiableOn_inv_sub_smul_one_apply_leftOrUpperHalfPlane {p : ℕ}
    {S : Matrix (Fin p) (Fin p) ℂ} (hS : S.PosSemidef) (i j : Fin p) :
    DifferentiableOn ℂ (fun z : ℂ ↦ (S - z • 1)⁻¹ i j) leftOrUpperHalfPlane := by
  let f : ℂ → ℂ := fun z ↦
    ∑ k : Fin p, (hS.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) i k *
      ((hS.isHermitian.eigenvalues k : ℂ) - z)⁻¹ *
      star ((hS.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℂ) j k)
  have hf_diff : DifferentiableOn ℂ f leftOrUpperHalfPlane := by
    refine DifferentiableOn.fun_sum fun k _ ↦ ?_
    refine ((differentiableOn_const _).mul ?_).mul (differentiableOn_const _)
    refine DifferentiableOn.inv ((differentiableOn_const _).sub differentiableOn_id)
      fun z hz h0 ↦ ?_
    have hnot := posSemidef_notMem_spectrum_of_mem_leftOrUpperHalfPlane hS hz
    rw [hS.isHermitian.spectrum_eq_image_range] at hnot
    exact hnot ⟨hS.isHermitian.eigenvalues k, ⟨k, rfl⟩, sub_eq_zero.mp h0⟩
  exact hf_diff.congr fun z hz ↦
    hS.isHermitian.inv_sub_smul_one_apply
      (posSemidef_notMem_spectrum_of_mem_leftOrUpperHalfPlane hS hz) i j

/-- For a real PSD matrix `S` and `lam > 0`, the complexified resolvent at `-(lam : ℂ)` equals
`ofRealMat ((S + lam • 1)⁻¹)`. -/
theorem ofRealMat_inv_add_smul_one {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) {lam : ℝ} (hlam : 0 < lam) :
    (ofRealMat S - (-(lam : ℂ)) • 1)⁻¹ = ofRealMat ((S + lam • 1)⁻¹) := by
  have hnot : -lam ∉ spectrum ℝ S := by
    rw [hS.isHermitian.spectrum_eq_image_range]
    rintro ⟨_, ⟨i, rfl⟩, hi⟩
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hi
    linarith [hS.eigenvalues_nonneg i]
  have hunit : IsUnit (S + lam • 1) := by
    have h1 : IsUnit (S - (-lam) • 1) := by
      simpa [Algebra.algebraMap_eq_smul_one] using (spectrum.notMem_iff.1 hnot).neg
    simpa [neg_smul, sub_neg_eq_add] using h1
  have hmul : (ofRealMat S - (-(lam : ℂ)) • 1) * ofRealMat ((S + lam • 1)⁻¹) = 1 := by
    have hrew : ofRealMat S - (-(lam : ℂ)) • 1 = ofRealMat (S + lam • 1) := by
      rw [neg_smul, sub_neg_eq_add, ofRealMat_add, ofRealMat_smul, ofRealMat_one]
    rw [hrew, ← ofRealMat_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), ofRealMat_one]
  exact Matrix.inv_eq_right_inv hmul

/-- On any compact subset `K ⊆ leftOrUpperHalfPlane`, `max (-z.re) z.im` admits a positive lower
bound. -/
theorem exists_pos_le_max_neg_re_im_of_isCompact {K : Set ℂ}
    (hK_sub : K ⊆ leftOrUpperHalfPlane) (hK : IsCompact K) :
    ∃ δ > 0, ∀ z ∈ K, δ ≤ max (-z.re) z.im := by
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun z : ℂ ↦ max (-z.re) z.im) K :=
      ((Complex.continuous_re.neg).max Complex.continuous_im).continuousOn
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hK.exists_isMinOn hne hcont
    have hpos : 0 < max (-z₀.re) z₀.im := by
      rcases hK_sub hz₀K with hre | him
      · exact lt_of_lt_of_le (neg_pos.mpr hre) (le_max_left _ _)
      · exact lt_of_lt_of_le him (le_max_right _ _)
    exact ⟨max (-z₀.re) z₀.im, hpos, fun z hz ↦ hz₀min hz⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hne] at hz⟩

end VitaliTransfer

/-! ### Almost-sure Ledoit–Péché weighted resolvent-trace limit -/

section LedoitPeche

private lemma exp_neg_le_two_div_sq' {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ 2 / x ^ 2 := by
  have hsum := Real.sum_le_exp_of_nonneg hx.le 3
  simp [Finset.sum_range_succ, Nat.factorial] at hsum
  have hsq : x ^ 2 / 2 ≤ Real.exp x := by linarith
  rw [Real.exp_neg]
  calc
    (Real.exp x)⁻¹ ≤ (x ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hsq
    _ = 2 / x ^ 2 := by field_simp

private lemma norm_weightedTraceOfCols_sub_le' {p n : ℕ} (B Aℂ : Matrix (Fin p) (Fin p) ℂ)
    {z : ℂ} (hz : 0 < z.im) {C : ℝ}
    (hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤ C)
    {cols cols' : Fin n → Fin p → ℝ} {j : Fin n} (hagree : ∀ l, l ≠ j → cols l = cols' l) :
    ‖weightedTraceOfCols B Aℂ z cols - weightedTraceOfCols B Aℂ z cols'‖ ≤
      2 * C / ((n : ℝ) * z.im) := by
  by_cases hn : n = 0
  · subst hn; rw [weightedTraceOfCols_def, weightedTraceOfCols_def]; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hS₁ := (Matrix.posSemidef_anisoColSum B n cols).isHermitian
  have hS₂ := (Matrix.posSemidef_anisoColSum B n cols').isHermitian
  rw [weightedTraceOfCols_def, weightedTraceOfCols_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have htr := Matrix.norm_trace_mul_inv_sub_smul_one_sub_le Aℂ hS₁ hS₂ hz.ne'
  rw [abs_of_pos hz] at htr
  have hrank : ((Matrix.anisoColSum B n cols - Matrix.anisoColSum B n cols').rank : ℝ) ≤ 2 := by
    simpa using Nat.cast_le (α := ℝ).mpr (Matrix.rank_anisoColSum_sub_le_two B n hagree)
  calc
    (n : ℝ)⁻¹ * ‖(Aℂ * (Matrix.anisoColSum B n cols - z • 1)⁻¹).trace -
          (Aℂ * (Matrix.anisoColSum B n cols' - z • 1)⁻¹).trace‖
        ≤ (n : ℝ)⁻¹ * (2 * (C / z.im)) :=
          mul_le_mul_of_nonneg_left
            (htr.trans (mul_le_mul hrank (div_le_div_of_nonneg_right hAℂ hz.le)
              (div_nonneg (norm_nonneg _) hz.le) zero_le_two))
            (by positivity)
    _ = 2 * C / ((n : ℝ) * z.im) := by field_simp [hn_pos.ne', hz.ne']

/-- Finite-sample McDiarmid exponential tail bound for `weightedTraceOfCols` of a standardized
fourth-moment matrix: changing one column shifts `n⁻¹ tr(A_ℂ R)` by at most `2 C / (n * z.im)`,
yielding the tail bound `4 * exp (-n * z.im ^ 2 * ε ^ 2 / (4 * C ^ 2))`. -/
theorem measureReal_norm_weightedTraceOfCols_sub_mean_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n : ℕ} (hn : 0 < n)
    (B Aℂ : Matrix (Fin p) (Fin p) ℂ) {Z : Ω → Matrix (Fin p) (Fin n) ℝ} {M₄ C : ℝ}
    (hZ : IsStandardizedFourthMomentMatrix Z P M₄) {z : ℂ} (hz : 0 < z.im) (hC : 0 < C)
    (hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℂ)) Aℂ‖ ≤ C) {ε : ℝ} (hε : 0 ≤ ε) :
    let g : Ω → ℂ := fun ω ↦ weightedTraceOfCols B Aℂ z (fun j i ↦ Z ω i j)
    P.real {ω | ε ≤ ‖g ω - ∫ ω', g ω' ∂P‖} ≤
      4 * Real.exp (-(n : ℝ) * z.im ^ 2 * ε ^ 2 / (4 * C ^ 2)) := by
  intro g
  have hcol := iIndepFun_columns hZ
  have hcol_meas : ∀ j : Fin n, AEMeasurable (fun ω (i : Fin p) ↦ Z ω i j) P :=
    fun j ↦ aemeasurable_pi_iff.2 fun i ↦ hZ.aemeasurable_entry i j
  have hg_meas : AEStronglyMeasurable g P :=
    ((measurable_weightedTraceOfCols B Aℂ z).comp_aemeasurable
      (aemeasurable_cols hZ)).aestronglyMeasurable
  have hg_int : Integrable g P :=
    (integrable_const (((p : ℝ) / (n : ℝ)) * (C / z.im))).mono' hg_meas
      (.of_forall fun ω ↦ norm_weightedTraceOfCols_le B Aℂ hz hC.le hAℂ _)
  have hre_int : (∫ ω', g ω' ∂P).re = ∫ ω', (g ω').re ∂P := by
    simpa using (Complex.reCLM.integral_comp_comm hg_int).symm
  have him_int : (∫ ω', g ω' ∂P).im = ∫ ω', (g ω').im ∂P := by
    simpa using (Complex.imCLM.integral_comp_comm hg_int).symm
  let δ : ℝ := ε / Real.sqrt 2
  have hδ : 0 ≤ δ := div_nonneg hε (Real.sqrt_nonneg 2)
  have hincl : {ω | ε ≤ ‖g ω - ∫ ω', g ω' ∂P‖} ⊆
      {ω | δ ≤ |(g ω).re - ∫ ω', (g ω').re ∂P|} ∪
        {ω | δ ≤ |(g ω).im - ∫ ω', (g ω').im ∂P|} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
    by_contra! hlt
    have hsq (x : ℝ) (hx : |x| < δ) : x ^ 2 < δ ^ 2 := by
      rw [← sq_abs]; exact sq_lt_sq.2 (by rwa [abs_abs, abs_of_nonneg hδ])
    have hδ_sq : δ ^ 2 + δ ^ 2 = ε ^ 2 := by
      dsimp only [δ]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    have hnorm_sq : ‖g ω - ∫ ω', g ω' ∂P‖ ^ 2 =
        ((g ω).re - ∫ ω', (g ω').re ∂P) ^ 2 + ((g ω).im - ∫ ω', (g ω').im ∂P) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        hre_int, him_int, sq, sq]
    linarith [hsq _ hlt.1, hsq _ hlt.2, sq_le_sq' (by linarith) hω]
  let c : Fin n → ℝ≥0 := fun _ ↦ (2 * C / ((n : ℝ) * z.im)).toNNReal
  have hc_coe (j : Fin n) : (c j : ℝ) = 2 * C / ((n : ℝ) * z.im) :=
    Real.coe_toNNReal _ (by positivity)
  have hre_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(weightedTraceOfCols B Aℂ z x).re - (weightedTraceOfCols B Aℂ z x').re| ≤ c j :=
    fun j x x' h ↦ by
      rw [← Complex.sub_re, hc_coe j]
      exact (Complex.abs_re_le_norm _).trans (norm_weightedTraceOfCols_sub_le' B Aℂ hz hAℂ h)
  have him_bd : ∀ (j : Fin n) (x x' : Fin n → Fin p → ℝ), (∀ l, l ≠ j → x l = x' l) →
      |(weightedTraceOfCols B Aℂ z x).im - (weightedTraceOfCols B Aℂ z x').im| ≤ c j :=
    fun j x x' h ↦ by
      rw [← Complex.sub_im, hc_coe j]
      exact (Complex.abs_im_le_norm _).trans (norm_weightedTraceOfCols_sub_le' B Aℂ hz hAℂ h)
  have hre := hcol.measureReal_abs_sub_integral_ge_le_of_bounded_differences hcol_meas
    (Complex.re ∘ weightedTraceOfCols B Aℂ z)
    (Complex.continuous_re.measurable.comp (measurable_weightedTraceOfCols B Aℂ z)) c hre_bd hδ
  have him := hcol.measureReal_abs_sub_integral_ge_le_of_bounded_differences hcol_meas
    (Complex.im ∘ weightedTraceOfCols B Aℂ z)
    (Complex.continuous_im.measurable.comp (measurable_weightedTraceOfCols B Aℂ z)) c him_bd hδ
  have hexp : -2 * δ ^ 2 / (∑ j : Fin n, (c j : ℝ) ^ 2) =
      -(n : ℝ) * z.im ^ 2 * ε ^ 2 / (4 * C ^ 2) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp only [hc_coe, δ]
    rw [div_pow, Real.sq_sqrt (by positivity), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hn0, hz.ne', hC.ne']
    ring
  rw [hexp] at hre him
  change P.real {ω | δ ≤ |(g ω).re - ∫ ω', (g ω').re ∂P|} ≤ _ at hre
  change P.real {ω | δ ≤ |(g ω).im - ∫ ω', (g ω').im ∂P|} ≤ _ at him
  exact ((measureReal_mono hincl).trans (measureReal_union_le _ _)).trans (by linarith)

/-- **Almost-sure fluctuation vanishing** for `weightedTraceOfCols` under a Marchenko–Pastur
schedule with `∑_k (n k)⁻² < ∞` and eventually uniformly bounded `‖A k‖`. -/
theorem ae_tendsto_weightedTraceOfCols_sub_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p n : ℕ → ℕ} {c M₄ C : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ) (hC : 0 ≤ C) (hAnorm : ∀ᶠ k in atTop, ‖A k‖ ≤ C)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦
        weightedTraceOfCols ((CFC.sqrt (A k)).map Complex.ofReal) ((A k).map Complex.ofReal) z
            (fun j i ↦ Z k ω i j) -
          ∫ ω', weightedTraceOfCols ((CFC.sqrt (A k)).map Complex.ofReal)
            ((A k).map Complex.ofReal) z (fun j i ↦ Z k ω' i j) ∂P)
      atTop (𝓝 0) := by
  let C₁ : ℝ := C + 1
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; linarith
  let g (k : ℕ) (ω : Ω) : ℂ :=
    weightedTraceOfCols ((CFC.sqrt (A k)).map Complex.ofReal) ((A k).map Complex.ofReal) z
      (fun j i ↦ Z k ω i j)
  let Δ (k : ℕ) (ω : Ω) : ℝ := ‖g k ω - ∫ ω', g k ω' ∂P‖
  have hbc (r : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, Δ k ω < (r + 1 : ℝ)⁻¹ := by
    let ε : ℝ := (r + 1 : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    let α : ℝ := z.im ^ 2 * ε ^ 2 / (4 * C₁ ^ 2)
    have hα : 0 < α := by positivity
    have hsum_real : Summable (fun k ↦ P.real {ω | ε ≤ Δ k ω}) := by
      refine Summable.of_norm_bounded_eventually (g := fun k ↦ (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹)
        (hsum.mul_left _) ?_
      rw [Nat.cofinite_eq_atTop]
      filter_upwards [hAnorm] with k hk
      rw [Real.norm_of_nonneg measureReal_nonneg]
      have hAℂ : ‖(Matrix.toEuclideanCLM (n := Fin (p k)) (𝕜 := ℂ))
          ((A k).map Complex.ofReal)‖ ≤ C₁ :=
        (norm_toEuclideanCLM_map_ofReal_le hk).trans (by dsimp only [C₁]; linarith)
      have htail := measureReal_norm_weightedTraceOfCols_sub_mean_ge_le (hS.sampleSize_pos k)
        ((CFC.sqrt (A k)).map Complex.ofReal) ((A k).map Complex.ofReal) (hZ k) hz hC₁ hAℂ hε.le
      have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hS.sampleSize_pos k)
      have hexp_eq : -(n k : ℝ) * z.im ^ 2 * ε ^ 2 / (4 * C₁ ^ 2) = -(α * (n k : ℝ)) := by
        dsimp only [α]; ring
      calc P.real {ω | ε ≤ Δ k ω}
          ≤ 4 * Real.exp (-(n k : ℝ) * z.im ^ 2 * ε ^ 2 / (4 * C₁ ^ 2)) := htail
        _ = 4 * Real.exp (-(α * (n k : ℝ))) := by rw [hexp_eq]
        _ ≤ 4 * (2 / (α * (n k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (exp_neg_le_two_div_sq' (mul_pos hα hn_pos)) (by norm_num)
        _ = (8 / α ^ 2) * ((n k : ℝ) ^ 2)⁻¹ := by field_simp [hα.ne', hn_pos.ne']; ring
    have htsum : (∑' k, P {ω | ε ≤ Δ k ω}) ≠ ∞ := by
      have heq : (fun k ↦ P {ω | ε ≤ Δ k ω}) = fun k ↦ ENNReal.ofReal (P.real {ω | ε ≤ Δ k ω}) :=
        funext fun k ↦ (ofReal_measureReal (s := {ω | ε ≤ Δ k ω})).symm
      rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem htsum] with _ hω using
      hω.mono fun _ hk ↦ lt_of_not_ge hk
  filter_upwards [ae_all_iff.2 hbc] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  obtain ⟨r, hr⟩ := exists_nat_gt δ⁻¹
  have hr_lt : (r + 1 : ℝ)⁻¹ < δ := (inv_lt_comm₀ hδ (by positivity)).1 (hr.trans (by linarith))
  filter_upwards [hω r] with k hk
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), Δ] using hk.trans hr_lt

/-- **Almost-sure Ledoit–Péché weighted resolvent-trace limit on `ℂ⁺`**:
for every `z` with `0 < z.im`,
`p_k⁻¹ tr(A_k (S_k(ω) - z I)⁻¹) → c⁻¹ * (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1)`
almost surely. -/
theorem anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_uhp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ (p k : ℂ)⁻¹ *
        (ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹).trace)
      atTop (𝓝 ((c : ℂ)⁻¹ * (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1))) := by
  obtain ⟨hH, ⟨C, hC, hAnorm⟩, hpsd, hspec⟩ := (isAnisotropicPopulation_iff A H).mp hA
  have hconc := ae_tendsto_weightedTraceOfCols_sub_mean hS hsum A hC hAnorm hZ hz
  have hmean := tendsto_integral_weightedTraceOfCols_anisotropicSampleCovariance
    hS hM₄ hH hC hAnorm hpsd hspec hZ hz
  have hrat_C : Tendsto (fun k ↦ ((p k : ℂ) / (n k : ℂ))) atTop (𝓝 (c : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.continuousAt.tendsto).comp hS.tendsto_aspectRatio
    simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_natCast] using h1
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.aspectRatio_pos.ne'
  filter_upwards [hconc] with ω hω
  have hg_tend : Tendsto
      (fun k ↦ weightedTraceOfCols ((CFC.sqrt (A k)).map Complex.ofReal)
        ((A k).map Complex.ofReal) z (fun j i ↦ Z k ω i j))
      atTop (𝓝 (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1)) := by
    simpa only [sub_add_cancel, zero_add] using hω.add hmean
  have hprod := (hrat_C.inv₀ hc0).mul hg_tend
  refine hprod.congr fun k ↦ ?_
  have hp0 : (p k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.featureDim_pos k).ne'
  have hn0 : (n k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS.sampleSize_pos k).ne'
  have hA_eq : (A k).map Complex.ofReal = ofRealMat (A k) := by ext i j; rfl
  have hS_eq : ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) =
      Matrix.anisoColSum ((CFC.sqrt (A k)).map Complex.ofReal) (n k) (fun j i ↦ Z k ω i j) := by
    have h1 : ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) =
        (Matrix.anisotropicSampleCovariance (A k) (Z k ω)).map Complex.ofReal := by ext i j; rfl
    rw [h1]
    exact Matrix.anisotropicSampleCovariance_map_ofReal_eq_anisoColSum (A k) (Z k ω)
  rw [weightedTraceOfCols_def, hA_eq, ← hS_eq, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← mul_assoc]
  congr 1
  field_simp [hp0, hn0]

/-- **Almost-sure Ledoit–Péché weighted resolvent-trace limit on the negative real axis**:
on a single full-measure event, for every `lam > 0`,
`p_k⁻¹ tr(A_k (S_k(ω) + lam • 1)⁻¹) → c⁻¹ * ((lam * realCompanionMPStieltjes c H lam)⁻¹ - 1)`. -/
theorem anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_real
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {p n : ℕ → ℕ} [∀ k, Nonempty (Fin (p k))] {c M₄ : ℝ}
    (hS : IsMarchenkoPasturSchedule p n c) (hsum : Summable (fun k : ℕ ↦ ((n k : ℝ) ^ 2)⁻¹))
    (hM₄ : 0 < M₄) {A : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ} {H : Measure ℝ}
    (hA : IsAnisotropicPopulation A H)
    {Z : ∀ k, Ω → Matrix (Fin (p k)) (Fin (n k)) ℝ}
    (hZ : ∀ k, IsStandardizedFourthMomentMatrix (Z k) P M₄) :
    ∀ᵐ ω ∂P, ∀ lam > 0,
      Tendsto
        (fun k ↦ (p k : ℝ)⁻¹ *
          (A k * (Matrix.anisotropicSampleCovariance (A k) (Z k ω) + lam • 1)⁻¹).trace)
        atTop (𝓝 (c⁻¹ * ((lam * realCompanionMPStieltjes c H lam)⁻¹ - 1))) := by
  have hH := hA.isCompactNonnegProbMeasure
  have hc := hS.aspectRatio_pos
  obtain ⟨C, hC, hAnorm⟩ := hA.exists_l2_opNorm_le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hAnorm
  let C_all : ℝ := C + ∑ k ∈ Finset.range N, ‖A k‖
  have hC_all_nn : 0 ≤ C_all := add_nonneg hC (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hA_all : ∀ k, ‖A k‖ ≤ C_all := fun k ↦ by
    by_cases hk : N ≤ k
    · exact (hN k hk).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (Nat.lt_of_not_ge hk)
      exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hmem).trans
        (le_add_of_nonneg_left hC)
  let F (ω : Ω) (k : ℕ) (z : ℂ) : ℂ :=
    (p k : ℂ)⁻¹ *
      (ofRealMat (A k) *
        (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹).trace
  let g (z : ℂ) : ℂ := (c : ℂ)⁻¹ * (-(z * generalizedCompanionMPStieltjes c H z)⁻¹ - 1)
  let limReal (lam : ℝ) : ℂ :=
    ((c⁻¹ * ((lam * realCompanionMPStieltjes c H lam)⁻¹ - 1) : ℝ) : ℂ)
  have hg_diff : DifferentiableOn ℂ g UpperHalfPlane.upperHalfPlaneSet := by
    refine (differentiableOn_const _).mul ?_
    refine (DifferentiableOn.inv ?_ ?_).neg.sub (differentiableOn_const _)
    · exact differentiableOn_id.mul (differentiableOn_generalizedCompanionMPStieltjes hc.le hH)
    · intro z hz
      have hz0 : z ≠ 0 := fun h ↦ by simp [UpperHalfPlane.upperHalfPlaneSet, h] at hz
      have hv0 : generalizedCompanionMPStieltjes c H z ≠ 0 := fun h ↦ by
        have him := im_generalizedCompanionMPStieltjes_pos hc.le hH hz
        rw [h, zero_im] at him; exact lt_irrefl 0 him
      exact mul_ne_zero hz0 hv0
  have hlim : ∀ lam : ℝ, 0 < lam → Tendsto (fun η : ℝ ↦ g (-(lam : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 (limReal lam)) := fun lam hlam ↦ by
    have hz_tend : Tendsto (fun η : ℝ ↦ -(lam : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (-(lam : ℂ))) := by
      have h0 : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] 0) (𝓝 0) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := -(lam : ℂ))).add (h0.mul tendsto_const_nhds)
    have hv_tend := tendsto_generalizedCompanionMPStieltjes_neg_add_I_nhdsGT_zero hc hH hlam
    have hne : -(lam : ℂ) * (realCompanionMPStieltjes c H lam : ℂ) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlam.ne'))
        (Complex.ofReal_ne_zero.mpr (realCompanionMPStieltjes_pos hc hH hlam).ne')
    have h1 := (((hz_tend.mul hv_tend).inv₀ hne).neg.sub_const 1).const_mul (c : ℂ)⁻¹
    have heq : (c : ℂ)⁻¹ * (-((-(lam : ℂ)) * (realCompanionMPStieltjes c H lam : ℂ))⁻¹ - 1) =
        limReal lam := by
      dsimp only [limReal]
      rw [neg_mul, inv_neg, neg_neg]
      push_cast; rfl
    rwa [heq] at h1
  have hseq : ∀ m : ℕ, ∀ᵐ ω ∂P, Tendsto (fun k ↦ F ω k (vitaliTestPt m)) atTop
      (𝓝 (g (vitaliTestPt m))) := fun m ↦
    anisotropic_sampleCovariance_tendsto_ae_weightedResolventTrace_uhp
      hS hsum hM₄ hA hZ (im_vitaliTestPt_pos m)
  filter_upwards [ae_all_iff.mpr hseq] with ω hω
  have hF_diff : ∀ k, DifferentiableOn ℂ (F ω k) leftOrUpperHalfPlane := fun k ↦ by
    have hS_psd : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω))).PosSemidef :=
      posSemidef_ofRealMat (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω))
    refine (differentiableOn_const _).mul ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine DifferentiableOn.fun_sum fun i _ ↦ ?_
    refine DifferentiableOn.fun_sum fun j _ ↦ ?_
    exact (differentiableOn_const _).mul
      (differentiableOn_inv_sub_smul_one_apply_leftOrUpperHalfPlane hS_psd j i)
  have hF_bdd : TauCeti.IsLocallyBoundedOn (F ω) leftOrUpperHalfPlane :=
    TauCeti.isLocallyBoundedOn_def.mpr fun K hK_sub hK ↦ by
      obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_le_max_neg_re_im_of_isCompact hK_sub hK
      refine ⟨C_all * δ⁻¹, fun k z hzK ↦ ?_⟩
      have hS_psd : (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω))).PosSemidef :=
        posSemidef_ofRealMat (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω))
      have htr := Matrix.norm_normalized_trace_le_l2_opNorm
        (ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹)
      rw [Fintype.card_fin] at htr
      have hR := (l2_opNorm_inv_sub_smul_one_le_of_mem_leftOrUpperHalfPlane hS_psd
        (hK_sub hzK)).trans (inv_anti₀ hδ (hδ_le z hzK))
      have hop : ‖ofRealMat (A k) *
          (ofRealMat (Matrix.anisotropicSampleCovariance (A k) (Z k ω)) - z • 1)⁻¹‖ ≤
          C_all * δ⁻¹ :=
        (Matrix.l2_opNorm_mul _ _).trans <|
          mul_le_mul ((l2_opNorm_ofRealMat_le (A k)).trans (hA_all k)) hR
            (norm_nonneg _) hC_all_nn
      exact htr.trans hop
  have hvitali := vitali_transfer_to_negRealAxis hF_diff hF_bdd hg_diff hω hlim
  intro lam hlam
  have hre := Complex.continuous_re.continuousAt.tendsto.comp (hvitali lam hlam)
  refine hre.congr (fun k ↦ ?_) |>.trans (by simp [limReal])
  dsimp only [Function.comp_apply, F]
  rw [ofRealMat_inv_add_smul_one (Matrix.posSemidef_anisotropicSampleCovariance (A k) (Z k ω)) hlam,
    ← ofRealMat_mul, ofRealMat_trace]
  simp

end LedoitPeche

end ProbabilityTheory
