module

public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic

import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.OneDim
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.Rectifiability
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Analysis.BoundedVariation.BlowUp
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Density
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace

/-!
# Blow-Up Density, Hausdorff Perimeter Representation, and the De Giorgi–Gauss–Green Formula

This module proves the blow-up integral limit, pointwise unit perimeter density, exact Hausdorff
measure representation of `TauCeti.variationMeasure`, local finiteness of
`μHE[n - 1].restrict (TauCeti.reducedBoundary volume ⊤ s)`, and the De Giorgi–Gauss–Green
divergence formula across all finite dimensions `n ≥ 0`.

## Main declarations

- `TauCeti.tendsto_blowup_integral_variationMeasure`: blow-up convergence of rescaled
  variation-measure test integrals to hyperplane Hausdorff integrals (`2 ≤ Module.finrank ℝ E`).
- `TauCeti.tendsto_variationMeasure_closedBall_div_volume`: pointwise unit perimeter density at
  every point of `TauCeti.reducedBoundary volume Ω s` (`1 ≤ Module.finrank ℝ E`).
- `TauCeti.map_variationMeasure_eq_restrict_reducedBoundary`: exact identification of the
  pushforward of `TauCeti.variationMeasure` with `μHE[n - 1]` restricted to
  `TauCeti.reducedBoundary volume Ω s` in all finite dimensions `n ≥ 0`.
- `HasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary` (in
  `PaperLib.Geometry.MeasureTheory`): exact Hausdorff perimeter identity
  `perimeter volume Ω s = μHE[n - 1] (reducedBoundary volume Ω s)`.
- `TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top`,
  `TauCeti.isLocallyFiniteMeasure_restrict_reducedBoundary`: compact finiteness and local
  finiteness of `μHE[n - 1]` restricted to the reduced boundary.
- `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal` (in
  `PaperLib.Geometry.MeasureTheory`): the De Giorgi–Gauss–Green divergence formula for `C¹`
  compactly supported vector fields on `Ω`.

-:
  `\label{thm:gmt-degiorgi-structure}` (items 2–3):
  `TauCeti.tendsto_blowup_integral_variationMeasure`,
  `TauCeti.tendsto_variationMeasure_closedBall_div_volume`,
  `TauCeti.map_variationMeasure_eq_restrict_reducedBoundary`,
  `HasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary`
  (in `PaperLib.Geometry.MeasureTheory`),
  `TauCeti.euclideanHausdorffMeasure_reducedBoundary_inter_lt_top`,
  `TauCeti.isLocallyFiniteMeasure_restrict_reducedBoundary`,
  `HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal`
  (in `PaperLib.Geometry.MeasureTheory`).
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions symmDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

private lemma tendsto_blowup_inner_outerNormal_variationMeasure {Ω : Opens E} {s : Set E} {x : E}
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun r : ℝ ↦ (r / r ^ finrank ℝ E) *
      ∫ y : Ω, ⟪postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ (outerNormal volume Ω s x)) ψ
          (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫
        ∂variationMeasure volume Ω (s.indicator 1)) (𝓝[>] 0)
      (𝓝 (∫ w in {w : E | ⟪w, outerNormal volume Ω s x⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1])) := by
  obtain ⟨hu, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  set ν := outerNormal volume Ω s x
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  let φ : 𝓓((⊤ : Opens E), E) := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ ν) ψ
  set H := {w : E | ⟪w, ν⟫ < 0}
  have hHm : MeasurableSet H := measurableSet_lt (by fun_prop) measurable_const
  have hflux_lim : Tendsto (fun r : ℝ ↦
      ∫ w, divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w) (𝓝[>] 0)
      (𝓝 (∫ w in {w : E | ⟪w, ν⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1])) := by
    have hH_eq : ∫ w in {w : E | ⟪w, ν⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1] =
        ∫ w, divergenceCLM φ w * H.indicator 1 w := by
      have heq1 : (∫ w, divergenceCLM φ w * H.indicator 1 w) = ∫ w in H, divergenceCLM φ w := by
        rw [← integral_indicator hHm]
        exact integral_congr_ae (Eventually.of_forall fun w ↦ by by_cases hw : w ∈ H <;> simp [hw])
      rw [heq1]; simp_rw [divergenceCLM_apply]
      rw [setIntegral_setOf_inner_lt_trace_fderiv hν1 0 (φ.contDiff.of_le (by simp))
        φ.hasCompactSupport]
      exact setIntegral_congr_fun (measurableSet_eq_fun (by fun_prop) measurable_const) fun _ _ ↦ by
        simp [φ, real_inner_smul_left, hν1]
    rw [hH_eq]
    obtain ⟨B, hB⟩ := (divergenceCLM φ).hasCompactSupport.exists_bound_of_continuous
      (divergenceCLM φ).continuous
    set B' := max B 0
    set K := tsupport (divergenceCLM φ)
    have hKc : IsCompact K := (divergenceCLM φ).hasCompactSupport.isCompact
    have hΔ := tendsto_measure_preimage_add_smul_symmDiff_setOf_inner_lt_inter hn hx hKc
    have hΔ_real : Tendsto
        (fun r : ℝ ↦ B' * (volume ((((fun w ↦ x + r • w) ⁻¹' s) ∆ H) ∩ K)).toReal)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hΔ)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hΔ_real.eventually (Iio_mem_nhds hε),
      eventually_forall_tsupport_add_smul_mem (reducedBoundary_subset hx) φ,
      self_mem_nhdsWithin] with r hrε hΩ (hr : 0 < r)
    obtain ⟨χ, _, hdiv⟩ := TestFunction.exists_eq_comp φ hr.ne' hΩ
    have hint_r : Integrable (fun w ↦ divergenceCLM φ w *
        ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w) := by
      have hk : Integrable (fun z ↦ divergenceCLM χ z * s.indicator 1 z) := by
        simpa only [smul_eq_mul] using TestFunction.integrable_smul (divergenceCLM χ) hu
      have hpt (w : E) : divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w =
          r * (divergenceCLM χ (x + r • w) * s.indicator 1 (x + r • w)) := by
        simp only [hdiv, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
        by_cases hw : x + r • w ∈ s <;> simp [hw, hr.ne']
      simp_rw [hpt]; exact ((hk.comp_add_left x).comp_smul hr.ne').const_mul r
    have hint_H : Integrable (fun w ↦ divergenceCLM φ w * H.indicator 1 w) := by
      refine (((divergenceCLM φ).continuous.integrable_of_hasCompactSupport
        (divergenceCLM φ).hasCompactSupport).indicator hHm).congr (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ H <;> simp [hw]
    rw [dist_eq_norm, ← integral_sub hint_r hint_H]
    set D_r := (((fun w ↦ x + r • w) ⁻¹' s) ∆ H) ∩ K
    have hD_fin : volume D_r ≠ ∞ :=
      ne_top_of_le_ne_top hKc.measure_lt_top.ne (measure_mono inter_subset_right)
    have hle_lint : ‖∫ w, divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w -
        divergenceCLM φ w * H.indicator 1 w‖ₑ ≤ ENNReal.ofReal B' * volume D_r := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans
        ((lintegral_mono (g := D_r.indicator (fun _ ↦ ENNReal.ofReal B')) fun w ↦ ?_).trans
          (lintegral_indicator_const_le D_r _))
      by_cases hwK : w ∈ K
      · by_cases hwΔ : w ∈ ((fun w ↦ x + r • w) ⁻¹' s) ∆ H
        · rw [indicator_of_mem (show w ∈ D_r from ⟨hwΔ, hwK⟩), ← mul_sub, eNorm_mul]
          have h1 : ‖((fun w ↦ x + r • w) ⁻¹' s).indicator (1 : E → ℝ) w -
              H.indicator 1 w‖ₑ ≤ 1 := by rcases hwΔ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
          calc ‖divergenceCLM φ w‖ₑ * _ ≤ ENNReal.ofReal B' * 1 := by
                gcongr; rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal ((hB w).trans (le_max_left _ _))
            _ = ENNReal.ofReal B' := mul_one _
        · have heq : ((fun w ↦ x + r • w) ⁻¹' s).indicator (1 : E → ℝ) w = H.indicator 1 w := by
            by_cases h1 : w ∈ (fun w ↦ x + r • w) ⁻¹' s
            · rw [indicator_of_mem h1, indicator_of_mem (of_not_not fun h2 ↦ hwΔ (Or.inl ⟨h1, h2⟩))]
            · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 ↦ hwΔ (Or.inr ⟨h2, h1⟩)]
          simp [heq]
      · simp [image_eq_zero_of_notMem_tsupport hwK]
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hD_fin, ← ENNReal.ofReal_mul (le_max_right _ _),
      ENNReal.ofReal_le_ofReal_iff
        (mul_nonneg (le_max_right _ _) ENNReal.toReal_nonneg)] at hle_lint
    exact hle_lint.trans_lt hrε
  refine hflux_lim.congr' ?_
  filter_upwards [eventually_forall_tsupport_add_smul_mem (reducedBoundary_subset hx) φ,
    self_mem_nhdsWithin] with r hΩ (hr : 0 < r)
  obtain ⟨χ, hχ, hdiv⟩ := TestFunction.exists_eq_comp φ hr.ne' hΩ
  have hpt (w : E) : divergenceCLM φ w * ((fun w ↦ x + r • w) ⁻¹' s).indicator 1 w =
      r * (divergenceCLM χ (x + r • w) * s.indicator 1 (x + r • w)) := by
    simp only [hdiv, add_sub_cancel_left, inv_smul_smul₀ hr.ne']
    by_cases hw : x + r • w ∈ s <;> simp [hw, hr.ne']
  have hGG : ∫ z, divergenceCLM χ z * s.indicator 1 z =
      ∫ y : Ω, ⟪χ y, outerNormal volume Ω s y⟫ ∂variationMeasure volume Ω (s.indicator 1) := by
    simpa only [divergenceCLM_apply] using
      integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal hu hfin
        (χ.contDiff.of_le (by simp)) χ.hasCompactSupport χ.tsupport_subset
  simp_rw [hpt]
  rw [integral_const_mul, (volume : Measure E).integral_comp_smul
    (fun z ↦ divergenceCLM χ (x + z) * s.indicator 1 (x + z)),
    integral_add_left_eq_self (fun z ↦ divergenceCLM χ z * s.indicator 1 z) x,
    hGG, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc, div_eq_mul_inv]
  congr 1; exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hχ y])

/-- **Blow-up convergence of rescaled perimeter integrals.** When `2 ≤ Module.finrank ℝ E` and
`x ∈ TauCeti.reducedBoundary volume Ω s`, for every compactly supported smooth function
`ψ : 𝓓((⊤ : Opens E), ℝ)`, the `(n - 1)`-dimensionally rescaled variation-measure integrals of
`y ↦ ψ (r⁻¹ • (y - x))` converge as `r → 0⁺` to the hyperplane Hausdorff integral of `ψ` over
`{w : E | ⟪w, outerNormal volume Ω s x⟫ = 0}`. -/
theorem tendsto_blowup_integral_variationMeasure {Ω : Opens E} {s : Set E} {x : E}
    (hn : 2 ≤ finrank ℝ E) (hx : x ∈ reducedBoundary volume Ω s) (ψ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun r : ℝ ↦ (r / r ^ finrank ℝ E) *
      ∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂variationMeasure volume Ω (s.indicator 1)) (𝓝[>] 0)
      (𝓝 (∫ w in {w : E | ⟪w, outerNormal volume Ω s x⟫ = 0}, ψ w ∂μHE[finrank ℝ E - 1])) := by
  set lam := variationMeasure volume Ω (s.indicator 1)
  set ν := outerNormal volume Ω s x
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  let φ : 𝓓((⊤ : Opens E), E) := postcompCLM (ContinuousLinearMap.toSpanSingleton ℝ ν) ψ
  obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set M' := max M 0; set R' := max R 1
  have hR' : 0 < R' := lt_max_of_lt_right one_pos
  have hdiff_zero : Tendsto (fun r : ℝ ↦ (r / r ^ finrank ℝ E) *
      ((∫ y : Ω, ⟪φ (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫ ∂lam) -
       (∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam))) (𝓝[>] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    set n := finrank ℝ E; set ω := (volume : Measure E).real (ball 0 1)
    set A := 4 * M' * n * ω * R' ^ (n - 1); set η := ε / (A + 1)
    have hη : 0 < η := div_pos hε (by positivity)
    have hRr : Tendsto (fun r : ℝ ↦ R' * r) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0
        (mul_zero R')).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos hR' hr⟩
    filter_upwards [hRr.eventually ((eventually_setIntegral_norm_outerNormal_sub_le hx hη).and
        (eventually_variationMeasure_closedBall_le hx (t := 2) (by norm_num))),
      eventually_forall_tsupport_add_smul_mem (reducedBoundary_subset hx) φ,
      self_mem_nhdsWithin] with r ⟨⟨hSfin, h1⟩, h2⟩ hΩ (hr : 0 < r)
    set S := ((↑) : Ω → E) ⁻¹' closedBall x (R' * r)
    obtain ⟨χ, hχ, _⟩ := TestFunction.exists_eq_comp φ hr.ne' hΩ
    have hint1 : Integrable (fun y : Ω ↦ ⟪φ (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫) lam :=
      (integrable_inner_polarDensity (μ := volume) (u := s.indicator 1)
        χ.continuous χ.hasCompactSupport χ.tsupport_subset).neg.congr
        (ae_outerNormal_eq.mono fun y hy ↦ by simp [hχ, hy, inner_neg_right])
    have hψ_off (y : Ω) (hy : y ∉ S) : ψ (r⁻¹ • ((y : E) - x)) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy ?_
      have hle : ‖r⁻¹ • ((y : E) - x)‖ ≤ R' :=
        (mem_closedBall_zero_iff.mp (hR hmem)).trans (le_max_left R 1)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr] at hle
      rw [mem_preimage, mem_closedBall, dist_eq_norm]; linarith
    have hint2 : Integrable (fun y : Ω ↦ ψ (r⁻¹ • ((y : E) - x))) lam :=
      (integrableOn_iff_integrable_of_support_subset
        (fun y hy ↦ of_not_not fun hyS ↦ hy (hψ_off y hyS))).mp
        (Measure.integrableOn_of_bounded hSfin
          (ψ.continuous.comp (continuous_const.smul
            (continuous_subtype_val.sub continuous_const))).aestronglyMeasurable (M := M')
          (Eventually.of_forall fun _ ↦ (hM _).trans (le_max_left _ _)))
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < r / r ^ n),
      ← integral_sub hint1 hint2]
    have hpt (y : Ω) : ⟪φ (r⁻¹ • ((y : E) - x)), outerNormal volume Ω s y⟫ -
        ψ (r⁻¹ • ((y : E) - x)) =
        S.indicator (fun z : Ω ↦ ψ (r⁻¹ • ((z : E) - x)) *
          ⟪ν, outerNormal volume Ω s z - ν⟫) y := by
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy,
          show φ (r⁻¹ • ((y : E) - x)) = ψ (r⁻¹ • ((y : E) - x)) • ν from rfl,
          real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hν1, one_pow,
          mul_sub, mul_one, real_inner_comm]
      · rw [indicator_of_notMem hy,
          show φ (r⁻¹ • ((y : E) - x)) = ψ (r⁻¹ • ((y : E) - x)) • ν from rfl,
          hψ_off y hy, zero_smul, inner_zero_left, sub_self]
    simp_rw [hpt]
    rw [integral_indicator (isClosed_closedBall.preimage continuous_subtype_val).measurableSet]
    have hnorm_int : |∫ z in S, ψ (r⁻¹ • ((z : E) - x)) * ⟪ν, outerNormal volume Ω s z - ν⟫ ∂lam| ≤
        M' * ∫ z in S, ‖outerNormal volume Ω s z - ν‖ ∂lam := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      refine norm_integral_le_of_norm_le
        (((integrableOn_outerNormal hSfin).sub (integrableOn_const hSfin)).norm.const_mul M')
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul]
      calc |ψ (r⁻¹ • ((z : E) - x))| * |⟪ν, outerNormal volume Ω s z - ν⟫|
          ≤ M' * (‖ν‖ * ‖outerNormal volume Ω s z - ν‖) := by
            gcongr
            · exact (hM _).trans (le_max_left _ _)
            · exact abs_real_inner_le_norm _ _
        _ = M' * ‖outerNormal volume Ω s z - ν‖ := by rw [hν1, one_mul]
    have hlamS : lam.real S ≤ 2 * (n * (R' * r) ^ (n - 1) * ω) := by
      have h := ENNReal.toReal_mono (by finiteness) h2
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
    have hrn : r / r ^ n * (R' * r) ^ (n - 1) = R' ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm
      conv_lhs => rw [hn1, Nat.add_sub_cancel, pow_succ, mul_pow]
      field_simp
    calc (r / r ^ n) * |∫ z in S, ψ (r⁻¹ • ((z : E) - x)) * ⟪ν, outerNormal volume Ω s z - ν⟫ ∂lam|
        ≤ (r / r ^ n) * (M' * (2 * η * (2 * (n * (R' * r) ^ (n - 1) * ω)))) := by
          gcongr
          exact hnorm_int.trans (mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hlamS (by positivity))) (le_max_right _ _))
      _ = A * η := by
          calc (r / r ^ n) * (M' * (2 * η * (2 * (n * (R' * r) ^ (n - 1) * ω))))
              = 4 * M' * n * ω * η * (r / r ^ n * (R' * r) ^ (n - 1)) := by ring
            _ = A * η := by rw [hrn]; ring
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hsub := (tendsto_blowup_inner_outerNormal_variationMeasure hn hx ψ).sub hdiff_zero
  rw [sub_zero] at hsub; exact hsub.congr fun _ ↦ by ring

private lemma hyperplane_inter_ball_measure {ν : E} (hν1 : ‖ν‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    μHE[finrank ℝ E - 1] (ball (0 : E) ρ ∩ {w : E | ⟪w, ν⟫ = 0}) =
      ENNReal.ofReal (ρ ^ (finrank ℝ E - 1)) *
        volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1) := by
  have hp := perimeter_setOf_inner_lt hν1 0 ⟨ball 0 ρ, isOpen_ball⟩
  have hp2 := perimeter_ball_setOf_inner_lt hν1 (0 : E) hρ
  rw [inner_zero_left, ← ENNReal.ofReal_pow hρ.le] at hp2
  exact hp.symm.trans hp2

private lemma setIntegral_ball_indicator_one_hyperplane {ν : E} (hν1 : ‖ν‖ = 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    IntegrableOn ((ball (0 : E) ρ).indicator (fun _ ↦ (1 : ℝ))) {w : E | ⟪w, ν⟫ = 0}
      μHE[finrank ℝ E - 1] ∧
    ∫ w in {w : E | ⟪w, ν⟫ = 0}, (ball (0 : E) ρ).indicator (fun _ ↦ (1 : ℝ)) w
      ∂μHE[finrank ℝ E - 1] =
      ρ ^ (finrank ℝ E - 1) *
        (volume (ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) 1)).toReal := by
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, integrable_indicator_iff measurableSet_ball]; refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_ball, hyperplane_inter_ball_measure hν1 hρ]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne
  · rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, inter_comm {w : E | ⟪w, ν⟫ = 0}, hyperplane_inter_ball_measure hν1 hρ,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le _)]

private lemma tendsto_variationMeasure_closedBall_div_volume_of_finrank_ge_two
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E} {x : E}
    (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦ variationMeasure volume Ω (s.indicator 1) (((↑) : Ω → E) ⁻¹' closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0) (𝓝 1) := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure volume Ω (s.indicator 1)
  set ν := outerNormal volume Ω s x; set k := finrank ℝ E - 1
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  let ωk : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hωk_pos : 0 < ωk.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  set P := {w : E | ⟪w, ν⟫ = 0}
  have hPm : MeasurableSet P := measurableSet_eq_fun (by fun_prop) measurable_const
  let f (r : ℝ) : ℝ :=
    ((r / r ^ finrank ℝ E) / ωk.toReal) * lam.real (((↑) : Ω → E) ⁻¹' closedBall x r)
  have hf_lim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
      ((continuous_pow k).continuousAt (x := (1 : ℝ))) (ε / 2) (half_pos hε)
    let δ : ℝ := max (1 / 2) (1 - η / 2)
    have hδ_pos : 0 < δ := lt_max_of_lt_left (by norm_num)
    have hδ_lt1 : δ < 1 := max_lt (by norm_num) (by linarith)
    have hδ_pow : 1 - ε / 2 < δ ^ k := by
      have h := hη (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hδ_lt1)]
        linarith [le_max_right (1 / 2) (1 - η / 2)])
      rw [one_pow, Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
    let ρ : ℝ := 1 + η / 2
    have hρ_gt1 : 1 < ρ := by dsimp [ρ]; linarith
    have hρ_pow : ρ ^ k < 1 + ε / 2 := by
      have hd : dist ρ 1 < η := by
        rw [Real.dist_eq, abs_of_pos (by dsimp [ρ]; linarith)]; dsimp [ρ]; linarith
      have h := hη hd; rw [one_pow, Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
    obtain ⟨ψ_low, hψl_01, hψl_1, hψl_supp⟩ := exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
      (Ω := (⊤ : Opens E)) (isCompact_closedBall (0 : E) δ) isOpen_ball
      (closedBall_subset_ball hδ_lt1) (subset_univ _)
    obtain ⟨ψ_up, hψu_01, hψu_1, hψu_supp⟩ := exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
      (Ω := (⊤ : Opens E)) (isCompact_closedBall (0 : E) 1) isOpen_ball
      (closedBall_subset_ball hρ_gt1) (subset_univ _)
    have hint_P (ψ : 𝓓((⊤ : Opens E), ℝ)) : IntegrableOn ψ P μHE[k] :=
      integrableOn_setOf_inner_eq hν1 0 ψ.continuous ψ.hasCompactSupport
    have hlow_P : δ ^ k * ωk.toReal ≤ ∫ w in P, ψ_low w ∂μHE[k] := by
      obtain ⟨hind, heq_m⟩ := setIntegral_ball_indicator_one_hyperplane hν1 hδ_pos
      rw [← heq_m]; refine setIntegral_mono_on hind (hint_P ψ_low) hPm fun w _ ↦ ?_
      by_cases hwB : w ∈ ball (0 : E) δ
      · rw [indicator_of_mem hwB, hψl_1.self_of_nhdsSet _ (ball_subset_closedBall hwB)]
      · rw [indicator_of_notMem hwB]; exact (hψl_01 w).1
    have hup_P : (∫ w in P, ψ_up w ∂μHE[k]) ≤ ρ ^ k * ωk.toReal := by
      obtain ⟨hind, heq_m⟩ := setIntegral_ball_indicator_one_hyperplane hν1
        (zero_lt_one.trans hρ_gt1)
      rw [← heq_m]; refine setIntegral_mono_on (hint_P ψ_up) hind hPm fun w _ ↦ ?_
      by_cases hwB : w ∈ ball (0 : E) ρ
      · rw [indicator_of_mem hwB]; exact (hψu_01 w).2
      · rw [indicator_of_notMem hwB, image_eq_zero_of_notMem_tsupport (fun h ↦ hwB (hψu_supp h))]
    have ht_low := (tendsto_blowup_integral_variationMeasure hn hx ψ_low).div_const ωk.toReal
    have ht_up := (tendsto_blowup_integral_variationMeasure hn hx ψ_up).div_const ωk.toReal
    have hlt_low : 1 - ε < (∫ w in P, ψ_low w ∂μHE[k]) / ωk.toReal := by
      linarith [(le_div_iff₀ hωk_pos).mpr hlow_P]
    have hlt_up : (∫ w in P, ψ_up w ∂μHE[k]) / ωk.toReal < 1 + ε := by
      linarith [(div_le_iff₀ hωk_pos).mpr hup_P]
    filter_upwards [ht_low.eventually (Ioi_mem_nhds hlt_low),
      ht_up.eventually (Iio_mem_nhds hlt_up),
      Ioo_mem_nhdsGT (div_pos hr₀ (zero_lt_one.trans hρ_gt1))] with r hrl hru hr_mem
    have hr_pos : 0 < r := hr_mem.1
    have hrρ_lt : r * ρ < r₀ := (lt_div_iff₀ (zero_lt_one.trans hρ_gt1)).mp hr_mem.2
    set Sr := ((↑) : Ω → E) ⁻¹' closedBall x r; set Sρ := ((↑) : Ω → E) ⁻¹' closedBall x (r * ρ)
    have hSr_m : MeasurableSet Sr :=
      (isClosed_closedBall.preimage continuous_subtype_val).measurableSet
    have hSρ_comp : IsCompact Sρ :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x (r * ρ))
        (by rw [Subtype.range_coe]; exact (closedBall_subset_closedBall hrρ_lt.le).trans hr₀Ω)
    have hSρ_fin : lam Sρ ≠ ∞ := hSρ_comp.measure_lt_top.ne
    have hSr_fin : lam Sr ≠ ∞ := ne_top_of_le_ne_top hSρ_fin
      (measure_mono (preimage_mono (closedBall_subset_closedBall (by nlinarith))))
    have hint_Sr : Integrable (Sr.indicator (1 : Ω → ℝ)) lam :=
      (integrable_indicator_iff hSr_m).mpr (integrableOn_const hSr_fin)
    have hint_ψ (ψ : 𝓓((⊤ : Opens E), ℝ)) (hsupp : tsupport ψ ⊆ ball 0 ρ) :
        Integrable (fun y : Ω ↦ ψ (r⁻¹ • ((y : E) - x))) lam := by
      refine (integrableOn_iff_integrable_of_support_subset (s := Sρ) ?_).mp ?_
      · intro y hy; by_contra hyS; refine hy (image_eq_zero_of_notMem_tsupport fun hmem ↦ hyS ?_)
        have hlt := mem_ball_zero_iff.mp (hsupp hmem)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_lt_iff₀ hr_pos] at hlt
        rw [mem_preimage, mem_closedBall, dist_eq_norm]; linarith
      · obtain ⟨C, hC⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
        exact Measure.integrableOn_of_bounded hSρ_fin
          (ψ.continuous.comp (continuous_const.smul
            (continuous_subtype_val.sub continuous_const))).aestronglyMeasurable
          (M := C) (Eventually.of_forall fun _ ↦ hC _)
    have hle1 : (∫ y : Ω, ψ_low (r⁻¹ • ((y : E) - x)) ∂lam) ≤ lam.real Sr := by
      rw [← integral_indicator_one hSr_m]
      refine integral_mono (hint_ψ ψ_low (hψl_supp.trans (ball_subset_ball hρ_gt1.le)))
        hint_Sr fun y ↦ ?_
      by_cases hy : y ∈ Sr
      · rw [indicator_of_mem hy, Pi.one_apply]; exact (hψl_01 _).2
      · rw [indicator_of_notMem hy]
        have hgt : 1 < ‖r⁻¹ • ((y : E) - x)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), lt_inv_mul_iff₀ hr_pos,
            mul_one]
          exact not_le.mp fun h ↦
            hy (by simpa [Sr, mem_preimage, mem_closedBall, dist_eq_norm] using h)
        rw [image_eq_zero_of_notMem_tsupport fun h ↦
          not_lt_of_ge (mem_ball_zero_iff.mp (hψl_supp h)).le hgt]
    have hle2 : lam.real Sr ≤ ∫ y : Ω, ψ_up (r⁻¹ • ((y : E) - x)) ∂lam := by
      rw [← integral_indicator_one hSr_m]
      refine integral_mono hint_Sr (hint_ψ ψ_up hψu_supp) fun y ↦ ?_
      by_cases hy : y ∈ Sr
      · rw [indicator_of_mem hy, Pi.one_apply, hψu_1.self_of_nhdsSet]
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_le_iff₀ hr_pos, mul_one]
        simpa [Sr, mem_preimage, mem_closedBall, dist_eq_norm] using hy
      · rw [indicator_of_notMem hy]; exact (hψu_01 _).1
    have hfac_nn : 0 ≤ (r / r ^ finrank ℝ E) / ωk.toReal := by positivity
    have hf_low : ((r / r ^ finrank ℝ E) * ∫ y : Ω, ψ_low (r⁻¹ • ((y : E) - x)) ∂lam) /
        ωk.toReal ≤ f r := by
      dsimp only [f]; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hle1 hfac_nn
    have hf_up : f r ≤
        ((r / r ^ finrank ℝ E) * ∫ y : Ω, ψ_up (r⁻¹ • ((y : E) - x)) ∂lam) / ωk.toReal := by
      dsimp only [f]; rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_left hle2 hfac_nn
    rw [Real.dist_eq, abs_lt]
    have hrl' : 1 - ε < ((r / r ^ finrank ℝ E) * ∫ y : Ω, ψ_low (r⁻¹ • ((y : E) - x)) ∂lam) /
        ωk.toReal := hrl
    have hru' : ((r / r ^ finrank ℝ E) * ∫ y : Ω, ψ_up (r⁻¹ • ((y : E) - x)) ∂lam) /
        ωk.toReal < 1 + ε := hru
    exact ⟨by linarith, by linarith⟩
  have henn := ENNReal.tendsto_ofReal hf_lim; rw [ENNReal.ofReal_one] at henn
  refine henn.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr_mem
  have hr_pos : 0 < r := hr_mem.1
  set Sr := ((↑) : Ω → E) ⁻¹' closedBall x r
  have hSr_comp : IsCompact Sr :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x r)
      (by rw [Subtype.range_coe]; exact (closedBall_subset_closedBall hr_mem.2.le).trans hr₀Ω)
  have hSr_fin : lam Sr ≠ ∞ := hSr_comp.measure_lt_top.ne
  have hn1 : finrank ℝ E = k + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ finrank ℝ E)).symm
  have hr_eq : r / r ^ finrank ℝ E = (r ^ k)⁻¹ := by rw [hn1, pow_succ]; field_simp
  have hf_eq : f r = lam.real Sr / (r ^ k * ωk.toReal) := by
    change ((r / r ^ finrank ℝ E) / ωk.toReal) * lam.real Sr = lam.real Sr / (r ^ k * ωk.toReal)
    rw [hr_eq]; field_simp [hωk_pos.ne', (pow_pos hr_pos k).ne']
  rw [hf_eq, ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hr_pos k) hωk_pos),
    ENNReal.ofReal_mul (pow_nonneg hr_pos.le k), ofReal_measureReal hSr_fin,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    Measure.addHaar_closedBall volume _ hr_pos.le, finrank_euclideanSpace_fin]

/-- **Pointwise unit perimeter density on the reduced boundary.** Whenever `1 ≤ Module.finrank ℝ E`,
at every point `x ∈ TauCeti.reducedBoundary volume Ω s`,
`|Dχ_s|(Ω ∩ closedBall x r) / (ω_{n - 1} r ^ (n - 1)) → 1` as `r → 0⁺`. -/
theorem tendsto_variationMeasure_closedBall_div_volume (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    Tendsto (fun r ↦ variationMeasure volume Ω (s.indicator 1)
        (((↑) : Ω → E) ⁻¹' closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0) (𝓝 1) := by
  rcases eq_or_lt_of_le h1 with h_eq1 | hn2
  · rw [show finrank ℝ E - 1 = 0 by omega]
    refine (tendsto_variationMeasure_closedBall_eq_one_of_finrank_eq_one h_eq1.symm hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
      Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
      show closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = {0} by
        ext y; simp [Subsingleton.elim y 0, hr.le],
      Measure.count_singleton, div_one]
  · exact tendsto_variationMeasure_closedBall_div_volume_of_finrank_ge_two hn2 hx

/-- **De Giorgi's Hausdorff measure representation.** In *every* finite dimension `n ≥ 0` (without
assuming `HasLocallyFinitePerimeterOn`), pushing `TauCeti.variationMeasure volume Ω (s.indicator 1)`
forward along `(↑) : Ω → E` equals `μHE[Module.finrank ℝ E - 1]` restricted to
`TauCeti.reducedBoundary volume Ω s`. -/
theorem map_variationMeasure_eq_restrict_reducedBoundary (Ω : Opens E) (s : Set E) :
    Measure.map ((↑) : Ω → E) (variationMeasure volume Ω (s.indicator 1)) =
      μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s) := by
  rcases lt_trichotomy (finrank ℝ E) 1 with h0 | h1 | hn2
  · have hz : finrank ℝ E = 0 := by omega
    rw [variationMeasure_eq_zero_of_finrank_eq_zero hz,
      reducedBoundary_eq_empty_of_finrank_eq_zero hz, Measure.map_zero, Measure.restrict_empty]
  · exact map_variationMeasure_eq_restrict_of_finrank_eq_one h1 Ω s
  · have := Ω.isOpen.locallyCompactSpace
    set lam := variationMeasure volume Ω (s.indicator 1); set μ := Measure.map ((↑) : Ω → E) lam
    set k := finrank ℝ E - 1; set R := reducedBoundary volume Ω s
    have hmeas : MeasurableSet R := measurableSet_reducedBoundary_measurability
    have hrect : CountablyRectifiable k R := countablyRectifiable_reducedBoundary
    have hdens := fun x (hx : x ∈ R) ↦ tendsto_variationMeasure_closedBall_div_volume (by omega) hx
    have hRU_fin {U : Set E} (hU : IsOpen U) (hμU : μ U < ∞) : μHE[k] (R ∩ U) < ∞ := by
      have hle : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * μHE[k] (R ∩ U) ≤ μ U := by
        refine Measure.mul_euclideanHausdorffMeasure_le_measure_of_isOpen μ k hU inter_subset_right
          fun x ⟨hxR, _⟩ ↦ ?_
        refine (((hdens x hxR).eventually (Ioi_mem_nhds (by norm_num : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) < 1)))
          |>.and self_mem_nhdsWithin).mono (fun r ⟨hr_gt, (hr : 0 < r)⟩ ↦ ?_) |>.frequently
        rw [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet]
        exact ((ENNReal.lt_div_iff_mul_lt (Or.inl (measure_closedBall_pos volume _ hr).ne')
          (Or.inl measure_closedBall_lt_top.ne)).mp hr_gt).le
      exact ENNReal.lt_top_of_mul_ne_top_right (hle.trans_lt hμU).ne (by norm_num)
    let KΩ := CompactExhaustion.choice Ω
    let V (n : ℕ) : Set E := ((↑) : Ω → E) '' interior (KΩ (n + 1))
    have hV_open (n : ℕ) : IsOpen (V n) := Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior
    have hV_mono : Monotone V := fun _ _ hij ↦
      image_mono (interior_mono (KΩ.subset (Nat.add_le_add_right hij 1)))
    have hV_union : (⋃ n : ℕ, V n) = Ω := by
      ext x; constructor
      · rintro ⟨_, ⟨n, rfl⟩, y, _, rfl⟩; exact y.2
      · intro hx; obtain ⟨n, hn⟩ := mem_iUnion.mp (KΩ.iUnion_eq ▸ mem_univ (⟨x, hx⟩ : Ω))
        exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, KΩ.subset_interior_succ n hn, rfl⟩
    have hlocal (n : ℕ) : μ.restrict (V n) = μHE[k].restrict (R ∩ V n) := by
      set U := V n; have hU : IsOpen U := hV_open n
      have hμU_fin : μ U < ∞ := by
        rw [Measure.map_apply measurable_subtype_coe hU.measurableSet,
          preimage_image_eq _ Subtype.val_injective]
        exact (measure_mono interior_subset).trans_lt (KΩ.isCompact (n + 1)).measure_lt_top
      set ρ₁ := μ.restrict U; set ρ₂ := μHE[k].restrict (R ∩ U)
      have : IsFiniteMeasure ρ₁ := ⟨by rw [Measure.restrict_apply_univ]; exact hμU_fin⟩
      have : IsFiniteMeasure ρ₂ := ⟨by rw [Measure.restrict_apply_univ]; exact hRU_fin hU hμU_fin⟩
      have hac : ρ₁ ≪ ρ₂ := Measure.AbsolutelyContinuous.mk fun N hN hN0 ↦ by
        rw [Measure.restrict_apply hN] at hN0 ⊢
        have hRc0 : μ Rᶜ = 0 := by
          rw [Measure.map_apply measurable_subtype_coe hmeas.compl]
          exact ae_iff.mp ae_mem_reducedBoundary
        have hsplit := measure_inter_add_sdiff (N ∩ U) hmeas (μ := μ)
        have hsdiff0 : μ ((N ∩ U) \ R) = 0 := measure_mono_null (fun _ hz ↦ hz.2) hRc0
        rw [hsdiff0, add_zero] at hsplit
        rw [← hsplit]
        refine map_variationMeasure_absolutelyContinuous_euclideanHausdorffMeasure ?_
        rwa [inter_assoc, inter_comm U R]
      have hdens_H :=
        (hrect.mono inter_subset_left).ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div
          (hmeas.inter hU.measurableSet).nullMeasurableSet
      have hrn : ∀ᵐ x ∂μHE[k], x ∈ R ∩ U →
          Tendsto (fun r ↦ ρ₁ (closedBall x r) / ρ₂ (closedBall x r)) (𝓝[>] 0)
            (𝓝 (ρ₁.rnDeriv ρ₂ x)) :=
        (ae_restrict_iff' (hmeas.inter hU.measurableSet)).mp (Besicovitch.ae_tendsto_rnDeriv ρ₁ ρ₂)
      have hae_one : ρ₁.rnDeriv ρ₂ =ᵐ[ρ₂] 1 := by
        refine (ae_restrict_iff' (hmeas.inter hU.measurableSet)).mpr ?_
        filter_upwards [hrn, hdens_H] with x hx_rn hx_H hxRU
        have hev_sub : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ U :=
          eventually_nhdsWithin_of_eventually_nhds
            (eventually_closedBall_subset (hU.mem_nhds hxRU.2))
        have hquot := ENNReal.Tendsto.div (hdens x hxRU.1) (Or.inl one_ne_zero)
          (hx_H hxRU) (Or.inl ENNReal.one_ne_top)
        rw [div_one] at hquot
        refine tendsto_nhds_unique (hx_rn hxRU) (hquot.congr' ?_)
        filter_upwards [hev_sub, self_mem_nhdsWithin] with r hrU (hr : 0 < r)
        have hvol_ne0 : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≠ 0 :=
          (measure_closedBall_pos volume _ hr).ne'
        have h1' : ρ₁ (closedBall x r) = lam (((↑) : Ω → E) ⁻¹' closedBall x r) := by
          rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_eq_left.mpr hrU,
            Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet]
        have h2' : ρ₂ (closedBall x r) = μHE[k] ((R ∩ U) ∩ closedBall x r) := by
          rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
        rw [h1', h2']
        set a := lam (((↑) : Ω → E) ⁻¹' closedBall x r); set b := μHE[k] ((R ∩ U) ∩ closedBall x r)
        set c := volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)
        calc (a / c) / (b / c) = (a * c⁻¹) * (c * b⁻¹) := by
              simp_rw [div_eq_mul_inv]
              rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hvol_ne0))
                (Or.inl (h2' ▸ measure_ne_top ρ₂ _)), inv_inv, mul_comm b⁻¹ c]
          _ = a * (c⁻¹ * c) * b⁻¹ := by ring
          _ = a / b := by
              rw [ENNReal.inv_mul_cancel hvol_ne0 measure_closedBall_lt_top.ne, mul_one,
                div_eq_mul_inv]
      calc ρ₁ = ρ₂.withDensity (ρ₁.rnDeriv ρ₂) := (Measure.withDensity_rnDeriv_eq ρ₁ ρ₂ hac).symm
        _ = ρ₂.withDensity 1 := withDensity_congr_ae hae_one
        _ = ρ₂ := withDensity_one
    ext A hA
    have hA_μ : μ A = μ (A ∩ Ω) := by
      rw [Measure.map_apply measurable_subtype_coe hA,
        Measure.map_apply measurable_subtype_coe (hA.inter Ω.isOpen.measurableSet)]
      congr 1; ext; simp
    have hA_H : (μHE[k].restrict R) A = (μHE[k].restrict R) (A ∩ Ω) := by
      rw [Measure.restrict_apply hA, Measure.restrict_apply (hA.inter Ω.isOpen.measurableSet),
        inter_assoc, inter_comm (Ω : Set E) R, inter_eq_left.mpr reducedBoundary_subset]
    rw [hA_μ, hA_H, show A ∩ (Ω : Set E) = ⋃ n : ℕ, A ∩ V n by rw [← inter_iUnion, hV_union]]
    have hmono_AV : Monotone (fun n : ℕ ↦ A ∩ V n) :=
      fun _ _ hij ↦ inter_subset_inter_right A (hV_mono hij)
    rw [hmono_AV.measure_iUnion, hmono_AV.measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    have hn_eq := congrArg (fun ν : Measure E ↦ ν A) (hlocal n)
    simp only [Measure.restrict_apply hA] at hn_eq
    rw [Measure.restrict_apply (hA.inter (hV_open n).measurableSet)]
    simpa only [← inter_assoc, inter_right_comm A R (V n)] using hn_eq

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-- **Exact Hausdorff perimeter formula.** If `s` has locally finite perimeter in `Ω` with respect
to Lebesgue measure, then `TauCeti.perimeter volume Ω s` equals the `(n - 1)`-dimensional Euclidean
Hausdorff measure of `TauCeti.reducedBoundary volume Ω s`. -/
theorem HasLocallyFinitePerimeterOn.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    perimeter volume Ω s = μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s) := by
  rw [perimeter_def,
    ← variationMeasure_univ hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top)]
  have hmap := congrArg (fun ν : Measure E ↦ ν Set.univ)
    (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
  simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] using hmap

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

/-- Every compact subset `K ⊆ Ω` meets `TauCeti.reducedBoundary volume Ω s` in a set of finite
`(n - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_reducedBoundary_inter_lt_top {Ω : Opens E} (s : Set E)
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    μHE[finrank ℝ E - 1] (reducedBoundary volume Ω s ∩ K) < ∞ := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure volume Ω (s.indicator 1)
  have hmap := congrArg (fun ν : Measure E ↦ ν K)
    (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
  rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet,
    Measure.restrict_apply hK.isClosed.measurableSet, inter_comm] at hmap
  rw [← hmap]
  exact (Topology.IsInducing.subtypeVal.isCompact_preimage' hK
    (by rwa [Subtype.range_coe])).measure_lt_top (μ := lam)

/-- The restriction of `μHE[Module.finrank ℝ E - 1]` to `TauCeti.reducedBoundary volume ⊤ s` is a
locally finite Borel measure on `E`. -/
theorem isLocallyFiniteMeasure_restrict_reducedBoundary (s : Set E) :
    IsLocallyFiniteMeasure (μHE[finrank ℝ E - 1].restrict (reducedBoundary volume ⊤ s)) := by
  refine ⟨fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos, ?_⟩⟩
  rw [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm]
  exact euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s (isCompact_closedBall x 1)
    (subset_univ _)

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

/-- **De Giorgi–Gauss–Green formula.** For every set `s ⊆ E` of locally finite perimeter in `Ω` and
every `C¹` vector field `φ : E → E` compactly supported in `Ω`,
`∫ x in s, tr (Dφ x) = ∫ y in ∂*(s; Ω), ⟪φ y, ν_s y⟫ dμHE[n - 1]`. -/
theorem HasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {φ : E → E}
    (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    ∫ x in s, LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E) =
      ∫ y in reducedBoundary volume Ω s,
        ⟪φ y, outerNormal volume Ω s y⟫ ∂μHE[finrank ℝ E - 1] := by
  set divφ : E → ℝ := fun x ↦ LinearMap.trace ℝ E (fderiv ℝ φ x : E →ₗ[ℝ] E)
  have hdiv_off (x : E) (hx : x ∉ (Ω : Set E)) : divφ x = 0 := by
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hx (hsupp h)
    simp [divφ, h0.fderiv_eq]
  have hlhs : ∫ x in s, divφ x = ∫ x, divφ x * s.indicator 1 x := by
    have h1 : ∫ x in s, divφ x = ∫ x in (Ω : Set E), divφ x ∂(volume.restrict s) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_off).symm
    rw [h1, Measure.restrict_restrict Ω.isOpen.measurableSet, inter_comm,
      ← integral_indicator₀ hs.nullMeasurableSet_inter]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set E)
    · by_cases hxs : x ∈ s <;> simp [hxΩ, hxs]
    · simp [hxΩ, hdiv_off x hxΩ]
  rw [hlhs, integral_trace_fderiv_mul_indicator_eq_integral_inner_outerNormal
    hs.locallyIntegrableOn (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top) hφ hc hsupp]
  have hcongr_R : ∫ y in reducedBoundary volume Ω s,
      ⟪φ y, outerNormal volume Ω s y⟫ ∂μHE[finrank ℝ E - 1] =
      ∫ y, ⟪φ y, outerNormalBorel volume Ω s y⟫
        ∂(μHE[finrank ℝ E - 1].restrict (reducedBoundary volume Ω s)) :=
    setIntegral_congr_fun measurableSet_reducedBoundary_measurability fun y hy ↦ by
      rw [outerNormalBorel_of_mem hy]
  rw [hcongr_R, ← map_variationMeasure_eq_restrict_reducedBoundary Ω s]
  have hf_meas : AEStronglyMeasurable (fun y : E ↦ ⟪φ y, outerNormalBorel volume Ω s y⟫)
      (Measure.map ((↑) : Ω → E) (variationMeasure volume Ω (s.indicator 1))) :=
    (continuous_inner.measurable.comp
      (hφ.continuous.measurable.prodMk measurable_outerNormalBorel)).aestronglyMeasurable
  rw [integral_map continuous_subtype_val.aemeasurable hf_meas]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_reducedBoundary] with y hy; rw [outerNormalBorel_of_mem hy]

end PaperLib.Geometry.MeasureTheory
