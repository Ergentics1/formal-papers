module

public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.MeasureTheory.Measure.NNReal
public import TauCeti.Probability.BrownianMotion.Integral.Integrable
public import TauCeti.Probability.BrownianMotion.Integral.Stopping

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.ExitExhaustion
import TauCeti.Probability.Process.HittingTime

/-!
# Pathwise Square-Energy Calculus, Cumulative Integrals, and Energy-Hitting Localization

This module provides the measure-theoretic and pathwise square-energy foundations for localized
Brownian Itô integration on raw filtrations without right-continuity or null-completion hypotheses:
1. Indicator-density vector measure restriction (`MeasureTheory.restrict_withDensityᵥ_indicator`)
   and `L²` convergence from vanishing second moments
   (`MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq`).
2. Closure and pathwise integrability properties of `TauCeti.LocallyBrownianIntegrable` under
   stopping-time cutoffs, negation, subtraction, squares, and products.
3. Strong predictability and pathwise continuity of cumulative half-line Bochner integrals
   (`ProbabilityTheory.isStronglyPredictable_integral_Ioc`,
   `ProbabilityTheory.continuous_integral_Ioc_of_forall_integrable`).
4. Accumulated-energy hitting-time localization: threshold stopping times with controlled
   quadratic energy (`TauCeti.LocallyBrownianIntegrable.exists_isStoppingTime_accumulatedEnergy_le`)
   and strictly positive monotone `(ℱ, P)`-localizing sequences reducing
   `LocallyBrownianIntegrable ℱ P` to `BrownianIntegrable ℱ P`
   (`TauCeti.LocallyBrownianIntegrable.exists_isLocalizingSequence_brownianIntegrable`).

## Main declarations

* `MeasureTheory.restrict_withDensityᵥ_indicator`,
  `MeasureTheory.tendsto_eLpNorm_two_zero_of_tendsto_integral_sq`.
* `TauCeti.LocallyBrownianIntegrable`: `ite_le_const`, `sub`, `neg`,
  `ae_integrableOn_sq`, `ae_integrableOn_mul`, `ae_integrableOn`,
  `exists_isStoppingTime_accumulatedEnergy_le`, `exists_isLocalizingSequence_brownianIntegrable`.
* `ProbabilityTheory`: `isStronglyPredictable_integral_Ioc`, `isStronglyPredictable_integral_sq`,
  `isStronglyPredictable_integral_mul`, `continuous_integral_Ioc_of_forall_integrable`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti
open scoped NNReal ENNReal Topology

namespace MeasureTheory

/-- Restricting a vector measure with indicator density `s.indicator f` to the measurable set `s`
leaves the vector measure unchanged. -/
theorem restrict_withDensityᵥ_indicator {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {s : Set X} (hs : MeasurableSet s)
    {f : X → E} (hf : Integrable (s.indicator f) μ) :
    (μ.withDensityᵥ (s.indicator f)).restrict s = μ.withDensityᵥ (s.indicator f) := by
  ext A hA
  rw [VectorMeasure.restrict_apply _ hs hA, withDensityᵥ_apply hf (hA.inter hs),
    withDensityᵥ_apply hf hA, ← integral_indicator (hA.inter hs), ← integral_indicator hA]
  congr 1 with x; by_cases h1 : x ∈ A <;> by_cases h2 : x ∈ s <;> simp [h1, h2]

/-- If a sequence of real `L²(μ)` functions has second moments tending to `0`, then its `L²`
seminorms `eLpNorm (f n) 2 μ` tend to `0`. -/
theorem tendsto_eLpNorm_two_zero_of_tendsto_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : ℕ → Ω → ℝ} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n ↦ ∫ ω, (f n ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have heq (n : ℕ) : eLpNorm (f n) 2 μ = (ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂μ)) ^ (2 : ℝ)⁻¹ := by
    have hsq := (hf n).eLpNorm_rpow_toReal_eq_enorm_integral (𝕜 := ℝ)
      two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs,
      RCLike.ofReal_real_eq_id, id_eq] at hsq
    rw [Real.eNorm_eq_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq
    rw [← hsq, ← ENNReal.rpow_mul, mul_inv_cancel₀ two_ne_zero, ENNReal.rpow_one]
  simp_rw [heq]; rw [← (by simp : (ENNReal.ofReal 0) ^ (2 : ℝ)⁻¹ = (0 : ℝ≥0∞))]
  exact (ENNReal.continuous_rpow_const.tendsto _).comp
    ((ENNReal.continuous_ofReal.tendsto 0).comp h)

end MeasureTheory

/-! ### Pathwise square-integrable predictable calculus and cumulative time integrals -/

namespace TauCeti.LocallyBrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}

/-- Cutting a `LocallyBrownianIntegrable` process off after `S : ℝ≥0` preserves it. -/
theorem ite_le_const (hH : LocallyBrownianIntegrable ℱ P H) (S : ℝ≥0) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ if t ≤ S then H t ω else 0) := by
  simpa only [WithTop.coe_le_coe] using hH.ite_le (isStoppingTime_const ℱ S)

/-- Subtraction preserves `LocallyBrownianIntegrable`. -/
theorem sub (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K) :
    LocallyBrownianIntegrable ℱ P (H - K) := by
  rw [show H - K = fun t ω ↦ H t ω + -1 * K t ω by ext t ω; simp [sub_eq_add_neg]]
  exact hH.add (hK.const_mul (-1))

/-- Negation preserves `LocallyBrownianIntegrable`. -/
theorem neg (hH : LocallyBrownianIntegrable ℱ P H) : LocallyBrownianIntegrable ℱ P (-H) := by
  rw [show (-H : ℝ≥0 → Ω → ℝ) = fun t ω ↦ (-1 : ℝ) * H t ω by ext t ω; simp]
  exact hH.const_mul (-1)

/-- Almost every sample path of `H ∈ LocallyBrownianIntegrable ℱ P` has integrable square on
`Ioc 0 T` with respect to `TauCeti.nnvolume` simultaneously for all `T : ℝ≥0`. -/
theorem ae_integrableOn_sq (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ (H s ω) ^ 2) (Ioc 0 T) nnvolume :=
  hH.ae_memLp.mono fun _ hω T ↦ by
    have hm := (hω T).integrable_sq; rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm

/-- For `H, K ∈ LocallyBrownianIntegrable ℱ P`, almost every sample path has integrable product
`s ↦ H s ω * K s ω` on `Ioc 0 T` with respect to `TauCeti.nnvolume` for all `T : ℝ≥0`. -/
theorem ae_integrableOn_mul (hH : LocallyBrownianIntegrable ℱ P H)
    (hK : LocallyBrownianIntegrable ℱ P K) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω * K s ω) (Ioc 0 T) nnvolume := by
  filter_upwards [hH.ae_memLp, hK.ae_memLp] with _ hω kω T
  have hm := (hω T).integrable_mul (kω T)
  rwa [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm

/-- Almost every sample path of `H ∈ LocallyBrownianIntegrable ℱ P` is Lebesgue integrable on
`Ioc 0 T` with respect to `TauCeti.nnvolume` simultaneously for all `T : ℝ≥0`. -/
theorem ae_integrableOn (hH : LocallyBrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ H s ω) (Ioc 0 T) nnvolume :=
  hH.ae_memLp.mono fun _ hω T ↦ by
    have hm := hω T; rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] at hm
    have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
      ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
    exact hm.integrable one_le_two

end TauCeti.LocallyBrownianIntegrable

namespace ProbabilityTheory

/-- Cumulative half-line Lebesgue Bochner integral of a strongly predictable real process is
strongly predictable on `ℱ` (including where non-integrable sections evaluate to `0`). -/
theorem isStronglyPredictable_integral_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) := by
  classical
  let Lpos : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ∫⁻ s in Iic t, ENNReal.ofReal (H s ω) ∂nnvolume
  let Lneg : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ∫⁻ s in Iic t, ENNReal.ofReal (-H s ω) ∂nnvolume
  have hLpos : IsStronglyPredictable ℱ Lpos := IsProgressive.isStronglyPredictable_setLIntegral_Iic
    (fun t ↦ by let : MeasurableSpace Ω := ℱ t
                exact (hH.isStronglyProgressive t).measurable.ennreal_ofReal) nnvolume
  have hLneg : IsStronglyPredictable ℱ Lneg := IsProgressive.isStronglyPredictable_setLIntegral_Iic
    (fun t ↦ by let : MeasurableSpace Ω := ℱ t
                exact (hH.isStronglyProgressive t).neg.measurable.ennreal_ofReal) nnvolume
  rw [show (fun t ω ↦ ∫ s in Ioc 0 t, H s ω ∂nnvolume) = fun t ω ↦
      if Lpos t ω < ∞ ∧ Lneg t ω < ∞ then (Lpos t ω).toReal - (Lneg t ω).toReal else 0 by
    ext t ω
    have hIic : nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
      rw [← Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
    have hp : Lpos t ω = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (H s ω) ∂nnvolume := by
      simp only [Lpos, hIic]
    have hn : Lneg t ω = ∫⁻ s in Ioc 0 t, ENNReal.ofReal (-H s ω) ∂nnvolume := by
      simp only [Lneg, hIic]
    have hmeas : Measurable (fun s ↦ H s ω) :=
      (hH.mono ℱ.predictable_le_prod).measurable.comp (measurable_id.prodMk measurable_const)
    have henorm : ∫⁻ s in Ioc 0 t, ‖H s ω‖ₑ ∂nnvolume = Lpos t ω + Lneg t ω := by
      rw [hp, hn, ← lintegral_add_left hmeas.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]; rcases le_total 0 (H s ω) with h0 | h0
      · rw [abs_of_nonneg h0, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h0), add_zero]
      · rw [abs_of_nonpos h0, ENNReal.ofReal_of_nonpos h0, zero_add]
    by_cases hfin : Lpos t ω < ∞ ∧ Lneg t ω < ∞
    · rw [ite_eq_left hfin, integral_eq_lintegral_pos_part_sub_lintegral_neg_part
        ⟨hmeas.aestronglyMeasurable, hasFiniteIntegral_iff_eNorm.mpr
          (henorm ▸ ENNReal.add_lt_top.mpr hfin)⟩, hp, hn]
    · rw [ite_eq_right hfin, integral_undef]
      exact fun hi ↦ hfin (ENNReal.add_lt_top.mp (henorm ▸ hasFiniteIntegral_iff_eNorm.mp hi.2))]
  exact (((ENNReal.measurable_toReal.comp hLpos.measurable).sub
    (ENNReal.measurable_toReal.comp hLneg.measurable)).stronglyMeasurable).ite
      ((measurableSet_lt hLpos.measurable measurable_const).inter
        (measurableSet_lt hLneg.measurable measurable_const)) stronglyMeasurable_zero

/-- Cumulative quadratic-energy Bochner integral of a strongly predictable process is strongly
predictable on `ℱ`. -/
theorem isStronglyPredictable_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : IsStronglyPredictable ℱ H) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Ioc 0 t, (H s ω) ^ 2 ∂nnvolume) :=
  isStronglyPredictable_integral_Ioc (hH.pow 2)

/-- Cumulative cross-energy Bochner integral of strongly predictable processes is strongly
predictable on `ℱ`. -/
theorem isStronglyPredictable_integral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (hK : IsStronglyPredictable ℱ K) :
    IsStronglyPredictable ℱ (fun t ω ↦ ∫ s in Ioc 0 t, H s ω * K s ω ∂nnvolume) :=
  isStronglyPredictable_integral_Ioc (hH.mul hK)

/-- If `f : ℝ≥0 → ℝ` is Lebesgue integrable on `Ioc 0 T` with respect to `TauCeti.nnvolume` for
every `T : ℝ≥0`, then `t ↦ ∫ s in Ioc 0 t, f s ∂nnvolume` is continuous on `ℝ≥0`. -/
theorem continuous_integral_Ioc_of_forall_integrable {f : ℝ≥0 → ℝ}
    (hf : ∀ T : ℝ≥0, IntegrableOn f (Ioc 0 T) nnvolume) :
    Continuous (fun t : ℝ≥0 ↦ ∫ s in Ioc 0 t, f s ∂nnvolume) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  let T : ℝ≥0 := t + 1
  have hc : Continuous (fun s : ℝ≥0 ↦ ((max s t - min s t : ℝ≥0) : ℝ≥0∞)) :=
    ENNReal.continuous_coe.comp ((continuous_id.max continuous_const).sub
      (continuous_id.min continuous_const))
  have hm0 : Tendsto ((nnvolume.restrict (Ioc 0 T)) ∘ fun s ↦ Ioc (min s t) (max s t))
      (𝓝 t) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hc.tendsto t)
      (fun _ ↦ zero_le) fun s ↦ (Measure.restrict_le_self _).trans_eq (nnvolume_Ioc _ _)
  have hlim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_setLIntegral_zero (hf T).2.ne hm0)
  simp only [ENNReal.toReal_zero, Function.comp_def] at hlim
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [Iio_mem_nhds (lt_add_one t)] with s (hsT : s < T)
  have htT : t ≤ T := le_self_add
  have hstep {a b : ℝ≥0} (hab : a ≤ b) (hbT : b ≤ T) :
      (∫ r in Ioc 0 b, f r ∂nnvolume) - ∫ r in Ioc 0 a, f r ∂nnvolume =
        ∫ r in Ioc a b, f r ∂nnvolume := by
    rw [← Ioc_union_Ioc_eq_Ioc zero_le hab, setIntegral_union
      (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc 0 a) (h2 : _ ∈ Ioc a b) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioc ((hf T).mono_set (Ioc_subset_Ioc_right (hab.trans hbT)))
      ((hf T).mono_set (Ioc_subset_Ioc zero_le hbT)), add_sub_cancel_left]
  have hsub_T : Ioc (min s t) (max s t) ⊆ Ioc 0 T := fun r hr ↦
    ⟨zero_le.trans_lt hr.1, hr.2.trans (max_le hsT.le htT)⟩
  refine (?_ : ‖(∫ r in Ioc 0 s, f r ∂nnvolume) - ∫ r in Ioc 0 t, f r ∂nnvolume‖ ≤
      ∫ r in Ioc (min s t) (max s t), ‖f r‖ ∂nnvolume).trans_eq ?_
  · rcases le_total s t with hst | hts <;>
      [rw [min_eq_left hst, max_eq_right hst, norm_sub_rev, hstep hst htT];
       rw [min_eq_right hts, max_eq_left hts, hstep hts hsT.le]] <;>
      exact norm_integral_le_integral_norm f
  · rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_self_of_subset_left hsub_T,
      integral_norm_eq_lintegral_eNorm ((hf T).mono_set hsub_T).aestronglyMeasurable]

end ProbabilityTheory

/-! ### Accumulated-energy hitting-time localization -/

section EnergyLocalizationHelpers

private lemma accumulatedEnergy_eq_setLIntegral_Ioc {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :
    nnvolume.accumulatedEnergy H t ω = ∫⁻ s in Ioc 0 t, ‖H s ω‖ₑ ^ 2 ∂nnvolume := by
  simp only [Measure.accumulatedEnergy_def]
  rw [← Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma accumulatedEnergy_cutoff_le {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :
    nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω ≤
      nnvolume.accumulatedEnergy H t ω := by
  simp only [Measure.accumulatedEnergy_def]; refine lintegral_mono fun s ↦ ?_
  by_cases hs : nnvolume.accumulatedEnergy H s ω < ∞
  · rw [Measure.finiteEnergyCutoff_of_lt_top hs]
  · rw [Measure.finiteEnergyCutoff_of_eq_top (top_le_iff.mp (le_of_not_gt hs))]; simp

private lemma continuous_accumulatedEnergy_finiteEnergyCutoff {Ω E : Type*}
    [NormedAddCommGroup E] (H : ℝ≥0 → Ω → E) (ω : Ω) :
    Continuous (fun t ↦ nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω) := by
  let E₁ : ℝ≥0 → ℝ≥0∞ := fun t ↦ nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω
  refine continuous_iff_continuousAt.mpr fun t ↦ continuousAt_iff_continuous_left_right.mpr
    ⟨continuousWithinAt_Iio_iff_Iic.mp (nnvolume.isLeftContinuous_accumulatedEnergy _ ω t), ?_⟩
  by_cases htop : E₁ t = ∞
  · refine (tendsto_const_nhds (x := E₁ t)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t ≤ s)
    exact htop.trans (top_le_iff.mp (htop ▸ nnvolume.monotone_accumulatedEnergy _ ω hs)).symm
  · have hdisj {s : ℝ≥0} : Disjoint (Iic t) (Ioc t s) :=
      disjoint_left.mpr fun _ h1 h2 ↦ h1.not_gt h2.1
    by_cases hex : ∃ u > t, nnvolume.accumulatedEnergy H u ω < ∞
    · obtain ⟨u, htu, hu_fin⟩ := hex
      have hdom :
          ∫⁻ r, ‖nnvolume.finiteEnergyCutoff H r ω‖ₑ ^ 2 ∂(nnvolume.restrict (Iic u)) ≠ ∞ := by
        simpa only [Measure.accumulatedEnergy_def] using
          ne_of_lt ((accumulatedEnergy_cutoff_le H u ω).trans_lt hu_fin)
      have hcont : Continuous (fun s : ℝ≥0 ↦ ((s - t : ℝ≥0) : ℝ≥0∞)) :=
        ENNReal.continuous_coe.comp (continuous_id.sub continuous_const)
      have hmeas_zero :
          Tendsto ((nnvolume.restrict (Iic u)) ∘ fun s ↦ Ioc t s) (𝓝[≥] t) (𝓝 0) := by
        refine ((by simpa using (hcont.tendsto t).mono_left nhdsWithin_le_nhds :
            Tendsto (fun s : ℝ≥0 ↦ ((s - t : ℝ≥0) : ℝ≥0∞)) (𝓝[≥] t) (𝓝 0))).congr' ?_
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htu)] with s (hsu : s < u)
        dsimp only [Function.comp_apply]
        rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Iic, min_eq_left hsu.le,
          nnvolume_Ioc]
      refine ((by simpa using tendsto_const_nhds.add (tendsto_setLIntegral_zero hdom hmeas_zero) :
          Tendsto (fun s ↦ E₁ t + ∫⁻ r in Ioc t s,
            ‖nnvolume.finiteEnergyCutoff H r ω‖ₑ ^ 2 ∂(nnvolume.restrict (Iic u)))
            (𝓝[≥] t) (𝓝 (E₁ t)))).congr' ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds htu)]
        with s (hts : t ≤ s) (hsu : s < u)
      dsimp only [E₁]; simp only [Measure.accumulatedEnergy_def]
      rw [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Iic, min_eq_left hsu.le,
        ← lintegral_union measurableSet_Ioc hdisj, Iic_union_Ioc_eq_Iic hts]
    · push Not at hex; refine (tendsto_const_nhds (x := E₁ t)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hts : t ≤ s)
      dsimp only [E₁]; simp only [Measure.accumulatedEnergy_def]
      rw [← Iic_union_Ioc_eq_Iic hts, lintegral_union measurableSet_Ioc hdisj,
        setLIntegral_congr_fun measurableSet_Ioc (g := 0) fun r hr ↦ by
          simp [Measure.finiteEnergyCutoff_of_eq_top (top_le_iff.mp (hex r hr.1))]]; simp

private noncomputable def energyBirat {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ENNReal.orderIsoUnitIntervalBirational
    (nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω)

private lemma continuous_energyBirat {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (ω : Ω) : Continuous (fun t ↦ energyBirat H t ω) :=
  (continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous).comp
    (continuous_accumulatedEnergy_finiteEnergyCutoff H ω)

private noncomputable def energyHittingTime {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (c : ℝ≥0) : Ω → WithTop ℝ≥0 :=
  hittingAfter (energyBirat H) (Ici (ENNReal.orderIsoUnitIntervalBirational (c : ℝ≥0∞) : ℝ)) 0

private noncomputable def energyStopTime {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (n : ℕ) : Ω → WithTop ℝ≥0 := energyHittingTime H (n + 1)

private lemma isStoppingTime_energyHittingTime {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → E} (hH : IsStronglyPredictable ℱ H) (c : ℝ≥0) :
    IsStoppingTime ℱ (energyHittingTime H c) := by
  have hadp_E := ((hH.finiteEnergyCutoff nnvolume).isStronglyProgressive
    |>.isStronglyPredictable_accumulatedEnergy nnvolume).stronglyAdapted.adapted
  have hbirat := continuous_subtype_val.comp
    ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous
  exact Adapted.isStoppingTime_hittingAfter_of_isClosed
    (fun t ↦ hbirat.measurable.comp (hadp_E t)) (continuous_energyBirat H) isClosed_Ici 0

private lemma isStoppingTime_energyStopTime {Ω E : Type*} [NormedAddCommGroup E]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H : ℝ≥0 → Ω → E} (hH : IsStronglyPredictable ℱ H) (n : ℕ) :
    IsStoppingTime ℱ (energyStopTime H n) := isStoppingTime_energyHittingTime hH (n + 1)

private lemma lt_energyHittingTime_of_lt {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) {c : ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (ht : nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω < (c : ℝ≥0∞)) :
    (t : WithTop ℝ≥0) < energyHittingTime H c ω := by
  by_contra hle
  obtain ⟨u, hu, hmem⟩ :=
    (isClosed_Ici.hittingAfter_le_iff (continuous_energyBirat H ω)).mp (le_of_not_gt hle)
  change (ENNReal.orderIsoUnitIntervalBirational (c : ℝ≥0∞) : ℝ) ≤ energyBirat H u ω at hmem
  rw [energyBirat, Subtype.coe_le_coe, OrderIso.le_iff_le] at hmem
  exact (hmem.trans (nnvolume.monotone_accumulatedEnergy _ ω hu.2)).not_gt ht

private lemma energyStopTime_pos {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (n : ℕ) (ω : Ω) : (0 : WithTop ℝ≥0) < energyStopTime H n ω :=
  lt_energyHittingTime_of_lt H (by simp)

private lemma mono_energyStopTime {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) : Monotone (energyStopTime H) := fun _ _ hmn ω ↦
  hittingAfter_anti _ 0 (Ici_subset_Ici.mpr <| by
    rw [Subtype.coe_le_coe, OrderIso.le_iff_le]; exact_mod_cast Nat.succ_le_succ hmn) ω

private lemma accumulatedEnergy_le_of_energyHittingTime {Ω E : Type*} [NormedAddCommGroup E]
    (H : ℝ≥0 → Ω → E) (c : ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ s in Ioc 0 T, ‖if (s : WithTop ℝ≥0) ≤ energyHittingTime H c ω then
      nnvolume.finiteEnergyCutoff H s ω else 0‖ₑ ^ 2 ∂nnvolume) ≤ (c : ℝ≥0∞) := by
  classical
  rw [show (∫⁻ s in Ioc 0 T, ‖if (s : WithTop ℝ≥0) ≤ energyHittingTime H c ω then
        nnvolume.finiteEnergyCutoff H s ω else 0‖ₑ ^ 2 ∂nnvolume) =
      stoppedProcess (fun u ω' ↦ ∫⁻ s in Ioc 0 u,
        ‖nnvolume.finiteEnergyCutoff H s ω'‖ₑ ^ 2 ∂nnvolume) (energyHittingTime H c) T ω by
    rw [← setLIntegral_ite_le_eq_stoppedProcess]
    exact setLIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by split_ifs <;> simp]
  have hIoc_le (u : ℝ≥0) :=
    (accumulatedEnergy_eq_setLIntegral_Ioc (nnvolume.finiteEnergyCutoff H) u ω).symm.le
  have hle_at_hit {u : ℝ≥0} (hu : (u : WithTop ℝ≥0) ≤ energyHittingTime H c ω) :
      nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) u ω ≤ (c : ℝ≥0∞) := by
    by_contra hgt; have hlt_val : (ENNReal.orderIsoUnitIntervalBirational (c : ℝ≥0∞) : ℝ) <
        energyBirat H u ω := by
      rw [energyBirat, Subtype.coe_lt_coe, OrderIso.lt_iff_lt]; exact lt_of_not_ge hgt
    have hu_pos : 0 < u := by
      by_contra hu0; obtain rfl := le_antisymm (le_of_not_gt hu0) zero_le
      rw [nnvolume.accumulatedEnergy_zero] at hgt; exact hgt zero_le
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      (((continuous_energyBirat H ω).tendsto u).eventually (Ioi_mem_nhds hlt_val))
    let m : ℝ := min (δ / 2) ((u : ℝ) / 2)
    have hm_pos : 0 < m := lt_min (half_pos hδ_pos) (half_pos (NNReal.coe_pos.mpr hu_pos))
    let v : ℝ≥0 := ((u : ℝ) - m).toNNReal; have hv_coe : (v : ℝ) = (u : ℝ) - m :=
      Real.coe_toNNReal _ (by linarith [min_le_right (δ / 2) ((u : ℝ) / 2), u.coe_nonneg])
    have hv_dist : dist v u < δ := by
      rw [NNReal.dist_eq, hv_coe, show (u : ℝ) - m - u = -m by ring, abs_neg, abs_of_pos hm_pos]
      linarith [min_le_left (δ / 2) ((u : ℝ) / 2)]
    exact (WithTop.coe_lt_coe.mpr (by rw [← NNReal.coe_lt_coe, hv_coe]; linarith : v < u)).not_ge
      (hu.trans (hittingAfter_le_of_mem zero_le (hball hv_dist).le))
  by_cases hT : (T : WithTop ℝ≥0) ≤ energyHittingTime H c ω
  · rw [stoppedProcess_eq_of_le hT]; exact (hIoc_le T).trans (hle_at_hit hT)
  · have hlt := lt_of_not_ge hT; rw [stoppedProcess_eq_of_ge hlt.le]
    obtain ⟨u, hu_eq, _, _⟩ :=
      isClosed_Ici.exists_hittingAfter_eq (continuous_energyBirat H ω) hlt.ne_top
    have hu_eq' : energyHittingTime H c ω = u := hu_eq
    rw [show (energyHittingTime H c ω).untopA = u by rw [hu_eq']; rfl]
    exact (hIoc_le u).trans (hle_at_hit hu_eq'.symm.le)

private lemma ae_tendsto_energyStopTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ} (hH : LocallyBrownianIntegrable ℱ P H) :
    (∀ᵐ ω ∂P, ∀ T : ℝ≥0, nnvolume.accumulatedEnergy H T ω < ∞) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ energyStopTime H n ω) atTop (𝓝 ⊤) := by
  have hae_fin : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, nnvolume.accumulatedEnergy H T ω < ∞ :=
    hH.ae_integrableOn_sq.mono fun _ hω T ↦ by
      rw [accumulatedEnergy_eq_setLIntegral_Ioc]
      simpa only [← eNorm_pow] using hasFiniteIntegral_iff_eNorm.mp (hω T).2
  refine ⟨hae_fin, hae_fin.mono fun ω hfin ↦ ?_⟩
  let U (n : ℕ) : Set ℝ := Iio (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ)
  simp_rw [show ∀ n, energyStopTime H n ω = hittingAfter (energyBirat H) (U n)ᶜ 0 ω from
    fun _ ↦ by rw [energyStopTime, energyHittingTime, compl_Iio]; push_cast; rfl]
  refine (continuous_energyBirat H ω).tendsto_hittingAfter_compl (fun _ ↦ isOpen_Iio)
    (fun _ _ hmn ↦ Iio_subset_Iio (by
      rw [Subtype.coe_le_coe, OrderIso.le_iff_le]; exact_mod_cast Nat.succ_le_succ hmn)) fun t ↦ ?_
  have ht_fin := (accumulatedEnergy_cutoff_le H t ω).trans_lt (hfin t)
  obtain ⟨n, hn⟩ :=
    exists_nat_gt (nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω).toNNReal
  refine ⟨n, ?_⟩
  change energyBirat H t ω < (ENNReal.orderIsoUnitIntervalBirational ((n + 1 : ℕ) : ℝ≥0∞) : ℝ)
  rw [energyBirat, Subtype.coe_lt_coe, OrderIso.lt_iff_lt, ← ENNReal.coe_toNNReal ht_fin.ne]
  exact (ENNReal.coe_lt_coe.mpr hn).trans (by exact_mod_cast Nat.lt_succ_self n)

private noncomputable def energyCutoffStage {Ω : Type*} (H : ℝ≥0 → Ω → ℝ) (n : ℕ)
    (t : ℝ≥0) (ω : Ω) : ℝ := by
  classical
  exact if (t : WithTop ℝ≥0) ≤ energyStopTime H n ω then nnvolume.finiteEnergyCutoff H t ω else 0

private lemma brownianIntegrable_energyCutoff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → ℝ}
    (hH : IsStronglyPredictable ℱ H) (n : ℕ) : BrownianIntegrable ℱ P (energyCutoffStage H n) := by
  classical
  have hpred : IsStronglyPredictable ℱ (energyCutoffStage H n) :=
    (hH.finiteEnergyCutoff nnvolume).ite_le (isStoppingTime_energyStopTime hH n)
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have haesm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  change (∫⁻ z, ‖(Function.uncurry (energyCutoffStage H n) ^ 2) z‖ₑ
    ∂(nnvolume.restrict (Ioc 0 T)).prod P) < ∞
  rw [lintegral_prod_symm _ ((haesm.pow 2).eNorm)]
  refine (lintegral_mono (g := fun _ ↦ (n + 1 : ℝ≥0∞)) fun ω ↦ ?_).trans_lt
    (by rw [lintegral_const]; exact ENNReal.mul_lt_top (by finiteness) (measure_lt_top P univ))
  have h := accumulatedEnergy_le_of_energyHittingTime H (n + 1) T ω
  change (∫⁻ s in Ioc 0 T, ‖energyCutoffStage H n s ω ^ 2‖ₑ ∂nnvolume) ≤ (n + 1 : ℝ≥0∞)
  simp only [energyCutoffStage, eNorm_pow, energyStopTime] at h ⊢; exact h.trans_eq (by simp)

end EnergyLocalizationHelpers

namespace TauCeti.LocallyBrownianIntegrable

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}

/-- For any `H ∈ LocallyBrownianIntegrable ℱ P` and positive threshold `c > 0`, there exists an
`ℱ`-stopping time `σ` such that outside one `P`-null set, the stopped square-energy on `Ioc 0 T`
is at most `c` for all `T : ℝ≥0`, and `(t : WithTop ℝ≥0) < σ ω` whenever `H · ω = 0`
`nnvolume`-almost everywhere on `Ioc 0 t`. -/
theorem exists_isStoppingTime_accumulatedEnergy_le
    (hH : LocallyBrownianIntegrable ℱ P H) {c : ℝ≥0} (hc : 0 < c) :
    ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ σ ∧
      ∀ᵐ ω ∂P,
        (∀ T : ℝ≥0, (∫⁻ s in Ioc 0 T,
          ‖if (s : WithTop ℝ≥0) ≤ σ ω then H s ω else 0‖ₑ ^ 2 ∂nnvolume) ≤ (c : ℝ≥0∞)) ∧
        (∀ t : ℝ≥0, (∀ᵐ s ∂(nnvolume.restrict (Ioc 0 t)), H s ω = 0) →
          (t : WithTop ℝ≥0) < σ ω) := by
  classical
  obtain ⟨hae_fin, -⟩ := ae_tendsto_energyStopTime hH
  refine ⟨energyHittingTime H c, isStoppingTime_energyHittingTime hH.isStronglyPredictable c,
    hae_fin.mono fun ω hfin ↦ ⟨fun T ↦ ?_, fun t hzero_ae ↦ ?_⟩⟩
  · refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_).trans_le
      (accumulatedEnergy_le_of_energyHittingTime H c T ω)
    have hcut : nnvolume.finiteEnergyCutoff H s ω = H s ω :=
      nnvolume.finiteEnergyCutoff_eqOn (hfin T) hs.2
    rw [hcut]
  · have hE0 : nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff H) t ω = 0 := by
      rw [accumulatedEnergy_eq_setLIntegral_Ioc, lintegral_congr_ae (g := 0) ?_]; · simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hzero_ae] with s hs h0
      have hcut : nnvolume.finiteEnergyCutoff H s ω = H s ω :=
        nnvolume.finiteEnergyCutoff_eqOn (hfin t) hs.2
      dsimp only [Pi.zero_apply]; rw [hcut, h0]; simp
    exact lt_energyHittingTime_of_lt H (hE0 ▸ ENNReal.coe_pos.mpr hc)

/-- **Energy-hitting localization of `LocallyBrownianIntegrable`**: on any finite measure space,
every `H ∈ LocallyBrownianIntegrable ℱ P` admits a monotone, strictly positive
`(ℱ, P)`-localizing sequence `τ` such that each truncated process
`fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0` lies in `BrownianIntegrable ℱ P`. -/
theorem exists_isLocalizingSequence_brownianIntegrable [IsFiniteMeasure P]
    (hH : LocallyBrownianIntegrable ℱ P H) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ Monotone τ ∧
      (∀ n ω, (0 : WithTop ℝ≥0) < τ n ω) ∧
      ∀ n, BrownianIntegrable ℱ P
        (fun t ω ↦ if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0) := by
  classical
  obtain ⟨hae_fin, hτ_top⟩ := ae_tendsto_energyStopTime hH
  refine ⟨energyStopTime H,
    ⟨⟨isStoppingTime_energyStopTime hH.isStronglyPredictable, hτ_top⟩,
      .of_forall fun ω _ _ hij ↦ mono_energyStopTime H hij ω⟩,
    mono_energyStopTime H, energyStopTime_pos H, fun n ↦ ?_⟩
  refine (brownianIntegrable_energyCutoff (P := P) hH.isStronglyPredictable n).congr
    (hH.isStronglyPredictable.ite_le (isStoppingTime_energyStopTime hH.isStronglyPredictable n))
    fun T ↦ ?_
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hs_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((nnvolume.restrict (Ioc 0 T)).prod P), p.1 ∈ Ioc 0 T :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hs_ae, QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_fin]
    with ⟨s, ω⟩ hs hfin
  change energyCutoffStage H n s ω =
    if (s : WithTop ℝ≥0) ≤ energyStopTime H n ω then H s ω else 0
  simp only [energyCutoffStage]
  have hcut : nnvolume.finiteEnergyCutoff H s ω = H s ω :=
    nnvolume.finiteEnergyCutoff_eqOn (hfin T) hs.2
  rw [hcut]

end TauCeti.LocallyBrownianIntegrable

end
end
