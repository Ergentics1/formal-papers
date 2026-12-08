module

public import PaperLib.Probability.StochasticProcess.Optional.Basic
public import TauCeti.Probability.Process.Filtration.Progressive

import TauCeti.Probability.Process.Progressive

/-!
# Optional–Predictable–Progressive Hierarchy and Discrete-Time Collapse

This module proves the stopping-ray inclusion `ℱ.stoppingRaySigma ≤ ℱ.optional`, establishes
optionality of stopping-time rays, intervals (`⟦σ, τ⟦`, `⟦σ, τ⟧`, `⟧σ, τ⟦`, `⟧σ, τ⟧`), and graphs
`⟦τ⟧`, proves the general hierarchy `ℱ.predictable ≤ ℱ.stoppingRaySigma ≤ ℱ.optional` and
`ℱ.stoppingRaySigma ≤ ℱ.progressive`, establishes `ℱ.optional ≤ ℱ.progressive` on `ℝ≥0` without
right-continuity or completeness assumptions, proves discrete-time collapse
`ℱ.optional = ℱ.stoppingRaySigma = ℱ.progressive` on `ℕ` (characterizing optional processes as
adapted processes), and provides a nontrivial `Bool` witness separating
`ℱ.predictable < ℱ.optional`.

## Main declarations

* `MeasureTheory.Filtration.stoppingRaySigma_le_optional`,
  `MeasureTheory.IsStoppingTime.measurableSet_stoppingRaySigma_stochasticIntervalIci`,
  `MeasureTheory.IsStoppingTime.measurableSet_stoppingRaySigma_stochasticIntervalIco`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticIntervalIci`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticIntervalIio`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticIntervalIco`,
  `MeasureTheory.IsStoppingTime.isStronglyOptional_indicator`: stopping-ray inclusion and optional
  measurability of right-open stochastic rays and intervals.
* `MeasureTheory.Filtration.predictable_le_stoppingRaySigma`,
  `MeasureTheory.Filtration.stoppingRaySigma_le_progressive`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticIntervalIcc`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticIntervalIoo`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticGraph`,
  `MeasureTheory.IsStoppingTime.measurableSet_optional_stochasticIntervalIoc`: predictable-to-
  optional and stopping-ray-to-progressive inclusions plus optionality of intervals and graphs.
* `MeasureTheory.Filtration.optional_le_progressive_nnreal`,
  `MeasureTheory.IsOptional.isProgressive_nnreal`, `MeasureTheory.IsOptional.adapted_nnreal`,
  `MeasureTheory.IsStronglyOptional.isStronglyProgressive_nnreal`,
  `MeasureTheory.IsStronglyOptional.stronglyAdapted_nnreal`: progressive measurability of optional
  processes on `ℝ≥0`.
* `MeasureTheory.Filtration.progressive_le_prod_nat`,
  `MeasureTheory.Filtration.stoppingRaySigma_eq_progressive_nat`,
  `MeasureTheory.Filtration.optional_eq_stoppingRaySigma_nat`,
  `MeasureTheory.Filtration.optional_eq_progressive_nat`,
  `MeasureTheory.isOptional_nat_iff_adapted`,
  `MeasureTheory.exists_predictable_lt_optional_nat`: discrete-time collapse on `ℕ` and strict
  separation `ℱ.predictable < ℱ.optional`.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace MeasureTheory

section OptionalHierarchy

variable {Ω ι E : Type*} {m : MeasurableSpace Ω}

/-! ### Stopping-ray inclusions, optionality of stochastic intervals, and hierarchy -/

section StoppingRayAndOptionalSets

private lemma isCadlag_indicator_Ici_withTop {ι : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] (u : WithTop ι) :
    IsCadlag (fun t : ι ↦ if u ≤ (t : WithTop ι) then (1 : ℝ) else 0) := by
  cases u with
  | top =>
    have heq : (fun t : ι ↦ if (⊤ : WithTop ι) ≤ (t : WithTop ι) then (1 : ℝ) else 0) =
        fun _ ↦ 0 := by ext t; simp
    rw [heq]; exact IsCadlag.const
  | coe a =>
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases hat : a ≤ t
      · have hev : (fun s : ι ↦ if (a : WithTop ι) ≤ s then (1 : ℝ) else 0) =ᶠ[𝓝[>] t]
            fun _ ↦ 1 := by
          filter_upwards [self_mem_nhdsWithin] with s (hts : t < s)
          exact ite_eq_left (WithTop.coe_le_coe.mpr (hat.trans hts.le))
        rw [ContinuousWithinAt, ite_eq_left (WithTop.coe_le_coe.mpr hat)]
        exact tendsto_const_nhds.congr' hev.symm
      · push Not at hat
        have hev : (fun s : ι ↦ if (a : WithTop ι) ≤ s then (1 : ℝ) else 0) =ᶠ[𝓝[>] t]
            fun _ ↦ 0 := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hat)] with s (hsa : s < a)
          exact ite_eq_right (not_le_of_gt (WithTop.coe_lt_coe.mpr hsa))
        rw [ContinuousWithinAt, ite_eq_right (not_le_of_gt (WithTop.coe_lt_coe.mpr hat))]
        exact tendsto_const_nhds.congr' hev.symm
    · by_cases hat : a < t
      · refine ⟨1, ?_⟩
        have hev : (fun s : ι ↦ if (a : WithTop ι) ≤ s then (1 : ℝ) else 0) =ᶠ[𝓝[<] t]
            fun _ ↦ 1 := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hat)] with s (has : a < s)
          exact ite_eq_left (WithTop.coe_le_coe.mpr has.le)
        exact tendsto_const_nhds.congr' hev.symm
      · push Not at hat
        refine ⟨0, ?_⟩
        have hev : (fun s : ι ↦ if (a : WithTop ι) ≤ s then (1 : ℝ) else 0) =ᶠ[𝓝[<] t]
            fun _ ↦ 0 := by
          filter_upwards [self_mem_nhdsWithin] with s (hst : s < t)
          exact ite_eq_right (not_le_of_gt (WithTop.coe_lt_coe.mpr (hst.trans_le hat)))
        exact tendsto_const_nhds.congr' hev.symm

/-- On any linearly ordered space with the order topology, every stopping-time ray `⟦τ, ∞⟦`
generates a subset of `ℱ.optional`: `ℱ.stoppingRaySigma ≤ ℱ.optional`. -/
theorem Filtration.stoppingRaySigma_le_optional [LinearOrder ι] [TopologicalSpace ι]
    [OrderTopology ι] (ℱ : Filtration ι m) : ℱ.stoppingRaySigma ≤ ℱ.optional := by
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨τ, hτ, rfl⟩
  classical
  let I : ι → Ω → ℝ := fun t ω ↦ if τ ω ≤ (t : WithTop ι) then 1 else 0
  have hI_adap : Adapted ℱ I := fun t ↦ by
    have heq : I t = {ω | τ ω ≤ t}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases h : τ ω ≤ t <;> simp [I, h]
    rw [heq]
    exact (@measurable_const ℝ Ω _ (ℱ t) 1).indicator (hτ t)
  have hI_cad : ∀ ω, IsCadlag (fun t ↦ I t ω) := fun ω ↦ isCadlag_indicator_Ici_withTop (τ ω)
  have hpre : Function.uncurry I ⁻¹' {(1 : ℝ)} = stochasticIntervalIci τ := by
    ext ⟨t, ω⟩; by_cases h : τ ω ≤ t <;> simp [I, h]
  exact hpre ▸ (hI_adap.isOptional_real_of_isCadlag hI_cad) (measurableSet_singleton 1)

section RayGeneratingSets

variable [Preorder ι] {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι}

/-- Every stopping-time closed ray `⟦τ, ∞⟦` belongs to `ℱ.stoppingRaySigma`. -/
theorem IsStoppingTime.measurableSet_stoppingRaySigma_stochasticIntervalIci
    (hτ : IsStoppingTime ℱ τ) : MeasurableSet[ℱ.stoppingRaySigma] (stochasticIntervalIci τ) :=
  MeasurableSpace.measurableSet_generateFrom ⟨τ, hτ, rfl⟩

/-- Every adapted upper rectangle `Ici t ×ˢ A` (`A ∈ ℱ t`) belongs to `ℱ.stoppingRaySigma`. -/
theorem measurableSet_stoppingRaySigma_Ici_prod (t : ι) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    MeasurableSet[ℱ.stoppingRaySigma] (Ici t ×ˢ A) :=
  (show stochasticIntervalIci (eventStoppingTime (fun _ ↦ (t : WithTop ι)) A) = Ici t ×ˢ A by
    ext ⟨s, ω⟩; simp [and_comm]) ▸
    (isStoppingTime_eventStoppingTime_const ℱ t
      hA).measurableSet_stoppingRaySigma_stochasticIntervalIci

end RayGeneratingSets

section LinearOrderStoppingRayIntervals

variable [LinearOrder ι] {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι}

/-- For any stopping times `σ, τ` on a linear order, `⟦σ, τ⟦` belongs to `ℱ.stoppingRaySigma`. -/
theorem IsStoppingTime.measurableSet_stoppingRaySigma_stochasticIntervalIco
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.stoppingRaySigma] (stochasticIntervalIco σ τ) :=
  stochasticIntervalIco_eq_sdiff σ τ ▸
    hσ.measurableSet_stoppingRaySigma_stochasticIntervalIci.diff
      hτ.measurableSet_stoppingRaySigma_stochasticIntervalIci

/-- Imposing an `ℱ_σ`-measurable event `A` on `⟦σ, τ⟦` preserves `stoppingRaySigma`
measurability. -/
theorem IsStoppingTime.measurableSet_stoppingRaySigma_stochasticIntervalIco_inter
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[ℱ.stoppingRaySigma] (stochasticIntervalIco σ τ ∩ (univ ×ˢ A)) :=
  (show stochasticIntervalIco σ τ ∩ (univ ×ˢ A) =
      stochasticIntervalIci (MeasureTheory.eventStoppingTime σ A) \ stochasticIntervalIci τ by
    ext p; simp [Set.mem_sdiff]; grind) ▸
    (hσ.eventStoppingTime hA).measurableSet_stoppingRaySigma_stochasticIntervalIci.diff
      hτ.measurableSet_stoppingRaySigma_stochasticIntervalIci

end LinearOrderStoppingRayIntervals

section LinearOrderOptionalIntervals

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] {ℱ : Filtration ι m}
  {σ τ : Ω → WithTop ι}

/-- For any stopping time `τ`, the closed upper ray `⟦τ, ∞⟦` is optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIci (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.optional] (stochasticIntervalIci τ) :=
  ℱ.stoppingRaySigma_le_optional _ hτ.measurableSet_stoppingRaySigma_stochasticIntervalIci

/-- Every adapted upper rectangle `Ici t ×ˢ A` (`A ∈ ℱ t`) is optional. -/
theorem measurableSet_optional_Ici_prod (t : ι) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    MeasurableSet[ℱ.optional] (Ici t ×ˢ A) :=
  ℱ.stoppingRaySigma_le_optional _ (measurableSet_stoppingRaySigma_Ici_prod t hA)

/-- For any stopping time `τ` on a linear order, `⟦0, τ⟦` is optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIio (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.optional] (stochasticIntervalIio τ) :=
  compl_stochasticIntervalIci τ ▸ hτ.measurableSet_optional_stochasticIntervalIci.compl

/-- For any stopping times `σ, τ` on a linear order, `⟦σ, τ⟦` is optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIco (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) : MeasurableSet[ℱ.optional] (stochasticIntervalIco σ τ) :=
  ℱ.stoppingRaySigma_le_optional _ (hσ.measurableSet_stoppingRaySigma_stochasticIntervalIco hτ)

/-- Imposing an `ℱ_σ`-measurable event `A` on `⟦σ, τ⟦` preserves optional measurability. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIco_inter
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    {A : Set Ω} (hA : MeasurableSet[hσ.measurableSpace] A) :
    MeasurableSet[ℱ.optional] (stochasticIntervalIco σ τ ∩ (univ ×ˢ A)) :=
  ℱ.stoppingRaySigma_le_optional _
    (hσ.measurableSet_stoppingRaySigma_stochasticIntervalIco_inter hτ hA)

/-- Indicator processes of upper stochastic rays `⟦τ, ∞⟦` of stopping times are strongly
optional. -/
theorem IsStoppingTime.isStronglyOptional_indicator [TopologicalSpace E] [Zero E]
    (hτ : IsStoppingTime ℱ τ) (c : E) :
    IsStronglyOptional ℱ (fun t ω ↦ (stochasticIntervalIci τ).indicator (fun _ ↦ c) (t, ω)) :=
  StronglyMeasurable.indicator (@stronglyMeasurable_const (ι × Ω) E ℱ.optional _ c)
    hτ.measurableSet_optional_stochasticIntervalIci

end LinearOrderOptionalIntervals
end StoppingRayAndOptionalSets

section Hierarchy

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

private lemma exists_countable_rightApproximants :
    ∃ S : Set ι, S.Countable ∧ ∀ ⦃s u : ι⦄, s < u → ∃ q ∈ S, s ≤ q ∧ q < u := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ι
  refine ⟨D ∪ {s : ι | ∃ r, s ⋖ r}, hDc.union countable_setOfPred_covBy_right, fun s u hsu ↦ ?_⟩
  by_cases hcov : s ⋖ u
  · exact ⟨s, Or.inr ⟨u, hcov⟩, le_rfl, hsu⟩
  · obtain ⟨q, hqD, hsq, hqu⟩ := hDd.exists_mem_open isOpen_Ioo
      ((not_covBy_iff_exists_mem_Ioo hsu).mp hcov)
    exact ⟨q, Or.inl hqD, hsq.le, hqu⟩

/-- Every predictable set belongs to `ℱ.stoppingRaySigma` on any second-countable bottomed linear
order. -/
theorem Filtration.predictable_le_stoppingRaySigma [OrderBot ι] (ℱ : Filtration ι m) :
    ℱ.predictable ≤ ℱ.stoppingRaySigma := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_rightApproximants (ι := ι)
  have hIoi (i : ι) {A : Set Ω} (hA : MeasurableSet[ℱ i] A) :
      MeasurableSet[ℱ.stoppingRaySigma] (Ioi i ×ˢ A) := by
    by_cases hcov : ∃ j, i ⋖ j
    · obtain ⟨j, hij⟩ := hcov
      exact hij.Ioi_eq ▸ measurableSet_stoppingRaySigma_Ici_prod j (ℱ.mono hij.le A hA)
    · push Not at hcov
      refine (show Ioi i ×ˢ A = ⋃ q ∈ S ∩ Ioi i, Ici q ×ˢ A by
        ext p; simp only [mem_prod, mem_Ioi, mem_iUnion, mem_inter_iff, mem_Ici]
        refine ⟨fun ⟨hip, hpA⟩ ↦ ?_, fun ⟨q, ⟨_, hiq⟩, hqp, hpA⟩ ↦ ⟨hiq.trans_le hqp, hpA⟩⟩
        obtain ⟨u, hiu, hup⟩ := (not_covBy_iff_exists_mem_Ioo hip).mp (hcov p.1)
        obtain ⟨q, hqS, hqu, hqp'⟩ := hS hup
        exact ⟨q, ⟨hqS, hiu.trans_le hqu⟩, hqp'.le, hpA⟩) ▸
        MeasurableSet.biUnion (hSc.mono inter_subset_left) fun q hq ↦
          measurableSet_stoppingRaySigma_Ici_prod q (ℱ.mono hq.2.le A hA)
  refine measurableSpace_le_predictable_of_measurableSet (fun A hA ↦ ?_) fun i _ hA ↦ hIoi i hA
  exact (show ({⊥} : Set ι) ×ˢ A = (Ici ⊥ ×ˢ A) \ (Ioi ⊥ ×ˢ A) by
    ext p; simp [Set.mem_sdiff, bot_lt_iff_ne_bot]; grind) ▸
    (measurableSet_stoppingRaySigma_Ici_prod ⊥ hA).diff (hIoi ⊥ hA)

/-- Every stopping-ray-generated set is progressively measurable on any second-countable linear
order with Borel-measurable opens. -/
theorem Filtration.stoppingRaySigma_le_progressive [MeasurableSpace ι] [OpensMeasurableSpace ι]
    (ℱ : Filtration ι m) : ℱ.stoppingRaySigma ≤ ℱ.progressive := by
  refine MeasurableSpace.generateFrom_le ?_; rintro _ ⟨τ, hτ, rfl⟩
  rw [Filtration.measurableSet_progressive_iff]; intro t
  obtain ⟨S, hSc, hS⟩ := exists_countable_rightApproximants (ι := ι)
  refine MeasurableSet.of_compl ((show
      ((fun p : Iic t × Ω ↦ ((p.1 : ι), p.2)) ⁻¹' stochasticIntervalIci τ)ᶜ =
      (univ ×ˢ {ω | τ ω ≤ t}ᶜ) ∪ ⋃ q ∈ S ∩ Iio t, (Subtype.val ⁻¹' Iic q) ×ˢ {ω | τ ω ≤ q}ᶜ by
    ext p; simp only [mem_compl_iff, mem_preimage, mem_stochasticIntervalIci, not_le, mem_union,
      mem_prod, mem_univ, true_and, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_Iio]
    refine ⟨fun hp ↦ ?_, fun h ↦ h.elim ((WithTop.coe_le_coe.mpr p.1.prop).trans_lt)
      fun ⟨q, _, hpq, hτq⟩ ↦ (WithTop.coe_le_coe.mpr hpq).trans_lt hτq⟩
    by_cases hτt : τ p.2 ≤ t
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top hτt)
      obtain ⟨q, hqS, hpq, hqu⟩ := hS (WithTop.coe_lt_coe.mp (hu ▸ hp))
      exact Or.inr ⟨q, ⟨hqS, hqu.trans_le (WithTop.coe_le_coe.mp (hu ▸ hτt))⟩, hpq,
        hu ▸ WithTop.coe_lt_coe.mpr hqu⟩
    · exact Or.inl (lt_of_not_ge hτt)) ▸
    (MeasurableSet.univ.prod (hτ t).compl).union
      (MeasurableSet.biUnion (hSc.mono inter_subset_left) fun q hq ↦
        (measurable_subtype_coe measurableSet_Iic).prod (ℱ.mono hq.2.le _ (hτ q).compl)))

/-- Every predictable process is optional. -/
theorem Filtration.IsPredictable.isOptional [OrderBot ι] [MeasurableSpace E] {ℱ : Filtration ι m}
    {u : ι → Ω → E} (hu : ℱ.IsPredictable u) : IsOptional ℱ u :=
  Measurable.mono hu ℱ.predictable_le_optional le_rfl

/-- Every strongly predictable process is strongly optional. -/
theorem IsStronglyPredictable.isStronglyOptional [OrderBot ι] [TopologicalSpace E]
    {ℱ : Filtration ι m} {u : ι → Ω → E} (hu : IsStronglyPredictable ℱ u) :
    IsStronglyOptional ℱ u := StronglyMeasurable.mono hu ℱ.predictable_le_optional

/-- For any stopping times `σ, τ` on a second-countable bottomed linear order, the closed
stochastic interval `⟦σ, τ⟧` is optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIcc [OrderBot ι]
    {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) : MeasurableSet[ℱ.optional] (stochasticIntervalIcc σ τ) :=
  hσ.measurableSet_optional_stochasticIntervalIci.inter
    (ℱ.predictable_le_optional _ hτ.measurableSet_predictable_stochasticIntervalIic)

/-- For any stopping times `σ, τ` on a second-countable bottomed linear order, the open stochastic
interval `⟧σ, τ⟦` is optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIoo [OrderBot ι]
    {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) : MeasurableSet[ℱ.optional] (stochasticIntervalIoo σ τ) :=
  (ℱ.predictable_le_optional _ hσ.measurableSet_predictable_stochasticIntervalIoi).inter
    hτ.measurableSet_optional_stochasticIntervalIio

/-- For any stopping time `τ` on a second-countable bottomed linear order, its graph `⟦τ⟧` is
optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticGraph [OrderBot ι]
    {ℱ : Filtration ι m} {τ : Ω → WithTop ι} (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.optional] (stochasticGraph τ) :=
  stochasticIntervalIcc_self τ ▸ hτ.measurableSet_optional_stochasticIntervalIcc hτ

/-- For any stopping times `σ, τ` on a second-countable bottomed linear order, `⟧σ, τ⟧` is
optional. -/
theorem IsStoppingTime.measurableSet_optional_stochasticIntervalIoc [OrderBot ι]
    {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι} (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) : MeasurableSet[ℱ.optional] (stochasticIntervalIoc σ τ) :=
  ℱ.predictable_le_optional _ (hσ.measurableSet_predictable_stochasticIntervalIoc hτ)

end Hierarchy

/-! ### Progressive inclusion and discrete-time collapse on `ℕ` and `ℝ≥0` -/

section NNRealAndNatHierarchy

/-- On `ℝ≥0`, every optional set is progressively measurable (`ℱ.optional ≤ ℱ.progressive`),
without requiring right-continuity or completeness of `ℱ`. -/
theorem Filtration.optional_le_progressive_nnreal (ℱ : Filtration ℝ≥0 m) :
    ℱ.optional ≤ ℱ.progressive :=
  ℱ.optional_le_progressive

/-- On `ℝ≥0`, every optional process is progressively measurable. -/
theorem IsOptional.isProgressive_nnreal [MeasurableSpace E] {ℱ : Filtration ℝ≥0 m}
    {u : ℝ≥0 → Ω → E} (hu : IsOptional ℱ u) : IsProgressive ℱ u :=
  (ℱ.measurable_progressive_iff (f := Function.uncurry u)).mp
    (Measurable.mono hu ℱ.optional_le_progressive_nnreal le_rfl)

/-- On `ℝ≥0`, every optional process is adapted. -/
theorem IsOptional.adapted_nnreal [MeasurableSpace E] {ℱ : Filtration ℝ≥0 m}
    {u : ℝ≥0 → Ω → E} (hu : IsOptional ℱ u) : Adapted ℱ u :=
  hu.isProgressive_nnreal.adapted

/-- On `ℝ≥0`, every strongly optional process is strongly progressively measurable. -/
theorem IsStronglyOptional.isStronglyProgressive_nnreal [TopologicalSpace E]
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} (hu : IsStronglyOptional ℱ u) :
    IsStronglyProgressive ℱ u := fun t ↦
  (StronglyMeasurable.mono hu ℱ.optional_le_progressive_nnreal).comp_measurable
    (ℱ.measurable_inclusion_progressive t)

/-- On `ℝ≥0`, every strongly optional process is strongly adapted. -/
theorem IsStronglyOptional.stronglyAdapted_nnreal [TopologicalSpace E]
    {ℱ : Filtration ℝ≥0 m} {u : ℝ≥0 → Ω → E} (hu : IsStronglyOptional ℱ u) :
    StronglyAdapted ℱ u := hu.isStronglyProgressive_nnreal.stronglyAdapted

/-- In discrete `ℕ` time, progressive sets are measurable for the product σ-algebra `ℬ(ℕ) ⊗ m`. -/
theorem Filtration.progressive_le_prod_nat (ℱ : Filtration ℕ m) :
    ℱ.progressive ≤ (inferInstance : MeasurableSpace ℕ).prod m :=
  ℱ.progressive_le_prod_of_cover id (fun _ ↦ trivial) fun t ↦ ⟨t, le_rfl⟩

/-- In discrete `ℕ` time, `ℱ.stoppingRaySigma` equals `ℱ.progressive`. -/
theorem Filtration.stoppingRaySigma_eq_progressive_nat (ℱ : Filtration ℕ m) :
    ℱ.stoppingRaySigma = ℱ.progressive := by
  apply le_antisymm ℱ.stoppingRaySigma_le_progressive; intro s hs
  rw [Filtration.measurableSet_progressive_iff] at hs
  refine (show s = ⋃ n : ℕ, {n} ×ˢ {ω | (n, ω) ∈ s} by
    ext ⟨k, ω⟩; simp only [mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun hp ↦ ⟨k, rfl, hp⟩, fun ⟨n, hn, hp⟩ ↦ hn ▸ hp⟩) ▸ .iUnion fun n ↦ ?_
  have hslice := (@measurable_prodMk_left (Iic n) Ω _ (ℱ n) ⟨n, mem_Iic.mpr le_rfl⟩) (hs n)
  exact (show ({n} : Set ℕ) ×ˢ {ω | (n, ω) ∈ s} =
      (Ici n ×ˢ {ω | (n, ω) ∈ s}) \ (Ici (n + 1) ×ˢ {ω | (n, ω) ∈ s}) by
    ext ⟨k, ω⟩; simp only [mem_prod, mem_singleton_iff, Set.mem_sdiff, mem_Ici, not_and]
    exact ⟨fun ⟨hk, hω⟩ ↦ ⟨⟨by omega, hω⟩, fun h _ ↦ by omega⟩,
      fun ⟨⟨hle, hω⟩, hn⟩ ↦ ⟨by_contra fun hne ↦ hn (by omega) hω, hω⟩⟩) ▸
    (measurableSet_stoppingRaySigma_Ici_prod n hslice).diff
      (measurableSet_stoppingRaySigma_Ici_prod (n + 1) (ℱ.mono (Nat.le_succ n) _ hslice))

private lemma isProgressive_of_adapted_nat [MeasurableSpace E] {ℱ : Filtration ℕ m}
    {u : ℕ → Ω → E} (hu : Adapted ℱ u) : IsProgressive ℱ u := fun n s hs ↦
  (show (fun p : Iic n × Ω ↦ u p.1 p.2) ⁻¹' s = ⋃ k : Iic n, {k} ×ˢ (u k ⁻¹' s) by
    ext ⟨k, ω⟩; simp only [mem_preimage, mem_iUnion, mem_prod, mem_singleton_iff]
    exact ⟨fun h ↦ ⟨k, rfl, h⟩, fun ⟨j, hj, h⟩ ↦ hj ▸ h⟩) ▸
    .iUnion fun k ↦ (measurableSet_singleton k).prod (ℱ.mono k.prop _ (hu k hs))

/-- In discrete `ℕ` time, `ℱ.optional` coincides with `ℱ.stoppingRaySigma`. -/
theorem Filtration.optional_eq_stoppingRaySigma_nat (ℱ : Filtration ℕ m) :
    ℱ.optional = ℱ.stoppingRaySigma := by
  refine le_antisymm ?_ ℱ.stoppingRaySigma_le_optional
  rw [ℱ.stoppingRaySigma_eq_progressive_nat]
  exact ℱ.optional_le_iff.mpr fun X hX _ ↦
    (ℱ.measurable_progressive_iff (f := Function.uncurry X)).mpr (isProgressive_of_adapted_nat hX)

/-- In discrete `ℕ` time, the optional and progressive σ-algebras coincide identically. -/
theorem Filtration.optional_eq_progressive_nat (ℱ : Filtration ℕ m) :
    ℱ.optional = ℱ.progressive :=
  (ℱ.optional_eq_stoppingRaySigma_nat).trans ℱ.stoppingRaySigma_eq_progressive_nat

/-- In discrete `ℕ` time, a process is optional if and only if it is adapted. -/
theorem isOptional_nat_iff_adapted [MeasurableSpace E] {ℱ : Filtration ℕ m} {u : ℕ → Ω → E} :
    IsOptional ℱ u ↔ Adapted ℱ u := by
  refine ⟨fun hu n s hs ↦ ?_, fun hu ↦ ?_⟩
  · have hprog : IsProgressive ℱ u :=
      (ℱ.measurable_progressive_iff (f := Function.uncurry u)).mp
        (ℱ.optional_eq_progressive_nat ▸ hu)
    exact hprog.adapted n hs
  · rw [isOptional_iff, ℱ.optional_eq_progressive_nat, ℱ.measurable_progressive_iff]
    exact isProgressive_of_adapted_nat hu

/-- Nontrivial two-point witness on `Bool` showing `ℱ.predictable < ℱ.optional`. -/
theorem exists_predictable_lt_optional_nat :
    ∃ (ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool)) (u : ℕ → Bool → ℝ),
      ℱ.predictable < ℱ.optional ∧ IsOptional ℱ u ∧ ¬ ℱ.IsPredictable u := by
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Bool) := {
    seq n := if n = 0 then ⊥ else ⊤
    mono' i j hij := by dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
    le' _ := le_top }
  let u : ℕ → Bool → ℝ := fun n b ↦ if n = 1 ∧ b then 1 else 0
  have hu_opt : IsOptional ℱ u := isOptional_nat_iff_adapted.mpr fun
    | 0 => (show u 0 = fun _ ↦ (0 : ℝ) by ext b; simp [u]) ▸ @measurable_const ℝ Bool _ _ 0
    | _ + 1 => fun _ _ ↦ trivial
  have hnot_bot (h : MeasurableSet[(⊥ : MeasurableSpace Bool)] ({true} : Set Bool)) : False := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp h with hempty | huniv
    · exact singleton_ne_empty true hempty
    · have hf : false ∈ ({true} : Set Bool) := huniv ▸ mem_univ false; simp at hf
  have hu_np : ¬ ℱ.IsPredictable u := fun hp ↦ hnot_bot
    ((show {b : Bool | (1, b) ∈ Function.uncurry u ⁻¹' {1}} = {true} by
      ext b; cases b <;> simp [u])
      ▸ measurableSet_prodMk_add_one_of_predictable (hp (measurableSet_singleton (1 : ℝ))) 0)
  refine ⟨ℱ, u, lt_of_le_of_ne ℱ.predictable_le_optional fun h ↦ hu_np ?_, hu_opt, hu_np⟩
  rw [Filtration.isPredictable_iff, h]; exact hu_opt

end NNRealAndNatHierarchy

end OptionalHierarchy

end MeasureTheory
