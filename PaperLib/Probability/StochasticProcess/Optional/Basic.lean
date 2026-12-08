module

public import Mathlib.Probability.Process.Predictable
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Process.Filtration.Optional

/-!
# Stochastic Intervals, Random-Time Graphs, and the Optional σ-Algebra

This module defines stochastic intervals and random-time graphs on `ι × Ω`, event-localized
stopping times `MeasureTheory.eventStoppingTime`, the stopping-time-ray σ-algebra
`MeasureTheory.Filtration.stoppingRaySigma` alongside the upstream optional σ-algebra
`MeasureTheory.Filtration.optional` (from `TauCeti`), and the process predicates
`MeasureTheory.Filtration.IsPredictable`, `MeasureTheory.IsOptional`, and
`MeasureTheory.IsStronglyOptional`, together with their basic algebraic and càdlàg-adapted API.

## Main declarations

* `MeasureTheory.stochasticGraph`, `MeasureTheory.stochasticIntervalIci`,
  `MeasureTheory.stochasticIntervalIoi`, `MeasureTheory.stochasticIntervalIic`,
  `MeasureTheory.stochasticIntervalIio`, `MeasureTheory.stochasticIntervalIcc`,
  `MeasureTheory.stochasticIntervalIco`, `MeasureTheory.stochasticIntervalIoc`,
  `MeasureTheory.stochasticIntervalIoo`: stochastic rays, intervals, and random-time graphs with
  order, complement, set-difference, and predictable-measurability bridges.
* `MeasureTheory.eventStoppingTime`, `MeasureTheory.IsStoppingTime.eventStoppingTime`,
  `MeasureTheory.isStoppingTime_eventStoppingTime_const`: localization of random and stopping times
  to measurable events.
* `MeasureTheory.Filtration.optional_def`, `MeasureTheory.Filtration.stoppingRaySigma`,
  `MeasureTheory.Filtration.IsPredictable`, `MeasureTheory.IsOptional`,
  `MeasureTheory.IsStronglyOptional`: optional and stopping-ray σ-algebras, process measurability
  predicates, raw-filtration càdlàg optionality (`MeasureTheory.Adapted.isOptional_of_isCadlag`,
  `MeasureTheory.StronglyAdapted.isStronglyOptional_of_isCadlag_of_secondCountable`), and algebraic
  closure lemmas.
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace MeasureTheory

/-! ### Stochastic intervals and random-time graphs -/

section StochasticIntervals

variable {Ω ι : Type*}

/-- The graph `⟦τ⟧ = {(t, ω) : (t : WithTop ι) = τ ω}` of a random time `τ : Ω → WithTop ι`. -/
def stochasticGraph (τ : Ω → WithTop ι) : Set (ι × Ω) := {p | (p.1 : WithTop ι) = τ p.2}

/-- Definitional expansion of `stochasticGraph`. -/
theorem stochasticGraph_def (τ : Ω → WithTop ι) :
    stochasticGraph τ = {p | (p.1 : WithTop ι) = τ p.2} := rfl

/-- Membership characterization of `stochasticGraph`. -/
@[simp, grind =]
theorem mem_stochasticGraph {τ : Ω → WithTop ι} {p : ι × Ω} :
    p ∈ stochasticGraph τ ↔ (p.1 : WithTop ι) = τ p.2 := .rfl

/-- The graph of the constant infinite time `⊤` is empty. -/
@[simp]
theorem stochasticGraph_top : stochasticGraph (fun _ : Ω ↦ (⊤ : WithTop ι)) = ∅ := by
  ext p; simp

/-- Pointwise distinct random times have disjoint graphs in `ι × Ω`. -/
theorem disjoint_stochasticGraph_of_forall_ne {σ τ : Ω → WithTop ι} (hne : ∀ ω, σ ω ≠ τ ω) :
    Disjoint (stochasticGraph σ) (stochasticGraph τ) :=
  disjoint_left.mpr fun p hpσ hpτ ↦ hne p.2 (hpσ.symm.trans hpτ)

section Preorder

variable [Preorder ι]

/-- The closed upper stochastic ray `⟦τ, ∞⟦ = {(t, ω) : τ ω ≤ t}`. -/
def stochasticIntervalIci (τ : Ω → WithTop ι) : Set (ι × Ω) := {p | τ p.2 ≤ p.1}

/-- The open upper stochastic ray `⟧τ, ∞⟦ = {(t, ω) : τ ω < t}`. -/
def stochasticIntervalIoi (τ : Ω → WithTop ι) : Set (ι × Ω) := {p | τ p.2 < p.1}

/-- The closed initial stochastic interval `⟦0, τ⟧` (`{(t, ω) : (t : WithTop ι) ≤ τ ω}`). -/
def stochasticIntervalIic (τ : Ω → WithTop ι) : Set (ι × Ω) := {p | (p.1 : WithTop ι) ≤ τ p.2}

/-- The right-open initial stochastic interval `⟦0, τ⟦` (`{(t, ω) : (t : WithTop ι) < τ ω}`). -/
def stochasticIntervalIio (τ : Ω → WithTop ι) : Set (ι × Ω) := {p | (p.1 : WithTop ι) < τ p.2}

/-- The closed stochastic interval `⟦σ, τ⟧ = {(t, ω) : σ ω ≤ t ∧ t ≤ τ ω}`. -/
def stochasticIntervalIcc (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 ≤ p.1 ∧ ↑p.1 ≤ τ p.2}

/-- The left-closed, right-open stochastic interval `⟦σ, τ⟦ = {(t, ω) : σ ω ≤ t ∧ t < τ ω}`. -/
def stochasticIntervalIco (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 ≤ p.1 ∧ ↑p.1 < τ p.2}

/-- The left-open, right-closed stochastic interval `⟧σ, τ⟧ = {(t, ω) : σ ω < t ∧ t ≤ τ ω}`. -/
def stochasticIntervalIoc (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 < p.1 ∧ ↑p.1 ≤ τ p.2}

/-- The open stochastic interval `⟧σ, τ⟦ = {(t, ω) : σ ω < t ∧ t < τ ω}`. -/
def stochasticIntervalIoo (σ τ : Ω → WithTop ι) : Set (ι × Ω) := {p | σ p.2 < p.1 ∧ ↑p.1 < τ p.2}

/-- Definitional expansion of `stochasticIntervalIci`. -/
theorem stochasticIntervalIci_def (τ : Ω → WithTop ι) :
    stochasticIntervalIci τ = {p | τ p.2 ≤ p.1} := rfl

/-- Definitional expansion of `stochasticIntervalIoi`. -/
theorem stochasticIntervalIoi_def (τ : Ω → WithTop ι) :
    stochasticIntervalIoi τ = {p | τ p.2 < p.1} := rfl

/-- Definitional expansion of `stochasticIntervalIic`. -/
theorem stochasticIntervalIic_def (τ : Ω → WithTop ι) :
    stochasticIntervalIic τ = {p | ↑p.1 ≤ τ p.2} := rfl

/-- Definitional expansion of `stochasticIntervalIio`. -/
theorem stochasticIntervalIio_def (τ : Ω → WithTop ι) :
    stochasticIntervalIio τ = {p | ↑p.1 < τ p.2} := rfl

/-- Definitional expansion of `stochasticIntervalIcc`. -/
theorem stochasticIntervalIcc_def (σ τ : Ω → WithTop ι) :
    stochasticIntervalIcc σ τ = {p | σ p.2 ≤ p.1 ∧ ↑p.1 ≤ τ p.2} := rfl

/-- Definitional expansion of `stochasticIntervalIco`. -/
theorem stochasticIntervalIco_def (σ τ : Ω → WithTop ι) :
    stochasticIntervalIco σ τ = {p | σ p.2 ≤ p.1 ∧ ↑p.1 < τ p.2} := rfl

/-- Definitional expansion of `stochasticIntervalIoc`. -/
theorem stochasticIntervalIoc_def (σ τ : Ω → WithTop ι) :
    stochasticIntervalIoc σ τ = {p | σ p.2 < p.1 ∧ ↑p.1 ≤ τ p.2} := rfl

/-- Definitional expansion of `stochasticIntervalIoo`. -/
theorem stochasticIntervalIoo_def (σ τ : Ω → WithTop ι) :
    stochasticIntervalIoo σ τ = {p | σ p.2 < p.1 ∧ ↑p.1 < τ p.2} := rfl

section PreorderSimp

variable {σ τ : Ω → WithTop ι} {p : ι × Ω}

/-- Membership characterization of `stochasticIntervalIci`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIci : p ∈ stochasticIntervalIci τ ↔ τ p.2 ≤ p.1 := .rfl

/-- Membership characterization of `stochasticIntervalIoi`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIoi : p ∈ stochasticIntervalIoi τ ↔ τ p.2 < p.1 := .rfl

/-- Membership characterization of `stochasticIntervalIic`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIic : p ∈ stochasticIntervalIic τ ↔ ↑p.1 ≤ τ p.2 := .rfl

/-- Membership characterization of `stochasticIntervalIio`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIio : p ∈ stochasticIntervalIio τ ↔ ↑p.1 < τ p.2 := .rfl

/-- Membership characterization of `stochasticIntervalIcc`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIcc :
    p ∈ stochasticIntervalIcc σ τ ↔ σ p.2 ≤ p.1 ∧ ↑p.1 ≤ τ p.2 := .rfl

/-- Membership characterization of `stochasticIntervalIco`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIco :
    p ∈ stochasticIntervalIco σ τ ↔ σ p.2 ≤ p.1 ∧ ↑p.1 < τ p.2 := .rfl

/-- Membership characterization of `stochasticIntervalIoc`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIoc :
    p ∈ stochasticIntervalIoc σ τ ↔ σ p.2 < p.1 ∧ ↑p.1 ≤ τ p.2 := .rfl

/-- Membership characterization of `stochasticIntervalIoo`. -/
@[simp, grind =]
theorem mem_stochasticIntervalIoo :
    p ∈ stochasticIntervalIoo σ τ ↔ σ p.2 < p.1 ∧ ↑p.1 < τ p.2 := .rfl

/-- The closed upper stochastic ray of the constant infinite time `⊤` is empty. -/
@[simp]
theorem stochasticIntervalIci_top :
    stochasticIntervalIci (fun _ : Ω ↦ (⊤ : WithTop ι)) = ∅ := by ext q; simp

/-- The closed upper stochastic ray of a constant finite time `t` is `Ici t ×ˢ univ`. -/
@[simp]
theorem stochasticIntervalIci_const (t : ι) :
    stochasticIntervalIci (fun _ : Ω ↦ (t : WithTop ι)) = Ici t ×ˢ univ := by ext ⟨s, ω⟩; simp

/-- `stochasticIntervalIci` is antitone with respect to the pointwise order on random times. -/
theorem stochasticIntervalIci_anti (h : σ ≤ τ) :
    stochasticIntervalIci τ ⊆ stochasticIntervalIci σ := fun q hq ↦ (h q.2).trans hq

/-- `stochasticIntervalIic` is monotone with respect to the pointwise order on random times. -/
theorem stochasticIntervalIic_mono (h : σ ≤ τ) :
    stochasticIntervalIic σ ⊆ stochasticIntervalIic τ := fun q hq ↦ hq.trans (h q.2)

/-- `⟦σ, τ⟧ = ⟦σ, ∞⟦ ∩ ⟦0, τ⟧`. -/
theorem stochasticIntervalIcc_eq_inter (σ τ : Ω → WithTop ι) :
    stochasticIntervalIcc σ τ = stochasticIntervalIci σ ∩ stochasticIntervalIic τ := rfl

/-- `⟧σ, τ⟦ = ⟧σ, ∞⟦ ∩ ⟦0, τ⟦`. -/
theorem stochasticIntervalIoo_eq_inter (σ τ : Ω → WithTop ι) :
    stochasticIntervalIoo σ τ = stochasticIntervalIoi σ ∩ stochasticIntervalIio τ := rfl

end PreorderSimp
end Preorder

section PartialOrder

variable [PartialOrder ι] (τ : Ω → WithTop ι)

/-- The graph `⟦τ⟧` is the intersection of `⟦τ, ∞⟦` and `⟦0, τ⟧`. -/
theorem stochasticGraph_eq_inter :
    stochasticGraph τ = stochasticIntervalIci τ ∩ stochasticIntervalIic τ := by
  ext p; simp [le_antisymm_iff, and_comm]

/-- The diagonal closed stochastic interval `⟦τ, τ⟧` equals the graph `⟦τ⟧`. -/
@[simp]
theorem stochasticIntervalIcc_self :
    stochasticIntervalIcc τ τ = stochasticGraph τ := (stochasticGraph_eq_inter τ).symm

/-- `⟦τ, ∞⟦` decomposes into `⟧τ, ∞⟦ ∪ ⟦τ⟧`. -/
theorem stochasticIntervalIci_eq_union_stochasticGraph :
    stochasticIntervalIci τ = stochasticIntervalIoi τ ∪ stochasticGraph τ := by
  ext p; simp only [mem_stochasticIntervalIci, mem_union, mem_stochasticIntervalIoi,
    mem_stochasticGraph]
  exact ⟨fun h ↦ h.lt_or_eq.imp_right Eq.symm, fun h ↦ h.elim le_of_lt (fun he ↦ he.symm.le)⟩

end PartialOrder

section LinearOrder

variable [LinearOrder ι] (σ τ : Ω → WithTop ι)

/-- The complement of `⟦τ, ∞⟦` on a linear order is `⟦0, τ⟦`. -/
@[simp]
theorem compl_stochasticIntervalIci :
    (stochasticIntervalIci τ)ᶜ = stochasticIntervalIio τ := by ext p; simp

/-- The complement of `⟦0, τ⟦` on a linear order is `⟦τ, ∞⟦`. -/
@[simp]
theorem compl_stochasticIntervalIio :
    (stochasticIntervalIio τ)ᶜ = stochasticIntervalIci τ := by ext p; simp

/-- The complement of `⟧τ, ∞⟦` on a linear order is `⟦0, τ⟧`. -/
@[simp]
theorem compl_stochasticIntervalIoi :
    (stochasticIntervalIoi τ)ᶜ = stochasticIntervalIic τ := by ext p; simp

/-- The complement of `⟦0, τ⟧` on a linear order is `⟧τ, ∞⟦`. -/
@[simp]
theorem compl_stochasticIntervalIic :
    (stochasticIntervalIic τ)ᶜ = stochasticIntervalIoi τ := by ext p; simp

/-- `⟦σ, τ⟦` equals the set difference `⟦σ, ∞⟦ \ ⟦τ, ∞⟦`. -/
theorem stochasticIntervalIco_eq_sdiff :
    stochasticIntervalIco σ τ = stochasticIntervalIci σ \ stochasticIntervalIci τ := by
  ext p; simp [Set.mem_sdiff]

/-- Removing `⟧σ, τ⟧` from `⟦σ, τ⟧` leaves `⟦σ⟧ ∩ ⟦0, τ⟧`. -/
theorem stochasticIntervalIcc_diff_stochasticIntervalIoc :
    stochasticIntervalIcc σ τ \ stochasticIntervalIoc σ τ =
      stochasticGraph σ ∩ stochasticIntervalIic τ := by
  ext p; simp only [Set.mem_sdiff, mem_stochasticIntervalIcc, mem_stochasticIntervalIoc,
    mem_inter_iff, mem_stochasticGraph, mem_stochasticIntervalIic, le_antisymm_iff]; grind

end LinearOrder

section PredictableBridges

variable {m : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] {ℱ : Filtration ι m} {σ τ : Ω → WithTop ι}

/-- The strict upper stochastic ray `⟧τ, ∞⟦` of any stopping time `τ` is predictable (`TauCeti`). -/
theorem IsStoppingTime.measurableSet_predictable_stochasticIntervalIoi (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] (stochasticIntervalIoi τ) := hτ.measurableSet_predictable_lt

/-- The closed initial stochastic interval `⟦0, τ⟧` of any stopping time `τ` is predictable. -/
theorem IsStoppingTime.measurableSet_predictable_stochasticIntervalIic (hτ : IsStoppingTime ℱ τ) :
    MeasurableSet[ℱ.predictable] (stochasticIntervalIic τ) := hτ.measurableSet_predictable_ge

/-- The stochastic interval `⟧σ, τ⟧` between any two stopping times `σ, τ` is predictable. -/
theorem IsStoppingTime.measurableSet_predictable_stochasticIntervalIoc (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) : MeasurableSet[ℱ.predictable] (stochasticIntervalIoc σ τ) :=
  hσ.measurableSet_predictable_Ioc hτ

end PredictableBridges
end StochasticIntervals

/-! ### Event-localized stopping times and the optional σ-algebra -/

section OptionalSigmaAlgebra

variable {Ω ι E : Type*} {m : MeasurableSpace Ω}

/-- Localizes a random time `τ : Ω → WithTop ι` to `A : Set Ω`, setting it to `⊤` outside `A`. -/
noncomputable def eventStoppingTime (τ : Ω → WithTop ι) (A : Set Ω) : Ω → WithTop ι := by
  classical exact fun ω ↦ if ω ∈ A then τ ω else ⊤

/-- Definitional expansion of `eventStoppingTime`. -/
theorem eventStoppingTime_def (τ : Ω → WithTop ι) (A : Set Ω) :
    eventStoppingTime τ A =
      have := Classical.propDecidable; fun ω ↦ if ω ∈ A then τ ω else ⊤ := by
  classical rfl

/-- On `A`, `eventStoppingTime τ A` agrees with `τ`. -/
@[simp]
theorem eventStoppingTime_of_mem {τ : Ω → WithTop ι} {A : Set Ω} {ω : Ω} (hω : ω ∈ A) :
    eventStoppingTime τ A ω = τ ω := by classical simp [eventStoppingTime, hω]

/-- Outside `A`, `eventStoppingTime τ A` takes the value `⊤`. -/
@[simp]
theorem eventStoppingTime_of_notMem {τ : Ω → WithTop ι} {A : Set Ω} {ω : Ω} (hω : ω ∉ A) :
    eventStoppingTime τ A ω = ⊤ := by classical simp [eventStoppingTime, hω]

/-- Sublevel characterization `eventStoppingTime τ A ω ≤ ↑i ↔ ω ∈ A ∧ τ ω ≤ i`. -/
@[simp, grind =]
theorem eventStoppingTime_le_coe_iff [Preorder ι] {τ : Ω → WithTop ι} {A : Set Ω}
    {i : ι} {ω : Ω} : eventStoppingTime τ A ω ≤ ↑i ↔ ω ∈ A ∧ τ ω ≤ i := by
  classical by_cases hω : ω ∈ A <;> simp [eventStoppingTime, hω]

/-- Restricting a stopping time `τ` to an `ℱ_τ`-measurable event `A` yields a stopping time. -/
theorem IsStoppingTime.eventStoppingTime [Preorder ι] {ℱ : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    IsStoppingTime ℱ (MeasureTheory.eventStoppingTime τ A) := by
  intro i; convert ((hτ.measurableSet A).mp hA).2 i using 1; ext ω; simp

/-- Localizing a constant time `t` to an `ℱ t`-measurable event `A` yields a stopping time. -/
theorem isStoppingTime_eventStoppingTime_const [Preorder ι] (ℱ : Filtration ι m) (t : ι)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    IsStoppingTime ℱ (eventStoppingTime (fun _ ↦ (t : WithTop ι)) A) := fun i ↦ by
  by_cases hti : t ≤ i
  · convert ℱ.mono hti A hA using 1; ext ω; simp [hti]
  · convert @MeasurableSet.empty Ω (ℱ i) using 1; ext ω; simp [hti]

/-- The closed upper ray of `eventStoppingTime τ A` is `⟦τ, ∞⟦ ∩ (univ ×ˢ A)`. -/
@[simp]
theorem stochasticIntervalIci_eventStoppingTime [Preorder ι] (τ : Ω → WithTop ι) (A : Set Ω) :
    stochasticIntervalIci (eventStoppingTime τ A) = stochasticIntervalIci τ ∩ (univ ×ˢ A) := by
  ext p; simp [and_comm]

namespace Filtration

/-- Definitional expansion of `Filtration.optional`. -/
theorem optional_def [Preorder ι] [TopologicalSpace ι] (ℱ : Filtration ι m) :
    ℱ.optional = ⨆ (X : ι → Ω → ℝ) (_ : Adapted ℱ X) (_ : ∀ ω, IsCadlag (fun t ↦ X t ω)),
      MeasurableSpace.comap (Function.uncurry X) inferInstance :=
  le_antisymm
    (ℱ.optional_le_iff.mpr fun X hX hc ↦
      measurable_iff_comap_le.mpr (le_iSup₂_of_le X hX (le_iSup_of_le hc le_rfl)))
    (iSup₂_le fun _ hX ↦ iSup_le fun hc ↦ (ℱ.measurable_optional hX hc).comap_le)

/-- The **stopping-time-ray σ-algebra** `ℱ.stoppingRaySigma` on `ι × Ω`, generated by all closed
upper stochastic rays `⟦τ, ∞⟦ = stochasticIntervalIci τ` of `ℱ`-stopping times `τ`. -/
@[instance_reducible]
def stoppingRaySigma [Preorder ι] (ℱ : Filtration ι m) : MeasurableSpace (ι × Ω) :=
  MeasurableSpace.generateFrom {s | ∃ τ, IsStoppingTime ℱ τ ∧ s = stochasticIntervalIci τ}

/-- Definitional expansion of `Filtration.stoppingRaySigma`. -/
theorem stoppingRaySigma_def [Preorder ι] (ℱ : Filtration ι m) :
    ℱ.stoppingRaySigma =
      MeasurableSpace.generateFrom {s | ∃ τ, IsStoppingTime ℱ τ ∧ s = stochasticIntervalIci τ} :=
  rfl

/-- Monotonicity of `stoppingRaySigma` with respect to filtration refinement. -/
theorem stoppingRaySigma_mono [Preorder ι] {ℱ 𝒢 : Filtration ι m} (h : ℱ ≤ 𝒢) :
    ℱ.stoppingRaySigma ≤ 𝒢.stoppingRaySigma :=
  MeasurableSpace.generateFrom_mono fun _ ⟨τ, hτ, hs⟩ ↦ ⟨τ, fun i ↦ h i _ (hτ i), hs⟩

/-- A process `u : ι → Ω → E` is **predictable** when `Function.uncurry u` is `ℱ.predictable`-
measurable (complementing `IsStronglyPredictable`). -/
def IsPredictable [Preorder ι] [OrderBot ι] [MeasurableSpace E] (ℱ : Filtration ι m)
    (u : ι → Ω → E) : Prop := Measurable[ℱ.predictable] (Function.uncurry u)

/-- Definitional expansion of `Filtration.IsPredictable`. -/
theorem isPredictable_def [Preorder ι] [OrderBot ι] [MeasurableSpace E] (ℱ : Filtration ι m)
    (u : ι → Ω → E) : ℱ.IsPredictable u = Measurable[ℱ.predictable] (Function.uncurry u) := rfl

/-- Equivalence characterization of `Filtration.IsPredictable`. -/
@[simp, grind =]
theorem isPredictable_iff [Preorder ι] [OrderBot ι] [MeasurableSpace E]
    {ℱ : Filtration ι m} {u : ι → Ω → E} :
    ℱ.IsPredictable u ↔ Measurable[ℱ.predictable] (Function.uncurry u) := .rfl

end Filtration

/-- A process `u : ι → Ω → E` is **optional** when `Function.uncurry u` is `ℱ.optional`-
measurable. -/
def IsOptional [Preorder ι] [TopologicalSpace ι] [MeasurableSpace E]
    (ℱ : Filtration ι m) (u : ι → Ω → E) : Prop :=
  Measurable[ℱ.optional] (Function.uncurry u)

/-- A process `u : ι → Ω → E` is **strongly optional** when `Function.uncurry u` is strongly
measurable for `ℱ.optional`. -/
def IsStronglyOptional [Preorder ι] [TopologicalSpace ι] [TopologicalSpace E]
    (ℱ : Filtration ι m) (u : ι → Ω → E) : Prop :=
  StronglyMeasurable[ℱ.optional] (Function.uncurry u)

section PreorderProcessAPI

variable [Preorder ι] [TopologicalSpace ι] {ℱ : Filtration ι m}

/-- Definitional expansion of `IsOptional`. -/
theorem isOptional_def [MeasurableSpace E] (ℱ : Filtration ι m) (u : ι → Ω → E) :
    IsOptional ℱ u = Measurable[ℱ.optional] (Function.uncurry u) := rfl

/-- Definitional expansion of `IsStronglyOptional`. -/
theorem isStronglyOptional_def [TopologicalSpace E] (ℱ : Filtration ι m) (u : ι → Ω → E) :
    IsStronglyOptional ℱ u = StronglyMeasurable[ℱ.optional] (Function.uncurry u) := rfl

/-- Equivalence characterization of `IsOptional`. -/
@[simp, grind =]
theorem isOptional_iff [MeasurableSpace E] {u : ι → Ω → E} :
    IsOptional ℱ u ↔ Measurable[ℱ.optional] (Function.uncurry u) := .rfl

/-- Equivalence characterization of `IsStronglyOptional`. -/
@[simp, grind =]
theorem isStronglyOptional_iff [TopologicalSpace E] {u : ι → Ω → E} :
    IsStronglyOptional ℱ u ↔ StronglyMeasurable[ℱ.optional] (Function.uncurry u) := .rfl

/-- Every real-valued càdlàg `ℱ`-adapted process is optional on the raw filtration `ℱ`. -/
theorem Adapted.isOptional_real_of_isCadlag {X : ι → Ω → ℝ}
    (hX : Adapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) : IsOptional ℱ X :=
  ℱ.measurable_optional hX hc

/-- Every càdlàg `ℱ`-adapted process into a pseudo-metrizable Borel space is optional on the raw
filtration `ℱ`, without right-continuity or completeness of `ℱ`. -/
theorem Adapted.isOptional_of_isCadlag [TopologicalSpace E] [PseudoMetrizableSpace E]
    [MeasurableSpace E] [BorelSpace E] {X : ι → Ω → E}
    (hX : Adapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) : IsOptional ℱ X := by
  let : PseudoMetricSpace E := TopologicalSpace.pseudoMetrizableSpacePseudoMetric E
  rw [IsOptional, measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map,
    BorelSpace.measurable_eq (α := E), borel_eq_generateFrom_isClosed]
  refine MeasurableSpace.generateFrom_le fun F hF ↦ ?_
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact @MeasurableSet.empty _ (MeasurableSpace.map (Function.uncurry X) ℱ.optional)
  · let Y : ι → Ω → ℝ := fun t ω ↦ Metric.infDist (X t ω) F
    have hcont : Continuous (fun x : E ↦ Metric.infDist x F) := Metric.continuous_infDist_pt F
    have hY_adap : Adapted ℱ Y := fun t ↦ hcont.measurable.comp (hX t)
    have hY_cad : ∀ ω, IsCadlag (fun t ↦ Y t ω) := fun ω ↦ (hc ω).continuous_comp hcont
    have hzero : Function.uncurry X ⁻¹' F = Function.uncurry Y ⁻¹' {0} := by
      ext ⟨t, ω⟩; simp [Y, hF.mem_iff_infDist_zero hFne]
    rw [MeasurableSpace.map_def, hzero]
    exact (hY_adap.isOptional_real_of_isCadlag hY_cad) (measurableSet_singleton 0)

/-- Every càdlàg strongly `ℱ`-adapted process into a second-countable pseudo-metrizable space is
strongly `ℱ`-optional on the raw filtration `ℱ`. -/
theorem StronglyAdapted.isStronglyOptional_of_isCadlag_of_secondCountable
    [TopologicalSpace E] [PseudoMetrizableSpace E] [SecondCountableTopology E] {X : ι → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    IsStronglyOptional ℱ X := by
  borelize E
  exact ((stronglyAdapted_iff_adapted.mp hX).isOptional_of_isCadlag hc).stronglyMeasurable

/-- Every constant process is optional. -/
theorem isOptional_const [MeasurableSpace E] (ℱ : Filtration ι m) (c : E) :
    IsOptional ℱ (fun _ _ ↦ c) := @measurable_const E (ι × Ω) _ ℱ.optional c

end PreorderProcessAPI

section PredictableProcessBridges

variable [Preorder ι] [OrderBot ι] {ℱ : Filtration ι m}

/-- Every strongly predictable process into a pseudo-metrizable Borel space is predictable. -/
theorem IsStronglyPredictable.isPredictable [TopologicalSpace E]
    [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E] {u : ι → Ω → E}
    (hu : IsStronglyPredictable ℱ u) : ℱ.IsPredictable u := StronglyMeasurable.measurable hu

/-- Every predictable process into a second-countable pseudo-metrizable space with measurable open
sets is strongly predictable. -/
theorem Filtration.IsPredictable.isStronglyPredictable [TopologicalSpace E]
    [PseudoMetrizableSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {u : ι → Ω → E} (hu : ℱ.IsPredictable u) :
    IsStronglyPredictable ℱ u := Measurable.stronglyMeasurable hu

end PredictableProcessBridges

section PreorderProcessAPI2

variable [Preorder ι] [TopologicalSpace ι] {ℱ : Filtration ι m}

/-- Every optional process into a second-countable pseudo-metrizable space with measurable open
sets is strongly optional. -/
theorem IsOptional.isStronglyOptional [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E] {u : ι → Ω → E}
    (hu : IsOptional ℱ u) : IsStronglyOptional ℱ u := Measurable.stronglyMeasurable hu

end PreorderProcessAPI2

namespace IsOptional

variable [Preorder ι] [TopologicalSpace ι] [MeasurableSpace E]
  {ℱ : Filtration ι m} {u v : ι → Ω → E}

/-- Pointwise product of optional processes is optional. -/
@[to_additive /-- Pointwise sum of optional processes is optional. -/]
protected theorem mul [Mul E] [MeasurableMul₂ E] (hu : IsOptional ℱ u) (hv : IsOptional ℱ v) :
    IsOptional ℱ (fun t ω ↦ u t ω * v t ω) := Measurable.mul hu hv

/-- Pointwise difference of optional processes is optional. -/
protected theorem sub [Sub E] [MeasurableSub₂ E] (hu : IsOptional ℱ u) (hv : IsOptional ℱ v) :
    IsOptional ℱ (fun t ω ↦ u t ω - v t ω) := Measurable.sub hu hv

/-- Postcomposing an optional process with a measurable map preserves optionality. -/
theorem comp {F : Type*} [MeasurableSpace F] {g : E → F} (hg : Measurable g)
    (hu : IsOptional ℱ u) : IsOptional ℱ (fun t ω ↦ g (u t ω)) := hg.comp hu

end IsOptional

namespace IsStronglyOptional

variable [Preorder ι] [TopologicalSpace ι] [TopologicalSpace E]
  {ℱ : Filtration ι m} {u v : ι → Ω → E}

/-- Pointwise product of strongly optional processes is strongly optional. -/
@[to_additive /-- Pointwise sum of strongly optional processes is strongly optional. -/]
protected theorem mul [Mul E] [ContinuousMul E] (hu : IsStronglyOptional ℱ u)
    (hv : IsStronglyOptional ℱ v) : IsStronglyOptional ℱ (fun t ω ↦ u t ω * v t ω) :=
  StronglyMeasurable.mul hu hv

/-- Pointwise difference of strongly optional processes is strongly optional. -/
protected theorem sub [Sub E] [ContinuousSub E] (hu : IsStronglyOptional ℱ u)
    (hv : IsStronglyOptional ℱ v) : IsStronglyOptional ℱ (fun t ω ↦ u t ω - v t ω) :=
  StronglyMeasurable.sub hu hv

/-- Postcomposing a strongly optional process with a continuous map preserves strong optionality. -/
theorem continuous_comp {F : Type*} [TopologicalSpace F] {g : E → F} (hg : Continuous g)
    (hu : IsStronglyOptional ℱ u) : IsStronglyOptional ℱ (fun t ω ↦ g (u t ω)) :=
  hg.comp_stronglyMeasurable hu

/-- Every strongly optional process into a pseudo-metrizable Borel space is optional. -/
theorem isOptional [PseudoMetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (hu : IsStronglyOptional ℱ u) : IsOptional ℱ u := StronglyMeasurable.measurable hu

end IsStronglyOptional

end OptionalSigmaAlgebra

end MeasureTheory
