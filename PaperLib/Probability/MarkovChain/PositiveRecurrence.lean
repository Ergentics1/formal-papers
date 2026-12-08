module

public import TauCeti.Probability.MarkovChain.Classification
public import TauCeti.Probability.MarkovChain.Examples.Absorbing
public import TauCeti.Probability.MarkovChain.Examples.Cycle
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Classification
public import TauCeti.Probability.MarkovChain.Invariant
public import TauCeti.Probability.MarkovChain.Recurrence

import TauCeti.Probability.Kernel.Invariance

/-!
# Excursion Occupation Measures, Kac's Theorem, and the Positive Recurrence Dichotomy

This module develops positive recurrence, null recurrence, excursion (cycle) occupation measures,
cycle stationarity, minimal dominance among invariant measures, Kac's return-time theorem, and
communicating-class and finite-state classification for discrete-time homogeneous Markov chains.

Given a Markov kernel `κ : Kernel S S` and a state `x : S`, `x` is positive recurrent
(`Kernel.IsPositiveRecurrent κ x`) when `κ.meanReturnTime x < ∞` and null recurrent
(`Kernel.IsNullRecurrent κ x`) when `κ.IsRecurrent x ∧ κ.meanReturnTime x = ∞`, partitioning `S`
disjointly into positive recurrent, null recurrent, and transient states. The excursion occupation
measure `κ.excursionMeasure x` records expected pre-return visits before
`hittingAfter (fun k ω ↦ ω k) {x} 1`, satisfies `κ.excursionMeasure x {x} = 1` and
`κ.excursionMeasure x Set.univ = κ.meanReturnTime x`, is `κ`-invariant at recurrent states, and
satisfies `μ {x} • κ.excursionMeasure x ≤ μ` for every `κ`-invariant measure `μ`. On irreducible
chains this yields Kac's formula `κ.meanReturnTime x = (π {x})⁻¹`, uniqueness of stationary
probability measures, the four-way equivalence for positive recurrence, class invariance, and
automatic positive recurrence on finite state spaces.

## Main declarations

* `Kernel.excursionMeasure`, `Kernel.excursionProbMeasure`: excursion occupation measures and their
  normalized probability versions.
* `Kernel.trichotomy_recurrence`, `Kernel.excursionMeasure_singleton_self`,
  `Kernel.excursionMeasure_univ`, `Kernel.isFiniteMeasure_excursionMeasure_iff`,
  `Kernel.lintegral_excursionMeasure`.
* `Kernel.IsRecurrent.invariant_excursionMeasure`,
  `Kernel.IsRecurrent.tsum_excursionMeasure_singleton_mul_eq`,
  `Kernel.excursionMeasure_singleton_pos_iff_reaches`,
  `Kernel.IsRecurrent.excursionMeasure_singleton_lt_top_of_communicates`,
  `Kernel.IsRecurrent.sigmaFinite_excursionMeasure_restrict_communicatingClass`,
  `Kernel.IsRecurrent.sigmaFinite_excursionMeasure`.
* `Kernel.smul_excursionMeasure_le_of_invariant`,
  `Kernel.mul_excursionMeasure_singleton_le_of_invariant`,
  `Kernel.excursionMeasure_le_of_invariant_of_one_le`.
* `Kernel.Invariant.apply_singleton_pos_of_isIrreducible`,
  `Kernel.Invariant.isPositiveRecurrent_of_isIrreducible`,
  `Kernel.Invariant.meanReturnTime_eq_inv_apply_singleton`,
  `Kernel.Invariant.eq_excursionProbMeasure`, `Kernel.Invariant.eq_of_isProbabilityMeasure`,
  `Kernel.tfae_isPositiveRecurrent_of_isIrreducible`.
* `Kernel.IsRecurrent.isPositiveRecurrent_of_finite`,
  `Kernel.existsUnique_invariant_probabilityMeasure`.
* `TauCeti.Probability.cycleKernel_two_isPositiveRecurrent_zero`,
  `TauCeti.Probability.integerWalk_half_isNullRecurrent_zero`,
  `TauCeti.Probability.integerWalk_one_isTransient_zero`,
  `TauCeti.Probability.absorbingChain_isPositiveRecurrent_true`,
  `TauCeti.Probability.absorbingChain_isTransient_false`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace ProbabilityTheory.Kernel

/-! ### Definitions and basic trichotomy -/

section Definitions

variable {S : Type*} [MeasurableSpace S]

/-- Positive recurrence expressed as `κ.meanReturnTime x ≠ ∞`. -/
theorem isPositiveRecurrent_iff_ne_top {κ : Kernel S S} [IsMarkovKernel κ] {x : S} :
    κ.IsPositiveRecurrent x ↔ κ.meanReturnTime x ≠ ∞ :=
  (κ.isPositiveRecurrent_iff x).trans lt_top_iff_ne_top

/-- The **excursion occupation measure** (or cycle occupation measure) `γ_x` of a Markov kernel `κ`
based at `x : S`: the sum over `n : ℕ` of the time-`n` state distribution restricted to paths that
have not yet made a positive-time return to `x` by step `n`. -/
noncomputable def excursionMeasure (κ : Kernel S S) [IsMarkovKernel κ] (x : S) : Measure S :=
  Measure.sum fun n : ℕ ↦
    ((markovChainLaw (Measure.dirac x) κ).restrict
      {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}).map (fun ω ↦ ω n)

/-- Definitional unfolding of `ProbabilityTheory.Kernel.excursionMeasure`. -/
theorem excursionMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.excursionMeasure x = Measure.sum fun n : ℕ ↦
      ((markovChainLaw (Measure.dirac x) κ).restrict
        {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}).map (fun ω ↦ ω n) := rfl

/-- Evaluation of `ProbabilityTheory.Kernel.excursionMeasure` on a measurable set `A`. -/
@[simp, grind =]
theorem excursionMeasure_apply (κ : Kernel S S) [IsMarkovKernel κ] (x : S) {A : Set S}
    (hA : MeasurableSet A) :
    κ.excursionMeasure x A =
      ∑' n : ℕ, markovChainLaw (Measure.dirac x) κ
        {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω ∧ ω n ∈ A} := by
  rw [excursionMeasure_def, Measure.sum_apply _ hA]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply (measurable_pi_apply n) hA,
    Measure.restrict_apply (hA.preimage (measurable_pi_apply n))]
  exact congrArg _ (Set.ext fun _ ↦ and_comm)

/-- The **normalized excursion measure** `π_x = (κ.meanReturnTime x)⁻¹ • κ.excursionMeasure x`
based at `x : S`. When `x` is positive recurrent, this is a `κ`-invariant probability measure. -/
noncomputable def excursionProbMeasure (κ : Kernel S S) [IsMarkovKernel κ] (x : S) : Measure S :=
  (κ.meanReturnTime x)⁻¹ • κ.excursionMeasure x

/-- Definitional unfolding of `ProbabilityTheory.Kernel.excursionProbMeasure`. -/
theorem excursionProbMeasure_def (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.excursionProbMeasure x = (κ.meanReturnTime x)⁻¹ • κ.excursionMeasure x := rfl

/-- Evaluation of `ProbabilityTheory.Kernel.excursionProbMeasure` on a set `A`. -/
@[simp, grind =]
theorem excursionProbMeasure_apply (κ : Kernel S S) [IsMarkovKernel κ] (x : S) (A : Set S) :
    κ.excursionProbMeasure x A = (κ.meanReturnTime x)⁻¹ * κ.excursionMeasure x A := by
  rw [excursionProbMeasure_def, smul_apply, smul_eq_mul]

/-- A positive recurrent state is not null recurrent. -/
theorem IsPositiveRecurrent.not_isNullRecurrent {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : κ.IsPositiveRecurrent x) : ¬ κ.IsNullRecurrent x :=
  fun h ↦ hx.meanReturnTime_ne_top h.meanReturnTime_eq_top

/-- Positive recurrence and null recurrence are mutually exclusive. -/
theorem not_isPositiveRecurrent_and_isNullRecurrent (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ¬ (κ.IsPositiveRecurrent x ∧ κ.IsNullRecurrent x) := fun ⟨h₁, h₂⟩ ↦ h₁.not_isNullRecurrent h₂

/-- A positive recurrent state is not transient. -/
theorem IsPositiveRecurrent.not_isTransient {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : κ.IsPositiveRecurrent x) : ¬ κ.IsTransient x :=
  fun h ↦ isTransient_iff.mp h hx.isRecurrent

/-- A transient state is not positive recurrent. -/
theorem IsTransient.not_isPositiveRecurrent {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : κ.IsTransient x) : ¬ κ.IsPositiveRecurrent x := fun h ↦ h.not_isTransient hx

/-- Positive recurrence and transience are mutually exclusive. -/
theorem not_isPositiveRecurrent_and_isTransient (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ¬ (κ.IsPositiveRecurrent x ∧ κ.IsTransient x) := fun ⟨h₁, h₂⟩ ↦ h₁.not_isTransient h₂

/-- A null recurrent state is not transient. -/
theorem IsNullRecurrent.not_isTransient {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : κ.IsNullRecurrent x) : ¬ κ.IsTransient x := fun h ↦ isTransient_iff.mp h hx.isRecurrent

/-- A transient state is not null recurrent. -/
theorem IsTransient.not_isNullRecurrent {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : κ.IsTransient x) : ¬ κ.IsNullRecurrent x := fun h ↦ h.not_isTransient hx

/-- Null recurrence and transience are mutually exclusive. -/
theorem not_isNullRecurrent_and_isTransient (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    ¬ (κ.IsNullRecurrent x ∧ κ.IsTransient x) := fun ⟨h₁, h₂⟩ ↦ h₁.not_isTransient h₂

/-- **Three-way recurrence partition.** Every state of a Markov kernel is positive recurrent, null
recurrent, or transient. -/
theorem trichotomy_recurrence (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.IsPositiveRecurrent x ∨ κ.IsNullRecurrent x ∨ κ.IsTransient x := by
  by_cases hx : κ.IsRecurrent x
  · exact (isRecurrent_iff_isPositiveRecurrent_or_isNullRecurrent.mp hx).imp_right Or.inl
  · exact Or.inr (Or.inr (isTransient_iff.mpr hx))

end Definitions

/-! ### Fundamental properties of the excursion occupation measure -/

section MeasurableSingletons

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma measurableSet_lt_returnSingleton_piLE (x : S) (n : ℕ) :
    MeasurableSet[Filtration.piLE n]
      {ω : ℕ → S | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω} :=
  (Filtration.adapted_piLE.isStoppingTime_hittingAfter (measurableSet_singleton x)).measurableSet_gt
    n

private lemma measurableSet_lt_returnSingleton (x : S) (n : ℕ) :
    MeasurableSet {ω : ℕ → S | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω} :=
  Filtration.le _ n _ (measurableSet_lt_returnSingleton_piLE x n)

/-- **Lebesgue integral against the excursion occupation measure.** For every measurable nonnegative
function `f : S → ℝ≥0∞`, integrating `f` against `κ.excursionMeasure x` equals the expected sum of
`f (ω n)` strictly before the first positive return to `x`. -/
theorem lintegral_excursionMeasure (κ : Kernel S S) [IsMarkovKernel κ] (x : S) {f : S → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ y, f y ∂κ.excursionMeasure x = ∫⁻ ω, ∑' n : ℕ,
      {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}.indicator (fun ω ↦ f (ω n)) ω
      ∂markovChainLaw (Measure.dirac x) κ := by
  rw [excursionMeasure_def, lintegral_sum_measure]
  have hm : ∀ n : ℕ, Measurable fun ω : ℕ → S ↦
      {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}.indicator
        (fun ω ↦ f (ω n)) ω :=
    fun n ↦ (hf.comp (measurable_pi_apply n)).indicator (measurableSet_lt_returnSingleton x n)
  rw [lintegral_tsum fun n ↦ (hm n).aemeasurable]
  refine tsum_congr fun n ↦ ?_
  rw [MeasureTheory.lintegral_map hf (measurable_pi_apply n),
    lintegral_indicator (measurableSet_lt_returnSingleton x n)]

/-- **Expectation formula for the excursion occupation measure.** For every measurable set `A`,
`κ.excursionMeasure x A` equals the expected count of visits to `A` strictly before the first
positive return to `x`. -/
theorem excursionMeasure_apply_eq_lintegral (κ : Kernel S S) [IsMarkovKernel κ] (x : S)
    {A : Set S} (hA : MeasurableSet A) :
    κ.excursionMeasure x A = ∫⁻ ω, ∑' n : ℕ,
      {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}.indicator
        (fun ω ↦ A.indicator 1 (ω n)) ω ∂markovChainLaw (Measure.dirac x) κ := by
  rw [← lintegral_indicator_one hA,
    lintegral_excursionMeasure κ x (f := A.indicator 1) (measurable_const.indicator hA)]

/-- An excursion started at `x` visits `x` exactly once (at time `0`) before returning to `x`. -/
@[simp high, grind =]
theorem excursionMeasure_singleton_self (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.excursionMeasure x {x} = 1 := by
  rw [excursionMeasure_apply κ x (measurableSet_singleton x), tsum_eq_single 0]
  · have hset : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω ∧
        ω 0 ∈ ({x} : Set S)} = {ω | ω 0 = x} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, and_iff_right_iff_imp]
      exact fun _ ↦ lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one) (le_hittingAfter ω)
    rw [hset, Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_mem rfl, Pi.one_apply]
  · intro n hn
    have hempty : {ω : ℕ → S |
        (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω ∧ ω n ∈ ({x} : Set S)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hlt ↦ notMem_of_lt_hittingAfter hlt (Nat.one_le_iff_ne_zero.mpr hn)
    rw [hempty, measure_empty]

/-- **Total mass of the excursion occupation measure.** The total mass `κ.excursionMeasure x univ`
equals the extended mean return time `κ.meanReturnTime x`. -/
@[simp high, grind =]
theorem excursionMeasure_univ (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.excursionMeasure x Set.univ = κ.meanReturnTime x := by
  rw [excursionMeasure_apply κ x MeasurableSet.univ, meanReturnTime_def]
  have henc (t : WithTop ℕ) : ENat.toENNReal t = ({n : ℕ | (n : WithTop ℕ) < t}.encard : ℝ≥0∞) := by
    induction t using WithTop.recTopCoe with
    | top =>
      rw [(Set.eq_univ_of_forall WithTop.coe_lt_top : {n : ℕ | (n : WithTop ℕ) < ⊤} = Set.univ),
        Set.encard_univ, ENat.card_eq_top_of_infinite]; rfl
    | coe m =>
      have hcard : ({n : ℕ | (n : WithTop ℕ) < (m : WithTop ℕ)}.encard : ℝ≥0∞) = (m : ℝ≥0∞) := by
        rw [(Set.ext fun _ ↦ WithTop.coe_lt_coe : {n : ℕ | (n : WithTop ℕ) < m} = {n | n < m}),
          Set.Nat.encard_range]; exact ENat.toENNReal_coe m
      exact (ENat.toENNReal_coe m).trans hcard.symm
  simp_rw [henc, Set.mem_univ, and_true]
  exact (lintegral_encard_setOf_eq_tsum _ (measurableSet_lt_returnSingleton x)).symm

/-- The excursion occupation measure at `x` is a finite measure if and only if `x` is positive
recurrent. -/
theorem isFiniteMeasure_excursionMeasure_iff {κ : Kernel S S} [IsMarkovKernel κ] {x : S} :
    IsFiniteMeasure (κ.excursionMeasure x) ↔ κ.IsPositiveRecurrent x := by
  rw [isFiniteMeasure_iff, excursionMeasure_univ, isPositiveRecurrent_iff]

/-- If `x` is positive recurrent, `κ.excursionMeasure x` is a finite measure. -/
theorem IsPositiveRecurrent.isFiniteMeasure_excursionMeasure {κ : Kernel S S} [IsMarkovKernel κ]
    {x : S} (hx : κ.IsPositiveRecurrent x) : IsFiniteMeasure (κ.excursionMeasure x) :=
  isFiniteMeasure_excursionMeasure_iff.mpr hx

/-- At the base state `x`, the normalized excursion measure has singleton mass
`(κ.meanReturnTime x)⁻¹`. -/
theorem excursionProbMeasure_singleton_self (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    κ.excursionProbMeasure x {x} = (κ.meanReturnTime x)⁻¹ := by
  rw [excursionProbMeasure_apply, excursionMeasure_singleton_self, mul_one]

/-- If `x` is positive recurrent, the normalized excursion measure `κ.excursionProbMeasure x` is a
probability measure. -/
theorem IsPositiveRecurrent.isProbabilityMeasure_excursionProbMeasure {κ : Kernel S S}
    [IsMarkovKernel κ] {x : S} (hx : κ.IsPositiveRecurrent x) :
    IsProbabilityMeasure (κ.excursionProbMeasure x) := by
  refine ⟨?_⟩
  rw [excursionProbMeasure_apply, excursionMeasure_univ]
  exact ENNReal.inv_mul_cancel
    (ne_zero_of_lt (lt_of_lt_of_le zero_lt_one one_le_meanReturnTime)) hx.meanReturnTime_ne_top

/-! ### Cycle stationarity and reachability support -/

/-- **Cycle stationarity of the excursion occupation measure.** At every recurrent state `x`, the
excursion occupation measure `κ.excursionMeasure x` is `κ`-invariant. -/
theorem IsRecurrent.invariant_excursionMeasure {κ : Kernel S S} [IsMarkovKernel κ] {x : S}
    (hx : κ.IsRecurrent x) : κ.Invariant (κ.excursionMeasure x) := by
  rw [Invariant]
  ext C hC
  rw [Measure.bind_apply hC κ.aemeasurable, lintegral_excursionMeasure κ x (κ.measurable_coe hC),
    excursionMeasure_apply_eq_lintegral κ x hC]
  set P := markovChainLaw (Measure.dirac x) κ
  set T := hittingAfter (fun k (ω : ℕ → S) ↦ ω k) {x} 1
  have hm₁ : ∀ n : ℕ, Measurable fun ω : ℕ → S ↦
      {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ κ (ω n) C) ω :=
    fun n ↦ ((κ.measurable_coe hC).comp (measurable_pi_apply n)).indicator
      (measurableSet_lt_returnSingleton x n)
  have hm₂ : ∀ n : ℕ, Measurable fun ω : ℕ → S ↦
      {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ C.indicator (1 : S → ℝ≥0∞) (ω (n + 1))) ω :=
    fun n ↦ ((measurable_const.indicator hC).comp (measurable_pi_apply (n + 1))).indicator
      (measurableSet_lt_returnSingleton x n)
  have hstep : ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < T ω}.indicator (fun ω ↦ κ (ω n) C) ω ∂P =
      ∫⁻ ω, ∑' n : ℕ, {ω | (n : WithTop ℕ) < T ω}.indicator
        (fun ω ↦ C.indicator (1 : S → ℝ≥0∞) (ω (n + 1))) ω ∂P := by
    rw [lintegral_tsum fun n ↦ (hm₁ n).aemeasurable,
      lintegral_tsum fun n ↦ (hm₂ n).aemeasurable]
    refine tsum_congr fun n ↦ ?_
    have hD : MeasurableSet ((fun w : ℕ → S ↦ w (n + 1)) ⁻¹' C) :=
      hC.preimage (measurable_pi_apply (n + 1))
    rw [lintegral_indicator (measurableSet_lt_returnSingleton x n),
      ← Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ n
        (measurableSet_lt_returnSingleton_piLE x n) hC,
      Set.inter_comm, ← Measure.restrict_apply hD, ← lintegral_indicator_one hD,
      ← lintegral_indicator (measurableSet_lt_returnSingleton x n)]
    rfl
  rw [hstep]
  have hfin : ∀ᵐ ω ∂P, T ω ≠ ⊤ := by
    have hE : MeasurableSet {ω : ℕ → S | T ω ≠ ⊤} :=
      measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton x) 1
    exact ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr (isRecurrent_iff.mp hx))
  refine lintegral_congr_ae ?_
  filter_upwards [markovChainLaw_dirac_ae_apply_zero κ x, hfin] with ω hω₀ hωT
  obtain ⟨M, hM⟩ := WithTop.ne_top_iff_exists.mp hωT
  have h1M : 1 ≤ M := WithTop.coe_le_coe.mp (hM.symm ▸ le_hittingAfter ω)
  obtain ⟨m₀, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  have hωM : ω (m₀ + 1) = x := by
    have hmem : ω (T ω).untopA ∈ ({x} : Set S) := hittingAfter_mem_set_of_ne_top hωT
    have huntop : (T ω).untopA = m₀ + 1 := by rw [← hM]; rfl
    rwa [huntop, Set.mem_singleton_iff] at hmem
  have hsum_eq (g : ℕ → (ℕ → S) → ℝ≥0∞) :
      (∑' n : ℕ, {w : ℕ → S | (n : WithTop ℕ) < T w}.indicator (g n) ω) =
        ∑ n ∈ Finset.range (m₀ + 1), g n ω := by
    rw [tsum_eq_sum (s := Finset.range (m₀ + 1)) fun n hn ↦ Set.indicator_of_notMem
      (fun hlt ↦ hn (Finset.mem_range.mpr (WithTop.coe_lt_coe.mp (hM ▸ hlt)))) _]
    refine Finset.sum_congr rfl fun n hn ↦ Set.indicator_of_mem ?_ _
    rw [Set.mem_ofPred_eq, ← hM]
    exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn)
  rw [hsum_eq (fun n w ↦ C.indicator (1 : S → ℝ≥0∞) (w (n + 1))),
    hsum_eq (fun n w ↦ C.indicator (1 : S → ℝ≥0∞) (w n)),
    Finset.sum_range_succ, Finset.sum_range_succ', hωM, hω₀]

/-- If `x` is positive recurrent, the normalized excursion probability measure
`κ.excursionProbMeasure x` is `κ`-invariant. -/
theorem IsPositiveRecurrent.invariant_excursionProbMeasure {κ : Kernel S S} [IsMarkovKernel κ]
    {x : S} (hx : κ.IsPositiveRecurrent x) : κ.Invariant (κ.excursionProbMeasure x) := by
  rw [Invariant, excursionProbMeasure_def, Measure.comp_smul,
    hx.isRecurrent.invariant_excursionMeasure.def]

/-- **Singleton support of the excursion occupation measure.** For any state `y : S`,
`0 < κ.excursionMeasure x {y}` holds if and only if `y` is reachable from `x`. -/
theorem excursionMeasure_singleton_pos_iff_reaches {κ : Kernel S S} [IsMarkovKernel κ]
    (x y : S) : 0 < κ.excursionMeasure x {y} ↔ κ.Reaches x y := by
  refine ⟨fun hpos ↦ ?_, fun hxy ↦ ?_⟩
  · rw [excursionMeasure_apply κ x (measurableSet_singleton y), pos_iff_ne_zero, Ne,
      tsum_eq_zero_iff, not_forall] at hpos
    obtain ⟨n, hn⟩ := hpos
    refine (reaches_def x y).mpr ⟨n, lt_of_lt_of_le (pos_iff_ne_zero.mpr hn) ?_⟩
    calc markovChainLaw (Measure.dirac x) κ
          {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω ∧ ω n ∈ ({y} : Set S)}
        ≤ markovChainLaw (Measure.dirac x) κ {ω | ω n = y} := measure_mono fun _ hω ↦ hω.2
      _ = (κ ^ n) x {y} := by
          rw [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ n).measurable]
  · classical
    have hex : ∃ n : ℕ, 0 < (κ ^ n) x {y} := (reaches_def x y).mp hxy
    set n := Nat.find hex
    have hn : 0 < (κ ^ n) x {y} := Nat.find_spec hex
    have hmin : ∀ m < n, (κ ^ m) x {y} = 0 :=
      fun m hm ↦ nonpos_iff_eq_zero.mp (not_lt.mp (Nat.find_min hex hm))
    rcases eq_or_ne n 0 with hn0 | hn_pos
    · have hyx : y = x := by
        by_contra hne
        rw [hn0, pow_zero, Kernel.one_def, Kernel.id_apply,
          Measure.dirac_apply' _ (measurableSet_singleton y),
          Set.indicator_of_notMem (by simpa [eq_comm] using hne)] at hn
        exact lt_irrefl 0 hn
      rw [hyx, excursionMeasure_singleton_self]
      exact zero_lt_one
    · rw [excursionMeasure_apply κ x (measurableSet_singleton y)]
      refine lt_of_lt_of_le (pos_iff_ne_zero.mpr fun hzero_exc ↦ hn.ne' ?_) (le_tsum _ n)
      set P := markovChainLaw (Measure.dirac x) κ
      set T := hittingAfter (fun k (ω : ℕ → S) ↦ ω k) {x} 1
      have hcov : {ω : ℕ → S | ω n = y} ⊆
          {ω | (n : WithTop ℕ) < T ω ∧ ω n ∈ ({y} : Set S)} ∪
            ⋃ k ∈ Finset.Icc 1 n, {ω | ω k = x ∧ ω n = y} := fun ω hω ↦ by
        rcases lt_or_ge (n : WithTop ℕ) (T ω) with hlt | hle
        · exact Or.inl ⟨hlt, hω⟩
        · have hfin : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
          obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hfin
          have hωk : ω k = x := by
            have hmem : ω (T ω).untopA ∈ ({x} : Set S) := hittingAfter_mem_set_of_ne_top hfin
            rwa [show (T ω).untopA = k by rw [← hk]; rfl, Set.mem_singleton_iff] at hmem
          exact Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr
            ⟨WithTop.coe_le_coe.mp (hk.symm ▸ le_hittingAfter ω),
              WithTop.coe_le_coe.mp (hk.symm ▸ hle)⟩) ⟨hωk, hω⟩)
      have hloop : ∀ k ∈ Finset.Icc 1 n, P {ω | ω k = x ∧ ω n = y} = 0 := fun k hk ↦ by
        obtain ⟨h1k, hkn⟩ := Finset.mem_Icc.mp hk
        have hAk : MeasurableSet ({w : Fin (k + 1) → S | w (Fin.last k) = x}) :=
          (measurableSet_singleton x).preimage (measurable_pi_apply (Fin.last k))
        have hEk : MeasurableSet ((fun ω : ℕ → S ↦ ω k) ⁻¹' {x}) :=
          (measurableSet_singleton x).preimage (measurable_pi_apply k)
        have hB : MeasurableSet ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {y}) :=
          (measurableSet_singleton y).preimage (measurable_pi_apply (n - k))
        have hset : {ω : ℕ → S | ω k = x ∧ ω n = y} =
            (shift S)^[k] ⁻¹' ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {y}) ∩
              (fun ω : ℕ → S ↦ ω k) ⁻¹' {x} := by
          ext ω; simp [shift_iterate_apply, Nat.sub_add_cancel hkn, and_comm]
        rw [hset, ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate k)),
          ← Measure.map_apply (measurable_shift_iterate k) hB,
          show (fun ω : ℕ → S ↦ ω k) ⁻¹' {x} =
            (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' {w | w (Fin.last k) = x} from rfl,
          Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x) κ k hAk,
          show (fun (ω : ℕ → S) (i : Fin (k + 1)) ↦ ω i.1) ⁻¹' {w | w (Fin.last k) = x} =
            (fun ω : ℕ → S ↦ ω k) ⁻¹' {x} from rfl,
          show ((fun z : ℕ → S ↦ z (n - k)) ⁻¹' {y}) = {z : ℕ → S | z (n - k) = y} from rfl,
          Measure.markovChainLaw_setOf_apply_eq_comp,
          Measure.bind_apply (measurableSet_singleton y) (κ ^ (n - k)).aemeasurable,
          MeasureTheory.lintegral_map ((κ ^ (n - k)).measurable_coe (measurableSet_singleton y))
            (measurable_pi_apply k),
          setLIntegral_congr_fun hEk fun ω (hω : ω k = x) ↦ by
            rw [hω, hmin (n - k) (Nat.sub_lt (Nat.pos_of_ne_zero hn_pos) h1k)],
          lintegral_zero]
      have hPn := measure_mono_null hcov (measure_union_null hzero_exc
        ((measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hloop))
      rwa [Measure.markovChainLaw_setOf_apply_eq_comp, Measure.dirac_bind (κ ^ n).measurable] at hPn

/-- If `x` is recurrent and `y` can reach `x`, then `κ.excursionMeasure x {y} < ∞`. -/
theorem IsRecurrent.excursionMeasure_singleton_lt_top_of_reaches_back {κ : Kernel S S}
    [IsMarkovKernel κ] {x y : S} (hx : κ.IsRecurrent x) (hyx : κ.Reaches y x) :
    κ.excursionMeasure x {y} < ∞ := by
  obtain ⟨r, hr⟩ := (reaches_def y x).mp hyx
  have hinv_pow : ((κ ^ r) ∘ₘ κ.excursionMeasure x) {x} = 1 := by
    rw [hx.invariant_excursionMeasure.pow_comp r, excursionMeasure_singleton_self]
  have hbound : (κ ^ r) y {x} * κ.excursionMeasure x {y} ≤ 1 := by
    rw [← hinv_pow, Measure.bind_apply (measurableSet_singleton x) (κ ^ r).aemeasurable,
      ← lintegral_singleton (fun z ↦ (κ ^ r) z {x}) y]
    exact setLIntegral_le_lintegral _ _
  refine lt_top_iff_ne_top.mpr fun htop ↦ ENNReal.one_ne_top (top_unique ?_)
  rwa [htop, ENNReal.mul_top hr.ne'] at hbound

/-- If `x` is recurrent and communicates with `y`, then `κ.excursionMeasure x {y} < ∞`. -/
theorem IsRecurrent.excursionMeasure_singleton_lt_top_of_communicates {κ : Kernel S S}
    [IsMarkovKernel κ] {x y : S} (hx : κ.IsRecurrent x) (hxy : κ.Communicates x y) :
    κ.excursionMeasure x {y} < ∞ :=
  hx.excursionMeasure_singleton_lt_top_of_reaches_back ((communicates_def x y).mp hxy).2

/-- If `x` is recurrent and communicates with `y`, then `0 < κ.excursionMeasure x {y} < ∞`. -/
theorem IsRecurrent.excursionMeasure_singleton_pos_and_lt_top_of_communicates {κ : Kernel S S}
    [IsMarkovKernel κ] {x y : S} (hx : κ.IsRecurrent x) (hxy : κ.Communicates x y) :
    0 < κ.excursionMeasure x {y} ∧ κ.excursionMeasure x {y} < ∞ :=
  ⟨(excursionMeasure_singleton_pos_iff_reaches x y).mpr ((communicates_def x y).mp hxy).1,
    hx.excursionMeasure_singleton_lt_top_of_communicates hxy⟩

private lemma countable_communicatingClass (κ : Kernel S S) [IsMarkovKernel κ] (x : S) :
    (κ.communicatingClass x).Countable := by
  have hc : (⋃ n : ℕ, {y | 0 < (κ ^ n) x {y}}).Countable :=
    Set.countable_iUnion fun n ↦ Measure.countable_meas_pos_of_disjoint_iUnion
      (fun y ↦ measurableSet_singleton y) fun _ _ h ↦ Set.disjoint_singleton.mpr h
  exact hc.mono fun y hy ↦ Set.mem_iUnion.mpr
    ((reaches_def x y).mp ((communicates_def x y).mp ((mem_communicatingClass_iff x y).mp hy)).1)

/-- At a recurrent state `x`, the restriction of `κ.excursionMeasure x` to the communicating class
of `x` is `σ`-finite. -/
theorem IsRecurrent.sigmaFinite_excursionMeasure_restrict_communicatingClass {κ : Kernel S S}
    [IsMarkovKernel κ] {x : S} (hx : κ.IsRecurrent x) :
    SigmaFinite ((κ.excursionMeasure x).restrict (κ.communicatingClass x)) := by
  have hC_cnt : (κ.communicatingClass x).Countable := countable_communicatingClass κ x
  have hC_meas : MeasurableSet (κ.communicatingClass x) := hC_cnt.measurableSet
  obtain ⟨f, hf⟩ := hC_cnt.exists_surjective ⟨x, by simp⟩
  refine ⟨⟨({
    set := fun n ↦ (κ.communicatingClass x)ᶜ ∪ {(f n).1}, set_mem := fun _ ↦ trivial
    finite := fun n ↦ ?_, spanning := ?_ } :
      ((κ.excursionMeasure x).restrict (κ.communicatingClass x)).FiniteSpanningSetsIn Set.univ)⟩⟩
  · refine lt_of_le_of_lt (measure_union_le _ _) ?_
    rw [Measure.restrict_apply hC_meas.compl, Set.compl_inter_self, measure_empty, zero_add]
    exact lt_of_le_of_lt (Measure.restrict_le_self _)
      (hx.excursionMeasure_singleton_lt_top_of_communicates
        ((mem_communicatingClass_iff x (f n).1).mp (f n).2))
  · ext y
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hy : y ∈ κ.communicatingClass x
    · exact let ⟨n, hn⟩ := hf ⟨y, hy⟩; ⟨n, Or.inr (congrArg Subtype.val hn.symm)⟩
    · exact ⟨0, Or.inl hy⟩

/-- On an irreducible Markov chain, `κ.excursionMeasure x` is globally `σ`-finite at every
recurrent state `x`. -/
theorem IsRecurrent.sigmaFinite_excursionMeasure {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {x : S} (hx : κ.IsRecurrent x) :
    SigmaFinite (κ.excursionMeasure x) := by
  have hC : κ.communicatingClass x = Set.univ :=
    Set.eq_univ_of_forall fun y ↦
      (mem_communicatingClass_iff x y).mpr (isIrreducible_count_iff_forall_communicates.mp ‹_› x y)
  simpa [hC] using hx.sigmaFinite_excursionMeasure_restrict_communicatingClass

/-! ### Minimal dominance among invariant measures -/

private lemma excursionStepMeasure_succ_apply_of_notMem (κ : Kernel S S) [IsMarkovKernel κ]
    (x : S) (n : ℕ) {A : Set S} (hA : MeasurableSet A) (hxA : x ∉ A) :
    (((markovChainLaw (Measure.dirac x) κ).restrict
        {ω | ((n + 1 : ℕ) : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}).map
        (fun ω ↦ ω (n + 1))) A =
      (κ ∘ₘ (((markovChainLaw (Measure.dirac x) κ).restrict
        {ω | (n : WithTop ℕ) < hittingAfter (fun k ω ↦ ω k) {x} 1 ω}).map (fun ω ↦ ω n))) A := by
  set P := markovChainLaw (Measure.dirac x) κ
  set T := hittingAfter (fun k (ω : ℕ → S) ↦ ω k) {x} 1
  have hset : ((fun ω : ℕ → S ↦ ω (n + 1)) ⁻¹' A ∩ {ω : ℕ → S | ((n + 1 : ℕ) : WithTop ℕ) < T ω}) =
      ({ω : ℕ → S | (n : WithTop ℕ) < T ω} ∩ (fun ω : ℕ → S ↦ ω (n + 1)) ⁻¹' A) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hωA, hlt⟩ ↦ ⟨lt_trans (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)) hlt, hωA⟩,
      fun ⟨hlt, hωA⟩ ↦ ⟨hωA, ?_⟩⟩
    by_contra hnot
    have hle : T ω ≤ ((n + 1 : ℕ) : WithTop ℕ) := not_lt.mp hnot
    have hfin : T ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hmn : n < m := WithTop.coe_lt_coe.mp (hm ▸ hlt)
    have hmn' : m ≤ n + 1 := WithTop.coe_le_coe.mp (hm ▸ hle)
    have hmeq : m = n + 1 := by omega
    have hωm : ω m = x := by
      have hmem : ω (T ω).untopA ∈ ({x} : Set S) := hittingAfter_mem_set_of_ne_top hfin
      have huntop : (T ω).untopA = m := by rw [← hm]; rfl
      rwa [huntop, Set.mem_singleton_iff] at hmem
    exact hxA ((hmeq ▸ hωm) ▸ hωA)
  rw [Measure.map_apply (measurable_pi_apply (n + 1)) hA,
    Measure.restrict_apply (hA.preimage (measurable_pi_apply (n + 1))), hset,
    Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac x) κ n
      (measurableSet_lt_returnSingleton_piLE x n) hA,
    Measure.bind_apply hA κ.aemeasurable,
    MeasureTheory.lintegral_map (κ.measurable_coe hA) (measurable_pi_apply n)]

/-- **Minimal dominance of the excursion occupation measure.** For any `κ`-invariant measure `μ`
(with no recurrence or finiteness assumption on `x` or `μ`), `μ {x} • κ.excursionMeasure x ≤ μ`. -/
theorem smul_excursionMeasure_le_of_invariant {κ : Kernel S S} [IsMarkovKernel κ] {μ : Measure S}
    (hμ : κ.Invariant μ) (x : S) :
    μ {x} • κ.excursionMeasure x ≤ μ := by
  set P := markovChainLaw (Measure.dirac x) κ
  set T := hittingAfter (fun k (ω : ℕ → S) ↦ ω k) {x} 1
  let μn : ℕ → Measure S := fun n ↦ (P.restrict {ω | (n : WithTop ℕ) < T ω}).map (fun ω ↦ ω n)
  have hsum_apply (s : Finset ℕ) (E : Set S) : (∑ k ∈ s, μn k) E = ∑ k ∈ s, μn k E := by
    induction s using Finset.cons_induction <;> simp [*]
  have hsum_lintegral (s : Finset ℕ) (f : S → ℝ≥0∞) :
      ∫⁻ z, f z ∂(∑ k ∈ s, μn k) = ∑ k ∈ s, ∫⁻ z, f z ∂μn k := by
    induction s using Finset.cons_induction <;> simp [lintegral_add_measure, *]
  have hμ0 : μn 0 = Measure.dirac x := by
    have huniv : {ω : ℕ → S | ((0 : ℕ) : WithTop ℕ) < T ω} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦
        lt_of_lt_of_le (WithTop.coe_lt_coe.mpr Nat.zero_lt_one) (le_hittingAfter ω)
    dsimp only [μn]; rw [huniv, Measure.restrict_univ]
    exact markovChainLaw_map_eval_zero (Measure.dirac x) κ
  have hμ_succ_self (n : ℕ) : μn (n + 1) {x} = 0 := by
    rw [Measure.map_apply (measurable_pi_apply (n + 1)) (measurableSet_singleton x),
      Measure.restrict_apply ((measurableSet_singleton x).preimage (measurable_pi_apply (n + 1)))]
    have hempty : ((fun ω : ℕ → S ↦ ω (n + 1)) ⁻¹' {x} ∩
        {ω : ℕ → S | ((n + 1 : ℕ) : WithTop ℕ) < T ω}) = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hmem hlt ↦ notMem_of_lt_hittingAfter hlt (Nat.le_add_left 1 n) hmem
    rw [hempty, measure_empty]
  have hind (N : ℕ) : μ {x} • ∑ n ∈ Finset.range (N + 1), μn n ≤ μ := by
    induction N with
    | zero =>
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      rw [Finset.sum_range_one, hμ0, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
      by_cases hxB : x ∈ B
      · rw [Set.indicator_of_mem hxB, Pi.one_apply, mul_one]
        exact measure_mono (Set.singleton_subset_iff.mpr hxB)
      · simp [hxB]
    | succ N ih =>
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      have hsplit : B = (B \ {x}) ∪ (B ∩ {x}) := (Set.sdiff_union_inter B {x}).symm
      have hdisj : Disjoint (B \ {x}) (B ∩ {x}) :=
        Set.disjoint_sdiff_left.mono_right Set.inter_subset_right
      have hBdiff : MeasurableSet (B \ {x}) := hB.diff (measurableSet_singleton x)
      have hBinter : MeasurableSet (B ∩ {x}) := hB.inter (measurableSet_singleton x)
      rw [hsplit, measure_union hdisj hBinter, measure_union hdisj hBinter]
      refine add_le_add ?_ ?_
      · have hx_not_diff : x ∉ B \ {x} := fun h ↦ h.2 rfl
        rw [smul_apply, smul_eq_mul, hsum_apply _ (B \ {x}), Finset.sum_range_succ' _ (N + 1)]
        have h0_diff : μn 0 (B \ {x}) = 0 := by
          rw [hμ0, Measure.dirac_apply' _ hBdiff, Set.indicator_of_notMem hx_not_diff]
        rw [h0_diff, add_zero,
          Finset.sum_congr rfl fun k _ ↦
            excursionStepMeasure_succ_apply_of_notMem κ x k hBdiff hx_not_diff,
          Finset.mul_sum]
        calc ∑ k ∈ Finset.range (N + 1), μ {x} * (κ ∘ₘ μn k) (B \ {x})
            = ∫⁻ z, κ z (B \ {x}) ∂(μ {x} • ∑ k ∈ Finset.range (N + 1), μn k) := by
              rw [lintegral_smul_measure, hsum_lintegral, smul_eq_mul, Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [Measure.bind_apply hBdiff κ.aemeasurable]
          _ ≤ ∫⁻ z, κ z (B \ {x}) ∂μ := lintegral_mono' ih le_rfl
          _ = μ (B \ {x}) := by rw [← Measure.bind_apply hBdiff κ.aemeasurable, hμ.def]
      · by_cases hxB : x ∈ B
        · have heq : B ∩ {x} = {x} := Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hxB)
          rw [heq, smul_apply, smul_eq_mul, hsum_apply _ {x},
            Finset.sum_range_succ' _ (N + 1), hμ0,
            Measure.dirac_apply_of_mem (Set.mem_singleton x),
            Finset.sum_eq_zero fun k _ ↦ hμ_succ_self k, zero_add, mul_one]
        · have heq : B ∩ {x} = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ hxB (hz.2 ▸ hz.1)
          rw [heq, measure_empty, measure_empty]
  refine Measure.le_iff.mpr fun B hB ↦ ?_
  rw [smul_apply, smul_eq_mul, excursionMeasure_def, Measure.sum_apply _ hB,
    ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_of_sum_range_le (Nat.rec (by simp) fun N _ ↦ ?_)
  have hN := Measure.le_iff.mp (hind N) B hB
  rwa [smul_apply, smul_eq_mul, hsum_apply _ B, Finset.mul_sum] at hN

/-- **Atomwise minimal dominance among invariant measures.** For any `κ`-invariant measure `μ` and
any states `x, y : S`, `μ {x} * κ.excursionMeasure x {y} ≤ μ {y}`. -/
theorem mul_excursionMeasure_singleton_le_of_invariant {κ : Kernel S S} [IsMarkovKernel κ]
    {μ : Measure S} (hμ : κ.Invariant μ) (x y : S) : μ {x} * κ.excursionMeasure x {y} ≤ μ {y} := by
  simpa only [smul_apply, smul_eq_mul] using (smul_excursionMeasure_le_of_invariant hμ x) {y}

/-- If `μ` is `κ`-invariant and `1 ≤ μ {x}`, then `κ.excursionMeasure x ≤ μ`. -/
theorem excursionMeasure_le_of_invariant_of_one_le {κ : Kernel S S} [IsMarkovKernel κ]
    {μ : Measure S} (hμ : κ.Invariant μ) {x : S} (hx : 1 ≤ μ {x}) : κ.excursionMeasure x ≤ μ :=
  fun A ↦ (one_mul _).symm.trans_le ((mul_le_mul_left hx _).trans
    (by simpa [smul_apply] using smul_excursionMeasure_le_of_invariant hμ x A))

end MeasurableSingletons

/-! ### Countable singleton balance, Kac's return-time theorem, and class invariance -/

section CountableBalance

variable {S : Type*} [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S]

/-- **Singleton cycle balance equation.** On a countable space with measurable singletons, if `x`
is recurrent then `∑' y : S, κ.excursionMeasure x {y} * κ y {z} = κ.excursionMeasure x {z}` for
every `z : S`. -/
theorem IsRecurrent.tsum_excursionMeasure_singleton_mul_eq {κ : Kernel S S} [IsMarkovKernel κ]
    {x : S} (hx : κ.IsRecurrent x) (z : S) :
    ∑' y : S, κ.excursionMeasure x {y} * κ y {z} = κ.excursionMeasure x {z} :=
  invariant_iff_singleton.mp hx.invariant_excursionMeasure z

end CountableBalance

section KacIrreducible

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- On an irreducible Markov chain, every `κ`-invariant probability measure `π` charges every
singleton positively. -/
theorem Invariant.apply_singleton_pos_of_isIrreducible {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (x : S) : 0 < π {x} := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : S, π {x₀} ≠ 0 := by
    by_contra h; have hone : π Set.univ = 1 := measure_univ
    have hzero : π = 0 := Measure.ext_iff_singleton.mpr fun z ↦ by simpa using not_exists.mp h z
    simp [hzero] at hone
  obtain ⟨r, hr⟩ := exists_pos_pow_apply_singleton (κ := κ) x₀ x
  rw [show π {x} = ((κ ^ r) ∘ₘ π) {x} by rw [hπ.pow_comp r],
    Measure.bind_apply (measurableSet_singleton x) (κ ^ r).aemeasurable]
  refine lt_of_lt_of_le (ENNReal.mul_pos hr.ne' hx₀) ?_
  rw [← lintegral_singleton (fun z ↦ (κ ^ r) z {x}) x₀]
  exact setLIntegral_le_lintegral _ _

/-- On an irreducible Markov chain admitting a `κ`-invariant probability measure, every state is
positive recurrent. -/
theorem Invariant.isPositiveRecurrent_of_isIrreducible {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (x : S) : κ.IsPositiveRecurrent x := by
  rw [isPositiveRecurrent_iff]
  have hpos : 0 < π {x} := hπ.apply_singleton_pos_of_isIrreducible x
  have hdom : π {x} * κ.meanReturnTime x ≤ 1 := by
    simpa only [smul_apply, smul_eq_mul, excursionMeasure_univ, measure_univ] using
      smul_excursionMeasure_le_of_invariant hπ x Set.univ
  refine lt_top_iff_ne_top.mpr fun htop ↦ ENNReal.one_ne_top (top_unique ?_)
  rwa [htop, ENNReal.mul_top hpos.ne'] at hdom

private lemma Invariant.eq_smul_excursionMeasure_of_isIrreducible {κ : Kernel S S}
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) (x : S) :
    π = π {x} • κ.excursionMeasure x := by
  classical
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  set μ₀ : Measure S := π {x} • κ.excursionMeasure x
  have hx : κ.IsPositiveRecurrent x := hπ.isPositiveRecurrent_of_isIrreducible x
  have hμ₀_inv : κ.Invariant μ₀ := by
    rw [Invariant, Measure.comp_smul, hx.isRecurrent.invariant_excursionMeasure]
  have hle : ∀ y : S, μ₀ {y} ≤ π {y} := fun y ↦ smul_excursionMeasure_le_of_invariant hπ x {y}
  refine Measure.ext_iff_singleton.mpr fun y₀ ↦ ?_
  by_contra hne
  have hlt : μ₀ {y₀} < π {y₀} := lt_of_le_of_ne (hle y₀) (Ne.symm hne)
  obtain ⟨r, hr⟩ := exists_pos_pow_apply_singleton (κ := κ) y₀ x
  have hmul_lt : μ₀ {y₀} * (κ ^ r) y₀ {x} < π {y₀} * (κ ^ r) y₀ {x} := by
    rw [mul_comm (μ₀ {y₀}), mul_comm (π {y₀})]
    exact ENNReal.mul_lt_mul_right hr.ne' (measure_ne_top _ _) hlt
  have hsum_μ₀ : ∑' y : S, μ₀ {y} * (κ ^ r) y {x} = π {x} := by
    rw [invariant_iff_singleton.mp (hμ₀_inv.pow r) x]
    simp [μ₀]
  have hsum_π : ∑' y : S, π {y} * (κ ^ r) y {x} = π {x} :=
    invariant_iff_singleton.mp (hπ.pow r) x
  have htail_le : (∑' y : S, if y = y₀ then 0 else μ₀ {y} * (κ ^ r) y {x}) ≤
      ∑' y : S, if y = y₀ then 0 else π {y} * (κ ^ r) y {x} :=
    tsum_le_tsum fun y ↦ by split_ifs; exacts [le_rfl, mul_le_mul_left (hle y) _]
  have htail_ne_top : (∑' y : S, if y = y₀ then 0 else μ₀ {y} * (κ ^ r) y {x}) ≠ ∞ :=
    ne_top_of_le_ne_top (hsum_μ₀ ▸ measure_ne_top π {x})
      (tsum_le_tsum fun y ↦ by split_ifs <;> simp)
  have hstrict : ∑' y : S, μ₀ {y} * (κ ^ r) y {x} < ∑' y : S, π {y} * (κ ^ r) y {x} := by
    rw [tsum_eq_add_tsum_ite y₀, tsum_eq_add_tsum_ite (f := fun y ↦ π {y} * _) y₀]
    exact ENNReal.add_lt_add_of_lt_of_le htail_ne_top hmul_lt htail_le
  rw [hsum_μ₀, hsum_π] at hstrict
  exact lt_irrefl _ hstrict

/-- **Kac's return-time formula.** For every `κ`-invariant probability measure `π` of an
irreducible Markov chain and every state `x : S`, `κ.meanReturnTime x = (π {x})⁻¹`. -/
theorem Invariant.meanReturnTime_eq_inv_apply_singleton {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (x : S) : κ.meanReturnTime x = (π {x})⁻¹ := by
  have heq := congrArg (fun ν : Measure S ↦ ν Set.univ)
    (hπ.eq_smul_excursionMeasure_of_isIrreducible x)
  rw [measure_univ, smul_apply, smul_eq_mul, excursionMeasure_univ, mul_comm] at heq
  exact ENNReal.eq_inv_of_mul_eq_one_left heq.symm

/-- Every `κ`-invariant probability measure `π` of an irreducible Markov chain coincides with the
normalized excursion probability measure `κ.excursionProbMeasure x` at any base state `x : S`. -/
theorem Invariant.eq_excursionProbMeasure {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π] (hπ : κ.Invariant π)
    (x : S) : π = κ.excursionProbMeasure x := by
  rw [excursionProbMeasure_def, ← hπ.apply_singleton_eq_inv_meanReturnTime x]
  exact hπ.eq_smul_excursionMeasure_of_isIrreducible x

/-- **Uniqueness of stationary probability measures.** An irreducible Markov chain admits at most
one invariant probability measure. -/
theorem Invariant.eq_of_isProbabilityMeasure {κ : Kernel S S} [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] {π₁ π₂ : Measure S} [IsProbabilityMeasure π₁]
    [IsProbabilityMeasure π₂] (hπ₁ : κ.Invariant π₁) (hπ₂ : κ.Invariant π₂) :
    π₁ = π₂ := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
  · rw [Measure.eq_zero_of_isEmpty π₁, Measure.eq_zero_of_isEmpty π₂]
  · rw [hπ₁.eq_excursionProbMeasure x, hπ₂.eq_excursionProbMeasure x]

/-- **Four-way characterization of positive recurrence on irreducible Markov chains.** Equivalence
between: (1) existence of an invariant probability measure, (2) existence of a nonzero finite
invariant measure, (3) existence of a positive recurrent state, and (4) positive recurrence of all
states together with a unique invariant probability measure `π {y} = (κ.meanReturnTime y)⁻¹`. -/
theorem tfae_isPositiveRecurrent_of_isIrreducible (κ : Kernel S S) [IsMarkovKernel κ]
    [IsIrreducible Measure.count κ] :
    [ ∃ π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π,
      ∃ μ : Measure S, IsFiniteMeasure μ ∧ μ ≠ 0 ∧ κ.Invariant μ,
      ∃ x : S, κ.IsPositiveRecurrent x,
      (∀ x : S, κ.IsPositiveRecurrent x) ∧
        (∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π) ∧
        ∀ π : Measure S, IsProbabilityMeasure π → κ.Invariant π →
          ∀ y : S, π {y} = (κ.meanReturnTime y)⁻¹ ].TFAE := by
  tfae_have 1 → 2 := fun ⟨π, hprob, hinv⟩ ↦ by
    have := hprob; exact ⟨π, inferInstance, IsProbabilityMeasure.ne_zero π, hinv⟩
  tfae_have 2 → 1 := fun ⟨μ, hfin, hne, hinv⟩ ↦ by
    have := hfin
    refine ⟨(μ Set.univ)⁻¹ • μ, ⟨?_⟩, by rw [Invariant, Measure.comp_smul, hinv]⟩
    rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (by simp [hne]) (measure_ne_top μ Set.univ)]
  tfae_have 1 → 4 := fun ⟨π, hprob, hinv⟩ ↦ by
    have := hprob
    exact ⟨fun x ↦ hinv.isPositiveRecurrent_of_isIrreducible x,
      ⟨π, ⟨hprob, hinv⟩, fun π' ⟨hprob', hinv'⟩ ↦ by
        have := hprob'; exact hinv'.eq_of_isProbabilityMeasure hinv⟩,
      fun π' hprob' hinv' y ↦ by
        have := hprob'; exact hinv'.apply_singleton_eq_inv_meanReturnTime y⟩
  tfae_have 4 → 3 := fun ⟨hall, ⟨π, ⟨hprob, _⟩, _⟩, _⟩ ↦ by
    have := hprob
    rcases isEmpty_or_nonempty S with hE | ⟨⟨x⟩⟩
    · have hone : π Set.univ = 1 := measure_univ
      simp [Measure.eq_zero_of_isEmpty π] at hone
    · exact ⟨x, hall x⟩
  tfae_have 3 → 1 := fun ⟨x, hx⟩ ↦
    ⟨κ.excursionProbMeasure x, hx.isProbabilityMeasure_excursionProbMeasure,
      hx.invariant_excursionProbMeasure⟩
  tfae_finish

end KacIrreducible

/-! ### Communicating-class invariance and finite state spaces -/

section ClassAndFinite

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- On a finite state space, every recurrent state is positive recurrent. -/
theorem IsRecurrent.isPositiveRecurrent_of_finite [Finite S] {κ : Kernel S S} [IsMarkovKernel κ]
    {x : S} (hx : κ.IsRecurrent x) : κ.IsPositiveRecurrent x := by
  have := Fintype.ofFinite S
  rw [isPositiveRecurrent_iff, ← excursionMeasure_univ, ← Finset.coe_univ, ← sum_measure_singleton]
  refine ENNReal.sum_lt_top.mpr fun z _ ↦ ?_
  by_cases hxz : κ.Reaches x z
  · exact hx.excursionMeasure_singleton_lt_top_of_communicates
      ((communicates_def x z).mpr ⟨hxz, hx.reaches_of_reaches hxz⟩)
  · rw [nonpos_iff_eq_zero.mp (not_lt.mp fun hpos ↦
      hxz ((excursionMeasure_singleton_pos_iff_reaches x z).mp hpos))]
    exact ENNReal.zero_lt_top

/-- Every finite nonempty irreducible Markov chain admits a unique invariant probability measure. -/
theorem existsUnique_invariant_probabilityMeasure [Finite S] [Nonempty S] (κ : Kernel S S)
    [IsMarkovKernel κ] [IsIrreducible Measure.count κ] :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨x⟩ := ‹Nonempty S›
  have hx : κ.IsPositiveRecurrent x := κ.isPositiveRecurrent_of_finite x
  exact ⟨κ.excursionProbMeasure x,
    ⟨hx.isProbabilityMeasure_excursionProbMeasure, hx.invariant_excursionProbMeasure⟩,
    fun π ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure x⟩

end ClassAndFinite

end ProbabilityTheory.Kernel

/-! ### Non-vacuity and separation witnesses on nontrivial state spaces -/

namespace TauCeti.Probability

/-- Positive witness for `IsPositiveRecurrent` on `Fin 2`: `cycleKernel 2` at `0 : Fin 2`. -/
theorem cycleKernel_two_isPositiveRecurrent_zero :
    Nontrivial (Fin 2) ∧ (cycleKernel 2).IsPositiveRecurrent 0 ∧
      ¬ (cycleKernel 2).IsNullRecurrent 0 ∧ ¬ (cycleKernel 2).IsTransient 0 := by
  have h := cycleKernel_isPositiveRecurrent 2 0
  exact ⟨inferInstance, h, h.not_isNullRecurrent, h.not_isTransient⟩

/-- Positive witness for `IsNullRecurrent` on `ℤ`: `integerWalk ⟨1 / 2, _⟩` at `0 : ℤ`. -/
theorem integerWalk_half_isNullRecurrent_zero : Nontrivial ℤ ∧
    (integerWalk ⟨1 / 2, by norm_num⟩).IsNullRecurrent 0 ∧
    ¬ (integerWalk ⟨1 / 2, by norm_num⟩).IsPositiveRecurrent 0 ∧
    ¬ (integerWalk ⟨1 / 2, by norm_num⟩).IsTransient 0 := by
  have h := (integerWalk_isNullRecurrent_iff ⟨1 / 2, by norm_num⟩ 0).mpr rfl
  exact ⟨inferInstance, h, h.not_isPositiveRecurrent, h.not_isTransient⟩

/-- Positive witness for `IsTransient` on `ℤ`: `integerWalk 1` at `0 : ℤ`. -/
theorem integerWalk_one_isTransient_zero : Nontrivial ℤ ∧ (integerWalk 1).IsTransient 0 ∧
    ¬ (integerWalk 1).IsPositiveRecurrent 0 ∧ ¬ (integerWalk 1).IsNullRecurrent 0 := by
  have htr : (integerWalk 1).IsTransient 0 := (integerWalk_isTransient_iff 1 0).mpr (by norm_num)
  exact ⟨inferInstance, htr, htr.not_isPositiveRecurrent, htr.not_isNullRecurrent⟩

/-- At the absorbing state `true : Bool`, `absorbingChain p` has mean return time `1` and is
therefore positive recurrent. -/
theorem absorbingChain_isPositiveRecurrent_true (p : unitInterval) :
    (absorbingChain p).IsPositiveRecurrent true := by
  rw [Kernel.isPositiveRecurrent_iff, Kernel.meanReturnTime_def]
  have hae : ∀ᵐ ω ∂markovChainLaw (Measure.dirac true) (absorbingChain p),
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {true} 1 ω) = 1 := by
    filter_upwards [ae_hittingAfter_true_absorbingChain p] with ω hω
    rw [hω.2]
    exact ENat.toENNReal_one
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  exact ENNReal.one_lt_top

/-- For `p < 1`, `false : Bool` is transient for `absorbingChain p`, separating positive-recurrent
and transient states on a single finite two-state chain. -/
theorem absorbingChain_isTransient_false (p : unitInterval) (hp : p < 1) :
    (absorbingChain p).IsTransient false := by
  rw [Kernel.isTransient_iff_return_probability_lt_one, absorbingChain_return_probability]
  exact_mod_cast hp

end TauCeti.Probability
