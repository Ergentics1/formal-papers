module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Independent Union Bounds, Chung–Erdős Inequalities, and Quasi-Independent Borel–Cantelli

This module develops quantitative union lower bounds for mutually independent events, finite
Chung–Erdős second-moment inequalities and real-measure forms of the first Borel–Cantelli lemma,
and the Erdős–Rényi / Kochen–Stone quantitative second Borel–Cantelli theory for pairwise
quasi-independent event families on finite measure spaces and probability spaces:

- Bijective reindexing of `ProbabilityTheory.iIndepSet` along equivalences, exact complement-product
  union identities, exponential union lower bounds, and universal $(1 - e^{-1})$ linear-minimum
  lower bounds for finite, prefix, and countable unions of mutually independent events, together
  with full-measure countable unions under divergent probability sums.
- Integrability and exact first and second moment identities for finite event-counting indicator
  sums $N_s = \sum_{i \in s} \mathbf{1}_{E_i}$, unconditional product forms and explicitly
  positivity-guarded ratio forms of the finite Chung–Erdős inequality, summability equivalence
  between $\sum_i \mu(E_i) < \infty$ and `Summable (fun i ↦ μ.real (E_i))`, and the first
  Borel–Cantelli lemma in real measure.
- Pairwise quasi-independent event families `ProbabilityTheory.IsPairwiseQuasiIndepSet` on finite
  measure spaces, upward constant monotonicity, injective and bijective reindexing, bridges from
  pairwise independence, nontrivial positive and negative witnesses on `Bool` under the fair
  Bernoulli measure, finite pair-correlation bounds, asymptotic correlation threshold lower bounds
  $C^{-1} \le \mu_{\mathbb{R}}(\limsup E_n)$, and the classical pairwise independent second
  Borel–Cantelli theorem.

## Main declarations

- `ProbabilityTheory.IsPairwiseQuasiIndepSet`: pairwise quasi-independence of an event family
  $(E_i)_{i \in \iota}$ with constant $C \in \mathbb{R}$ on a finite measure space $(\Omega, \mu)$.
- `ProbabilityTheory.iIndepSet_comp_equiv`,
  `ProbabilityTheory.iIndepSet.measureReal_biUnion_eq_one_sub_prod`,
  `ProbabilityTheory.iIndepSet.one_sub_exp_neg_sum_le_measureReal_biUnion`,
  `ProbabilityTheory.iIndepSet.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion`,
  `ProbabilityTheory.iIndepSet.one_sub_exp_neg_one_mul_min_le_measureReal_iUnion_nat`,
  `ProbabilityTheory.iIndepSet.measure_iUnion_eq_one_of_tsum_eq_top`: reindexing and finite or
  countable union identities and lower bounds for mutually independent events.
- `ProbabilityTheory.sq_sum_measureReal_le_measureReal_biUnion_mul`,
  `ProbabilityTheory.div_le_measureReal_biUnion_of_sum_inter_pos`,
  `ProbabilityTheory.div_le_measureReal_biUnion_of_sum_pos`,
  `ProbabilityTheory.tsum_measure_ne_top_iff_summable_measureReal`,
  `ProbabilityTheory.measureReal_limsup_eq_zero_of_summable`: finite Chung–Erdős inequalities and
  real-measure first Borel–Cantelli lemmas.
- `ProbabilityTheory.sum_measureReal_inter_le_of_isPairwiseQuasiIndepSet`,
  `ProbabilityTheory.inv_le_measureReal_limsup_of_frequently_correlation_le`,
  `ProbabilityTheory.inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet`,
  `ProbabilityTheory.measure_limsup_eq_one_of_pairwise_indepSet`,
  `ProbabilityTheory.measureReal_limsup_eq_one_of_pairwise_indepSet`: Erdős–Rényi / Kochen–Stone
  quantitative Borel–Cantelli bounds and the pairwise independent second Borel–Cantelli theorem.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

section QuasiIndepDef

/-- A family of events `E : ι → Set Ω` on a finite measure space `(Ω, μ)` is *pairwise
quasi-independent with constant `C`* if `μ.real (E i ∩ E j) ≤ C * μ.real (E i) * μ.real (E j)` for
all distinct indices `i ≠ j`. Requiring `[IsFiniteMeasure μ]` guards against the totalized default
`μ.real s = 0` on infinite-measure sets. -/
@[nolint unusedArguments]
def IsPairwiseQuasiIndepSet {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (C : ℝ) (E : ι → Set Ω) : Prop :=
  ∀ ⦃i j : ι⦄, i ≠ j → μ.real (E i ∩ E j) ≤ C * μ.real (E i) * μ.real (E j)

/-- Definitional equality unfolding `ProbabilityTheory.IsPairwiseQuasiIndepSet`. -/
lemma isPairwiseQuasiIndepSet_def {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (C : ℝ) (E : ι → Set Ω) :
    IsPairwiseQuasiIndepSet μ C E =
      (∀ ⦃i j : ι⦄, i ≠ j → μ.real (E i ∩ E j) ≤ C * μ.real (E i) * μ.real (E j)) := by
  rfl

/-- Logical equivalence characterizing `ProbabilityTheory.IsPairwiseQuasiIndepSet`. -/
@[simp, grind =]
lemma isPairwiseQuasiIndepSet_iff {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ι → Set Ω} :
    IsPairwiseQuasiIndepSet μ C E ↔
      ∀ ⦃i j : ι⦄, i ≠ j → μ.real (E i ∩ E j) ≤ C * μ.real (E i) * μ.real (E j) := by
  exact Iff.rfl

end QuasiIndepDef

section IndependentUnionLowerBounds

private lemma one_sub_exp_neg_one_mul_min_le_one_sub_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    (1 - Real.exp (-1)) * min 1 t ≤ 1 - Real.exp (-t) := by
  rcases le_total 1 t with ht1 | ht1
  · rw [min_eq_left ht1, mul_one]
    have hexp : Real.exp (-t) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (neg_le_neg ht1)
    linarith
  · rw [min_eq_right ht1]
    have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (-1 : ℝ))
      (sub_nonneg.mpr ht1) ht (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_neg, mul_one, Real.exp_zero] at hconv
    linarith [mul_comm (Real.exp (-1)) t]

/-- Bijective reindexing invariance of mutual event independence `ProbabilityTheory.iIndepSet`
along an equivalence `e : κ ≃ ι` on any measure space. -/
theorem iIndepSet_comp_equiv {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : ι → Set Ω} (e : κ ≃ ι) :
    iIndepSet (fun k : κ ↦ E (e k)) μ ↔ iIndepSet E μ :=
  ⟨iIndepSet.of_precomp e.surjective, iIndepSet.precomp e.injective⟩

/-- Exact complement-product formula for the probability of a finite union of mutually independent
measurable events on a probability space:
`μ.real (⋃ i ∈ s, A i) = 1 - ∏ i ∈ s, (1 - μ.real (A i))`. -/
theorem iIndepSet.measureReal_biUnion_eq_one_sub_prod {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω} (h_indep : iIndepSet A μ)
    {s : Finset ι} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    μ.real (⋃ i ∈ s, A i) = 1 - ∏ i ∈ s, (1 - μ.real (A i)) := by
  have h_compl_inter : μ (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, μ (A i)ᶜ :=
    (iIndepSet_iff A μ).mp h_indep s fun i _ ↦
      (MeasurableSpace.measurableSet_generateFrom (mem_singleton (A i))).compl
  have h_real_inter : μ.real (⋂ i ∈ s, (A i)ᶜ) = ∏ i ∈ s, (1 - μ.real (A i)) := by
    rw [measureReal_def, h_compl_inter, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [← measureReal_def, probReal_compl_eq_one_sub (hA i hi)]
  have h_de_morgan : (⋃ i ∈ s, A i)ᶜ = ⋂ i ∈ s, (A i)ᶜ := by
    ext ω
    simp
  have h_add := probReal_add_probReal_compl (μ := μ) (s.measurableSet_biUnion hA)
  rw [h_de_morgan, h_real_inter] at h_add
  linarith

/-- Exact complement-product formula for a finite-index union `⋃ i : ι, A i` of mutually
independent measurable events on a probability space. -/
theorem iIndepSet.measureReal_iUnion_eq_one_sub_prod {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ι, MeasurableSet (A i)) :
    μ.real (⋃ i : ι, A i) = 1 - ∏ i : ι, (1 - μ.real (A i)) := by
  have hunion : (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    ext ω
    simp
  rw [hunion]
  exact h_indep.measureReal_biUnion_eq_one_sub_prod fun i _ ↦ hA i

/-- Exact complement-product formula for a prefix union `⋃ i ∈ Finset.range N, A i` of mutually
independent measurable events on a probability space. -/
theorem iIndepSet.measureReal_biUnion_range_eq_one_sub_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (h_indep : iIndepSet A μ) (N : ℕ)
    (hA : ∀ i < N, MeasurableSet (A i)) :
    μ.real (⋃ i ∈ Finset.range N, A i) = 1 - ∏ i ∈ Finset.range N, (1 - μ.real (A i)) :=
  h_indep.measureReal_biUnion_eq_one_sub_prod fun i hi ↦ hA i (Finset.mem_range.mp hi)

/-- Exponential lower bound for a finite union of mutually independent measurable events on a
probability space: `1 - Real.exp (- ∑ i ∈ s, μ.real (A i)) ≤ μ.real (⋃ i ∈ s, A i)`. -/
theorem iIndepSet.one_sub_exp_neg_sum_le_measureReal_biUnion {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω} (h_indep : iIndepSet A μ)
    {s : Finset ι} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    1 - Real.exp (-∑ i ∈ s, μ.real (A i)) ≤ μ.real (⋃ i ∈ s, A i) := by
  rw [h_indep.measureReal_biUnion_eq_one_sub_prod hA, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hprod : ∏ i ∈ s, (1 - μ.real (A i)) ≤ ∏ i ∈ s, Real.exp (-μ.real (A i)) :=
    Finset.prod_le_prod₀ (fun i _ ↦ sub_nonneg.mpr measureReal_le_one)
      fun i _ ↦ Real.one_sub_le_exp_neg (μ.real (A i))
  linarith

/-- Exponential lower bound for a finite-type union `⋃ i : ι, A i` of mutually independent
measurable events on a probability space. -/
theorem iIndepSet.one_sub_exp_neg_sum_le_measureReal_iUnion {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ι, MeasurableSet (A i)) :
    1 - Real.exp (-∑ i : ι, μ.real (A i)) ≤ μ.real (⋃ i : ι, A i) := by
  have hunion : (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    ext ω
    simp
  rw [hunion]
  exact h_indep.one_sub_exp_neg_sum_le_measureReal_biUnion fun i _ ↦ hA i

/-- Exponential lower bound for a prefix union `⋃ i ∈ Finset.range N, A i` of mutually independent
measurable events on a probability space. -/
theorem iIndepSet.one_sub_exp_neg_sum_le_measureReal_biUnion_range {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (N : ℕ) (hA : ∀ i < N, MeasurableSet (A i)) :
    1 - Real.exp (-∑ i ∈ Finset.range N, μ.real (A i)) ≤ μ.real (⋃ i ∈ Finset.range N, A i) :=
  h_indep.one_sub_exp_neg_sum_le_measureReal_biUnion fun i hi ↦ hA i (Finset.mem_range.mp hi)

/-- Universal `(1 - Real.exp (-1))` linear-minimum lower bound for a finite union of mutually
independent measurable events on a probability space. -/
theorem iIndepSet.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion {Ω ι : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (h_indep : iIndepSet A μ) {s : Finset ι} (hA : ∀ i ∈ s, MeasurableSet (A i)) :
    (1 - Real.exp (-1)) * min 1 (∑ i ∈ s, μ.real (A i)) ≤ μ.real (⋃ i ∈ s, A i) :=
  (one_sub_exp_neg_one_mul_min_le_one_sub_exp_neg
    (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)).trans
    (h_indep.one_sub_exp_neg_sum_le_measureReal_biUnion hA)

/-- Universal `(1 - Real.exp (-1))` linear-minimum lower bound for a finite-type union
`⋃ i : ι, A i` of mutually independent measurable events on a probability space. -/
theorem iIndepSet.one_sub_exp_neg_one_mul_min_le_measureReal_iUnion {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ i : ι, MeasurableSet (A i)) :
    (1 - Real.exp (-1)) * min 1 (∑ i : ι, μ.real (A i)) ≤ μ.real (⋃ i : ι, A i) := by
  have hunion : (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by
    ext ω
    simp
  rw [hunion]
  exact h_indep.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion fun i _ ↦ hA i

/-- Universal `(1 - Real.exp (-1))` linear-minimum lower bound for a prefix union
`⋃ i ∈ Finset.range N, A i` of mutually independent measurable events on a probability space. -/
theorem iIndepSet.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion_range {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (N : ℕ) (hA : ∀ i < N, MeasurableSet (A i)) :
    (1 - Real.exp (-1)) * min 1 (∑ i ∈ Finset.range N, μ.real (A i)) ≤
      μ.real (⋃ i ∈ Finset.range N, A i) :=
  h_indep.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion
    fun i hi ↦ hA i (Finset.mem_range.mp hi)

/-- Countable `(1 - Real.exp (-1))` linear-minimum union lower bound for a mutually independent
sequence `A : ℕ → Set Ω` of measurable events with summable real probabilities. -/
theorem iIndepSet.one_sub_exp_neg_one_mul_min_le_measureReal_iUnion_nat {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω}
    (h_indep : iIndepSet A μ) (hA : ∀ n : ℕ, MeasurableSet (A n))
    (h_sum : Summable (fun n : ℕ ↦ μ.real (A n))) :
    (1 - Real.exp (-1)) * min 1 (∑' n : ℕ, μ.real (A n)) ≤ μ.real (⋃ n : ℕ, A n) := by
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, μ.real (A n)) atTop
      (𝓝 (∑' n : ℕ, μ.real (A n))) := h_sum.hasSum.tendsto_sum_nat
  have hcont : Continuous (fun t : ℝ ↦ (1 - Real.exp (-1)) * min 1 t) :=
    continuous_const.mul (continuous_const.min continuous_id)
  have hlim_lhs : Tendsto
      (fun N : ℕ ↦ (1 - Real.exp (-1)) * min 1 (∑ n ∈ Finset.range N, μ.real (A n))) atTop
      (𝓝 ((1 - Real.exp (-1)) * min 1 (∑' n : ℕ, μ.real (A n)))) :=
    hcont.continuousAt.tendsto.comp hlim_sum
  refine le_of_tendsto hlim_lhs (Eventually.of_forall fun N ↦ ?_)
  refine (h_indep.one_sub_exp_neg_one_mul_min_le_measureReal_biUnion_range N
    (fun n _ ↦ hA n)).trans ?_
  exact measureReal_mono (iUnion₂_subset fun n _ ↦ subset_iUnion A n) (measure_ne_top μ _)

/-- Countable union of mutually independent measurable events with non-summable real probabilities
has real probability `1`. -/
theorem iIndepSet.measureReal_iUnion_eq_one_of_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (h_indep : iIndepSet A μ)
    (hA : ∀ n : ℕ, MeasurableSet (A n)) (h_div : ¬ Summable (fun n : ℕ ↦ μ.real (A n))) :
    μ.real (⋃ n : ℕ, A n) = 1 := by
  have h_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, μ.real (A n)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp h_div
  have hexp : Tendsto (fun N : ℕ ↦ 1 - Real.exp (-∑ n ∈ Finset.range N, μ.real (A n))) atTop
      (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h_tendsto))
  refine le_antisymm measureReal_le_one (le_of_tendsto hexp (Eventually.of_forall fun N ↦ ?_))
  refine (h_indep.one_sub_exp_neg_sum_le_measureReal_biUnion_range N (fun n _ ↦ hA n)).trans ?_
  exact measureReal_mono (iUnion₂_subset fun n _ ↦ subset_iUnion A n) (measure_ne_top μ _)

/-- Countable union of mutually independent measurable events with non-summable real probabilities
has `ℝ≥0∞`-valued measure `1`. -/
theorem iIndepSet.measure_iUnion_eq_one_of_not_summable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (h_indep : iIndepSet A μ)
    (hA : ∀ n : ℕ, MeasurableSet (A n)) (h_div : ¬ Summable (fun n : ℕ ↦ μ.real (A n))) :
    μ (⋃ n : ℕ, A n) = 1 := by
  rw [← ofReal_measureReal (h := measure_ne_top μ _),
    h_indep.measureReal_iUnion_eq_one_of_not_summable hA h_div, ENNReal.ofReal_one]

end IndependentUnionLowerBounds

section ChungErdosAndFirstBorelCantelli

private lemma sq_sum_indicator_one_eq {Ω ι : Type*} (s : Finset ι) (E : ι → Set Ω) :
    (fun ω ↦ (∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω) ^ 2) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, (E i ∩ E j).indicator (1 : Ω → ℝ) ω := by
  ext ω
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Pi.mul_apply, ← Set.inter_indicator_one]

variable {Ω ι : Type*} [MeasurableSpace Ω]

private lemma integrable_indicator_one {μ : Measure Ω} [IsFiniteMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) :
    Integrable (A.indicator (1 : Ω → ℝ)) μ := by
  exact (integrable_const (1 : ℝ)).indicator hA

/-- On a finite measure space `(Ω, μ)`, the finite event-counting sum
`ω ↦ ∑ i ∈ s, (E i).indicator 1 ω` is Bochner integrable whenever `E i` is measurable for all
`i ∈ s`. -/
theorem integrable_sum_indicator_one (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    Integrable (fun ω ↦ ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω) μ :=
  integrable_finsetSum s fun i hi ↦ integrable_indicator_one (hE i hi)

/-- First moment of the finite event-counting sum on a finite measure space:
`∫ ω, (∑ i ∈ s, (E i).indicator 1 ω) ∂μ = ∑ i ∈ s, μ.real (E i)`. -/
theorem _root_.PaperLib.ProbabilityTheory.integral_sum_indicator_one (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    ∫ ω, (∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω) ∂μ = ∑ i ∈ s, μ.real (E i) := by
  rw [integral_finsetSum s fun i hi ↦ integrable_indicator_one (hE i hi)]
  exact Finset.sum_congr rfl fun i hi ↦ integral_indicator_one (hE i hi)

/-- On a finite measure space `(Ω, μ)`, the squared event-counting sum
`ω ↦ (∑ i ∈ s, (E i).indicator 1 ω) ^ 2` is Bochner integrable whenever `E i` is measurable for
all `i ∈ s`. -/
theorem integrable_sq_sum_indicator_one (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    Integrable (fun ω ↦ (∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω) ^ 2) μ := by
  rw [sq_sum_indicator_one_eq s E]
  exact integrable_finsetSum s fun i hi ↦ integrable_finsetSum s fun j hj ↦
    integrable_indicator_one ((hE i hi).inter (hE j hj))

/-- Second moment of the finite event-counting sum on a finite measure space:
`∫ ω, (∑ i ∈ s, (E i).indicator 1 ω) ^ 2 ∂μ = ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)`. -/
theorem integral_sq_sum_indicator_one (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    ∫ ω, (∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω) ^ 2 ∂μ =
      ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
  rw [sq_sum_indicator_one_eq s E,
    integral_finsetSum s (fun i hi ↦ integrable_finsetSum s fun j hj ↦
    integrable_indicator_one ((hE i hi).inter (hE j hj)))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s (fun j hj ↦ integrable_indicator_one ((hE i hi).inter (hE j hj)))]
  exact Finset.sum_congr rfl fun j hj ↦ integral_indicator_one ((hE i hi).inter (hE j hj))

/-- Unconditional product form of the finite Chung–Erdős inequality in real measure on a finite
measure space:
`(∑ i ∈ s, μ.real (E i)) ^ 2 ≤ μ.real (⋃ i ∈ s, E i) * ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)`. -/
theorem sq_sum_measureReal_le_measureReal_biUnion_mul (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    (∑ i ∈ s, μ.real (E i)) ^ 2 ≤
      μ.real (⋃ i ∈ s, E i) * ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
  set U := ⋃ i ∈ s, E i
  set a := ∑ i ∈ s, μ.real (E i)
  set b := μ.real U
  let f : Ω → ℝ := fun ω ↦ ∑ i ∈ s, (E i).indicator (1 : Ω → ℝ) ω
  let u : Ω → ℝ := U.indicator (1 : Ω → ℝ)
  have hU : MeasurableSet U := s.measurableSet_biUnion hE
  by_cases hb : b = 0
  · have ha : a = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm
      ((measureReal_mono (subset_biUnion_of_mem (u := E) hi) (measure_ne_top μ U)).trans_eq hb)
      measureReal_nonneg
    simp [ha, hb]
  · have hb_pos : 0 < b := lt_of_le_of_ne measureReal_nonneg (Ne.symm hb)
    have h1 : ∀ ω, u ω * f ω = f ω := fun ω ↦ by
      simp only [u, f, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Pi.mul_apply, ← Set.inter_indicator_one,
        inter_eq_self_of_subset_right fun x hx ↦ mem_iUnion₂.mpr ⟨i, hi, hx⟩]
    have h_ident : (fun ω ↦ u ω * (b * f ω - a) ^ 2) =
        fun ω ↦ (b ^ 2 * f ω ^ 2 - 2 * a * b * f ω) + a ^ 2 * u ω := by
      ext ω
      calc u ω * (b * f ω - a) ^ 2
          = b ^ 2 * (u ω * f ω) * f ω - 2 * a * b * (u ω * f ω) + a ^ 2 * u ω := by ring
        _ = (b ^ 2 * f ω ^ 2 - 2 * a * b * f ω) + a ^ 2 * u ω := by rw [h1 ω]; ring
    have h_nonneg : 0 ≤ ∫ ω, u ω * (b * f ω - a) ^ 2 ∂μ :=
      integral_nonneg fun ω ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (sq_nonneg _)
    have h_int1 : Integrable (fun ω ↦ b ^ 2 * f ω ^ 2) μ :=
      (integrable_sq_sum_indicator_one μ s E hE).const_mul (b ^ 2)
    have h_int2 : Integrable (fun ω ↦ 2 * a * b * f ω) μ :=
      (integrable_sum_indicator_one μ s E hE).const_mul (2 * a * b)
    have h_int3 : Integrable (fun ω ↦ a ^ 2 * u ω) μ :=
      (integrable_indicator_one hU).const_mul (a ^ 2)
    have h_int12 : Integrable (fun ω ↦ b ^ 2 * f ω ^ 2 - 2 * a * b * f ω) μ := h_int1.sub h_int2
    have hu_int : ∫ ω, u ω ∂μ = b := integral_indicator_one hU
    rw [h_ident, integral_add h_int12 h_int3, integral_sub h_int1 h_int2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_sq_sum_indicator_one μ s E hE,
      PaperLib.ProbabilityTheory.integral_sum_indicator_one μ s E hE, hu_int]
      at h_nonneg
    nlinarith

/-- Unconditional product form of the finite Chung–Erdős inequality in `ℝ≥0∞` on a finite measure
space: `(∑ i ∈ s, μ (E i)) ^ 2 ≤ μ (⋃ i ∈ s, E i) * ∑ i ∈ s, ∑ j ∈ s, μ (E i ∩ E j)`. -/
theorem sq_sum_measure_le_measure_biUnion_mul (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i)) :
    (∑ i ∈ s, μ (E i)) ^ 2 ≤ μ (⋃ i ∈ s, E i) * ∑ i ∈ s, ∑ j ∈ s, μ (E i ∩ E j) := by
  have h_real := ENNReal.ofReal_le_ofReal (sq_sum_measureReal_le_measureReal_biUnion_mul μ s E hE)
  have h_lhs : ENNReal.ofReal ((∑ i ∈ s, μ.real (E i)) ^ 2) = (∑ i ∈ s, μ (E i)) ^ 2 := by
    rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ ↦ ofReal_measureReal)
  have h_rhs : ENNReal.ofReal (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) =
      ∑ i ∈ s, ∑ j ∈ s, μ (E i ∩ E j) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    exact Finset.sum_congr rfl fun j _ ↦ ofReal_measureReal
  rwa [h_lhs, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal (h := measure_ne_top μ _),
    h_rhs] at h_real

/-- Ratio form of the finite Chung–Erdős inequality on a finite measure space, explicitly guarded
by positivity of the pair-correlation sum `0 < ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)`. -/
theorem div_le_measureReal_biUnion_of_sum_inter_pos (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hpos : 0 < ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) :
    (∑ i ∈ s, μ.real (E i)) ^ 2 / (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) ≤
      μ.real (⋃ i ∈ s, E i) :=
  (div_le_iff₀ hpos).mpr (sq_sum_measureReal_le_measureReal_biUnion_mul μ s E hE)

/-- Ratio form of the finite Chung–Erdős inequality on a finite measure space, guarded by
positivity of the first-moment sum `0 < ∑ i ∈ s, μ.real (E i)`. -/
theorem div_le_measureReal_biUnion_of_sum_pos (μ : Measure Ω) [IsFiniteMeasure μ]
    (s : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ s, MeasurableSet (E i))
    (hpos : 0 < ∑ i ∈ s, μ.real (E i)) :
    (∑ i ∈ s, μ.real (E i)) ^ 2 / (∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j)) ≤
      μ.real (⋃ i ∈ s, E i) := by
  classical
  have hdiag : ∑ i ∈ s, μ.real (E i) ≤ ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hsingle : μ.real (E i ∩ E i) ≤ ∑ j ∈ s, μ.real (E i ∩ E j) :=
      Finset.single_le_sum (f := fun j ↦ μ.real (E i ∩ E j)) (fun _ _ ↦ measureReal_nonneg) hi
    rwa [Set.inter_self] at hsingle
  exact div_le_measureReal_biUnion_of_sum_inter_pos μ s E hE (hpos.trans_le hdiag)

/-- On a finite measure space `(Ω, μ)`, the extended-real series `∑' i, μ (E i)` is finite if and
only if the real series `fun i ↦ μ.real (E i)` is summable. -/
theorem tsum_measure_ne_top_iff_summable_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    (E : ι → Set Ω) :
    (∑' i, μ (E i)) ≠ ∞ ↔ Summable (fun i ↦ μ.real (E i)) := by
  refine ⟨fun h ↦ ENNReal.summable_toReal h, fun h ↦ ?_⟩
  simpa [ofReal_measureReal] using h.tsum_ofReal_ne_top

/-- On a finite measure space `(Ω, μ)`, the extended-real series `∑' i, μ (E i)` diverges to `∞`
if and only if `fun i ↦ μ.real (E i)` is not summable. -/
theorem tsum_measure_eq_top_iff_not_summable_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    (E : ι → Set Ω) :
    (∑' i, μ (E i)) = ∞ ↔ ¬ Summable (fun i ↦ μ.real (E i)) := by
  rw [← not_iff_not, not_not]
  exact tsum_measure_ne_top_iff_summable_measureReal E

/-- Countable union of mutually independent measurable events with `(∑' n, μ (A n)) = ∞` on a
probability space has measure `1`. -/
theorem iIndepSet.measure_iUnion_eq_one_of_tsum_eq_top {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A : ℕ → Set Ω} (h_indep : iIndepSet A μ) (hA : ∀ n : ℕ, MeasurableSet (A n))
    (h_div : (∑' n : ℕ, μ (A n)) = ∞) :
    μ (⋃ n : ℕ, A n) = 1 :=
  h_indep.measure_iUnion_eq_one_of_not_summable hA
    ((tsum_measure_eq_top_iff_not_summable_measureReal A).mp h_div)

/-- Countable union of mutually independent measurable events with `(∑' n, μ (A n)) = ∞` on a
probability space has real probability `1`. -/
theorem iIndepSet.measureReal_iUnion_eq_one_of_tsum_eq_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A : ℕ → Set Ω} (h_indep : iIndepSet A μ)
    (hA : ∀ n : ℕ, MeasurableSet (A n)) (h_div : (∑' n : ℕ, μ (A n)) = ∞) :
    μ.real (⋃ n : ℕ, A n) = 1 :=
  h_indep.measureReal_iUnion_eq_one_of_not_summable hA
    ((tsum_measure_eq_top_iff_not_summable_measureReal A).mp h_div)

/-- First Borel–Cantelli lemma under real-measure summability on a finite measure space: if
`fun n ↦ μ.real (E n)` is summable, then `μ (limsup E atTop) = 0`. -/
theorem measure_limsup_eq_zero_of_summable_measureReal {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hsum : Summable (fun n ↦ μ.real (E n))) :
    μ (limsup E atTop) = 0 :=
  measure_limsup_atTop_eq_zero ((tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum)

/-- First Borel–Cantelli lemma in real measure on a finite measure space: if
`fun n ↦ μ.real (E n)` is summable, then `μ.real (limsup E atTop) = 0`. -/
theorem measureReal_limsup_eq_zero_of_summable {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hsum : Summable (fun n ↦ μ.real (E n))) :
    μ.real (limsup E atTop) = 0 :=
  (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr
    (measure_limsup_eq_zero_of_summable_measureReal hsum)

end ChungErdosAndFirstBorelCantelli

section ErdosRenyiKochenStone

variable {Ω ι κ : Type*} [MeasurableSpace Ω]

/-- Upward monotonicity of `ProbabilityTheory.IsPairwiseQuasiIndepSet` in the constant
`C₁ ≤ C₂`. -/
theorem IsPairwiseQuasiIndepSet.mono {μ : Measure Ω} [IsFiniteMeasure μ] {C₁ C₂ : ℝ}
    {E : ι → Set Ω} (h : IsPairwiseQuasiIndepSet μ C₁ E) (hC : C₁ ≤ C₂) :
    IsPairwiseQuasiIndepSet μ C₂ E := by
  rw [isPairwiseQuasiIndepSet_iff] at h ⊢
  intro i j hij
  exact (h hij).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC measureReal_nonneg) measureReal_nonneg)

/-- Preservation of `ProbabilityTheory.IsPairwiseQuasiIndepSet` under injective reindexing
`φ : κ → ι`. -/
theorem IsPairwiseQuasiIndepSet.comp_injective {μ : Measure Ω} [IsFiniteMeasure μ] {C : ℝ}
    {E : ι → Set Ω} (h : IsPairwiseQuasiIndepSet μ C E) {φ : κ → ι}
    (hφ : Function.Injective φ) :
    IsPairwiseQuasiIndepSet μ C (fun k ↦ E (φ k)) :=
  fun _ _ hij ↦ h (hφ.ne hij)

/-- Bijective reindexing invariance of `ProbabilityTheory.IsPairwiseQuasiIndepSet` along an
equivalence `e : κ ≃ ι`. -/
theorem IsPairwiseQuasiIndepSet.comp_equiv {μ : Measure Ω} [IsFiniteMeasure μ] {C : ℝ}
    {E : ι → Set Ω} (e : κ ≃ ι) :
    IsPairwiseQuasiIndepSet μ C (fun k ↦ E (e k)) ↔ IsPairwiseQuasiIndepSet μ C E :=
  ⟨fun h ↦ by
    simpa only [Equiv.apply_symm_apply] using h.comp_injective e.symm.injective,
    fun h ↦ h.comp_injective e.injective⟩

/-- Every pairwise independent family of events on a finite measure space is pairwise
quasi-independent with any constant `C ≥ 1`. -/
theorem isPairwiseQuasiIndepSet_of_pairwise_indepSet {μ : Measure Ω} [IsFiniteMeasure μ] {C : ℝ}
    {E : ι → Set Ω} (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ)) (hC : 1 ≤ C) :
    IsPairwiseQuasiIndepSet μ C E := by
  rw [isPairwiseQuasiIndepSet_iff]
  intro i j hij
  calc μ.real (E i ∩ E j)
      = μ.real (E i) * μ.real (E j) := by
          simp only [measureReal_def, (hIndep hij).measure_inter_eq_mul, ENNReal.toReal_mul]
    _ = 1 * μ.real (E i) * μ.real (E j) := by ring
    _ ≤ C * μ.real (E i) * μ.real (E j) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC measureReal_nonneg) measureReal_nonneg

/-- On the nontrivial two-point space `Bool` equipped with the fair Bernoulli probability measure
`bernoulliMeasure true false ⟨1 / 2, _⟩`, the constant sequence `E n = {true}` is pairwise
quasi-independent with constant `C = 2`. -/
theorem isPairwiseQuasiIndepSet_two_const_true :
    IsPairwiseQuasiIndepSet (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) 2
      (fun _ : ℕ ↦ ({true} : Set Bool)) := by
  rw [isPairwiseQuasiIndepSet_iff]
  intro i j _
  have hval :
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool) = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (mem_singleton true) (by decide)
  rw [Set.inter_self, hval]
  norm_num

/-- On the nontrivial two-point space `Bool` equipped with the fair Bernoulli probability measure
`bernoulliMeasure true false ⟨1 / 2, _⟩`, the constant sequence `E n = {true}` fails pairwise
quasi-independence with constant `C = 1`. -/
theorem not_isPairwiseQuasiIndepSet_one_const_true :
    ¬ IsPairwiseQuasiIndepSet (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩) 1
      (fun _ : ℕ ↦ ({true} : Set Bool)) := by
  intro h
  have h01 := h (by decide : (0 : ℕ) ≠ 1)
  have hval :
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool) = 1 / 2 :=
    bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
      (measurableSet_singleton true) (mem_singleton true) (by decide)
  rw [Set.inter_self, hval] at h01
  norm_num at h01

/-- Non-vacuity witness on the nontrivial carrier `Bool`: there exist a probability measure `μ`
and a sequence of events `E : ℕ → Set Bool` with positive measure that satisfy
`IsPairwiseQuasiIndepSet μ 2 E`. -/
theorem exists_isPairwiseQuasiIndepSet :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (E : ℕ → Set Bool),
      (∀ n, 0 < μ.real (E n)) ∧ IsPairwiseQuasiIndepSet μ 2 E := by
  refine ⟨bernoulliMeasure true false ⟨1 / 2, by norm_num⟩, inferInstance,
    fun _ ↦ {true}, fun _ ↦ ?_, isPairwiseQuasiIndepSet_two_const_true⟩
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
    (measurableSet_singleton true) (mem_singleton true) (by decide)]
  norm_num

/-- Non-tautology witness on the nontrivial carrier `Bool`: there exist a probability measure `μ`
and a sequence of events `E : ℕ → Set Bool` that fail `IsPairwiseQuasiIndepSet μ 1 E`. -/
theorem exists_not_isPairwiseQuasiIndepSet :
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (E : ℕ → Set Bool),
      ¬ IsPairwiseQuasiIndepSet μ 1 E :=
  ⟨bernoulliMeasure true false ⟨1 / 2, by norm_num⟩, inferInstance,
    fun _ ↦ {true}, not_isPairwiseQuasiIndepSet_one_const_true⟩

/-- Finite pair-correlation bound under `ProbabilityTheory.IsPairwiseQuasiIndepSet` with `0 ≤ C`:
`∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) ≤ ∑ i ∈ s, μ.real (E i) + C * (∑ i ∈ s, μ.real (E i)) ^ 2`.
-/
theorem sum_measureReal_inter_le_of_isPairwiseQuasiIndepSet {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : ℝ} {E : ι → Set Ω} (s : Finset ι) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 ≤ C) :
    ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) ≤
      (∑ i ∈ s, μ.real (E i)) + C * (∑ i ∈ s, μ.real (E i)) ^ 2 := by
  classical
  refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum
    (g := fun j ↦ (if i = j then μ.real (E i) else 0) + C * μ.real (E i) * μ.real (E j))
    fun j _ ↦ ?_).trans_eq ?_
  · by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Set.inter_self]
      have hnonneg : 0 ≤ C * μ.real (E i) * μ.real (E i) := by positivity
      linarith
    · simp only [hij, ↓reduceIte, zero_add]
      exact hQI hij
  · simp only [Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ by simp [hi]) ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Finset.mul_sum, mul_assoc]

private lemma measure_limsup_eq_iInf_biUnion {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    μ (limsup E atTop) = ⨅ m : ℕ, μ (⋃ n ≥ m, E n) := by
  rw [limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion]
  exact Antitone.measure_iInter
    (fun _ _ hm ↦ iUnion₂_mono' fun n hn ↦ ⟨n, hm.trans hn, Subset.rfl⟩)
    (fun _ ↦ (MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE n).nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩

private lemma le_measureReal_limsup_of_forall_le_biUnion {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ}
    (hc : ∀ m : ℕ, c ≤ μ.real (⋃ n ≥ m, E n)) :
    c ≤ μ.real (limsup E atTop) := by
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _),
    measure_limsup_eq_iInf_biUnion hE]
  refine le_iInf fun m ↦ ?_
  rw [← ofReal_measureReal (h := measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (hc m)

/-- Tail-union lower bound `C⁻¹ ≤ μ.real (⋃ n ≥ m, E n)` (`0 < C`) under arbitrarily large slice
measure sums with quadratic pair-correlation control on `{m, ..., N - 1}`. -/
theorem inv_le_measureReal_iUnion_ge_of_frequently_correlation_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (hC : 0 < C)
    (m : ℕ) (hcorr : ∀ M : ℝ, ∃ N ≥ m, M ≤ ∑ i ∈ Finset.Ico m N, μ.real (E i) ∧
      ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, μ.real (E i ∩ E j) ≤
        (∑ i ∈ Finset.Ico m N, μ.real (E i)) + C * (∑ i ∈ Finset.Ico m N, μ.real (E i)) ^ 2) :
    C⁻¹ ≤ μ.real (⋃ n ≥ m, E n) := by
  set u : ℝ := μ.real (⋃ n ≥ m, E n)
  by_contra! h_lt
  have h_pos : 0 < 1 - C * u := by
    linarith [(mul_lt_mul_of_pos_left h_lt hC).trans_eq (mul_inv_cancel₀ hC.ne')]
  rcases hcorr ((u + 1) / (1 - C * u)) with ⟨N, _, hA_ge, h_sum2⟩
  set A : ℝ := ∑ i ∈ Finset.Ico m N, μ.real (E i)
  have h_union_le : μ.real (⋃ i ∈ Finset.Ico m N, E i) ≤ u :=
    measureReal_mono (iUnion₂_subset fun i hi ↦
      subset_iUnion₂ (s := fun n (_ : n ≥ m) ↦ E n) i (Finset.mem_Ico.mp hi).1)
      (measure_ne_top μ _)
  have h_pair_nn : 0 ≤ ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, μ.real (E i ∩ E j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have h_ineq : A ^ 2 ≤ u * (A + C * A ^ 2) :=
    (sq_sum_measureReal_le_measureReal_biUnion_mul μ (Finset.Ico m N) E
      fun i _ ↦ hE i).trans ((mul_le_mul_of_nonneg_right h_union_le h_pair_nn).trans
        (mul_le_mul_of_nonneg_left h_sum2 measureReal_nonneg))
  have hu_nn : 0 ≤ u := measureReal_nonneg
  have hM_pos : 0 < (u + 1) / (1 - C * u) := by positivity
  have hA_pos : 0 < A := hM_pos.trans_le hA_ge
  have h_lin : u + 1 ≤ A * (1 - C * u) :=
    (div_mul_cancel₀ (u + 1) h_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hA_ge h_pos.le)
  nlinarith

/-- Erdős–Rényi / Kochen–Stone asymptotic correlation threshold lower bound
`C⁻¹ ≤ μ.real (limsup E atTop)` on a finite measure space (`0 < C`). -/
theorem inv_le_measureReal_limsup_of_frequently_correlation_le {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (hC : 0 < C)
    (hcorr : ∀ (m : ℕ) (M : ℝ), ∃ N ≥ m, M ≤ ∑ i ∈ Finset.Ico m N, μ.real (E i) ∧
      ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, μ.real (E i ∩ E j) ≤
        (∑ i ∈ Finset.Ico m N, μ.real (E i)) + C * (∑ i ∈ Finset.Ico m N, μ.real (E i)) ^ 2) :
    C⁻¹ ≤ μ.real (limsup E atTop) :=
  le_measureReal_limsup_of_forall_le_biUnion hE fun m ↦
    inv_le_measureReal_iUnion_ge_of_frequently_correlation_le hE hC m (hcorr m)

/-- Positivity `0 < μ (limsup E atTop)` under the asymptotic correlation threshold hypothesis
(`0 < C`) on a finite measure space. -/
theorem measure_limsup_pos_of_frequently_correlation_le {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (hC : 0 < C)
    (hcorr : ∀ (m : ℕ) (M : ℝ), ∃ N ≥ m, M ≤ ∑ i ∈ Finset.Ico m N, μ.real (E i) ∧
      ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, μ.real (E i ∩ E j) ≤
        (∑ i ∈ Finset.Ico m N, μ.real (E i)) + C * (∑ i ∈ Finset.Ico m N, μ.real (E i)) ^ 2) :
    0 < μ (limsup E atTop) :=
  (ENNReal.toReal_pos_iff.mp ((inv_pos.mpr hC).trans_le
    (inv_le_measureReal_limsup_of_frequently_correlation_le hE hC hcorr))).1

/-- Tail-union lower bound `C⁻¹ ≤ μ.real (⋃ n ≥ m, E n)` for a `C`-pairwise quasi-independent
sequence of measurable events (`0 < C`) with non-summable real measures. -/
theorem inv_le_measureReal_iUnion_ge_of_isPairwiseQuasiIndepSet {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) (hQI : IsPairwiseQuasiIndepSet μ C E)
    (hC : 0 < C) (m : ℕ) :
    C⁻¹ ≤ μ.real (⋃ n ≥ m, E n) := by
  refine inv_le_measureReal_iUnion_ge_of_frequently_correlation_le hE hC m fun M ↦ ?_
  have h_tendsto : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, μ.real (E i)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  rcases ((h_tendsto.eventually_ge_atTop ((∑ i ∈ Finset.range m, μ.real (E i)) + M)).and
    (eventually_ge_atTop m)).exists with ⟨N, hN_sum, hmN⟩
  exact ⟨N, hmN,
    by linarith [Finset.sum_range_add_sum_Ico (fun i ↦ μ.real (E i)) hmN],
    sum_measureReal_inter_le_of_isPairwiseQuasiIndepSet (Finset.Ico m N) hQI hC.le⟩

/-- Erdős–Rényi / Kochen–Stone quantitative second Borel–Cantelli bound
`C⁻¹ ≤ μ.real (limsup E atTop)` for a `C`-pairwise quasi-independent sequence (`0 < C`) of
measurable events with non-summable real measures. -/
theorem inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) (hQI : IsPairwiseQuasiIndepSet μ C E)
    (hC : 0 < C) :
    C⁻¹ ≤ μ.real (limsup E atTop) :=
  le_measureReal_limsup_of_forall_le_biUnion hE
    (inv_le_measureReal_iUnion_ge_of_isPairwiseQuasiIndepSet hE hdiv hQI hC)

/-- Positivity `0 < μ (limsup E atTop)` for a `C`-pairwise quasi-independent sequence (`0 < C`) of
measurable events with non-summable real measures. -/
theorem measure_limsup_pos_of_isPairwiseQuasiIndepSet {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) (hQI : IsPairwiseQuasiIndepSet μ C E)
    (hC : 0 < C) :
    0 < μ (limsup E atTop) :=
  (ENNReal.toReal_pos_iff.mp ((inv_pos.mpr hC).trans_le
    (inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet hE hdiv hQI hC))).1

/-- Erdős–Rényi / Kochen–Stone bound `C⁻¹ ≤ μ.real (limsup E atTop)` under `(∑' n, μ (E n)) = ∞`
and `C`-pairwise quasi-independence (`0 < C`) on a finite measure space. -/
theorem inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : (∑' n, μ (E n)) = ∞) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 < C) :
    C⁻¹ ≤ μ.real (limsup E atTop) :=
  inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet hE
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv) hQI hC

/-- Positivity `0 < μ (limsup E atTop)` under `(∑' n, μ (E n)) = ∞` and `C`-pairwise
quasi-independence (`0 < C`) on a finite measure space. -/
theorem measure_limsup_pos_of_isPairwiseQuasiIndepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : (∑' n, μ (E n)) = ∞) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 < C) :
    0 < μ (limsup E atTop) :=
  measure_limsup_pos_of_isPairwiseQuasiIndepSet hE
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv) hQI hC

/-- Pairwise independent second Borel–Cantelli theorem in real measure under non-summability: on a
probability space `(Ω, μ)`, if `E : ℕ → Set Ω` are pairwise independent measurable events with
`¬ Summable (fun n ↦ μ.real (E n))`, then `μ.real (limsup E atTop) = 1`. -/
theorem measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    μ.real (limsup E atTop) = 1 := by
  have hQI : IsPairwiseQuasiIndepSet μ 1 E :=
    isPairwiseQuasiIndepSet_of_pairwise_indepSet hIndep le_rfl
  have hge : (1 : ℝ)⁻¹ ≤ μ.real (limsup E atTop) :=
    inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet hE hdiv hQI one_pos
  linarith [measureReal_le_one (μ := μ) (s := limsup E atTop)]

/-- Pairwise independent second Borel–Cantelli theorem in `ℝ≥0∞` under non-summability of real
probabilities on a probability space. -/
theorem measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    μ (limsup E atTop) = 1 := by
  rw [← ofReal_measureReal (h := measure_ne_top μ _),
    measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE hIndep hdiv,
    ENNReal.ofReal_one]

/-- Pairwise independent second Borel–Cantelli theorem on a probability space: if
`E : ℕ → Set Ω` are pairwise independent measurable events with `(∑' n, μ (E n)) = ∞`, then
`μ (limsup E atTop) = 1`. -/
theorem measure_limsup_eq_one_of_pairwise_indepSet {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ)) (hdiv : (∑' n, μ (E n)) = ∞) :
    μ (limsup E atTop) = 1 :=
  measure_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE hIndep
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

/-- Pairwise independent second Borel–Cantelli theorem in real measure on a probability space: if
`E : ℕ → Set Ω` are pairwise independent measurable events with `(∑' n, μ (E n)) = ∞`, then
`μ.real (limsup E atTop) = 1`. -/
theorem measureReal_limsup_eq_one_of_pairwise_indepSet {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ)) (hdiv : (∑' n, μ (E n)) = ∞) :
    μ.real (limsup E atTop) = 1 :=
  measureReal_limsup_eq_one_of_pairwise_indepSet_of_not_summable hE hIndep
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

end ErdosRenyiKochenStone

end ProbabilityTheory
