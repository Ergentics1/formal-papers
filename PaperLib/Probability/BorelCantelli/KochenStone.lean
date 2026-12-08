module

public import PaperLib.Probability.Independence.BorelCantelli

import Mathlib.Algebra.Order.Archimedean.IndicatorCard
import Mathlib.Analysis.PSeries
import TauCeti.Probability.Moments.Chebyshev

/-!
# Exact Kochen–Stone Limsup Formula and Erdős–Rényi Strong Borel–Cantelli Law

This module develops the exact Kochen–Stone correlation-ratio limsup inequality on finite measure
spaces, the Erdős–Rényi strong quantitative Borel–Cantelli law under `1`-pairwise
quasi-independence, and the pairwise-independent Borel–Cantelli extremal limsup law for sequences
of real-valued random variables, together with sharpness and necessity witnesses on `Bool`.

## Main declarations

- `ProbabilityTheory.prefixEventCount`, `ProbabilityTheory.prefixCorrelationRatio`,
  `ProbabilityTheory.limsup_prefixCorrelationRatio_le_measureReal_limsup`,
  `ProbabilityTheory.inv_ofReal_le_measure_limsup_of_isPairwiseQuasiIndepSet`,
  `ProbabilityTheory.integral_sq_prefixEventCount_sub_le`,
  `ProbabilityTheory.tendsto_integral_sq_prefixEventCount_div_sub_one`,
  `ProbabilityTheory.ae_tendsto_prefixEventCount_div_of_isPairwiseQuasiIndepSet`,
  `ProbabilityTheory.ae_isBoundedUnder_and_ereal_limsup_le_of_tsum_ne_top`,
  `ProbabilityTheory.ae_limsup_eq_of_pairwise_indepSet`,
  `ProbabilityTheory.ae_limsup_eq_of_pairwise_indepFun`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace ProbabilityTheory

private lemma tendsto_one_div_natCast_add (c : ℝ) :
    Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + c)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

section EventCountDefs

variable {Ω : Type*}

/-- Prefix occupation count `ω ↦ ∑ k ∈ Finset.range n, (E k).indicator 1 ω` of `E : ℕ → Set Ω`. -/
noncomputable def prefixEventCount (E : ℕ → Set Ω) (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ k ∈ Finset.range n, (E k).indicator (1 : Ω → ℝ) ω

/-- Definitional equality unfolding `ProbabilityTheory.prefixEventCount` as a function `Ω → ℝ`. -/
lemma prefixEventCount_def (E : ℕ → Set Ω) (n : ℕ) :
    prefixEventCount E n = fun ω ↦ ∑ k ∈ Finset.range n, (E k).indicator (1 : Ω → ℝ) ω := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.prefixEventCount`. -/
@[simp, grind =]
lemma prefixEventCount_apply (E : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    prefixEventCount E n ω = ∑ k ∈ Finset.range n, (E k).indicator (1 : Ω → ℝ) ω := by rfl

/-- At horizon `0`, `ProbabilityTheory.prefixEventCount E 0` is identically `0`. -/
@[simp, grind =]
lemma prefixEventCount_zero (E : ℕ → Set Ω) : prefixEventCount E 0 = 0 := by ext ω; simp

/-- One-step recurrence `prefixEventCount E (n + 1) ω = prefixEventCount E n ω + 1_{E n}(ω)`. -/
lemma prefixEventCount_succ (E : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    prefixEventCount E (n + 1) ω = prefixEventCount E n ω + (E n).indicator (1 : Ω → ℝ) ω := by
  simp only [prefixEventCount_apply, Finset.sum_range_succ]

/-- Nonnegativity `0 ≤ prefixEventCount E n ω` for every horizon `n` and sample point `ω`. -/
theorem prefixEventCount_nonneg (E : ℕ → Set Ω) (n : ℕ) (ω : Ω) : 0 ≤ prefixEventCount E n ω :=
  Finset.sum_nonneg fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) ω

/-- Horizon upper bound `prefixEventCount E n ω ≤ n`. -/
theorem prefixEventCount_le_natCast (E : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    prefixEventCount E n ω ≤ n := by
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun k _ ↦ ?_).trans_eq (by simp)
  by_cases h : ω ∈ E k <;> simp [h]

/-- Stepwise monotonicity `prefixEventCount E n ω ≤ prefixEventCount E (n + 1) ω`. -/
theorem prefixEventCount_le_succ (E : ℕ → Set Ω) (n : ℕ) (ω : Ω) :
    prefixEventCount E n ω ≤ prefixEventCount E (n + 1) ω :=
  (prefixEventCount_succ E n ω).symm ▸
    le_add_of_nonneg_right (indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

/-- Monotonicity of `n ↦ prefixEventCount E n ω` on `ℕ` for every `ω : Ω`. -/
theorem monotone_prefixEventCount (E : ℕ → Set Ω) (ω : Ω) :
    Monotone (fun n ↦ prefixEventCount E n ω) :=
  monotone_nat_of_le_succ fun n ↦ prefixEventCount_le_succ E n ω

/-- Set-level occupation-count characterization of `limsup E atTop`. -/
theorem limsup_eq_setOf_tendsto_prefixEventCount (E : ℕ → Set Ω) :
    limsup E atTop = {ω | Tendsto (fun n ↦ prefixEventCount E n ω) atTop atTop} :=
  Set.limsup_eq_tendsto_sum_indicator_atTop (r := (1 : ℝ)) zero_lt_one E

/-- Pointwise divergence characterization of `ω ∈ limsup E atTop` via `prefixEventCount`. -/
theorem mem_limsup_iff_tendsto_prefixEventCount (E : ℕ → Set Ω) (ω : Ω) :
    ω ∈ limsup E atTop ↔ Tendsto (fun n ↦ prefixEventCount E n ω) atTop atTop := by
  rw [limsup_eq_setOf_tendsto_prefixEventCount]; rfl

end EventCountDefs

section CorrelationRatioAndKochenStone

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Bochner integrability of `prefixEventCount E n` on a finite measure space. -/
theorem integrable_prefixEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {n : ℕ}
    (hE : ∀ k < n, MeasurableSet (E k)) : Integrable (prefixEventCount E n) μ := by
  rw [prefixEventCount_def]
  exact integrable_sum_indicator_one μ (Finset.range n) E fun k hk ↦ hE k (Finset.mem_range.mp hk)

/-- First moment `∫ ω, prefixEventCount E n ω ∂μ = ∑ k < n, μ.real (E k)`. -/
theorem integral_prefixEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {n : ℕ}
    (hE : ∀ k < n, MeasurableSet (E k)) :
    ∫ ω, prefixEventCount E n ω ∂μ = ∑ k ∈ Finset.range n, μ.real (E k) := by
  simp only [prefixEventCount_apply]
  exact PaperLib.ProbabilityTheory.integral_sum_indicator_one μ (Finset.range n) E
    fun k hk ↦ hE k (Finset.mem_range.mp hk)

/-- Bochner integrability of `(prefixEventCount E n ·) ^ 2` on a finite measure space. -/
theorem integrable_sq_prefixEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {n : ℕ}
    (hE : ∀ k < n, MeasurableSet (E k)) : Integrable (fun ω ↦ (prefixEventCount E n ω) ^ 2) μ := by
  simp only [prefixEventCount_apply]
  exact integrable_sq_sum_indicator_one μ (Finset.range n) E
    fun k hk ↦ hE k (Finset.mem_range.mp hk)

/-- Second moment of `prefixEventCount E n` as the prefix pair-correlation sum. -/
theorem integral_sq_prefixEventCount (μ : Measure Ω) [IsFiniteMeasure μ] {E : ℕ → Set Ω} {n : ℕ}
    (hE : ∀ k < n, MeasurableSet (E k)) :
    ∫ ω, (prefixEventCount E n ω) ^ 2 ∂μ =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, μ.real (E i ∩ E j) := by
  simp only [prefixEventCount_apply]
  exact integral_sq_sum_indicator_one μ (Finset.range n) E
    fun k hk ↦ hE k (Finset.mem_range.mp hk)

/-- *Prefix correlation ratio* `(∑ k < n, μ.real (E k)) ^ 2 / ∑ i < n, ∑ j < n, μ.real (E i ∩ E j)`
on a finite measure space (`[IsFiniteMeasure μ]` guards against `μ.real ⊤ = 0`). -/
@[nolint unusedArguments]
noncomputable def prefixCorrelationRatio (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω)
    (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range n, μ.real (E k)) ^ 2 /
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, μ.real (E i ∩ E j)

/-- Definitional equality unfolding `ProbabilityTheory.prefixCorrelationRatio`. -/
lemma prefixCorrelationRatio_def (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω) (n : ℕ) :
    prefixCorrelationRatio μ E n = (∑ k ∈ Finset.range n, μ.real (E k)) ^ 2 /
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, μ.real (E i ∩ E j) := by rfl

/-- At horizon `0`, `ProbabilityTheory.prefixCorrelationRatio μ E 0` equals `0`. -/
@[simp, grind =]
lemma prefixCorrelationRatio_zero (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω) :
    prefixCorrelationRatio μ E 0 = 0 := by simp [prefixCorrelationRatio]

/-- Prefix pair-correlation double sum vanishes iff `∀ k < n, μ.real (E k) = 0`. -/
theorem sum_measureReal_inter_range_eq_zero_iff (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, μ.real (E i ∩ E j) = 0) ↔
      ∀ k < n, μ.real (E k) = 0 := by
  constructor
  · intro h k hk
    have hk_mem : k ∈ Finset.range n := Finset.mem_range.mpr hk
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg).mp h k hk_mem
    have hdiag := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg).mp hrow k hk_mem
    rwa [Set.inter_self] at hdiag
  · exact fun h ↦ Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun _ _ ↦
      le_antisymm ((measureReal_mono Set.inter_subset_left (measure_ne_top μ _)).trans_eq
        (h i (Finset.mem_range.mp hi))) measureReal_nonneg

/-- Vanishing criterion `prefixCorrelationRatio μ E n = 0 ↔ ∀ k < n, μ.real (E k) = 0`. -/
theorem prefixCorrelationRatio_eq_zero_iff (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω)
    (n : ℕ) : prefixCorrelationRatio μ E n = 0 ↔ ∀ k < n, μ.real (E k) = 0 := by
  rw [prefixCorrelationRatio_def, div_eq_zero_iff, sq_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ measureReal_nonneg,
    sum_measureReal_inter_range_eq_zero_iff]
  simp only [Finset.mem_range, or_self]

/-- Nonnegativity `0 ≤ prefixCorrelationRatio μ E n` on any finite measure space. -/
theorem prefixCorrelationRatio_nonneg (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω) (n : ℕ) :
    0 ≤ prefixCorrelationRatio μ E n :=
  div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ measureReal_nonneg)

/-- Finite Chung–Erdős upper bound `prefixCorrelationRatio μ E n ≤ μ.real (⋃ k < n, E k)`. -/
theorem prefixCorrelationRatio_le_measureReal_biUnion (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} {n : ℕ} (hE : ∀ k < n, MeasurableSet (E k)) :
    prefixCorrelationRatio μ E n ≤ μ.real (⋃ k ∈ Finset.range n, E k) := by
  by_cases h0 : ∑ k ∈ Finset.range n, μ.real (E k) = 0
  · rw [prefixCorrelationRatio_def, h0, zero_pow two_ne_zero, zero_div]; exact measureReal_nonneg
  · exact div_le_measureReal_biUnion_of_sum_pos μ (Finset.range n) E
      (fun k hk ↦ hE k (Finset.mem_range.mp hk))
      (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg) (Ne.symm h0))

/-- Global upper bound `prefixCorrelationRatio μ E n ≤ μ.real Set.univ` for measurable events. -/
theorem prefixCorrelationRatio_le_measureReal_univ (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} {n : ℕ} (hE : ∀ k < n, MeasurableSet (E k)) :
    prefixCorrelationRatio μ E n ≤ μ.real Set.univ :=
  (prefixCorrelationRatio_le_measureReal_biUnion μ hE).trans
    (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _))

/-- Boundedness above of `prefixCorrelationRatio μ E` along `atTop` for measurable events. -/
theorem isBoundedUnder_le_prefixCorrelationRatio (μ : Measure Ω) [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) :
    IsBoundedUnder (· ≤ ·) atTop (prefixCorrelationRatio μ E) :=
  ⟨μ.real Set.univ, eventually_map.mpr <|
    Eventually.of_forall fun _ ↦ prefixCorrelationRatio_le_measureReal_univ μ fun k _ ↦ hE k⟩

/-- `prefixCorrelationRatio μ E` is cobounded under eventual upper bounds along `atTop`. -/
theorem isCoboundedUnder_le_prefixCorrelationRatio (μ : Measure Ω) [IsFiniteMeasure μ]
    (E : ℕ → Set Ω) : IsCoboundedUnder (· ≤ ·) atTop (prefixCorrelationRatio μ E) :=
  isCoboundedUnder_le_of_le atTop (prefixCorrelationRatio_nonneg μ E)

private lemma le_measureReal_limsup_of_forall_le_iUnion_ge {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {c : ℝ}
    (hc : ∀ m : ℕ, c ≤ μ.real (⋃ k ≥ m, E k)) : c ≤ μ.real (limsup E atTop) := by
  have h_eq : μ (limsup E atTop) = ⨅ m : ℕ, μ (⋃ k ≥ m, E k) := by
    rw [limsup_eq_iInf_iSup_of_nat]
    simp only [iInf_eq_iInter, iSup_eq_iUnion]
    exact Antitone.measure_iInter
      (fun _ _ hm ↦ iUnion₂_mono' fun k hk ↦ ⟨k, hm.trans hk, Subset.rfl⟩)
      (fun _ ↦ (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hE k).nullMeasurableSet)
      ⟨0, measure_ne_top μ _⟩
  rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _), h_eq]
  refine le_iInf fun m ↦ ?_
  rw [← ofReal_measureReal (h := measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (hc m)

private lemma sum_measureReal_le_sum_inter {μ : Measure Ω} (s : Finset ℕ) (E : ℕ → Set Ω) :
    ∑ i ∈ s, μ.real (E i) ≤ ∑ i ∈ s, ∑ j ∈ s, μ.real (E i ∩ E j) := by
  classical
  refine Finset.sum_le_sum fun i hi ↦ ?_
  simpa only [Set.inter_self] using
    Finset.single_le_sum (f := fun j ↦ μ.real (E i ∩ E j)) (fun _ _ ↦ measureReal_nonneg) hi

private lemma mul_prefixCorrelationRatio_le_measureReal_iUnion_ge {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) {m N : ℕ} (hmN : m ≤ N)
    (hM_lt : ∑ k ∈ Finset.range m, μ.real (E k) < ∑ k ∈ Finset.range N, μ.real (E k)) :
    (1 - (∑ k ∈ Finset.range m, μ.real (E k)) / (∑ k ∈ Finset.range N, μ.real (E k))) ^ 2 *
      prefixCorrelationRatio μ E N ≤ μ.real (⋃ k ≥ m, E k) := by
  set Mm : ℝ := ∑ k ∈ Finset.range m, μ.real (E k)
  set MN : ℝ := ∑ k ∈ Finset.range N, μ.real (E k)
  set Mtail : ℝ := ∑ k ∈ Finset.Ico m N, μ.real (E k)
  set Vtail : ℝ := ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, μ.real (E i ∩ E j)
  set VN : ℝ := ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, μ.real (E i ∩ E j)
  have hsplit : Mm + Mtail = MN := Finset.sum_range_add_sum_Ico (fun k ↦ μ.real (E k)) hmN
  have hMN_ne : MN ≠ 0 := ((Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg).trans_lt hM_lt).ne'
  have hMtail_pos : 0 < Mtail := by linarith
  have h_ident : (1 - Mm / MN) ^ 2 * prefixCorrelationRatio μ E N = Mtail ^ 2 / VN := by
    have hQr : prefixCorrelationRatio μ E N = MN ^ 2 / VN := rfl
    rw [hQr, one_sub_div hMN_ne, show MN - Mm = Mtail by linarith]; field_simp [hMN_ne]
  have hdiag : Mtail ≤ Vtail := sum_measureReal_le_sum_inter (Finset.Ico m N) E
  have hsub : Finset.Ico m N ⊆ Finset.range N :=
    fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  have hV_le : Vtail ≤ VN :=
    (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun _ _ _ ↦ measureReal_nonneg).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  calc (1 - Mm / MN) ^ 2 * prefixCorrelationRatio μ E N
      = Mtail ^ 2 / VN := h_ident
    _ ≤ Mtail ^ 2 / Vtail :=
          div_le_div_of_nonneg_left (sq_nonneg _) (hMtail_pos.trans_le hdiag) hV_le
    _ ≤ μ.real (⋃ k ∈ Finset.Ico m N, E k) :=
          div_le_measureReal_biUnion_of_sum_pos μ (Finset.Ico m N) E (fun k _ ↦ hE k) hMtail_pos
    _ ≤ μ.real (⋃ k ≥ m, E k) :=
          measureReal_mono (iUnion₂_subset fun k hk ↦
            subset_iUnion₂ (s := fun n (_ : n ≥ m) ↦ E n) k (Finset.mem_Ico.mp hk).1)
            (measure_ne_top μ _)

/-- **Exact Kochen–Stone limsup correlation inequality** on a finite measure space under
`¬ Summable (fun n ↦ μ.real (E n))`. -/
theorem limsup_prefixCorrelationRatio_le_measureReal_limsup {μ : Measure Ω} [IsFiniteMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n)) (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) :
    limsup (prefixCorrelationRatio μ E) atTop ≤ μ.real (limsup E atTop) := by
  refine le_measureReal_limsup_of_forall_le_iUnion_ge hE fun m ↦ ?_
  set u : ℝ := μ.real (⋃ k ≥ m, E k)
  let M : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, μ.real (E k)
  have hM_top : Tendsto M atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hfac_lim : Tendsto (fun N ↦ (1 - M m / M N) ^ 2) atTop (𝓝 1) := by
    simpa only [sub_zero, one_pow] using (((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := M m)).div_atTop hM_top)).pow 2)
  have hbound_r : ∀ r : ℕ,
      (1 - 1 / ((r : ℝ) + 2)) * limsup (prefixCorrelationRatio μ E) atTop ≤ u := fun r ↦ by
    set c : ℝ := 1 - 1 / ((r : ℝ) + 2)
    have hc_lt : c < 1 := sub_lt_self 1 (one_div_pos.mpr (by positivity))
    have hc_pos : 0 < c := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)] : (2 : ℝ) ≤ (r : ℝ) + 2)]
    have hev : ∀ᶠ N in atTop, prefixCorrelationRatio μ E N ≤ u / c := by
      filter_upwards [eventually_ge_atTop m, hM_top.eventually_gt_atTop (M m),
        hfac_lim.eventually (Ioi_mem_nhds hc_lt)] with N hmN hM_lt hfac
      exact (le_div_iff₀' hc_pos).mpr
        ((mul_le_mul_of_nonneg_right (le_of_lt hfac) (prefixCorrelationRatio_nonneg μ E N)).trans
          (mul_prefixCorrelationRatio_le_measureReal_iUnion_ge hE hmN hM_lt))
    exact (le_div_iff₀' hc_pos).mp
      (Filter.limsup_le_of_le (isCoboundedUnder_le_prefixCorrelationRatio μ E) hev)
  have hlim_r : Tendsto (fun r : ℕ ↦ (1 - 1 / ((r : ℝ) + 2)) *
      limsup (prefixCorrelationRatio μ E) atTop) atTop
      (𝓝 (limsup (prefixCorrelationRatio μ E) atTop)) := by
    simpa only [sub_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_natCast_add 2)).mul
        (tendsto_const_nhds (x := limsup (prefixCorrelationRatio μ E) atTop))
  exact le_of_tendsto hlim_r (Eventually.of_forall hbound_r)

/-- Exact Kochen–Stone limsup correlation inequality under `(∑' n, μ (E n)) = ∞`. -/
theorem limsup_prefixCorrelationRatio_le_measureReal_limsup_of_tsum_eq_top {μ : Measure Ω}
    [IsFiniteMeasure μ] {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : (∑' n, μ (E n)) = ∞) :
    limsup (prefixCorrelationRatio μ E) atTop ≤ μ.real (limsup E atTop) :=
  limsup_prefixCorrelationRatio_le_measureReal_limsup hE
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

/-- Lower bound `C⁻¹ ≤ limsup (prefixCorrelationRatio μ E) atTop` (`0 < C`). -/
theorem inv_le_limsup_prefixCorrelationRatio_of_isPairwiseQuasiIndepSet {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) (hQI : IsPairwiseQuasiIndepSet μ C E)
    (hC : 0 < C) : C⁻¹ ≤ limsup (prefixCorrelationRatio μ E) atTop := by
  let M : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, μ.real (E k)
  have hM_top : Tendsto M atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hlow_lim : Tendsto (fun N ↦ ((M N)⁻¹ + C)⁻¹) atTop (𝓝 C⁻¹) := by
    simpa only [Function.comp_apply, zero_add] using
      ((tendsto_inv_atTop_zero.comp hM_top).add (tendsto_const_nhds (x := C))).inv₀
        (by linarith : 0 + C ≠ 0)
  have hev : (fun N ↦ ((M N)⁻¹ + C)⁻¹) ≤ᶠ[atTop] prefixCorrelationRatio μ E := by
    filter_upwards [hM_top.eventually_gt_atTop 0] with N hMN_pos
    have hV_le := sum_measureReal_inter_le_of_isPairwiseQuasiIndepSet (Finset.range N) hQI hC.le
    have hdiag : M N ≤ ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, μ.real (E i ∩ E j) :=
      sum_measureReal_le_sum_inter (Finset.range N) E
    have hMN_ne : M N ≠ 0 := hMN_pos.ne'
    have h_eq : ((M N)⁻¹ + C)⁻¹ = M N ^ 2 / (M N + C * M N ^ 2) := by
      have hpos_den : 0 < M N + C * M N ^ 2 := by positivity
      field_simp [hMN_ne, hpos_den.ne']
    rw [h_eq, prefixCorrelationRatio_def]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hMN_pos.trans_le hdiag) hV_le
  rw [← hlow_lim.limsup_eq]
  exact Filter.limsup_le_limsup hev hlow_lim.isCoboundedUnder_le
    (isBoundedUnder_le_prefixCorrelationRatio μ hE)

/-- Extended-real bound `ENNReal.ofReal C⁻¹ ≤ μ (limsup E atTop)` (`0 < C`). -/
theorem ofReal_inv_le_measure_limsup_of_isPairwiseQuasiIndepSet {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 < C) :
    ENNReal.ofReal C⁻¹ ≤ μ (limsup E atTop) :=
  ofReal_measureReal (μ := μ) (h := measure_ne_top μ _) ▸ ENNReal.ofReal_le_ofReal
    (inv_le_measureReal_limsup_of_isPairwiseQuasiIndepSet hE hdiv hQI hC)

/-- Extended-real inverse form `(ENNReal.ofReal C)⁻¹ ≤ μ (limsup E atTop)` (`0 < C`). -/
theorem inv_ofReal_le_measure_limsup_of_isPairwiseQuasiIndepSet {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : ¬ Summable (fun n ↦ μ.real (E n))) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 < C) :
    (ENNReal.ofReal C)⁻¹ ≤ μ (limsup E atTop) :=
  ENNReal.ofReal_inv_of_pos hC ▸
    ofReal_inv_le_measure_limsup_of_isPairwiseQuasiIndepSet hE hdiv hQI hC

/-- Extended-real bound `ENNReal.ofReal C⁻¹ ≤ μ (limsup E atTop)` under `(∑' n, μ (E n)) = ∞`. -/
theorem ofReal_inv_le_measure_limsup_of_isPairwiseQuasiIndepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : (∑' n, μ (E n)) = ∞) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 < C) :
    ENNReal.ofReal C⁻¹ ≤ μ (limsup E atTop) :=
  ofReal_inv_le_measure_limsup_of_isPairwiseQuasiIndepSet hE
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv) hQI hC

/-- Extended-real bound `(ENNReal.ofReal C)⁻¹ ≤ μ (limsup E atTop)` under `(∑' n, μ (E n)) = ∞`. -/
theorem inv_ofReal_le_measure_limsup_of_isPairwiseQuasiIndepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsFiniteMeasure μ] {C : ℝ} {E : ℕ → Set Ω} (hE : ∀ n, MeasurableSet (E n))
    (hdiv : (∑' n, μ (E n)) = ∞) (hQI : IsPairwiseQuasiIndepSet μ C E) (hC : 0 < C) :
    (ENNReal.ofReal C)⁻¹ ≤ μ (limsup E atTop) :=
  inv_ofReal_le_measure_limsup_of_isPairwiseQuasiIndepSet hE
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv) hQI hC

end CorrelationRatioAndKochenStone

section BernoulliSharpness

private lemma bernoulliMeasure_real_singleton_true (p : unitInterval) :
    (bernoulliMeasure true false p).real ({true} : Set Bool) = (p : ℝ) :=
  bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
    (mem_singleton true) (by decide)

/-- On `Bool` under `bernoulliMeasure true false p` (`0 < p`), `prefixCorrelationRatio` is `p`. -/
theorem prefixCorrelationRatio_bernoulliMeasure_const_true (p : unitInterval) (hp : 0 < (p : ℝ))
    {n : ℕ} (hn : 1 ≤ n) : prefixCorrelationRatio (bernoulliMeasure true false p)
      (fun _ : ℕ ↦ ({true} : Set Bool)) n = (p : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  rw [prefixCorrelationRatio_def]
  simp only [Set.inter_self, bernoulliMeasure_real_singleton_true p, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  field_simp [hn_ne, hp.ne']

/-- Sharpness `limsup (prefixCorrelationRatio μ E) atTop = p` on `Bool` for `0 < p`. -/
theorem limsup_prefixCorrelationRatio_bernoulliMeasure_const_true (p : unitInterval)
    (hp : 0 < (p : ℝ)) : limsup (prefixCorrelationRatio (bernoulliMeasure true false p)
      (fun _ : ℕ ↦ ({true} : Set Bool))) atTop = (p : ℝ) :=
  ((tendsto_const_nhds (x := (p : ℝ))).congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
    (prefixCorrelationRatio_bernoulliMeasure_const_true p hp hn).symm)).limsup_eq

/-- Real probability `μ.real (limsup E atTop) = p` for `E n = {true}` under `bernoulliMeasure`. -/
theorem measureReal_limsup_bernoulliMeasure_const_true (p : unitInterval) :
    (bernoulliMeasure true false p).real (limsup (fun _ : ℕ ↦ ({true} : Set Bool)) atTop) =
      (p : ℝ) := by rw [limsup_const, bernoulliMeasure_real_singleton_true]

/-- Pairwise quasi-independence with sharp constant `p⁻¹` for `E n = {true}` on `Bool`. -/
theorem isPairwiseQuasiIndepSet_inv_bernoulliMeasure_const_true (p : unitInterval)
    (hp : 0 < (p : ℝ)) : IsPairwiseQuasiIndepSet (bernoulliMeasure true false p) (p : ℝ)⁻¹
      (fun _ : ℕ ↦ ({true} : Set Bool)) :=
  isPairwiseQuasiIndepSet_iff.mpr fun _ _ _ ↦ by
    rw [Set.inter_self, bernoulliMeasure_real_singleton_true, inv_mul_cancel₀ hp.ne', one_mul]

/-- Sharpness `ENNReal.ofReal ((p : ℝ)⁻¹)⁻¹ = μ (limsup E atTop)` at `C = (p : ℝ)⁻¹` on `Bool`. -/
theorem ofReal_inv_inv_eq_measure_limsup_bernoulliMeasure_const_true (p : unitInterval) :
    ENNReal.ofReal ((p : ℝ)⁻¹)⁻¹ =
      bernoulliMeasure true false p (limsup (fun _ : ℕ ↦ ({true} : Set Bool)) atTop) := by
  rw [inv_inv, ← ofReal_measureReal (h := measure_ne_top _ _),
    measureReal_limsup_bernoulliMeasure_const_true]

/-- Sharpness `(ENNReal.ofReal (p : ℝ)⁻¹)⁻¹ = μ (limsup E atTop)` for `0 < (p : ℝ)` on `Bool`. -/
theorem inv_ofReal_inv_eq_measure_limsup_bernoulliMeasure_const_true (p : unitInterval)
    (hp : 0 < (p : ℝ)) : (ENNReal.ofReal (p : ℝ)⁻¹)⁻¹ =
      bernoulliMeasure true false p (limsup (fun _ : ℕ ↦ ({true} : Set Bool)) atTop) :=
  ENNReal.ofReal_inv_of_pos (inv_pos.mpr hp) ▸
    ofReal_inv_inv_eq_measure_limsup_bernoulliMeasure_const_true p

end BernoulliSharpness

section ErdosRenyiStrong

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma exists_nat_subseq_sq_sandwich {M : ℕ → ℝ} (hM0 : M 0 = 0)
    (hM_step : ∀ n, M (n + 1) - M n ≤ 1) (hM_mono : Monotone M) (hM_top : Tendsto M atTop atTop) :
    ∃ ν : ℕ → ℕ,
      (∀ m : ℕ, 1 ≤ m → 1 ≤ ν m ∧ (m : ℝ) ^ 2 ≤ M (ν m) ∧ M (ν m) < (m : ℝ) ^ 2 + 1) ∧
      (∀ m n : ℕ, 1 ≤ m → (m : ℝ) ^ 2 ≤ M n → ν m ≤ n) ∧
      (∀ m n : ℕ, 1 ≤ m → M n < (m : ℝ) ^ 2 → n < ν m) := by
  classical
  have hex : ∀ m : ℕ, ∃ n, (m : ℝ) ^ 2 ≤ M n :=
    fun m ↦ (hM_top.eventually_ge_atTop ((m : ℝ) ^ 2)).exists
  let ν : ℕ → ℕ := fun m ↦ Nat.find (hex m)
  refine ⟨ν, fun m hm ↦ ?_, fun m n _ hle ↦ Nat.find_min' (hex m) hle, fun m n _ hlt ↦ ?_⟩
  · have hspec : (m : ℝ) ^ 2 ≤ M (ν m) := Nat.find_spec (hex m)
    have hν_pos : 1 ≤ ν m := by
      by_contra! h0
      have hm_cast : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      nlinarith [Nat.lt_one_iff.mp h0 ▸ hspec, hM0]
    have hprev_lt : M (ν m - 1) < (m : ℝ) ^ 2 :=
      lt_of_not_ge (Nat.find_min (hex m) (Nat.sub_one_lt_of_le hν_pos le_rfl))
    have hstep := hM_step (ν m - 1); rw [Nat.sub_add_cancel hν_pos] at hstep
    exact ⟨hν_pos, hspec, by linarith⟩
  · by_contra! hge; linarith [Nat.find_spec (hex m), hM_mono hge]

private lemma floor_sqrt_sq_sandwich {x : ℝ} (hx : 1 ≤ x) :
    (⌊Real.sqrt x⌋₊ : ℝ) ^ 2 ≤ x ∧ x < ((⌊Real.sqrt x⌋₊ + 1 : ℕ) : ℝ) ^ 2 := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hlt : Real.sqrt x < ((⌊Real.sqrt x⌋₊ + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (Real.sqrt x)
  exact ⟨(pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (Real.sqrt_nonneg x)) 2).trans_eq
    (Real.sq_sqrt hx0),
    (Real.sq_sqrt hx0).symm.trans_lt (pow_lt_pow_left₀ hlt (Real.sqrt_nonneg x) two_ne_zero)⟩

private lemma tendsto_div_one_of_subseq_sq_sandwich {S M : ℕ → ℝ} (hS_nn : ∀ n, 0 ≤ S n)
    (hS_mono : Monotone S) (hM_top : Tendsto M atTop atTop) {ν : ℕ → ℕ}
    (hν_bds : ∀ m : ℕ, 1 ≤ m → 1 ≤ ν m ∧ (m : ℝ) ^ 2 ≤ M (ν m) ∧ M (ν m) < (m : ℝ) ^ 2 + 1)
    (hν_le : ∀ m n : ℕ, 1 ≤ m → (m : ℝ) ^ 2 ≤ M n → ν m ≤ n)
    (hν_gt : ∀ m n : ℕ, 1 ≤ m → M n < (m : ℝ) ^ 2 → n < ν m)
    (hlim : Tendsto (fun m ↦ S (ν m) / M (ν m)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ S n / M n) atTop (𝓝 1) := by
  let idx : ℕ → ℕ := fun n ↦ ⌊Real.sqrt (M n)⌋₊
  have hidx_top : Tendsto idx atTop atTop := tendsto_atTop_atTop.mpr fun K ↦ by
    rcases (hM_top.eventually_ge_atTop ((K : ℝ) ^ 2)).exists_forall_of_atTop with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ Nat.le_floor <|
      (Real.sqrt_sq (Nat.cast_nonneg K)).symm.trans_le (Real.sqrt_le_sqrt (hN n hn))⟩
  have h0 : Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfac_lo : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 2) / (((m + 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
    refine (?_ : Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)⁻¹)⁻¹ ^ 2) atTop (𝓝 1)).congr' ?_
    · simpa only [add_zero, inv_one, one_pow] using
        ((((tendsto_const_nhds (x := (1 : ℝ))).add h0).inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)).pow 2)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
      push_cast; field_simp [hm_ne]
  have hfac_hi :
      Tendsto (fun m : ℕ ↦ ((((m + 1 : ℕ) : ℝ) ^ 2 + 1) / ((m : ℝ) ^ 2))) atTop (𝓝 1) := by
    refine (?_ : Tendsto (fun m : ℕ ↦ (1 + (m : ℝ)⁻¹) ^ 2 + ((m : ℝ)⁻¹) ^ 2) atTop (𝓝 1)).congr' ?_
    · simpa only [add_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
        (((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2).add (h0.pow 2)
    · filter_upwards [eventually_ge_atTop 1] with m hm
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm)
      push_cast; field_simp [hm_ne]
  have hlo_lim : Tendsto (fun n ↦ (S (ν (idx n)) / M (ν (idx n))) *
      (((idx n : ℝ) ^ 2) / (((idx n + 1 : ℕ) : ℝ) ^ 2))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, mul_one] using (hlim.comp hidx_top).mul (hfac_lo.comp hidx_top)
  have hhi_lim : Tendsto (fun n ↦ (S (ν (idx n + 1)) / M (ν (idx n + 1))) *
      ((((idx n + 1 : ℕ) : ℝ) ^ 2 + 1) / ((idx n : ℝ) ^ 2))) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, mul_one] using
      (hlim.comp ((tendsto_add_atTop_nat 1).comp hidx_top)).mul (hfac_hi.comp hidx_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hM_top.eventually_ge_atTop 1, hidx_top.eventually_ge_atTop 1] with n hMn1 hm1
    obtain ⟨hk_sq_le, hMn_lt_sq⟩ := floor_sqrt_sq_sandwich hMn1
    set k : ℕ := idx n
    have hMk_ge : (k : ℝ) ^ 2 ≤ M (ν k) := (hν_bds k hm1).2.1
    have hk_sq_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hm1; positivity
    calc (S (ν k) / M (ν k)) * ((k : ℝ) ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)
        = (S (ν k) * ((k : ℝ) ^ 2 / M (ν k))) / ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
      _ ≤ (S (ν k) * 1) / ((k + 1 : ℕ) : ℝ) ^ 2 := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((div_le_one (hk_sq_pos.trans_le hMk_ge)).mpr hMk_ge)
              (hS_nn _)) (by positivity)
      _ ≤ S n / M n := by
            rw [mul_one]
            exact div_le_div₀ (hS_nn n) (hS_mono (hν_le k n hm1 hk_sq_le))
              (zero_lt_one.trans_le hMn1) hMn_lt_sq.le
  · filter_upwards [hM_top.eventually_ge_atTop 1, hidx_top.eventually_ge_atTop 1] with n hMn1 hm1
    obtain ⟨hk_sq_le, hMn_lt_sq⟩ := floor_sqrt_sq_sandwich hMn1
    set k : ℕ := idx n
    have hMk1_bds := hν_bds (k + 1) (Nat.le_add_left 1 k)
    have hk_sq_pos : (0 : ℝ) < (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hm1; positivity
    have hMk1_pos : 0 < M (ν (k + 1)) :=
      (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2).trans_le hMk1_bds.2.1
    calc S n / M n
        ≤ S (ν (k + 1)) / (k : ℝ) ^ 2 :=
          div_le_div₀ (hS_nn _) (hS_mono (hν_gt (k + 1) n (Nat.le_add_left 1 k) hMn_lt_sq).le)
            hk_sq_pos hk_sq_le
      _ = (S (ν (k + 1)) * 1) / (k : ℝ) ^ 2 := by rw [mul_one]
      _ ≤ (S (ν (k + 1)) * ((((k + 1 : ℕ) : ℝ) ^ 2 + 1) / M (ν (k + 1)))) / (k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((one_le_div hMk1_pos).mpr hMk1_bds.2.2.le) (hS_nn _))
              hk_sq_pos.le
      _ = (S (ν (k + 1)) / M (ν (k + 1))) * ((((k + 1 : ℕ) : ℝ) ^ 2 + 1) / (k : ℝ) ^ 2) := by
            ring

/-- Bochner integrability of `ω ↦ (prefixEventCount E n ω - ∑ k < n, μ.real (E k)) ^ 2`. -/
theorem integrable_sq_prefixEventCount_sub {μ : Measure Ω} [IsFiniteMeasure μ] {E : ℕ → Set Ω}
    (hE : ∀ k, MeasurableSet (E k)) (n : ℕ) :
    Integrable (fun ω ↦ (prefixEventCount E n ω - ∑ k ∈ Finset.range n, μ.real (E k)) ^ 2) μ := by
  set M : ℝ := ∑ k ∈ Finset.range n, μ.real (E k)
  have h : (fun ω ↦ (prefixEventCount E n ω - M) ^ 2) =
      fun ω ↦ (prefixEventCount E n ω ^ 2 - 2 * M * prefixEventCount E n ω) + M ^ 2 := by ext; ring
  exact h ▸ (((integrable_sq_prefixEventCount μ fun k _ ↦ hE k).sub
    ((integrable_prefixEventCount μ fun k _ ↦ hE k).const_mul (2 * M))).add (integrable_const _))

/-- **Erdős–Rényi centered second-moment bound** under `IsPairwiseQuasiIndepSet μ 1 E`:
`∫ ω, (prefixEventCount E n ω - ∑ k < n, μ.real (E k)) ^ 2 ∂μ ≤ ∑ k < n, μ.real (E k)`. -/
theorem integral_sq_prefixEventCount_sub_le {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hQI : IsPairwiseQuasiIndepSet μ 1 E) (n : ℕ) :
    ∫ ω, (prefixEventCount E n ω - ∑ k ∈ Finset.range n, μ.real (E k)) ^ 2 ∂μ ≤
      ∑ k ∈ Finset.range n, μ.real (E k) := by
  set M : ℝ := ∑ k ∈ Finset.range n, μ.real (E k)
  have hexpand : (fun ω ↦ (prefixEventCount E n ω - M) ^ 2) =
      fun ω ↦ (prefixEventCount E n ω ^ 2 - 2 * M * prefixEventCount E n ω) + M ^ 2 := by ext; ring
  have hint_sq : Integrable (fun ω ↦ prefixEventCount E n ω ^ 2) μ :=
    integrable_sq_prefixEventCount μ fun k _ ↦ hE k
  have hint_lin : Integrable (fun ω ↦ 2 * M * prefixEventCount E n ω) μ :=
    (integrable_prefixEventCount μ fun k _ ↦ hE k).const_mul (2 * M)
  have hint_diff : Integrable (fun ω ↦ prefixEventCount E n ω ^ 2 - 2 * M * prefixEventCount E n ω)
      μ := hint_sq.sub hint_lin
  rw [hexpand, integral_add hint_diff (integrable_const (M ^ 2)),
    integral_sub hint_sq hint_lin, integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_sq_prefixEventCount μ fun k _ ↦ hE k,
    integral_prefixEventCount μ fun k _ ↦ hE k]
  linarith [sum_measureReal_inter_le_of_isPairwiseQuasiIndepSet (Finset.range n) hQI zero_le_one]

/-- **Erdős–Rényi `L²` ratio convergence** under `IsPairwiseQuasiIndepSet μ 1 E` and
`¬ Summable (fun k ↦ μ.real (E k))`. -/
theorem tendsto_integral_sq_prefixEventCount_div_sub_one {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hQI : IsPairwiseQuasiIndepSet μ 1 E)
    (hdiv : ¬ Summable (fun k ↦ μ.real (E k))) :
    Tendsto (fun n ↦ ∫ ω,
      (prefixEventCount E n ω / (∑ k ∈ Finset.range n, μ.real (E k)) - 1) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  let M : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, μ.real (E k)
  have hM_top : Tendsto M atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
    (tendsto_inv_atTop_zero.comp hM_top)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
  filter_upwards [hM_top.eventually_gt_atTop 0] with n hMn_pos
  have hMn_ne : M n ≠ 0 := hMn_pos.ne'
  have hfun : (fun ω ↦ (prefixEventCount E n ω / M n - 1) ^ 2) =
      fun ω ↦ (M n ^ 2)⁻¹ * (prefixEventCount E n ω - M n) ^ 2 := by ext ω; field_simp [hMn_ne]
  rw [hfun, integral_const_mul]
  calc (M n ^ 2)⁻¹ * ∫ ω, (prefixEventCount E n ω - M n) ^ 2 ∂μ
      ≤ (M n ^ 2)⁻¹ * M n :=
        mul_le_mul_of_nonneg_left (integral_sq_prefixEventCount_sub_le hE hQI n) (by positivity)
    _ = (M n)⁻¹ := by field_simp [hMn_ne]

/-- Erdős–Rényi `L²` ratio convergence under `(∑' k, μ (E k)) = ∞` on a probability space. -/
theorem tendsto_integral_sq_prefixEventCount_div_sub_one_of_tsum_eq_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hQI : IsPairwiseQuasiIndepSet μ 1 E) (hdiv : (∑' k, μ (E k)) = ∞) :
    Tendsto (fun n ↦ ∫ ω,
      (prefixEventCount E n ω / (∑ k ∈ Finset.range n, μ.real (E k)) - 1) ^ 2 ∂μ)
      atTop (𝓝 0) :=
  tendsto_integral_sq_prefixEventCount_div_sub_one hE hQI
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

private lemma ae_tendsto_subseq_prefixEventCount_div {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hQI : IsPairwiseQuasiIndepSet μ 1 E)
    {ν : ℕ → ℕ}
    (hν_ge : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ 2 ≤ ∑ k ∈ Finset.range (ν m), μ.real (E k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun m ↦ prefixEventCount E (ν m) ω /
      ∑ k ∈ Finset.range (ν m), μ.real (E k)) atTop (𝓝 1) := by
  let M : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, μ.real (E k)
  have hall : ∀ r : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ m in atTop,
      |prefixEventCount E (ν m) ω / M (ν m) - 1| < 1 / ((r : ℝ) + 1) := fun r ↦ by
    set η : ℝ := 1 / ((r : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    let B : ℕ → Set Ω := fun m ↦ {ω | η ≤ |prefixEventCount E (ν m) ω / M (ν m) - 1|}
    let g : ℕ → ℝ := fun m ↦ ({0} : Set ℕ).indicator (1 : ℕ → ℝ) m + (η ^ 2)⁻¹ * (1 / (m : ℝ) ^ 2)
    have hB_le : ∀ m : ℕ, μ (B m) ≤ ENNReal.ofReal (g m) := fun m ↦ by
      by_cases hm0 : m = 0
      · subst hm0
        simp only [g, mem_singleton_iff, indicator_of_mem, Pi.one_apply, Nat.cast_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, mul_zero, add_zero,
          ENNReal.ofReal_one]
        exact prob_le_one
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_sq_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1; positivity
        have hM_ge : (m : ℝ) ^ 2 ≤ M (ν m) := hν_ge m hm1
        have hM_pos : 0 < M (ν m) := hm_sq_pos.trans_le hM_ge
        have hsub : B m ⊆ {ω | η * M (ν m) ≤ ‖prefixEventCount E (ν m) ω - M (ν m)‖} := by
          intro ω hω
          change η ≤ |prefixEventCount E (ν m) ω / M (ν m) - 1| at hω
          change η * M (ν m) ≤ ‖prefixEventCount E (ν m) ω - M (ν m)‖
          have hsub_eq : prefixEventCount E (ν m) ω / M (ν m) - 1 =
              (prefixEventCount E (ν m) ω - M (ν m)) / M (ν m) := by field_simp [hM_pos.ne']
          rw [Real.norm_eq_abs]; rw [hsub_eq, abs_div, abs_of_pos hM_pos] at hω
          exact (le_div_iff₀ hM_pos).mp hω
        have hint : Integrable (fun ω ↦ ‖prefixEventCount E (ν m) ω - M (ν m)‖ ^ 2) μ := by
          simpa only [Real.norm_eq_abs, sq_abs] using integrable_sq_prefixEventCount_sub hE (ν m)
        have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq hint (mul_pos hη_pos hM_pos)
        simp only [g, mem_singleton_iff, hm0, not_false_eq_true, indicator_of_notMem, zero_add]
        refine (measure_mono hsub).trans (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
        simp only [Real.norm_eq_abs, sq_abs]
        calc (∫ ω, (prefixEventCount E (ν m) ω - M (ν m)) ^ 2 ∂μ) / (η * M (ν m)) ^ 2
            ≤ M (ν m) / (η * M (ν m)) ^ 2 := div_le_div_of_nonneg_right
                (integral_sq_prefixEventCount_sub_le hE hQI (ν m)) (by positivity)
          _ = (η ^ 2)⁻¹ * (1 / M (ν m)) := by field_simp [hη_pos.ne', hM_pos.ne']
          _ ≤ (η ^ 2)⁻¹ * (1 / (m : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hm_sq_pos hM_ge) (by positivity)
    have hg_sum : Summable g :=
      (summable_of_ne_finset_zero (s := {0}) fun m hm ↦
        indicator_of_notMem (Finset.notMem_singleton.mp hm) _).add
        ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (η ^ 2)⁻¹)
    filter_upwards [ae_eventually_notMem
      (ne_top_of_le_ne_top hg_sum.tsum_ofReal_ne_top (tsum_le_tsum hB_le))] with ω hω
    exact hω.mono fun _ hm ↦ lt_of_not_ge hm
  filter_upwards [ae_all_iff.mpr hall] with ω hω
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hε
  rcases (hω r).exists_forall_of_atTop with ⟨N, hN⟩
  exact ⟨N, fun m hm ↦ by simpa [Real.dist_eq] using (hN m hm).trans hr⟩

/-- **Erdős–Rényi strong quantitative Borel–Cantelli law** under `IsPairwiseQuasiIndepSet μ 1 E`
and `¬ Summable (fun k ↦ μ.real (E k))`. -/
theorem ae_tendsto_prefixEventCount_div_of_isPairwiseQuasiIndepSet {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hQI : IsPairwiseQuasiIndepSet μ 1 E) (hdiv : ¬ Summable (fun k ↦ μ.real (E k))) : ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ prefixEventCount E n ω / ∑ k ∈ Finset.range n, μ.real (E k)) atTop (𝓝 1) := by
  let M : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, μ.real (E k)
  have hM_top : Tendsto M atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun n ↦ by
    simp only [M, Finset.sum_range_succ, le_add_iff_nonneg_right, measureReal_nonneg]
  have hM_step : ∀ n, M (n + 1) - M n ≤ 1 := fun n ↦ by
    simp only [M, Finset.sum_range_succ, add_sub_cancel_left]; exact measureReal_le_one
  rcases exists_nat_subseq_sq_sandwich (by simp [M]) hM_step hM_mono hM_top with
    ⟨ν, hν_bds, hν_le, hν_gt⟩
  filter_upwards [ae_tendsto_subseq_prefixEventCount_div hE hQI
    fun m hm ↦ (hν_bds m hm).2.1] with ω hω
  exact tendsto_div_one_of_subseq_sq_sandwich (fun n ↦ prefixEventCount_nonneg E n ω)
    (monotone_prefixEventCount E ω) hM_top hν_bds hν_le hν_gt hω

/-- Erdős–Rényi almost-sure ratio law under `(∑' k, μ (E k)) = ∞` and `1`-quasi-independence. -/
theorem ae_tendsto_prefixEventCount_div_of_isPairwiseQuasiIndepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hQI : IsPairwiseQuasiIndepSet μ 1 E) (hdiv : (∑' k, μ (E k)) = ∞) : ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ prefixEventCount E n ω / ∑ k ∈ Finset.range n, μ.real (E k)) atTop (𝓝 1) :=
  ae_tendsto_prefixEventCount_div_of_isPairwiseQuasiIndepSet hE hQI
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

/-- Erdős–Rényi almost-sure ratio law for pairwise independent events (`¬ Summable`). -/
theorem ae_tendsto_prefixEventCount_div_of_pairwise_indepSet {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ))
    (hdiv : ¬ Summable (fun k ↦ μ.real (E k))) : ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ prefixEventCount E n ω / ∑ k ∈ Finset.range n, μ.real (E k)) atTop (𝓝 1) :=
  ae_tendsto_prefixEventCount_div_of_isPairwiseQuasiIndepSet hE
    (isPairwiseQuasiIndepSet_of_pairwise_indepSet hIndep le_rfl) hdiv

/-- Erdős–Rényi almost-sure ratio law for pairwise independent events (`∑' k, μ (E k) = ∞`). -/
theorem ae_tendsto_prefixEventCount_div_of_pairwise_indepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hIndep : Pairwise (fun i j ↦ IndepSet (E i) (E j) μ)) (hdiv : (∑' k, μ (E k)) = ∞) : ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ prefixEventCount E n ω / ∑ k ∈ Finset.range n, μ.real (E k)) atTop (𝓝 1) :=
  ae_tendsto_prefixEventCount_div_of_pairwise_indepSet hE hIndep
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

/-- Erdős–Rényi almost-sure ratio law for mutually independent events (`¬ Summable`). -/
theorem ae_tendsto_prefixEventCount_div_of_iIndepSet {μ : Measure Ω} [IsProbabilityMeasure μ]
    {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) (hIndep : iIndepSet E μ)
    (hdiv : ¬ Summable (fun k ↦ μ.real (E k))) : ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ prefixEventCount E n ω / ∑ k ∈ Finset.range n, μ.real (E k)) atTop (𝓝 1) :=
  ae_tendsto_prefixEventCount_div_of_pairwise_indepSet hE
    (fun _ _ hij ↦ (IndepSet_iff_Indep _ _ μ).mpr
      (((iIndepSet_iff_iIndep E μ).mp hIndep).indep hij)) hdiv

/-- Erdős–Rényi almost-sure ratio law for mutually independent events (`∑' k, μ (E k) = ∞`). -/
theorem ae_tendsto_prefixEventCount_div_of_iIndepSet_of_tsum_eq_top {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k))
    (hIndep : iIndepSet E μ) (hdiv : (∑' k, μ (E k)) = ∞) : ∀ᵐ ω ∂μ,
    Tendsto (fun n ↦ prefixEventCount E n ω / ∑ k ∈ Finset.range n, μ.real (E k)) atTop (𝓝 1) :=
  ae_tendsto_prefixEventCount_div_of_iIndepSet hE hIndep
    ((tsum_measure_eq_top_iff_not_summable_measureReal E).mp hdiv)

end ErdosRenyiStrong

section ErdosRenyiCounterexample

/-- Non-summability of real probabilities for `E k = {true}` under fair `bernoulliMeasure`. -/
theorem not_summable_measureReal_bernoulliMeasure_half_const_true :
    ¬ Summable (fun _ : ℕ ↦
      (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool)) := by
  rw [bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
    (measurableSet_singleton true) (mem_singleton true) (by decide), summable_const_iff]
  norm_num

/-- Under fair `bernoulliMeasure` with `E k = {true}`, the occupation ratio is `2` or `0`. -/
theorem prefixEventCount_div_bernoulliMeasure_half_const_true {n : ℕ} (hn : 1 ≤ n) :
    prefixEventCount (fun _ : ℕ ↦ ({true} : Set Bool)) n true /
      (∑ _ ∈ Finset.range n,
        (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool)) = 2 ∧
    prefixEventCount (fun _ : ℕ ↦ ({true} : Set Bool)) n false /
      (∑ _ ∈ Finset.range n,
        (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool)) = 0 := by
  have hval := bernoulliMeasure_real_apply_of_mem_of_notMem ⟨1 / 2, by norm_num⟩
    (measurableSet_singleton true) (mem_singleton true) (by decide : false ∉ ({true} : Set Bool))
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
  refine ⟨?_, by simp [prefixEventCount_apply, (by decide : false ∉ ({true} : Set Bool))]⟩
  simp only [prefixEventCount_apply, mem_singleton_iff, indicator_of_mem, Pi.one_apply,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hval]
  field_simp [hn_ne]

/-- Necessity of `C = 1`: under fair `bernoulliMeasure`, `E k = {true}` has empty `→ 1` locus. -/
theorem setOf_tendsto_prefixEventCount_div_bernoulliMeasure_half_eq_empty :
    {ω : Bool | Tendsto (fun n ↦
      prefixEventCount (fun _ : ℕ ↦ ({true} : Set Bool)) n ω /
        ∑ _ ∈ Finset.range n,
          (bernoulliMeasure true false ⟨1 / 2, by norm_num⟩).real ({true} : Set Bool))
      atTop (𝓝 1)} = ∅ := by
  ext ω; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
  cases ω <;> intro hlim
  · have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique
      ((tendsto_const_nhds (x := (0 : ℝ))).congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
        ((prefixEventCount_div_bernoulliMeasure_half_const_true hn).2).symm)) hlim
    norm_num at h01
  · have h21 : (2 : ℝ) = 1 := tendsto_nhds_unique
      ((tendsto_const_nhds (x := (2 : ℝ))).congr' ((eventually_ge_atTop 1).mono fun _ hn ↦
        ((prefixEventCount_div_bernoulliMeasure_half_const_true hn).1).symm)) hlim
    norm_num at h21

end ErdosRenyiCounterexample

section ExtremalLimsup

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma ereal_le_coe_of_forall_le_add_one_div {z : EReal} {c : ℝ}
    (h : ∀ k : ℕ, z ≤ ((c + 1 / ((k : ℝ) + 1) : ℝ) : EReal)) : z ≤ (c : EReal) := by
  induction z using EReal.rec with
  | bot => exact bot_le
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    have hlim : Tendsto (fun k : ℕ ↦ c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := c)).add (tendsto_one_div_natCast_add 1)
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mp (h k))
  | top => exact absurd (h 0) (not_le_of_gt (EReal.coe_lt_top _))

private lemma coe_le_ereal_of_forall_sub_one_div_le {z : EReal} {c : ℝ}
    (h : ∀ k : ℕ, ((c - 1 / ((k : ℝ) + 1) : ℝ) : EReal) ≤ z) : (c : EReal) ≤ z := by
  induction z using EReal.rec with
  | bot => exact absurd (h 0) (not_le_of_gt (EReal.bot_lt_coe _))
  | coe x =>
    rw [EReal.coe_le_coe_iff]
    have hlim : Tendsto (fun k : ℕ ↦ c - 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub (tendsto_one_div_natCast_add 1)
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mp (h k))
  | top => exact le_top

private lemma ae_forall_eventually_le_add_one_div {μ : Measure Ω} {X : ℕ → Ω → ℝ} {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, X n ω ≤ c + 1 / ((k : ℝ) + 1) :=
  ae_all_iff.mpr fun k ↦ by
    filter_upwards [ae_eventually_notMem (hupper (1 / ((k : ℝ) + 1)) (by positivity))] with _ hω
    exact hω.mono fun _ hn ↦ le_of_not_gt hn

private lemma ae_forall_frequently_gt_sub_one_div {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {c : ℝ}
    (hindep : ∀ ε : ℝ, 0 < ε →
      Pairwise (fun m n ↦ IndepSet {ω | c - ε < X m ω} {ω | c - ε < X n ω} μ))
    (hlower : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c - ε < X n ω}) = ∞) :
    ∀ᵐ ω ∂μ, ∀ k : ℕ, ∃ᶠ n in atTop, c - 1 / ((k : ℝ) + 1) < X n ω :=
  ae_all_iff.mpr fun k ↦ by
    set ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun n ↦ {ω | c - ε < X n ω}
    have hE_meas : ∀ n, MeasurableSet (E n) := fun n ↦ measurableSet_Ioi.preimage (hX n)
    have hmeas : MeasurableSet (limsup E atTop) := by
      rw [limsup_eq_iInf_iSup_of_nat]
      exact .iInter fun _ ↦ .iUnion fun n ↦ .iUnion fun _ ↦ hE_meas n
    have hprob1 : μ (limsup E atTop) = 1 :=
      measure_limsup_eq_one_of_pairwise_indepSet hE_meas (hindep ε hε) (hlower ε hε)
    filter_upwards [ae_iff.mpr ((prob_compl_eq_zero_iff hmeas).mpr hprob1)] with _ hω
    exact mem_limsup_iff_frequently_mem.mp hω

/-- **Borel–Cantelli upper extremal limsup bound (`EReal`)** under summable upper tails
`∀ ε > 0, ∑' n, μ {ω | c + ε < X n ω} ≠ ∞` on an arbitrary measure space. -/
theorem ae_isBoundedUnder_and_ereal_limsup_le_of_tsum_ne_top {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {c : ℝ} (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞) :
    ∀ᵐ ω ∂μ, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) ∧
      limsup (fun n ↦ (X n ω : EReal)) atTop ≤ (c : EReal) := by
  filter_upwards [ae_forall_eventually_le_add_one_div hupper] with ω hω
  refine ⟨⟨_, eventually_map.mpr (hω 0)⟩, ereal_le_coe_of_forall_le_add_one_div fun k ↦ ?_⟩
  exact Filter.limsup_le_of_le (h := (hω k).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn)

/-- **Borel–Cantelli upper extremal limsup bound (`ℝ`)** under summable upper tails
`∀ ε > 0, ∑' n, μ {ω | c + ε < X n ω} ≠ ∞` on an arbitrary measure space. -/
theorem ae_limsup_le_of_tsum_ne_top {μ : Measure Ω} {X : ℕ → Ω → ℝ} {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞) :
    ∀ᵐ ω ∂μ, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) ∧
      (IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) → limsup (fun n ↦ X n ω) atTop ≤ c) := by
  filter_upwards [ae_forall_eventually_le_add_one_div hupper] with ω hω
  refine ⟨⟨_, eventually_map.mpr (hω 0)⟩, fun hcob ↦ ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ c + 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := c)).add (tendsto_one_div_natCast_add 1)
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ Filter.limsup_le_of_le hcob (hω k))

/-- **Pairwise-independent Borel–Cantelli extremal limsup law (`ℝ`)**: almost-sure boundedness,
coboundedness, and `limsup X_n = c` on a probability space. -/
theorem ae_limsup_eq_of_pairwise_indepSet {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞)
    (hindep : ∀ ε : ℝ, 0 < ε →
      Pairwise (fun m n ↦ IndepSet {ω | c - ε < X m ω} {ω | c - ε < X n ω} μ))
    (hlower : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c - ε < X n ω}) = ∞) :
    ∀ᵐ ω ∂μ, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) ∧
      limsup (fun n ↦ X n ω) atTop = c := by
  filter_upwards [ae_limsup_le_of_tsum_ne_top hupper,
    ae_forall_frequently_gt_sub_one_div hX hindep hlower] with ω ⟨hbdd, hle_imp⟩ hfreq
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) :=
    IsCoboundedUnder.of_frequently_ge ((hfreq 0).mono fun _ hn ↦ hn.le)
  refine ⟨hbdd, hcob, le_antisymm (hle_imp hcob) ?_⟩
  have hlim : Tendsto (fun k : ℕ ↦ c - 1 / ((k : ℝ) + 1)) atTop (𝓝 c) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := c)).sub (tendsto_one_div_natCast_add 1)
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦
    Filter.le_limsup_of_frequently_le ((hfreq k).mono fun _ hn ↦ hn.le) hbdd)

/-- **Pairwise-independent Borel–Cantelli extremal limsup law (`EReal`)**: almost surely
`limsup (fun n ↦ (X n ω : EReal)) atTop = (c : EReal)`. -/
theorem ae_ereal_limsup_eq_of_pairwise_indepSet {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n)) {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞)
    (hindep : ∀ ε : ℝ, 0 < ε →
      Pairwise (fun m n ↦ IndepSet {ω | c - ε < X m ω} {ω | c - ε < X n ω} μ))
    (hlower : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c - ε < X n ω}) = ∞) :
    ∀ᵐ ω ∂μ, limsup (fun n ↦ (X n ω : EReal)) atTop = (c : EReal) := by
  filter_upwards [ae_isBoundedUnder_and_ereal_limsup_le_of_tsum_ne_top hupper,
    ae_forall_frequently_gt_sub_one_div hX hindep hlower] with ω ⟨_, hle⟩ hfreq
  refine le_antisymm hle (coe_le_ereal_of_forall_sub_one_div_le fun k ↦ ?_)
  exact Filter.le_limsup_of_frequently_le
    ((hfreq k).mono fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)

/-- Extremal limsup law (`ℝ`) for pairwise independent random variables `IndepFun`. -/
theorem ae_limsup_eq_of_pairwise_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : Pairwise (fun m n ↦ IndepFun (X m) (X n) μ)) {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞)
    (hlower : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c - ε < X n ω}) = ∞) :
    ∀ᵐ ω ∂μ, IsBoundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ X n ω) ∧
      limsup (fun n ↦ X n ω) atTop = c :=
  ae_limsup_eq_of_pairwise_indepSet hX hupper
    (fun ε _ _ _ hmn ↦ (indepFun_iff_indepSet_preimage (hX _) (hX _)).mp (hIndep hmn)
      (Set.Ioi (c - ε)) (Set.Ioi (c - ε)) measurableSet_Ioi measurableSet_Ioi) hlower

/-- Extremal limsup law (`EReal`) for pairwise independent random variables `IndepFun`. -/
theorem ae_ereal_limsup_eq_of_pairwise_indepFun {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : Pairwise (fun m n ↦ IndepFun (X m) (X n) μ)) {c : ℝ}
    (hupper : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c + ε < X n ω}) ≠ ∞)
    (hlower : ∀ ε : ℝ, 0 < ε → (∑' n, μ {ω | c - ε < X n ω}) = ∞) :
    ∀ᵐ ω ∂μ, limsup (fun n ↦ (X n ω : EReal)) atTop = (c : EReal) :=
  ae_ereal_limsup_eq_of_pairwise_indepSet hX hupper
    (fun ε _ _ _ hmn ↦ (indepFun_iff_indepSet_preimage (hX _) (hX _)).mp (hIndep hmn)
      (Set.Ioi (c - ε)) (Set.Ioi (c - ε)) measurableSet_Ioi measurableSet_Ioi) hlower

end ExtremalLimsup

end ProbabilityTheory
