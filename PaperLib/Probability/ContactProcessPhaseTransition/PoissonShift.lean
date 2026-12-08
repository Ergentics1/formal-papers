module

public import PaperLib.Probability.ContactProcessPhaseTransition.PhaseTransition
public import PaperLib.Probability.ContactProcessPhaseTransition.PoissonGraphical
public import PaperLib.Probability.ContactProcessPhaseTransition.SurvivalEvents
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Renewal.Basic
public import TauCeti.Probability.Renewal.Count
public import TauCeti.Probability.Renewal.Restart.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Poisson Time Shifts, Past-Future Independence, and Spatial 0–1 Law

This module develops Poisson graphical-space shift symmetries and past-future independence on
`ProbabilityTheory.ContactGraphicalSample`:

* Single-stream restart `shiftStream` and past truncation `truncateStream` built on TauCeti's
  exponential renewal restart and prefix-slice factorization, together with measure preservation,
  past-future independence, and the semigroup property `shiftStream_add`.
* Coordinatewise time-shift `timeShiftSample` and past truncation `truncateSample` on
  `ContactGraphicalSample V`: exact measure preservation, past-future independence
  `IndepFun (truncateSample rate t) (timeShiftSample rate t)`, semigroup property
  `timeShiftSample_add`, and open-path invariance of `canonicalHarrisEnv` under `truncateSample`
  and `timeShiftSample` on the almost-sure set `goodGraphicalSet V`.
* Spatial 0–1 law `contactGraphicalMeasure_real_eq_zero_or_one_of_shift_invariant` for
  `comapGraphicalSample (· + 1)` on `ℤ`, and convergence of the global survival probability from
  `[-n, n]` to `1` whenever single-site survival has positive probability.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Single-stream exponential renewal bridge -/

section SingleStream

/-- Nonnegative clamped coordinates `k ↦ Real.toNNReal (w k)` of a real clock stream `w`. -/
def streamNNReal (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := Real.toNNReal (w k)

theorem measurable_streamNNReal (k : ℕ) : Measurable (streamNNReal k) :=
  (measurable_pi_apply k).real_toNNReal

theorem iIndepFun_streamNNReal : iIndepFun streamNNReal poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [poissonStreamMeasure_def]
  exact iIndepFun_infinitePi fun _ ↦ measurable_real_toNNReal

theorem hasLaw_streamNNReal_expMeasure (k : ℕ) :
    HasLaw (fun w ↦ (streamNNReal k w : ℝ)) (expMeasure (1 : ℝ≥0)) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ) :=
    measurable_real_toNNReal.coe_nnreal_real
  have hae : (fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) =ᵐ[expMeasure 1] id := by
    filter_upwards [ae_pos_expMeasure 1] with x hx
    exact Real.coe_toNNReal x hx.le
  refine ⟨(measurable_streamNNReal k).coe_nnreal_real.aemeasurable, ?_⟩
  change poissonStreamMeasure.map ((fun x : ℝ ↦ ((Real.toNNReal x : ℝ≥0) : ℝ)) ∘ fun w ↦ w k) =
    expMeasure 1
  rw [← Measure.map_map hm (measurable_pi_apply k), poissonStreamMeasure_def,
    Measure.infinitePi_map_eval, Measure.map_congr hae, Measure.map_id]

private theorem streamPartialSum_eq_sum (n : ℕ) (w : ℕ → ℝ) :
    streamPartialSum n w = ∑ k ∈ Finset.range n, max (w k) 0 := rfl

theorem arrival_streamNNReal_eq_streamPartialSum (n : ℕ) (w : ℕ → ℝ) :
    (arrival streamNNReal n w : ℝ) = streamPartialSum n w := by
  simp only [arrival_def, streamNNReal, streamPartialSum_eq_sum, NNReal.coe_sum, Real.coe_toNNReal']

theorem ae_pos_poissonStreamMeasure :
    ∀ᵐ w ∂poissonStreamMeasure, ∀ k : ℕ, 0 < w k := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine ae_all_iff.mpr fun k ↦ ?_
  have hmap : poissonStreamMeasure.map (fun w : ℕ → ℝ ↦ w k) = expMeasure 1 := by
    rw [poissonStreamMeasure_def, Measure.infinitePi_map_eval]
  have hpos := ae_pos_expMeasure 1
  rw [← hmap] at hpos
  exact ae_of_ae_map (measurable_pi_apply k).aemeasurable hpos

theorem ae_tendsto_arrival_streamNNReal :
    ∀ᵐ w ∂poissonStreamMeasure, Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop :=
  ae_tendsto_arrival_atTop_of_expMeasure iIndepFun_streamNNReal hasLaw_streamNNReal_expMeasure

/-- Number of arrivals of `w` in `[0, t]` (in unit-rate time). -/
def streamCount (t : ℝ≥0) (w : ℕ → ℝ) : ℕ := renewalCountNat streamNNReal t w

theorem measurable_streamCount (t : ℝ≥0) : Measurable (streamCount t) :=
  measurable_renewalCountNat measurable_streamNNReal t

/-- Restarted exponential stream after unit-rate time `t : ℝ≥0`. -/
def shiftStream (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  (renewalRestart streamNNReal t n w : ℝ)

/-- Past-truncated stream retaining only the arrivals of `w` in `[0, t]` (in unit-rate time) and
pushing all subsequent arrivals strictly beyond `t`. -/
def truncateStream (t : ℝ≥0) (w : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n < streamCount t w then max (w n) 0 else (t : ℝ) + 1

theorem measurable_shiftStream (t : ℝ≥0) : Measurable (shiftStream t) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero =>
      have heq : (fun x ↦ shiftStream t x 0) = fun x ↦ (renewalExcess streamNNReal t x : ℝ) :=
        funext fun x ↦ by simp [shiftStream, renewalRestart_zero]
      rw [heq]
      exact (measurable_renewalExcess measurable_streamNNReal t).coe_nnreal_real
    | succ n =>
      have heq : (fun x ↦ shiftStream t x (n + 1)) =
          fun x ↦ (renewalUnusedTail streamNNReal t x n : ℝ) :=
        funext fun x ↦ by
          simp [shiftStream, renewalRestart_succ, renewalUnusedTail_apply, Nat.add_right_comm]
      rw [heq]
      exact ((measurable_pi_apply n).comp
        (measurable_renewalUnusedTail measurable_streamNNReal t)).coe_nnreal_real

theorem measurable_truncateStream (t : ℝ≥0) : Measurable (truncateStream t) :=
  measurable_pi_iff.mpr fun n ↦
    Measurable.ite (measurableSet_lt measurable_const (measurable_streamCount t))
      ((measurable_pi_apply n).max measurable_const) measurable_const

theorem measurePreserving_shiftStream (t : ℝ≥0) :
    MeasurePreserving (shiftStream t) poissonStreamMeasure poissonStreamMeasure where
  measurable := measurable_shiftStream t
  map_eq := by
    let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
    have hid := identDistrib_renewalRestart_of_expMeasure measurable_streamNNReal
      iIndepFun_streamNNReal hasLaw_streamNNReal_expMeasure t
    have hcoe : Measurable fun (f : ℕ → ℝ≥0) (n : ℕ) ↦ (f n : ℝ) :=
      measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply n).coe_nnreal_real
    have hcomp := hid.comp hcoe
    have hae : (fun w n ↦ (streamNNReal n w : ℝ)) =ᵐ[poissonStreamMeasure] id := by
      filter_upwards [ae_pos_poissonStreamMeasure] with w hw
      funext n
      exact Real.coe_toNNReal (w n) (hw n).le
    have hmap : poissonStreamMeasure.map (fun w n ↦ (streamNNReal n w : ℝ)) =
        poissonStreamMeasure := by
      rw [Measure.map_congr hae, Measure.map_id]
    exact hcomp.map_eq.trans hmap

theorem indepFun_truncateStream_shiftStream (t : ℝ≥0) :
    IndepFun (truncateStream t) (shiftStream t) poissonStreamMeasure := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hμ_shift : poissonStreamMeasure.map (shiftStream t) = poissonStreamMeasure :=
    (measurePreserving_shiftStream t).map_eq
  let join : ℝ × (ℕ → ℝ≥0) → (ℕ → ℝ) := fun p n ↦ match n with
    | 0 => p.1
    | n + 1 => (p.2 n : ℝ)
  have hjoin : Measurable join := measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => exact measurable_fst
    | succ n => exact ((measurable_pi_apply n).comp measurable_snd).coe_nnreal_real
  have hshift_eq : shiftStream t = join ∘ fun w ↦
      ((renewalExcess streamNNReal t w : ℝ), renewalUnusedTail streamNNReal t w) := by
    funext w n
    cases n with
    | zero => simp [shiftStream, join, renewalRestart_zero]
    | succ n => simp [shiftStream, join, renewalRestart_succ, renewalUnusedTail_apply,
        Nat.add_right_comm]
  let L : Measure (ℝ × (ℕ → ℝ≥0)) :=
    (expMeasure (1 : ℝ≥0)).prod
      (Measure.infinitePi fun _ : ℕ ↦ poissonStreamMeasure.map (streamNNReal 0))
  have hL_map : L.map join = poissonStreamMeasure := by
    have hlaw_join := (map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
      measurable_streamNNReal iIndepFun_streamNNReal hasLaw_streamNNReal_expMeasure)
    have hY : Measurable fun w ↦
        ((renewalExcess streamNNReal t w : ℝ), renewalUnusedTail streamNNReal t w) :=
      (measurable_renewalExcess measurable_streamNNReal t).coe_nnreal_real.prodMk
        (measurable_renewalUnusedTail measurable_streamNNReal t)
    have hmapY : poissonStreamMeasure.map
        (fun w ↦ ((renewalExcess streamNNReal t w : ℝ),
          renewalUnusedTail streamNNReal t w)) = L := by
      ext C hC
      rw [Measure.map_apply hY hC]
      have hpart : (fun w ↦ ((renewalExcess streamNNReal t w : ℝ),
          renewalUnusedTail streamNNReal t w)) ⁻¹' C =
          ⋃ n : ℕ, ((fun w ↦ ((renewalExcess streamNNReal t w : ℝ),
            renewalUnusedTail streamNNReal t w)) ⁻¹' C ∩ {w | streamCount t w = n}) := by
        ext w; simp [streamCount]
      rw [hpart, measure_iUnion]
      · have hterm : ∀ n : ℕ, poissonStreamMeasure
            ((fun w ↦ ((renewalExcess streamNNReal t w : ℝ),
              renewalUnusedTail streamNNReal t w)) ⁻¹' C ∩ {w | streamCount t w = n}) =
            poissonStreamMeasure {w | streamCount t w = n} * L C := fun n ↦ by
          have hs := hlaw_join n MeasurableSet.univ t
          have hset : {w : ℕ → ℝ |
              (fun i : Fin n ↦ streamNNReal i w) ∈ (Set.univ : Set (Fin n → ℝ≥0)) ∧
              renewalCountNat streamNNReal t w = n} = {w | streamCount t w = n} := by
            ext w; simp [streamCount]
          rw [hset] at hs
          have h1 := congrArg (fun ν : Measure (ℝ × (ℕ → ℝ≥0)) ↦ ν C) hs
          simpa [Measure.map_apply hY hC, Measure.restrict_apply (hY hC), L] using h1
        simp_rw [hterm]
        rw [ENNReal.tsum_mul_right]
        have hsum1 : ∑' n : ℕ, poissonStreamMeasure {w | streamCount t w = n} = 1 := by
          rw [← measure_iUnion]
          · have huniv : (⋃ n : ℕ, {w : ℕ → ℝ | streamCount t w = n}) = Set.univ := by
              ext w
              exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨streamCount t w, rfl⟩⟩
            rw [huniv, measure_univ]
          · intro i j hij
            exact Set.disjoint_left.mpr fun w hi hj ↦ hij (hi.symm.trans hj)
          · intro n; exact measurable_streamCount t (measurableSet_singleton n)
        rw [hsum1, one_mul]
      · intro i j hij
        exact Set.disjoint_left.mpr fun w hi hj ↦ hij (hi.2.symm.trans hj.2)
      · intro n
        exact (hY hC).inter (measurable_streamCount t (measurableSet_singleton n))
    rw [← hmapY, Measure.map_map hjoin hY, ← hshift_eq, hμ_shift]
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  let Y : (ℕ → ℝ) → ℝ × (ℕ → ℝ≥0) := fun w ↦
    ((renewalExcess streamNNReal t w : ℝ), renewalUnusedTail streamNNReal t w)
  have hY : Measurable Y :=
    (measurable_renewalExcess measurable_streamNNReal t).coe_nnreal_real.prodMk
      (measurable_renewalUnusedTail measurable_streamNNReal t)
  have hpart : truncateStream t ⁻¹' A ∩ shiftStream t ⁻¹' B =
      ⋃ n : ℕ, (Y ⁻¹' (join ⁻¹' B) ∩
        (truncateStream t ⁻¹' A ∩ {w | streamCount t w = n})) := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred,
      hshift_eq, Function.comp_apply, Y]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨streamCount t w, hb, ha, rfl⟩, fun ⟨_, hb, ha, _⟩ ↦ ⟨ha, hb⟩⟩
  rw [hpart, measure_iUnion]
  · have hterm : ∀ n : ℕ, poissonStreamMeasure
        (Y ⁻¹' (join ⁻¹' B) ∩ (truncateStream t ⁻¹' A ∩ {w | streamCount t w = n})) =
        poissonStreamMeasure (truncateStream t ⁻¹' A ∩ {w | streamCount t w = n}) *
          poissonStreamMeasure B := fun n ↦ by
      let pad (v : Fin n → ℝ≥0) (k : ℕ) : ℝ :=
        if hk : k < n then (v ⟨k, hk⟩ : ℝ) else (t : ℝ) + 1
      have hpad : Measurable pad := measurable_pi_iff.mpr fun k ↦ by
        by_cases hk : k < n
        · simp only [pad, hk, ↓reduceDIte]
          exact (measurable_pi_apply (⟨k, hk⟩ : Fin n)).coe_nnreal_real
        · simp only [pad, hk, ↓reduceDIte]; exact measurable_const
      let Bn : Set (Fin n → ℝ≥0) := pad ⁻¹' A
      have hBn : MeasurableSet Bn := hpad hA
      have hslice : truncateStream t ⁻¹' A ∩ {w | streamCount t w = n} =
          {w | (fun i : Fin n ↦ streamNNReal i w) ∈ Bn ∧
            renewalCountNat streamNNReal t w = n} := by
        ext w
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred, Bn, streamCount]
        refine ⟨fun ⟨ha, hn⟩ ↦ ⟨?_, hn⟩, fun ⟨ha, hn⟩ ↦ ⟨?_, hn⟩⟩
        · convert ha using 1
          funext k
          by_cases hk : k < n
          · simp [pad, truncateStream, streamCount, hn, hk, streamNNReal, Real.coe_toNNReal']
          · simp [pad, truncateStream, streamCount, hn, hk]
        · convert ha using 1
          funext k
          by_cases hk : k < n
          · simp [pad, truncateStream, streamCount, hn, hk, streamNNReal, Real.coe_toNNReal']
          · simp [pad, truncateStream, streamCount, hn, hk]
      have hs := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
        measurable_streamNNReal iIndepFun_streamNNReal hasLaw_streamNNReal_expMeasure n hBn t
      have h1 := congrArg (fun ν : Measure (ℝ × (ℕ → ℝ≥0)) ↦ ν (join ⁻¹' B)) hs
      change (poissonStreamMeasure.restrict _).map Y (join ⁻¹' B) =
          (poissonStreamMeasure _ • L) (join ⁻¹' B) at h1
      rw [Measure.map_apply hY (hjoin hB), Measure.restrict_apply (hY (hjoin hB)),
        ← hslice, smul_apply, smul_eq_mul] at h1
      rw [h1, ← Measure.map_apply hjoin hB, hL_map]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right]
    have hsumA :
        ∑' n : ℕ, poissonStreamMeasure (truncateStream t ⁻¹' A ∩ {w | streamCount t w = n}) =
        poissonStreamMeasure (truncateStream t ⁻¹' A) := by
      rw [← measure_iUnion]
      · congr 1
        ext w
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred]
        exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨streamCount t w, ha, rfl⟩⟩
      · intro i j hij
        exact Set.disjoint_left.mpr fun w hi hj ↦ hij (hi.2.symm.trans hj.2)
      · intro n
        exact (measurable_truncateStream t hA).inter
          (measurable_streamCount t (measurableSet_singleton n))
    rw [hsumA, ← Measure.map_apply (measurable_shiftStream t) hB, hμ_shift]
  · intro i j hij
    exact Set.disjoint_left.mpr fun w hi hj ↦ hij (hi.2.2.symm.trans hj.2.2)
  · intro n
    exact (hY (hjoin hB)).inter ((measurable_truncateStream t hA).inter
      (measurable_streamCount t (measurableSet_singleton n)))

theorem streamPartialSum_shiftStream {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) + streamPartialSum (n + 1) (shiftStream t w) =
      streamPartialSum (streamCount t w + n + 1) w := by
  have h := add_arrival_renewalRestart hw t n
  have hreal := congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) h
  rw [streamPartialSum_eq_sum, streamPartialSum_eq_sum]
  simpa [NNReal.coe_add, arrival_def, shiftStream, streamCount, streamNNReal,
    Real.coe_toNNReal', max_eq_left (NNReal.coe_nonneg _)] using hreal

theorem streamPartialSum_truncateStream_of_lt (t : ℝ≥0) (w : ℕ → ℝ) {k : ℕ}
    (hk : k ≤ streamCount t w) :
    streamPartialSum k (truncateStream t w) = streamPartialSum k w := by
  simp only [streamPartialSum_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : j < streamCount t w := (Finset.mem_range.mp hj).trans_le hk
  simp [truncateStream, hlt]

theorem lt_streamPartialSum_truncateStream_of_ge (t : ℝ≥0) (w : ℕ → ℝ) {k : ℕ}
    (hk : streamCount t w ≤ k) :
    (t : ℝ) < streamPartialSum (k + 1) (truncateStream t w) := by
  have hterm : max (truncateStream t w k) 0 = (t : ℝ) + 1 := by
    simp only [truncateStream, not_lt.mpr hk, ↓reduceIte]
    exact max_eq_left (by positivity)
  have hle : max (truncateStream t w k) 0 ≤ streamPartialSum (k + 1) (truncateStream t w) := by
    rw [streamPartialSum_succ]
    exact le_add_of_nonneg_left (streamPartialSum_nonneg k _)
  linarith

theorem streamPartialSum_le_of_le_streamCount {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (t : ℝ≥0) {k : ℕ}
    (hk : k ≤ streamCount t w) :
    streamPartialSum k w ≤ (t : ℝ) := by
  rw [← arrival_streamNNReal_eq_streamPartialSum]
  exact_mod_cast (le_renewalCountNat_iff hw).mp hk

theorem lt_streamPartialSum_of_streamCount_lt {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (t : ℝ≥0) {k : ℕ}
    (hk : streamCount t w < k) :
    (t : ℝ) < streamPartialSum k w := by
  rw [← arrival_streamNNReal_eq_streamPartialSum]
  have hnot : ¬ arrival streamNNReal k w ≤ t :=
    fun h ↦ hk.not_ge ((le_renewalCountNat_iff hw).mpr h)
  exact_mod_cast lt_of_not_ge hnot

theorem shiftStream_add {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop) (s t : ℝ≥0) :
    shiftStream t (shiftStream s w) = shiftStream (s + t) w := by
  have hw_s : Tendsto (fun n ↦ arrival streamNNReal n (shiftStream s w)) atTop atTop := by
    simpa [arrival_def, streamNNReal, shiftStream] using tendsto_arrival_renewalRestart hw s
  have hcount : streamCount (s + t) w = streamCount s w + streamCount t (shiftStream s w) := by
    have h1 := renewalCountNat_renewalRestart hw s t
    have hmono : renewalCountNat streamNNReal s w ≤ renewalCountNat streamNNReal (s + t) w :=
      monotone_renewalCountNat streamNNReal w le_self_add
    have hrc_eq : renewalCountNat streamNNReal t (shiftStream s w) =
        renewalCountNat (renewalRestart streamNNReal s) t w := by
      refine le_antisymm ?_ ?_
      · rw [le_renewalCountNat_iff (tendsto_arrival_renewalRestart hw s)]
        have hle := (le_renewalCountNat_iff hw_s (t := t)).mp le_rfl
        simpa [arrival_def, streamNNReal, shiftStream, Real.toNNReal_coe] using hle
      · rw [le_renewalCountNat_iff hw_s]
        have hle :=
          (le_renewalCountNat_iff (tendsto_arrival_renewalRestart hw s) (t := t)).mp le_rfl
        simpa [arrival_def, streamNNReal, shiftStream, Real.toNNReal_coe] using hle
    rw [streamCount, streamCount, streamCount, hrc_eq]
    exact (Nat.eq_add_of_sub_eq hmono h1.symm).trans (Nat.add_comm _ _)
  have hsum : ∀ m, streamPartialSum (m + 1) (shiftStream t (shiftStream s w)) =
      streamPartialSum (m + 1) (shiftStream (s + t) w) := fun m ↦ by
    have ha := streamPartialSum_shiftStream hw_s t m
    have hb := streamPartialSum_shiftStream hw s (streamCount t (shiftStream s w) + m)
    have hc := streamPartialSum_shiftStream hw (s + t) m
    have hLHS : (s : ℝ) + (t : ℝ) + streamPartialSum (m + 1) (shiftStream t (shiftStream s w)) =
        streamPartialSum (streamCount s w + (streamCount t (shiftStream s w) + m) + 1) w := by
      linarith
    have hRHS : (s : ℝ) + (t : ℝ) + streamPartialSum (m + 1) (shiftStream (s + t) w) =
        streamPartialSum (streamCount (s + t) w + m + 1) w := by
      simpa [NNReal.coe_add] using hc
    have hidx : streamCount s w + (streamCount t (shiftStream s w) + m) + 1 =
        streamCount (s + t) w + m + 1 := by omega
    rw [hidx] at hLHS
    linarith
  funext k
  have hnonneg1 : 0 ≤ shiftStream t (shiftStream s w) k := by
    unfold shiftStream; exact NNReal.coe_nonneg _
  have hnonneg2 : 0 ≤ shiftStream (s + t) w k := by
    unfold shiftStream; exact NNReal.coe_nonneg _
  cases k with
  | zero =>
    have h0 := hsum 0
    simpa [streamPartialSum_succ, streamPartialSum_zero, max_eq_left hnonneg1,
      max_eq_left hnonneg2] using h0
  | succ k =>
    have hk1 := hsum (k + 1)
    have hk0 := hsum k
    rw [streamPartialSum_succ (k + 1), streamPartialSum_succ (k + 1), hk0, max_eq_left hnonneg1,
      max_eq_left hnonneg2] at hk1
    linarith

end SingleStream

/-! ### Graphical-space time shift and past truncation -/

section GraphicalShift

/-- Time-shift operator on `ContactGraphicalSample V` advancing all recovery streams by `t` and
all arrow streams by `rate * t`. -/
def timeShiftSample {V : Type*} (rate : ℝ) (t : ℝ≥0) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => shiftStream t (ω (.inl u))
  | .inr p => shiftStream (Real.toNNReal rate * t) (ω (.inr p))

/-- Past-truncation operator on `ContactGraphicalSample V` retaining all recovery marks in `[0, t]`
and all arrow marks in `[0, t]` (for `0 < rate`). -/
def truncateSample {V : Type*} (rate : ℝ) (t : ℝ≥0) (ω : ContactGraphicalSample V) :
    ContactGraphicalSample V
  | .inl u => truncateStream t (ω (.inl u))
  | .inr p => truncateStream (Real.toNNReal rate * t) (ω (.inr p))

@[simp] theorem timeShiftSample_inl {V : Type*} (rate : ℝ) (t : ℝ≥0)
    (ω : ContactGraphicalSample V) (u : V) :
    timeShiftSample rate t ω (.inl u) = shiftStream t (ω (.inl u)) := rfl

@[simp] theorem timeShiftSample_inr {V : Type*} (rate : ℝ) (t : ℝ≥0)
    (ω : ContactGraphicalSample V) (p : V × V) :
    timeShiftSample rate t ω (.inr p) =
      shiftStream (Real.toNNReal rate * t) (ω (.inr p)) := rfl

@[simp] theorem truncateSample_inl {V : Type*} (rate : ℝ) (t : ℝ≥0)
    (ω : ContactGraphicalSample V) (u : V) :
    truncateSample rate t ω (.inl u) = truncateStream t (ω (.inl u)) := rfl

@[simp] theorem truncateSample_inr {V : Type*} (rate : ℝ) (t : ℝ≥0)
    (ω : ContactGraphicalSample V) (p : V × V) :
    truncateSample rate t ω (.inr p) =
      truncateStream (Real.toNNReal rate * t) (ω (.inr p)) := rfl

theorem measurable_timeShiftSample {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    Measurable (timeShiftSample (V := V) rate t) :=
  measurable_pi_iff.mpr fun i ↦ match i with
    | .inl u => (measurable_shiftStream t).comp (measurable_pi_apply (Sum.inl u))
    | .inr p =>
      (measurable_shiftStream (Real.toNNReal rate * t)).comp (measurable_pi_apply (Sum.inr p))

theorem measurable_truncateSample {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    Measurable (truncateSample (V := V) rate t) :=
  measurable_pi_iff.mpr fun i ↦ match i with
    | .inl u => (measurable_truncateStream t).comp (measurable_pi_apply (Sum.inl u))
    | .inr p =>
      (measurable_truncateStream (Real.toNNReal rate * t)).comp (measurable_pi_apply (Sum.inr p))

theorem measurePreserving_timeShiftSample {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    MeasurePreserving (timeShiftSample (V := V) rate t)
      (contactGraphicalMeasure V) (contactGraphicalMeasure V) where
  measurable := measurable_timeShiftSample rate t
  map_eq := by
    rw [contactGraphicalMeasure_def]
    refine Measure.eq_infinitePi
      (fun _ : ContactStreamIndex V ↦ poissonStreamMeasure) fun s A hA ↦ ?_
    have hpre : timeShiftSample rate t ⁻¹' (s : Set (ContactStreamIndex V)).pi A =
        (s : Set (ContactStreamIndex V)).pi fun i ↦ match i with
          | .inl _ => shiftStream t ⁻¹' A i
          | .inr _ => shiftStream (Real.toNNReal rate * t) ⁻¹' A i := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe]
      refine forall₂_congr fun i _ ↦ ?_
      cases i <;> rfl
    rw [Measure.map_apply (measurable_timeShiftSample rate t)
      (MeasurableSet.pi s.countable_toSet fun i _ ↦ hA i), hpre, Measure.infinitePi_pi]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases i with
      | inl u =>
        rw [← Measure.map_apply (measurable_shiftStream t) (hA (.inl u)),
          (measurePreserving_shiftStream t).map_eq]
      | inr p =>
        rw [← Measure.map_apply (measurable_shiftStream (Real.toNNReal rate * t)) (hA (.inr p)),
          (measurePreserving_shiftStream (Real.toNNReal rate * t)).map_eq]
    · intro i _
      cases i with
      | inl u => exact measurable_shiftStream t (hA (.inl u))
      | inr p => exact measurable_shiftStream (Real.toNNReal rate * t) (hA (.inr p))

theorem indepFun_truncateSample_timeShiftSample {V : Type*} (rate : ℝ) (t : ℝ≥0) :
    IndepFun (truncateSample (V := V) rate t) (timeShiftSample (V := V) rate t)
      (contactGraphicalMeasure V) := by
  let f (i : ContactStreamIndex V) : (ℕ → ℝ) → (ℕ → ℝ) := match i with
    | .inl _ => truncateStream t
    | .inr _ => truncateStream (Real.toNNReal rate * t)
  let g (i : ContactStreamIndex V) : (ℕ → ℝ) → (ℕ → ℝ) := match i with
    | .inl _ => shiftStream t
    | .inr _ => shiftStream (Real.toNNReal rate * t)
  have hf : ∀ i, Measurable (f i) := fun i ↦ by
    cases i <;> [exact measurable_truncateStream t; exact measurable_truncateStream _]
  have hg : ∀ i, Measurable (g i) := fun i ↦ by
    cases i <;> [exact measurable_shiftStream t; exact measurable_shiftStream _]
  have hfg : ∀ i, IndepFun (f i) (g i) poissonStreamMeasure := fun i ↦ by
    cases i with
    | inl _ => exact indepFun_truncateStream_shiftStream t
    | inr _ => exact indepFun_truncateStream_shiftStream _
  have hT_eq : truncateSample (V := V) rate t = fun ω i ↦ f i (ω i) := by
    funext ω i; cases i <;> rfl
  have hS_eq : timeShiftSample (V := V) rate t = fun ω i ↦ g i (ω i) := by
    funext ω i; cases i <;> rfl
  rw [hT_eq, hS_eq]
  let C : Set (Set (ContactGraphicalSample V)) :=
    {S | ∃ (I : Finset (ContactStreamIndex V)) (B : ContactStreamIndex V → Set (ℕ → ℝ)),
      (∀ i ∈ I, MeasurableSet (B i)) ∧ S = (I : Set (ContactStreamIndex V)).pi B}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨I₁, B₁, hB₁, rfl⟩ _ ⟨I₂, B₂, hB₂, rfl⟩ _
    classical
    refine ⟨I₁ ∪ I₂, fun i ↦ (if i ∈ I₁ then B₁ i else Set.univ) ∩
        (if i ∈ I₂ then B₂ i else Set.univ), fun i _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs with hi <;> [exact hB₁ i hi; exact MeasurableSet.univ]
      · split_ifs with hi <;> [exact hB₂ i hi; exact MeasurableSet.univ]
    · ext ω; simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ i _
        exact ⟨by split_ifs with hi <;> [exact h1 i hi; trivial],
          by split_ifs with hi <;> [exact h2 i hi; trivial]⟩
      · intro h
        exact ⟨fun i hi ↦ by simpa [hi] using (h i (Or.inl hi)).1,
          fun i hi ↦ by simpa [hi] using (h i (Or.inr hi)).2⟩
  have hgen : (inferInstance : MeasurableSpace (ContactGraphicalSample V)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨i, B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ ↦ B, fun _ _ ↦ hB, ?_⟩
      ext ω; simp
    · rintro _ ⟨I, B, hB, rfl⟩
      exact MeasurableSet.pi I.countable_toSet fun i hi ↦ hB i hi
  have hF_meas : Measurable (fun (ω : ContactGraphicalSample V) i ↦ f i (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ (hf i).comp (measurable_pi_apply i)
  have hG_meas : Measurable (fun (ω : ContactGraphicalSample V) i ↦ g i (ω i)) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  refine indepFun_iff_measure_inter_preimage_eq_mul.mpr ?_
  have hind : Indep (MeasurableSpace.comap (fun (ω : ContactGraphicalSample V) i ↦ f i (ω i))
      (MeasurableSpace.generateFrom C))
      (MeasurableSpace.comap (fun (ω : ContactGraphicalSample V) i ↦ g i (ω i))
      (MeasurableSpace.generateFrom C)) (contactGraphicalMeasure V) := by
    have hpi_pre : ∀ (H : ContactGraphicalSample V → ContactGraphicalSample V),
        IsPiSystem ((fun S ↦ H ⁻¹' S) '' C) := by
      rintro H _ ⟨S₁, h₁, rfl⟩ _ ⟨S₂, h₂, rfl⟩ ⟨ω, hω⟩
      exact ⟨S₁ ∩ S₂, hC_pi S₁ h₁ S₂ h₂ ⟨H ω, hω⟩, rfl⟩
    rw [MeasurableSpace.comap_generateFrom, MeasurableSpace.comap_generateFrom]
    refine IndepSets.indep' ?_ ?_ (hpi_pre _) (hpi_pre _) ((IndepSets_iff _ _ _).mpr ?_)
    · rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
      exact hF_meas (MeasurableSet.pi I.countable_toSet fun i hi ↦ hB i hi)
    · rintro _ ⟨_, ⟨I, B, hB, rfl⟩, rfl⟩
      exact hG_meas (MeasurableSet.pi I.countable_toSet fun i hi ↦ hB i hi)
    · rintro _ _ ⟨_, ⟨I₁, A₁, hA₁, rfl⟩, rfl⟩ ⟨_, ⟨I₂, A₂, hA₂, rfl⟩, rfl⟩
      classical
      let I := I₁ ∪ I₂
      let A' (i : ContactStreamIndex V) : Set (ℕ → ℝ) := if i ∈ I₁ then A₁ i else Set.univ
      let B' (i : ContactStreamIndex V) : Set (ℕ → ℝ) := if i ∈ I₂ then A₂ i else Set.univ
      have hA' : ∀ i, MeasurableSet (A' i) := fun i ↦ by
        dsimp [A']; split_ifs with hi <;> [exact hA₁ i hi; exact MeasurableSet.univ]
      have hB' : ∀ i, MeasurableSet (B' i) := fun i ↦ by
        dsimp [B']; split_ifs with hi <;> [exact hA₂ i hi; exact MeasurableSet.univ]
      have hpre1 : (fun (ω : ContactGraphicalSample V) i ↦ f i (ω i)) ⁻¹'
          (I₁ : Set (ContactStreamIndex V)).pi A₁ =
          (I : Set (ContactStreamIndex V)).pi fun i ↦ f i ⁻¹' A' i := by
        ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, I, Finset.mem_union, A']
        exact ⟨fun h i _ ↦ by split_ifs with hi <;> [exact h i hi; trivial],
          fun h i hi ↦ by simpa [hi] using h i (Or.inl hi)⟩
      have hpre2 : (fun (ω : ContactGraphicalSample V) i ↦ g i (ω i)) ⁻¹'
          (I₂ : Set (ContactStreamIndex V)).pi A₂ =
          (I : Set (ContactStreamIndex V)).pi fun i ↦ g i ⁻¹' B' i := by
        ext ω; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, I, Finset.mem_union, B']
        exact ⟨fun h i _ ↦ by split_ifs with hi <;> [exact h i hi; trivial],
          fun h i hi ↦ by simpa [hi] using h i (Or.inr hi)⟩
      have hpre12 : ((fun (ω : ContactGraphicalSample V) i ↦ f i (ω i)) ⁻¹'
          (I₁ : Set (ContactStreamIndex V)).pi A₁) ∩
          ((fun (ω : ContactGraphicalSample V) i ↦ g i (ω i)) ⁻¹'
            (I₂ : Set (ContactStreamIndex V)).pi A₂) =
          (I : Set (ContactStreamIndex V)).pi fun i ↦ f i ⁻¹' A' i ∩ g i ⁻¹' B' i := by
        rw [hpre1, hpre2]; ext ω; simp only [Set.mem_inter_iff, Set.mem_pi]
        exact ⟨fun ⟨h1, h2⟩ i hi ↦ ⟨h1 i hi, h2 i hi⟩,
          fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩⟩
      rw [hpre12, hpre1, hpre2, contactGraphicalMeasure_def,
        Measure.infinitePi_pi _ fun i _ ↦ (hf i (hA' i)).inter (hg i (hB' i)),
        Measure.infinitePi_pi _ fun i _ ↦ hf i (hA' i),
        Measure.infinitePi_pi _ fun i _ ↦ hg i (hB' i), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp (hfg i)) (A' i) (B' i) (hA' i) (hB' i)
  rw [← hgen] at hind
  exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hind)

/-- Almost-sure set of well-behaved graphical samples: all streams have positive inter-arrivals and
nonexplosive partial sums tending to `∞`. -/
def goodGraphicalSet (V : Type*) : Set (ContactGraphicalSample V) :=
  {ω | ∀ i : ContactStreamIndex V, (∀ k : ℕ, 0 < ω i k) ∧
    Tendsto (fun n ↦ arrival streamNNReal n (ω i)) atTop atTop}

theorem ae_mem_goodGraphicalSet {V : Type*} [Countable V] :
    ∀ᵐ ω ∂(contactGraphicalMeasure V), ω ∈ goodGraphicalSet V := by
  refine ae_all_iff.mpr fun (i : ContactStreamIndex V) ↦ ?_
  have h1 : ∀ᵐ w ∂poissonStreamMeasure, (∀ k : ℕ, 0 < w k) ∧
      Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop :=
    ae_pos_poissonStreamMeasure.and ae_tendsto_arrival_streamNNReal
  have hmap : (contactGraphicalMeasure V).map (fun ω ↦ ω i) = poissonStreamMeasure := by
    rw [contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
  rw [← hmap] at h1
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable h1

theorem ae_noMarkAt_canonicalHarrisEnv {V : Type*} [Countable V] (rate : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ω ∂(contactGraphicalMeasure V),
      (∀ u : V, t ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : V, (t, 0) ∉ (canonicalHarrisEnv rate ω).arrows u v) := by
  have hrec : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (u : V) (n : ℕ), recoveryArrival u n ω ≠ t :=
    ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun n ↦ by
      rw [ae_iff, show {ω : ContactGraphicalSample V | ¬ recoveryArrival u n ω ≠ t} =
          (fun ω : ContactGraphicalSample V ↦ ω (Sum.inl u)) ⁻¹'
            {w | streamArrival 1 n w = t} from by ext; simp [recoveryArrival_def],
        ← Measure.map_apply (measurable_pi_apply (Sum.inl u))
          (measurable_streamArrival 1 n (measurableSet_singleton t)),
        contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
      exact poissonStreamMeasure_streamArrival_eq_zero one_pos n t
  have harr : ∀ᵐ ω ∂(contactGraphicalMeasure V),
      ∀ (u v : V) (n : ℕ), (arrowArrival rate u v n ω).1 ≠ t := by
    by_cases hrate : 0 < rate
    · exact ae_all_iff.mpr fun u ↦ ae_all_iff.mpr fun v ↦ ae_all_iff.mpr fun n ↦ by
        rw [ae_iff, show {ω : ContactGraphicalSample V | ¬ (arrowArrival rate u v n ω).1 ≠ t} =
            (fun ω : ContactGraphicalSample V ↦ ω (Sum.inr (u, v))) ⁻¹'
              {w | streamArrival rate n w = t} from by
                ext; simp [arrowArrival_def],
          ← Measure.map_apply (measurable_pi_apply (Sum.inr (u, v)))
            (measurable_streamArrival rate n (measurableSet_singleton t)),
          contactGraphicalMeasure_def, Measure.infinitePi_map_eval]
        exact poissonStreamMeasure_streamArrival_eq_zero hrate n t
    · exact ae_of_all _ fun _ _ _ _ ↦ by
        simp only [arrowArrival_def, streamArrival_def, hrate, ↓reduceIte]
        linarith
  filter_upwards [hrec, harr] with ω hr ha
  refine ⟨fun u ⟨n, hn⟩ ↦ hr u n hn, fun u v ⟨n, hn⟩ ↦ ha u v n (congrArg Prod.fst hn)⟩

theorem mem_range_streamArrival_truncateStream_iff {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop)
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) {τ : ℝ} (hτ : τ ≤ (t : ℝ)) :
    (∃ n : ℕ, streamArrival r n (truncateStream (Real.toNNReal r * t) w) = τ) ↔
      ∃ n : ℕ, streamArrival r n w = τ := by
  let rt : ℝ≥0 := Real.toNNReal r * t
  have hrt : (rt : ℝ) = r * (t : ℝ) := by
    simp [rt, Real.coe_toNNReal r hr.le]
  constructor
  · rintro ⟨n, hn⟩
    by_cases hlt : n < streamCount rt w
    · refine ⟨n, ?_⟩
      simp only [streamArrival_def, hr, ↓reduceIte] at hn ⊢
      rwa [streamPartialSum_truncateStream_of_lt rt w (Nat.succ_le_of_lt hlt)] at hn
    · have hgt := lt_streamPartialSum_truncateStream_of_ge rt w (not_lt.mp hlt)
      rw [hrt] at hgt
      have hdiv : (t : ℝ) < streamArrival r n (truncateStream rt w) := by
        simp only [streamArrival_def, hr, ↓reduceIte]
        exact (lt_div_iff₀ hr).mpr (by linarith)
      linarith
  · rintro ⟨n, hn⟩
    by_cases hlt : n < streamCount rt w
    · refine ⟨n, ?_⟩
      simp only [streamArrival_def, hr, ↓reduceIte] at hn ⊢
      rwa [streamPartialSum_truncateStream_of_lt rt w (Nat.succ_le_of_lt hlt)]
    · have hgt := lt_streamPartialSum_of_streamCount_lt hw rt (Nat.lt_succ_of_le (not_lt.mp hlt))
      rw [hrt] at hgt
      have hdiv : (t : ℝ) < streamArrival r n w := by
        simp only [streamArrival_def, hr, ↓reduceIte]
        exact (lt_div_iff₀ hr).mpr (by linarith)
      linarith

theorem mem_range_streamArrival_shiftStream_iff {w : ℕ → ℝ}
    (hw : Tendsto (fun n ↦ arrival streamNNReal n w) atTop atTop)
    {r : ℝ} (hr : 0 < r) (t : ℝ≥0) (hno : ∀ n : ℕ, streamArrival r n w ≠ (t : ℝ))
    {τ : ℝ} (hτ : 0 ≤ τ) :
    (∃ n : ℕ, streamArrival r n (shiftStream (Real.toNNReal r * t) w) = τ) ↔
      ∃ m : ℕ, streamArrival r m w = (t : ℝ) + τ := by
  let rt : ℝ≥0 := Real.toNNReal r * t
  have hrt : (rt : ℝ) = r * (t : ℝ) := by
    simp [rt, Real.coe_toNNReal r hr.le]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨streamCount rt w + n, ?_⟩
    have hps := streamPartialSum_shiftStream hw rt n
    rw [hrt] at hps
    simp only [streamArrival_def, hr, ↓reduceIte] at hn ⊢
    rw [← hps, add_div, mul_div_cancel_left₀ _ hr.ne', hn]
  · rintro ⟨m, hm⟩
    have hgt_t : (t : ℝ) < streamArrival r m w := by
      rcases hτ.eq_or_lt with rfl | hpos
      · exact False.elim (hno m (by simpa using hm))
      · linarith
    have hgt_ps : (rt : ℝ) < streamPartialSum (m + 1) w := by
      rw [hrt]
      simp only [streamArrival_def, hr, ↓reduceIte] at hgt_t
      have := (lt_div_iff₀ hr).mp hgt_t
      linarith
    have hcm : streamCount rt w ≤ m := by
      by_contra hlt
      have hle := streamPartialSum_le_of_le_streamCount hw rt (Nat.succ_le_of_lt (not_le.mp hlt))
      linarith
    refine ⟨m - streamCount rt w, ?_⟩
    have hps := streamPartialSum_shiftStream hw rt (m - streamCount rt w)
    have hidx : streamCount rt w + (m - streamCount rt w) + 1 = m + 1 := by omega
    rw [hidx, hrt] at hps
    simp only [streamArrival_def, hr, ↓reduceIte] at hm ⊢
    have hm' : streamPartialSum (m + 1) w = r * ((t : ℝ) + τ) := by
      rw [← hm]; field_simp [hr.ne']
    have hdiff : streamPartialSum (m - streamCount rt w + 1) (shiftStream rt w) = r * τ := by
      linarith
    rw [hdiff, mul_div_cancel_left₀ _ hr.ne']

theorem hasOpenPath_truncateSample_iff {V : Type*} {G : SimpleGraph V} {rate : ℝ}
    (hrate : 0 < rate) {t : ℝ≥0} {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodGraphicalSet V) {s t' : ℝ} (ht' : t' ≤ (t : ℝ)) {u v : V} :
    (canonicalHarrisEnv rate (truncateSample rate t ω)).HasOpenPath G rate s u t' v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate s u t' v := by
  have hrec : ∀ (x : V) (τ : ℝ), τ ≤ (t : ℝ) →
      (τ ∈ (canonicalHarrisEnv rate (truncateSample rate t ω)).recoveries x ↔
        τ ∈ (canonicalHarrisEnv rate ω).recoveries x) := fun x τ hτ ↦ by
    have h1 := mem_range_streamArrival_truncateStream_iff (hω (.inl x)).2 one_pos t hτ
    simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] using h1
  have harr : ∀ (x y : V) (τ : ℝ), τ ≤ (t : ℝ) →
      ((canonicalHarrisEnv rate (truncateSample rate t ω)).HasActiveArrow G rate x y τ ↔
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y τ) := fun x y τ hτ ↦ by
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, truncateSample_inr]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      mem_range_streamArrival_truncateStream_iff (hω (.inr (x, y))).2 hrate t hτ
  constructor
  · intro hp
    induction hp with
    | @residence a b x hab hfree =>
      refine .residence hab ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
      rw [← hrec x τ (hτ.2.trans ht')]
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
    | @arrowStep a m b x y z ham hmb hfree ha _ ih =>
      refine .arrowStep ham hmb ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
        ((harr x y m (hmb.trans ht')).mp ha) (ih ht')
      rw [← hrec x τ (hτ.2.trans (hmb.trans ht'))]
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
  · intro hp
    induction hp with
    | @residence a b x hab hfree =>
      refine .residence hab ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
      rw [hrec x τ (hτ.2.trans ht')]
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ
    | @arrowStep a m b x y z ham hmb hfree ha _ ih =>
      refine .arrowStep ham hmb ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ ↦ ?_)
        ((harr x y m (hmb.trans ht')).mpr ha) (ih ht')
      rw [hrec x τ (hτ.2.trans (hmb.trans ht'))]
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree τ hτ

theorem hasOpenPath_timeShiftSample_iff {V : Type*} {G : SimpleGraph V} {rate : ℝ}
    (hrate : 0 < rate) {t : ℝ≥0} {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodGraphicalSet V)
    (hno : (∀ u : V, (t : ℝ) ∉ (canonicalHarrisEnv rate ω).recoveries u) ∧
      (∀ u v : V, ((t : ℝ), 0) ∉ (canonicalHarrisEnv rate ω).arrows u v))
    {s s' : ℝ} (hs : 0 ≤ s) {u v : V} :
    (canonicalHarrisEnv rate (timeShiftSample rate t ω)).HasOpenPath G rate s u s' v ↔
      (canonicalHarrisEnv rate ω).HasOpenPath G rate ((t : ℝ) + s) u ((t : ℝ) + s') v := by
  have hrec : ∀ (x : V) (τ : ℝ), 0 ≤ τ →
      (τ ∈ (canonicalHarrisEnv rate (timeShiftSample rate t ω)).recoveries x ↔
        (t : ℝ) + τ ∈ (canonicalHarrisEnv rate ω).recoveries x) := fun x τ hτ ↦ by
    have hno_x : ∀ n : ℕ, streamArrival 1 n (ω (.inl x)) ≠ (t : ℝ) :=
      fun n hn ↦ hno.1 x ⟨n, hn⟩
    have h1 := mem_range_streamArrival_shiftStream_iff (hω (.inl x)).2 one_pos t hno_x hτ
    simpa [mem_recoveries_canonicalHarrisEnv_iff, recoveryArrival_def] using h1
  have harr : ∀ (x y : V) (τ : ℝ), 0 ≤ τ →
      ((canonicalHarrisEnv rate (timeShiftSample rate t ω)).HasActiveArrow G rate x y τ ↔
        (canonicalHarrisEnv rate ω).HasActiveArrow G rate x y ((t : ℝ) + τ)) := fun x y τ hτ ↦ by
    have hno_xy : ∀ n : ℕ, streamArrival rate n (ω (.inr (x, y))) ≠ (t : ℝ) :=
      fun n hn ↦ hno.2 x y ⟨n, Prod.ext hn rfl⟩
    simp only [hasActiveArrow_canonicalHarrisEnv_iff, timeShiftSample_inr]
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      mem_range_streamArrival_shiftStream_iff (hω (.inr (x, y))).2 hrate t hno_xy hτ
  constructor
  · intro hp
    induction hp with
    | @residence a b x hab hfree =>
      refine .residence (by linarith)
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
      have hsub : 0 ≤ τ - (t : ℝ) := by linarith [hτ.1]
      have hmem' : (t : ℝ) + (τ - (t : ℝ)) ∈ (canonicalHarrisEnv rate ω).recoveries x := by
        simpa using hmem
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree (τ - (t : ℝ))
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ ((hrec x _ hsub).mpr hmem')
    | @arrowStep a m b x y z ham hmb hfree ha _ ih =>
      refine .arrowStep (by linarith) (by linarith)
        ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
        ((harr x y m (hs.trans ham)).mp ha) (ih (hs.trans ham))
      have hsub : 0 ≤ τ - (t : ℝ) := by linarith [hτ.1]
      have hmem' : (t : ℝ) + (τ - (t : ℝ)) ∈ (canonicalHarrisEnv rate ω).recoveries x := by
        simpa using hmem
      exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree (τ - (t : ℝ))
        ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ ((hrec x _ hsub).mpr hmem')
  · have hback : ∀ {a b : ℝ} {x y : V},
        (canonicalHarrisEnv rate ω).HasOpenPath G rate a x b y → (t : ℝ) ≤ a →
        (canonicalHarrisEnv rate (timeShiftSample rate t ω)).HasOpenPath G rate
          (a - (t : ℝ)) x (b - (t : ℝ)) y := by
      intro a b x y hp ha
      induction hp with
      | @residence a₀ b₀ x₀ hab hfree =>
        refine .residence (by linarith)
          ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
        exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree ((t : ℝ) + τ)
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          ((hrec x₀ τ (by linarith [hτ.1])).mp hmem)
      | @arrowStep a₀ m₀ b₀ x₀ y₀ z₀ ham hmb hfree harrow _ ih =>
        have hm_sub : 0 ≤ m₀ - (t : ℝ) := by linarith
        refine .arrowStep (by linarith) (by linarith)
          ((HarrisEnv.isRecoveryFree_iff _ _ _ _).mpr fun τ hτ hmem ↦ ?_)
          ((harr x₀ y₀ (m₀ - (t : ℝ)) hm_sub).mpr (by simpa using harrow)) (ih (ha.trans ham))
        exact (HarrisEnv.isRecoveryFree_iff _ _ _ _).mp hfree ((t : ℝ) + τ)
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          ((hrec x₀ τ (by linarith [hτ.1])).mp hmem)
    intro hp
    simpa only [add_sub_cancel_left] using hback hp (by linarith)

theorem timeShiftSample_add {V : Type*} {rate : ℝ} {ω : ContactGraphicalSample V}
    (hω : ω ∈ goodGraphicalSet V) (s t : ℝ≥0) :
    timeShiftSample rate t (timeShiftSample rate s ω) = timeShiftSample rate (s + t) ω := by
  funext i
  cases i with
  | inl u =>
    exact shiftStream_add (hω (.inl u)).2 s t
  | inr p =>
    simpa [mul_add] using
      shiftStream_add (hω (.inr p)).2 (Real.toNNReal rate * s) (Real.toNNReal rate * t)

end GraphicalShift

/-! ### Spatial mixing and 0–1 law on `ℤ` -/

section SpatialErgodicity

private def coordRadius : ContactStreamIndex ℤ → ℕ
  | .inl u => u.natAbs
  | .inr (u, v) => max u.natAbs v.natAbs

theorem contactGraphicalMeasure_real_eq_zero_or_one_of_shift_invariant
    {S : Set (ContactGraphicalSample ℤ)} (hS : MeasurableSet S)
    (hinv : comapGraphicalSample (· + (1 : ℤ)) ⁻¹' S = S) :
    (contactGraphicalMeasure ℤ).real S = 0 ∨ (contactGraphicalMeasure ℤ).real S = 1 := by
  classical
  let μ := contactGraphicalMeasure ℤ
  have hinv_nat : ∀ k : ℕ, comapGraphicalSample (· + (k : ℤ)) ⁻¹' S = S := fun k ↦ by
    induction k with
    | zero =>
      have hid : comapGraphicalSample (· + (0 : ℤ)) = id := by
        funext ω i; cases i <;> simp [comapGraphicalSample_def]
      rw [Nat.cast_zero, hid, Set.preimage_id]
    | succ k ih =>
      have hcomp : comapGraphicalSample (· + ((k + 1 : ℕ) : ℤ)) =
          comapGraphicalSample (· + (k : ℤ)) ∘ comapGraphicalSample (· + (1 : ℤ)) := by
        funext ω i
        cases i with
        | inl u => simp [comapGraphicalSample_def, add_assoc]
        | inr p => rcases p with ⟨u, v⟩; simp [comapGraphicalSample_def, add_assoc]
      rw [hcomp, Set.preimage_comp, ih, hinv]
  let restrictF (I : Finset (ContactStreamIndex ℤ)) (ω : ContactGraphicalSample ℤ) :
      I → (ℕ → ℝ) := fun i ↦ ω i
  have hmeas_res (I : Finset (ContactStreamIndex ℤ)) : Measurable (restrictF I) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  let C : Set (Set (ContactGraphicalSample ℤ)) :=
    {D | ∃ (I : Finset (ContactStreamIndex ℤ)) (E : Set (I → (ℕ → ℝ))),
      MeasurableSet E ∧ D = restrictF I ⁻¹' E}
  have hC_ring : IsSetRing C := by
    refine ⟨⟨∅, ∅, MeasurableSet.empty, rfl⟩, ?_, ?_⟩
    · rintro _ _ ⟨I₁, E₁, hE₁, rfl⟩ ⟨I₂, E₂, hE₂, rfl⟩
      let I := I₁ ∪ I₂
      let p₁ : (I → (ℕ → ℝ)) → (I₁ → (ℕ → ℝ)) := fun f i ↦ f ⟨i.1, Finset.mem_union_left I₂ i.2⟩
      let p₂ : (I → (ℕ → ℝ)) → (I₂ → (ℕ → ℝ)) := fun f i ↦ f ⟨i.1, Finset.mem_union_right I₁ i.2⟩
      have hp₁ : Measurable p₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hp₂ : Measurable p₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      refine ⟨I, p₁ ⁻¹' E₁ ∪ p₂ ⁻¹' E₂, (hp₁ hE₁).union (hp₂ hE₂), ?_⟩
      ext ω; rfl
    · rintro _ _ ⟨I₁, E₁, hE₁, rfl⟩ ⟨I₂, E₂, hE₂, rfl⟩
      let I := I₁ ∪ I₂
      let p₁ : (I → (ℕ → ℝ)) → (I₁ → (ℕ → ℝ)) := fun f i ↦ f ⟨i.1, Finset.mem_union_left I₂ i.2⟩
      let p₂ : (I → (ℕ → ℝ)) → (I₂ → (ℕ → ℝ)) := fun f i ↦ f ⟨i.1, Finset.mem_union_right I₁ i.2⟩
      have hp₁ : Measurable p₁ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      have hp₂ : Measurable p₂ := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _
      refine ⟨I, p₁ ⁻¹' E₁ \ p₂ ⁻¹' E₂, (hp₁ hE₁).diff (hp₂ hE₂), ?_⟩
      ext ω; rfl
  have hC_cov : ∃ D : Set (Set (ContactGraphicalSample ℤ)),
      D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    rintro _ rfl
    exact ⟨∅, Set.univ, MeasurableSet.univ, rfl⟩
  have hgen : (inferInstance : MeasurableSpace (ContactGraphicalSample ℤ)) =
      MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · rw [MeasurableSpace.pi_eq_generateFrom_projections]
      refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨i, B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom
        ⟨{i}, (fun f : ({i} : Finset _) → (ℕ → ℝ) ↦ f ⟨i, Finset.mem_singleton_self i⟩) ⁻¹' B,
          measurable_pi_apply _ hB, rfl⟩
    · rintro _ ⟨I, E, hE, rfl⟩
      exact hmeas_res I hE
  have hsq : μ.real S = (μ.real S) ^ 2 := by
    refine le_antisymm ?_ ?_ <;> refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    all_goals
      have hε4 : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by linarith)
      obtain ⟨D, ⟨I, E, hE, rfl⟩, hDS⟩ :=
        exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hgen hS hε4
      let D := restrictF I ⁻¹' E
      have hD_meas : MeasurableSet D := hmeas_res I hE
      have hDS_real : μ.real (symmDiff D S) ≤ ε / 4 := by
        have hlt := ENNReal.toReal_mono ENNReal.ofReal_ne_top hDS.le
        rw [ENNReal.toReal_ofReal (by linarith)] at hlt
        exact hlt
      let M : ℕ := 2 * I.sup coordRadius + 1
      let T := comapGraphicalSample (· + (M : ℤ))
      have hT_mp : MeasurePreserving T μ μ :=
        measurePreserving_comapGraphicalSample (add_left_injective (M : ℤ))
      let shiftIdx : ContactStreamIndex ℤ → ContactStreamIndex ℤ :=
        Sum.map (· + (M : ℤ)) (Prod.map (· + (M : ℤ)) (· + (M : ℤ)))
      let J : Finset (ContactStreamIndex ℤ) := I.image shiftIdx
      have hdisj : Disjoint I J := by
        rw [Finset.disjoint_left]
        intro j hjI hjJ
        obtain ⟨i, hiI, hij⟩ := Finset.mem_image.mp hjJ
        have hi_le : coordRadius i ≤ I.sup coordRadius := Finset.le_sup hiI
        have hj_le : coordRadius j ≤ I.sup coordRadius := Finset.le_sup hjI
        cases i with
        | inl u =>
          cases j with
          | inl v =>
            simp only [shiftIdx, Sum.map_inl, Sum.inl.injEq] at hij
            simp only [coordRadius] at hi_le hj_le
            omega
          | inr _ => simp [shiftIdx] at hij
        | inr p =>
          cases j with
          | inl _ => simp [shiftIdx] at hij
          | inr q =>
            rcases p with ⟨p1, p2⟩
            rcases q with ⟨q1, q2⟩
            simp only [shiftIdx, Sum.map_inr, Prod.map_apply, Sum.inr.injEq, Prod.mk.injEq] at hij
            simp only [coordRadius] at hi_le hj_le
            have : p1.natAbs ≤ I.sup coordRadius := le_trans (le_max_left _ _) hi_le
            have : q1.natAbs ≤ I.sup coordRadius := le_trans (le_max_left _ _) hj_le
            omega
      have hind_res : IndepFun (restrictF I) (restrictF J) μ := by
        have hi : iIndepFun (fun (i : ContactStreamIndex ℤ) (ω : ContactGraphicalSample ℤ) ↦ ω i)
            μ := by
          rw [show μ = Measure.infinitePi (fun _ ↦ poissonStreamMeasure) from
            contactGraphicalMeasure_def ℤ]
          exact iIndepFun_infinitePi fun _ ↦ measurable_id
        exact hi.indepFun_finset I J hdisj fun i ↦ measurable_pi_apply i
      let pullE : (J → (ℕ → ℝ)) → (I → (ℕ → ℝ)) :=
        fun f i ↦ f ⟨shiftIdx i.1, Finset.mem_image_of_mem shiftIdx i.2⟩
      have hpullE : Measurable pullE := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hTD : T ⁻¹' D = restrictF J ⁻¹' (pullE ⁻¹' E) := by
        ext ω
        simp only [Set.mem_preimage, D, restrictF, T, pullE, shiftIdx]
        refine iff_of_eq (congrArg (· ∈ E) ?_)
        funext i
        cases i.1 <;> rfl
      have hD_ind : μ.real (D ∩ T ⁻¹' D) = (μ.real D) ^ 2 := by
        rw [hTD, Measure.real_def,
          (indepFun_iff_measure_inter_preimage_eq_mul.mp hind_res) E (pullE ⁻¹' E) hE (hpullE hE),
          ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← hTD,
          hT_mp.measureReal_preimage hD_meas.nullMeasurableSet, sq]
      have hS_TD : μ.real (symmDiff S (T ⁻¹' D)) ≤ ε / 4 := by
        rw [← hinv_nat M, ← Set.preimage_symmDiff,
          hT_mp.measureReal_preimage (hS.symmDiff hD_meas).nullMeasurableSet, symmDiff_comm]
        exact hDS_real
      have hSD_diff : |μ.real S - μ.real D| ≤ ε / 4 := by
        have h1 : μ.real S - μ.real D ≤ μ.real (symmDiff D S) := by
          have hsub : S ⊆ D ∪ symmDiff D S := fun x hx ↦ by
            by_cases h : x ∈ D
            · exact Or.inl h
            · exact Or.inr (Or.inr ⟨hx, h⟩)
          have := (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
            (measureReal_union_le _ _)
          linarith
        have h2 : μ.real D - μ.real S ≤ μ.real (symmDiff D S) := by
          have hsub : D ⊆ S ∪ symmDiff D S := fun x hx ↦ by
            by_cases h : x ∈ S
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨hx, h⟩)
          have := (measureReal_mono (μ := μ) hsub (measure_ne_top μ _)).trans
            (measureReal_union_le _ _)
          linarith
        exact abs_sub_le_iff.mpr ⟨h1.trans hDS_real, h2.trans hDS_real⟩
      have hS_inter_diff : |μ.real S - μ.real (D ∩ T ⁻¹' D)| ≤ ε / 2 := by
        have hsub1 : S ⊆ (D ∩ T ⁻¹' D) ∪ symmDiff D S ∪ symmDiff S (T ⁻¹' D) := fun x hx ↦ by
          by_cases h1 : x ∈ D
          · by_cases h2 : x ∈ T ⁻¹' D
            · exact Or.inl (Or.inl ⟨h1, h2⟩)
            · exact Or.inr (Or.inl ⟨hx, h2⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hx, h1⟩))
        have hsub2 : D ∩ T ⁻¹' D ⊆ S ∪ symmDiff D S := fun x hx ↦ by
          by_cases h : x ∈ S
          · exact Or.inl h
          · exact Or.inr (Or.inl ⟨hx.1, h⟩)
        have h1 : μ.real S - μ.real (D ∩ T ⁻¹' D) ≤ ε / 2 := by
          have ha1 : μ.real S ≤
              μ.real ((D ∩ T ⁻¹' D) ∪ symmDiff D S) + μ.real (symmDiff S (T ⁻¹' D)) :=
            (measureReal_mono (μ := μ) hsub1 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
          have ha2 : μ.real ((D ∩ T ⁻¹' D) ∪ symmDiff D S) ≤
              μ.real (D ∩ T ⁻¹' D) + μ.real (symmDiff D S) :=
            measureReal_union_le _ _
          linarith
        have h2 : μ.real (D ∩ T ⁻¹' D) - μ.real S ≤ ε / 2 := by
          have ha := (measureReal_mono (μ := μ) hsub2 (measure_ne_top μ _)).trans
            (measureReal_union_le _ _)
          linarith
        exact abs_sub_le_iff.mpr ⟨h1, h2⟩
      have hsq_diff : |(μ.real S) ^ 2 - (μ.real D) ^ 2| ≤ ε / 2 := by
        have hfact : (μ.real S) ^ 2 - (μ.real D) ^ 2 =
            (μ.real S - μ.real D) * (μ.real S + μ.real D) := by ring
        rw [hfact, abs_mul]
        have hsum_le : |μ.real S + μ.real D| ≤ 2 := by
          rw [abs_of_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg)]
          have h1 : μ.real S ≤ 1 := measureReal_le_one
          have h2 : μ.real D ≤ 1 := measureReal_le_one
          linarith
        calc |μ.real S - μ.real D| * |μ.real S + μ.real D|
            ≤ (ε / 4) * 2 := mul_le_mul hSD_diff hsum_le (abs_nonneg _) (by linarith)
          _ = ε / 2 := by ring
      rw [hD_ind] at hS_inter_diff
      have htot : |μ.real S - (μ.real S) ^ 2| ≤ ε := by
        calc |μ.real S - (μ.real S) ^ 2|
            = |(μ.real S - (μ.real D) ^ 2) - ((μ.real S) ^ 2 - (μ.real D) ^ 2)| := by ring_nf
          _ ≤ |μ.real S - (μ.real D) ^ 2| + |(μ.real S) ^ 2 - (μ.real D) ^ 2| := abs_sub _ _
          _ ≤ ε / 2 + ε / 2 := add_le_add hS_inter_diff hsq_diff
          _ = ε := by ring
      linarith [(abs_sub_le_iff.mp htot).1, (abs_sub_le_iff.mp htot).2]
  have hprod : μ.real S * (1 - μ.real S) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by linarith)

theorem globalSurvivalEvent_finset_eq_biUnion {V : Type*} (G : SimpleGraph V) (rate : ℝ)
    (F : Finset V) :
    globalSurvivalEvent G rate (F : Set V) = ⋃ u ∈ F, globalSurvivalEvent G rate {u} := by
  classical
  ext ω
  simp only [mem_globalSurvivalEvent_iff, Set.mem_iUnion]
  constructor
  · intro hF
    by_contra hnone
    push Not at hnone
    choose T hT0 hT using fun u (hu : u ∈ F) ↦ hnone u hu
    let M : ℝ := F.sup' (by
        obtain ⟨v, u, hu, _⟩ := hF 0 le_rfl
        exact ⟨u, Finset.mem_coe.mp hu⟩)
      fun u ↦ if hu : u ∈ F then T u hu else 0
    have hM0 : 0 ≤ M := by
      obtain ⟨v, u, hu, _⟩ := hF 0 le_rfl
      have huF : u ∈ F := Finset.mem_coe.mp hu
      have hle : (if h : u ∈ F then T u h else 0) ≤ M :=
        Finset.le_sup' (f := fun x ↦ if hx : x ∈ F then T x hx else 0) huF
      rw [dite_eq_left huF] at hle
      exact (hT0 u huF).trans hle
    obtain ⟨v, u, hu, hp⟩ := hF M hM0
    have huF : u ∈ F := Finset.mem_coe.mp hu
    have hTM : T u huF ≤ M := by
      have hle := Finset.le_sup' (f := fun x ↦ if hx : x ∈ F then T x hx else 0) huF
      simpa [huF] using hle
    obtain ⟨w, hpw, _⟩ := (HarrisEnv.hasOpenPath_iff_exists_mid (hT0 u huF) hTM).mp hp
    exact (Set.eq_empty_iff_forall_notMem.mp (hT u huF)) w ⟨u, rfl, hpw⟩
  · rintro ⟨u, huF, hu⟩ t ht
    obtain ⟨v, x, hx, hp⟩ := hu t ht
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨v, u, Finset.mem_coe.mpr huF, hp⟩

theorem tendsto_contactGraphicalMeasure_real_globalSurvivalEvent_Icc {rate : ℝ}
    (hpos : 0 < (contactGraphicalMeasure ℤ).real (globalSurvivalEvent intLineGraph rate {0})) :
    Tendsto (fun n : ℕ ↦ (contactGraphicalMeasure ℤ).real
      (globalSurvivalEvent intLineGraph rate (Set.Icc (-(n : ℤ)) (n : ℤ)))) atTop (𝓝 1) := by
  let B : Set (ContactGraphicalSample ℤ) := ⋃ k : ℤ, globalSurvivalEvent intLineGraph rate {k}
  have hB_meas : MeasurableSet B :=
    MeasurableSet.iUnion fun k ↦ measurableSet_globalSurvivalEvent intLineGraph rate {k}
  have hB_inv : comapGraphicalSample (· + (1 : ℤ)) ⁻¹' B = B := by
    ext ω
    simp only [Set.mem_preimage, B, Set.mem_iUnion]
    have hstep : ∀ k : ℤ,
        comapGraphicalSample (· + (1 : ℤ)) ω ∈ globalSurvivalEvent intLineGraph rate {k} ↔
        ω ∈ globalSurvivalEvent intLineGraph rate {k + 1} := fun k ↦ by
      have hpre := preimage_globalSurvivalEvent_comapGraphicalSample_iso
        (intLineTranslateIso 1) rate {k}
      have hf : (⇑(intLineTranslateIso 1) : ℤ → ℤ) = (· + (1 : ℤ)) := rfl
      rw [hf] at hpre
      simpa [Set.image_singleton] using Set.ext_iff.mp hpre ω
    simp_rw [hstep]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k + 1, hk⟩, fun ⟨k, hk⟩ ↦ ⟨k - 1, by simpa using hk⟩⟩
  have hB_pos : 0 < (contactGraphicalMeasure ℤ).real B :=
    hpos.trans_le (measureReal_mono
      (Set.subset_iUnion (fun k : ℤ ↦ globalSurvivalEvent intLineGraph rate {k}) 0)
      (measure_ne_top _ _))
  have hB_one : (contactGraphicalMeasure ℤ).real B = 1 :=
    (contactGraphicalMeasure_real_eq_zero_or_one_of_shift_invariant hB_meas hB_inv).resolve_left
      hB_pos.ne'
  have hunion :
      (⋃ n : ℕ, globalSurvivalEvent intLineGraph rate (Set.Icc (-(n : ℤ)) (n : ℤ))) = B := by
    ext ω
    simp only [Set.mem_iUnion, B]
    constructor
    · rintro ⟨n, hω⟩
      rw [show (Set.Icc (-(n : ℤ)) (n : ℤ)) = ((Finset.Icc (-(n : ℤ)) (n : ℤ)) : Set ℤ) by simp,
        globalSurvivalEvent_finset_eq_biUnion] at hω
      obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hω
      exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      refine ⟨k.natAbs, globalSurvivalEvent_mono_set intLineGraph rate ?_ hk⟩
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst x
      exact ⟨by omega, by omega⟩
  have hmono : Monotone fun n : ℕ ↦
      globalSurvivalEvent intLineGraph rate (Set.Icc (-(n : ℤ)) (n : ℤ)) := fun m n hmn ↦
    globalSurvivalEvent_mono_set intLineGraph rate fun x ⟨hx1, hx2⟩ ↦
      ⟨by omega, by omega⟩
  have htend := tendsto_measure_iUnion_atTop (μ := contactGraphicalMeasure ℤ) hmono
  rw [hunion] at htend
  have hreal : Tendsto (fun n : ℕ ↦ ((contactGraphicalMeasure ℤ)
      (globalSurvivalEvent intLineGraph rate (Set.Icc (-(n : ℤ)) (n : ℤ)))).toReal)
      atTop (𝓝 ((contactGraphicalMeasure ℤ) B).toReal) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend
  simpa only [← Measure.real_def, hB_one] using hreal

end SpatialErgodicity

end ProbabilityTheory
