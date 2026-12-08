module

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.MarkovChain.FosterDrift
public import PaperLib.Probability.MarkovChain.PositiveRecurrence
public import TauCeti.Probability.MarkovChain.ClosedClass

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Probability.Kernel.Invariance
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Communication
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Recurrence
import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.ReturnMean
import TauCeti.Probability.MarkovChain.StrongMarkov.Basic
import TauCeti.Probability.MarkovChain.Visits

/-!
# State-Dependent Multi-Step Foster–Lyapunov Positive Recurrence

Multi-step (state-dependent) Foster–Lyapunov drift theory for discrete-time homogeneous Markov
chains (Robert, *Stochastic Networks and Queues*, Theorem 8.6; Meyn–Tweedie): hitting-time and
set return-time bounds under state-dependent drift `ε * n(x) + P^{n(x)} V(x) ≤ V(x)` outside a
finite set `A`, positive recurrence from finite mean set return times on `A`, state-dependent
Foster positive recurrence criteria in `ℝ≥0∞` and `ℝ` (`tsum` and Bochner-integral) forms,
closed-class subtype invariance of positive recurrence and transient nullity under invariant
measures, and `[Nontrivial]` infinite-state positive and sharpness witnesses.

## Main declarations

* Hitting & return-time bounds: `mul_meanSetHittingTime_le_of_stateDependentFoster`,
  `meanSetHittingTime_le_of_stateDependentFoster`, `meanSetReturnTime_le_of_stateDependentFoster`,
  `meanSetReturnTime_lt_top_of_stateDependentFoster`.
* State-dependent Foster positive recurrence:
  `isPositiveRecurrent_of_forall_mem_meanSetReturnTime_lt_top`,
  `isPositiveRecurrent_of_stateDependentFoster`,
  `existsUnique_invariant_probabilityMeasure_of_stateDependentFoster`,
  `isPositiveRecurrent_of_stateDependentFoster_real`,
  `existsUnique_invariant_probabilityMeasure_of_stateDependentFoster_real`,
  `isPositiveRecurrent_of_stateDependentFoster_bddBelow`,
  `isPositiveRecurrent_of_stateDependentFoster_integral`,
  `existsUnique_invariant_probabilityMeasure_of_stateDependentFoster_integral`.
* Closed-class transfer & transient nullity: `meanReturnTime_subtype_state_dependent_foster`,
  `Invariant.apply_singleton_eq_zero_of_isTransient`.
* Witnesses: `twoStepDecayTransition`, `twoStepDecayKernel`, `twoStepDecayKernel_apply_zero`,
  `twoStepDecayKernel_apply_odd`, `twoStepDecayKernel_apply_even`,
  `isIrreducible_twoStepDecayKernel`, `isPositiveRecurrent_twoStepDecayKernel_of_foster`,
  `exists_infinite_isPositiveRecurrent_of_stateDependentFoster`,
  `exists_zero_step_counterexample_stateDependentFoster`,
  `exists_zero_drift_counterexample_stateDependentFoster`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology

namespace ProbabilityTheory.Kernel

/-! ### 1. State-dependent Foster hitting-time and return-time bounds -/

section StateDependentClock

private def sampledClock {S : Type*} (A : Set S) [DecidablePred (· ∈ A)] (n : S → ℕ) :
    ℕ → (ℕ → S) → ℕ
  | 0, _ => 0
  | k + 1, ω =>
    let t := sampledClock A n k ω
    if ω t ∈ A then t else t + n (ω t)

private lemma sampledClock_mono {S : Type*} {A : Set S} [DecidablePred (· ∈ A)] (n : S → ℕ)
    (ω : ℕ → S) : Monotone (fun k ↦ sampledClock A n k ω) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    refine ih.trans ?_
    dsimp [sampledClock]
    split_ifs <;> omega

private lemma le_sampledClock_of_forall_notMem {S : Type*} {A : Set S} [DecidablePred (· ∈ A)]
    (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x) {ω : ℕ → S}
    (hnot : ∀ k, ω (sampledClock A n k ω) ∉ A) (k : ℕ) : k ≤ sampledClock A n k ω := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hstep : sampledClock A n (k + 1) ω =
        sampledClock A n k ω + n (ω (sampledClock A n k ω)) := by
      simp [sampledClock, hnot k]
    rw [hstep]
    have := hn_pos _ (hnot k)
    omega

private lemma hittingAfter_zero_le_iSup_sampledClock {S : Type*} {A : Set S}
    [DecidablePred (· ∈ A)] (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x) (ω : ℕ → S) :
    ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) A 0 ω) ≤
      ⨆ k : ℕ, (sampledClock A n k ω : ℝ≥0∞) := by
  by_cases hhit : ∃ k, ω (sampledClock A n k ω) ∈ A
  · obtain ⟨k, hk⟩ := hhit
    have hle : hittingAfter (fun j ω ↦ ω j) A 0 ω ≤ sampledClock A n k ω :=
      hittingAfter_le_of_mem (Nat.zero_le _) hk
    exact (ENat.toENNReal_mono hle).trans_eq (ENat.toENNReal_coe _) |>.trans
      (le_iSup (fun m ↦ (sampledClock A n m ω : ℝ≥0∞)) k)
  · push Not at hhit
    have htop : (⨆ k : ℕ, (sampledClock A n k ω : ℝ≥0∞)) = ⊤ := by
      rw [iSup_eq_top]
      intro b hb
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_gt hb.ne
      exact ⟨k, hk.trans_le (Nat.cast_le.mpr (le_sampledClock_of_forall_notMem n hn_pos hhit k))⟩
    rw [htop]
    exact le_top

end StateDependentClock

section StateDependentHitting

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

private lemma isStoppingTime_sampledClock {A : Set S} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {n : S → ℕ} (hn : Measurable n) (k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (fun ω : ℕ → S ↦ (sampledClock A n k ω : WithTop ℕ)) := by
  induction k with
  | zero => exact isStoppingTime_const _ 0
  | succ k ih =>
    intro r
    have hset : {ω : ℕ → S | (sampledClock A n (k + 1) ω : WithTop ℕ) ≤ r} =
        ⋃ m ∈ Finset.range (r + 1),
          {ω | (sampledClock A n k ω : WithTop ℕ) = m} ∩
            {ω | (if ω m ∈ A then m else m + n (ω m)) ≤ r} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Finset.mem_range,
        exists_prop]
      constructor
      · intro hle
        have hle' : sampledClock A n (k + 1) ω ≤ r := WithTop.coe_le_coe.mp hle
        have hkm : sampledClock A n k ω ≤ sampledClock A n (k + 1) ω :=
          sampledClock_mono n ω (Nat.le_succ k)
        refine ⟨sampledClock A n k ω, Nat.lt_succ_of_le (hkm.trans hle'), rfl, ?_⟩
        simpa [sampledClock] using hle'
      · rintro ⟨m, _, hkm, hmle⟩
        have hkm' : sampledClock A n k ω = m := WithTop.coe_eq_coe.mp hkm
        exact WithTop.coe_le_coe.mpr (by simpa [sampledClock, hkm'] using hmle)
    change MeasurableSet[Filtration.piLE r]
      {ω : ℕ → S | (sampledClock A n (k + 1) ω : WithTop ℕ) ≤ r}
    rw [hset]
    refine MeasurableSet.biUnion (Finset.range (r + 1)).countable_toSet fun m hm ↦ ?_
    have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    refine .inter (Filtration.piLE.mono hmr _ (ih.measurableSet_eq_of_countable m)) ?_
    have heval : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S) r] (fun ω : ℕ → S ↦ ω m) := by
      change Measurable[MeasurableSpace.pi.comap (Preorder.restrictLe (π := fun _ : ℕ ↦ S) r)]
        ((fun f : (j : Set.Iic r) → S ↦ f ⟨m, hmr⟩) ∘
          Preorder.restrictLe (π := fun _ : ℕ ↦ S) r)
      exact (measurable_pi_apply (⟨m, hmr⟩ : Set.Iic r)).comp (comap_measurable _)
    have hcond : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ S) r]
        (fun ω : ℕ → S ↦ if ω m ∈ A then m else m + n (ω m)) :=
      Measurable.ite (heval hA) measurable_const (measurable_const.add (hn.comp heval))
    exact hcond measurableSet_Iic

private lemma measurable_eval_comp_nat {A : Set S} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    {n : S → ℕ} (hn : Measurable n) {V : S → ℝ≥0∞} (hV : Measurable V) :
    Measurable fun η : ℕ → S ↦ V (η (if η 0 ∈ A then 0 else n (η 0))) := by
  intro s hs
  have heq : (fun η : ℕ → S ↦ V (η (if η 0 ∈ A then 0 else n (η 0)))) ⁻¹' s =
      ⋃ m : ℕ, {η : ℕ → S | (if η 0 ∈ A then 0 else n (η 0)) = m} ∩
        ((fun η : ℕ → S ↦ V (η m)) ⁻¹' s) := by
    ext η
    simp [Set.mem_preimage]
  rw [heq]
  have hidx : Measurable fun η : ℕ → S ↦ if η 0 ∈ A then 0 else n (η 0) :=
    Measurable.ite (hA.preimage (measurable_pi_apply 0)) measurable_const
      (hn.comp (measurable_pi_apply 0))
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_singleton m).preimage hidx).inter ((hV.comp (measurable_pi_apply m)) hs)

private lemma measurable_sampledClock_ennreal {A : Set S} [DecidablePred (· ∈ A)]
    (hA : MeasurableSet A) {n : S → ℕ} (hn : Measurable n) (m : ℕ) :
    Measurable fun ω : ℕ → S ↦ (sampledClock A n m ω : ℝ≥0∞) := by
  have hs := (isStoppingTime_sampledClock hA hn m).measurable'
  have h_untop : (fun ω ↦ (sampledClock A n m ω : ℝ≥0∞)) =
      fun ω ↦ (((sampledClock A n m ω : WithTop ℕ)).untopA : ℝ≥0∞) := funext fun _ ↦ rfl
  rw [h_untop]
  exact Measurable.of_discrete.comp ((measurable_of_countable WithTop.untopA).comp hs)

/-- **State-dependent Foster hitting-time bound (multiplicative form):**
under state-dependent drift `ε * n(x) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x` outside `A`
with `0 < n x`, we have `ε * κ.meanSetHittingTime A x ≤ V x` for every `x : S`. -/
theorem mul_meanSetHittingTime_le_of_stateDependentFoster {A : Set S} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} {n : S → ℕ} (hn : Measurable n)
    (hn_pos : ∀ x ∉ A, 0 < n x) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x) (x : S) :
    ε * κ.meanSetHittingTime A x ≤ V x := by
  classical
  let P := markovChainLaw (Measure.dirac x) κ
  let g : (ℕ → S) → ℝ≥0∞ := fun η ↦
    ε * (if η 0 ∈ A then 0 else (n (η 0) : ℝ≥0∞)) +
      V (η (if η 0 ∈ A then 0 else n (η 0)))
  have hstep_meas : Measurable fun η : ℕ → S ↦
      (if η 0 ∈ A then (0 : ℝ≥0∞) else (n (η 0) : ℝ≥0∞)) :=
    Measurable.ite (hA.preimage (measurable_pi_apply 0)) measurable_const
      (Measurable.of_discrete.comp (hn.comp (measurable_pi_apply 0)))
  have hg_meas : Measurable g :=
    (measurable_const.mul hstep_meas).add (measurable_eval_comp_nat hA hn hV)
  have hy_bound (y : S) : ∫⁻ η, g η ∂markovChainLaw (Measure.dirac y) κ ≤ V y := by
    have hV0 : ∀ᵐ η ∂markovChainLaw (Measure.dirac y) κ, V (η 0) = V y :=
      κ.ae_eval_zero_mem_of_mem ((measurableSet_singleton (V y)).preimage hV) rfl
    by_cases hyA : y ∈ A
    · have hae : ∀ᵐ η ∂markovChainLaw (Measure.dirac y) κ, g η = V y := by
        filter_upwards [κ.ae_eval_zero_mem_of_mem hA hyA, hV0] with η hηA hηV
        simp [g, hηA, hηV]
      rw [lintegral_congr_ae hae, MeasureTheory.lintegral_const, measure_univ, mul_one]
    · have hn0 : ∀ᵐ η ∂markovChainLaw (Measure.dirac y) κ, n (η 0) = n y :=
        κ.ae_eval_zero_mem_of_mem ((measurableSet_singleton (n y)).preimage hn) rfl
      have hae : ∀ᵐ η ∂markovChainLaw (Measure.dirac y) κ,
          g η = ε * (n y : ℝ≥0∞) + V (η (n y)) := by
        filter_upwards [κ.ae_eval_zero_mem_of_mem hA.compl hyA, hn0] with η hηA hηn
        simp [g, show η 0 ∉ A from hηA, hηn]
      rw [lintegral_congr_ae hae, lintegral_add_left measurable_const,
        MeasureTheory.lintegral_const, measure_univ, mul_one,
        ← MeasureTheory.lintegral_map hV (measurable_pi_apply (n y)),
        Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ n y).measurable]
      exact hdrift y hyA
  have hind (k : ℕ) :
      ε * (∫⁻ ω, (sampledClock A n k ω : ℝ≥0∞) ∂P) +
        ∫⁻ ω, V (ω (sampledClock A n k ω)) ∂P ≤ V x := by
    induction k with
    | zero =>
      have h0 : ∀ ω : ℕ → S, (sampledClock A n 0 ω : ℝ≥0∞) = 0 := fun _ ↦ Nat.cast_zero
      have hV_dirac : ∫⁻ ω, V (ω 0) ∂P = V x := by
        rw [← MeasureTheory.lintegral_map hV (measurable_pi_apply 0),
          markovChainLaw_map_eval_zero, lintegral_dirac' x hV]
      simp_rw [h0, lintegral_zero, mul_zero, zero_add]
      exact hV_dirac.le
    | succ k ih =>
      let τ : (ℕ → S) → WithTop ℕ := fun ω ↦ (sampledClock A n k ω : WithTop ℕ)
      have hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ :=
        isStoppingTime_sampledClock hA hn k
      let θ : (ℕ → S) → ℕ → S := stoppedValue (fun m ↦ (shift S)^[m]) τ
      let Y : (ℕ → S) → S := stoppedValue (fun m ω ↦ ω m) τ
      have hθ_meas : Measurable θ :=
        measurable_stoppedValue_of_countable (fun m ↦ measurable_shift_iterate m) hτ.measurable'
      have hY_meas : Measurable Y :=
        (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
      have hY_eq (ω : ℕ → S) : Y ω = ω (sampledClock A n k ω) := rfl
      have hθ_apply (ω : ℕ → S) (j : ℕ) : θ ω j = ω (sampledClock A n k ω + j) := by
        rw [show θ ω j = (shift S)^[(τ ω).untopA] ω j from rfl, shift_iterate_apply, Nat.add_comm]
        rfl
      have hlaw : P.map θ = markovChainLaw (P.map Y) κ := by
        have hS : (Set.univ ∩ {ω : ℕ → S | τ ω ≠ ⊤}) = Set.univ := by
          ext ω; simp [τ]
        have hsm := Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate
          (Measure.dirac x) κ hτ MeasurableSet.univ
        rwa [hS, Measure.restrict_univ] at hsm
      have hsucc_eq (ω : ℕ → S) :
          ε * (sampledClock A n (k + 1) ω : ℝ≥0∞) + V (ω (sampledClock A n (k + 1) ω)) =
            ε * (sampledClock A n k ω : ℝ≥0∞) + g (θ ω) := by
        dsimp only [sampledClock, g]
        rw [hθ_apply ω 0, Nat.add_zero]
        by_cases hmem : ω (sampledClock A n k ω) ∈ A
        · simp [hmem, hθ_apply ω 0]
        · simp only [hmem, ↓reduceIte, Nat.cast_add, mul_add]
          rw [hθ_apply ω (n (ω (sampledClock A n k ω))), add_assoc]
      have hck_meas := measurable_sampledClock_ennreal hA hn k
      have hck1_meas := measurable_sampledClock_ennreal hA hn (k + 1)
      have hg_bound : ∫⁻ ω, g (θ ω) ∂P ≤ ∫⁻ ω, V (ω (sampledClock A n k ω)) ∂P := by
        rw [← MeasureTheory.lintegral_map hg_meas hθ_meas, hlaw, Measure.markovChainLaw_eq_comp,
          Measure.lintegral_bind κ.markovChainKernel.measurable.aemeasurable hg_meas.aemeasurable,
          MeasureTheory.lintegral_map (Measurable.lintegral_kernel hg_meas) hY_meas]
        refine lintegral_mono fun ω ↦ ?_
        rw [hY_eq, markovChainKernel_apply]
        exact hy_bound (ω (sampledClock A n k ω))
      calc ε * (∫⁻ ω, (sampledClock A n (k + 1) ω : ℝ≥0∞) ∂P) +
            ∫⁻ ω, V (ω (sampledClock A n (k + 1) ω)) ∂P
          = (∫⁻ ω, ε * (sampledClock A n (k + 1) ω : ℝ≥0∞) ∂P) +
              ∫⁻ ω, V (ω (sampledClock A n (k + 1) ω)) ∂P := by
            rw [lintegral_const_mul _ hck1_meas]
        _ = ∫⁻ ω, (ε * (sampledClock A n (k + 1) ω : ℝ≥0∞) +
              V (ω (sampledClock A n (k + 1) ω))) ∂P :=
            (lintegral_add_left (measurable_const.mul hck1_meas) _).symm
        _ = ∫⁻ ω, (ε * (sampledClock A n k ω : ℝ≥0∞) + g (θ ω)) ∂P :=
            lintegral_congr hsucc_eq
        _ = (∫⁻ ω, ε * (sampledClock A n k ω : ℝ≥0∞) ∂P) + ∫⁻ ω, g (θ ω) ∂P :=
            lintegral_add_left (measurable_const.mul hck_meas) _
        _ = ε * (∫⁻ ω, (sampledClock A n k ω : ℝ≥0∞) ∂P) + ∫⁻ ω, g (θ ω) ∂P := by
            rw [lintegral_const_mul _ hck_meas]
        _ ≤ ε * (∫⁻ ω, (sampledClock A n k ω : ℝ≥0∞) ∂P) +
              ∫⁻ ω, V (ω (sampledClock A n k ω)) ∂P := add_le_add_right hg_bound _
        _ ≤ V x := ih
  have hck_meas (k : ℕ) := measurable_sampledClock_ennreal hA hn k
  have hck_mono : Monotone fun k (ω : ℕ → S) ↦ (sampledClock A n k ω : ℝ≥0∞) :=
    fun i j hij ω ↦ Nat.cast_le.mpr (sampledClock_mono n ω hij)
  rw [meanSetHittingTime_def]
  calc ε * ∫⁻ ω, ENat.toENNReal (hittingAfter (fun k ω ↦ ω k) A 0 ω) ∂P
      ≤ ε * ∫⁻ ω, (⨆ k : ℕ, (sampledClock A n k ω : ℝ≥0∞)) ∂P :=
        mul_le_mul_right (lintegral_mono (hittingAfter_zero_le_iSup_sampledClock n hn_pos)) ε
    _ = ε * ⨆ k : ℕ, ∫⁻ ω, (sampledClock A n k ω : ℝ≥0∞) ∂P := by
        rw [lintegral_iSup hck_meas hck_mono]
    _ = ⨆ k : ℕ, ε * ∫⁻ ω, (sampledClock A n k ω : ℝ≥0∞) ∂P := by
        rw [ENNReal.mul_iSup]
    _ ≤ V x := iSup_le fun k ↦ le_self_add.trans (hind k)

/-- **State-dependent Foster hitting-time bound (division form):**
`κ.meanSetHittingTime A x ≤ V x / ε`. -/
theorem meanSetHittingTime_le_of_stateDependentFoster {A : Set S} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {n : S → ℕ} (hn : Measurable n)
    (hn_pos : ∀ x ∉ A, 0 < n x) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x) (x : S) :
    κ.meanSetHittingTime A x ≤ V x / ε :=
  (ENNReal.le_div_iff_mul_le (Or.inl hε0.ne') (Or.inl hε_top)).mpr <| by
    rw [mul_comm]
    exact mul_meanSetHittingTime_le_of_stateDependentFoster κ hA hn hn_pos hV hdrift x

/-- **State-dependent Foster set return-time bound:**
`κ.meanSetReturnTime A x ≤ 1 + κ.transitionOp V x / ε`. -/
theorem meanSetReturnTime_le_of_stateDependentFoster {A : Set S} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {n : S → ℕ} (hn : Measurable n)
    (hn_pos : ∀ x ∉ A, 0 < n x) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x) (x : S) :
    κ.meanSetReturnTime A x ≤ 1 + κ.transitionOp V x / ε := by
  rw [meanSetReturnTime_eq_one_add_lintegral κ hA x]
  refine add_le_add_right ((lintegral_mono fun y ↦
    meanSetHittingTime_le_of_stateDependentFoster κ hA hε0 hε_top hn hn_pos hV hdrift y).trans_eq
      ?_) 1
  simp_rw [div_eq_mul_inv, mul_comm _ ε⁻¹]
  rw [lintegral_const_mul ε⁻¹ hV, transitionOp_apply, mul_comm]

/-- If `κ.transitionOp V x ≠ ∞` alongside state-dependent Foster drift outside `A`, then
`κ.meanSetReturnTime A x < ∞`. -/
theorem meanSetReturnTime_lt_top_of_stateDependentFoster {A : Set S} (hA : MeasurableSet A)
    {ε : ℝ≥0∞} (hε0 : 0 < ε) (hε_top : ε ≠ ∞) {n : S → ℕ} (hn : Measurable n)
    (hn_pos : ∀ x ∉ A, 0 < n x) {V : S → ℝ≥0∞} (hV : Measurable V)
    (hdrift : ∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x)
    {x : S} (hx : κ.transitionOp V x ≠ ∞) :
    κ.meanSetReturnTime A x < ∞ :=
  lt_of_le_of_lt
    (meanSetReturnTime_le_of_stateDependentFoster κ hA hε0 hε_top hn hn_pos hV hdrift x)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.div_lt_top hx hε0.ne'⟩)

end StateDependentHitting

/-! ### 2. Positive recurrence via finite return times and state-dependent Foster criteria -/

section StateDependentFoster

variable {S : Type*} [MeasurableSpace S] (κ : Kernel S S) [IsMarkovKernel κ]

/-- **Positive recurrence from finite mean set return times on a finite nonempty set:**
for an irreducible Markov kernel `κ` and finite nonempty `A ⊆ S`, if `κ.meanSetReturnTime A a < ∞`
for all `a ∈ A`, then every state `x₀ : S` is positive recurrent and `κ` admits a unique invariant
probability measure. -/
theorem isPositiveRecurrent_of_forall_mem_meanSetReturnTime_lt_top
    [MeasurableSingletonClass S] [κ.IsIrreducible Measure.count]
    (A : Set S) (hA : A.Finite) (hAne : A.Nonempty)
    (hret_lt : ∀ a ∈ A, κ.meanSetReturnTime A a < ∞) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  classical
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hA_meas : MeasurableSet A := hA.countable.measurableSet
  have hret_ae (a : S) (ha : a ∈ A) : ∀ᵐ ω ∂markovChainLaw (Measure.dirac a) κ,
      hittingAfter (fun k ω ↦ ω k) A 1 ω ≠ ⊤ :=
    ae_hittingAfter_one_ne_top_of_meanSetReturnTime_ne_top κ hA_meas (hret_lt a ha).ne
  have : Finite A := hA.to_subtype
  have : Nonempty A := hAne.to_subtype
  have : Fintype A := Fintype.ofFinite A
  let K : Kernel A A := κ.firstReturnKernel hA.countable
  have : IsMarkovKernel K := isMarkovKernel_firstReturnKernel κ hA.countable hret_ae
  have : K.IsIrreducible Measure.count := isIrreducible_firstReturnKernel κ hA.countable
  obtain ⟨ν, ⟨hν_prob, hν_inv⟩, -⟩ := existsUnique_invariant_probabilityMeasure K
  have : IsProbabilityMeasure ν := hν_prob
  let μ : Measure S := Measure.sum fun a : A ↦ ν {a} • κ.excursionSetMeasure A a.1
  have hμ_apply {C : Set S} (hC : MeasurableSet C) :
      μ C = ∑ a : A, ν {a} * κ.excursionSetMeasure A a.1 C := by
    rw [Measure.sum_apply _ hC, tsum_fintype]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [hμ_apply MeasurableSet.univ]
    refine ENNReal.sum_lt_top.mpr fun a _ ↦ ?_
    rw [excursionSetMeasure_univ κ hA_meas a.1]
    exact ENNReal.mul_lt_top (measure_lt_top ν {a}) (hret_lt a.1 a.2)⟩
  have hμ_A : μ A = 1 := by
    rw [hμ_apply hA_meas]
    simp_rw [excursionSetMeasure_apply_self κ hA_meas (Subtype.coe_prop _), mul_one]
    rw [show (∑ a : A, ν {a}) = ν Set.univ by rw [← Finset.coe_univ, ← sum_measure_singleton],
      measure_univ]
  have hμ_inv : κ.Invariant μ := by
    rw [Invariant]
    refine Measure.ext_of_singleton fun y ↦ ?_
    have hy := measurableSet_singleton y
    have hbind : (κ ∘ₘ μ) {y} = ∑ a : A, ν {a} * (κ ∘ₘ κ.excursionSetMeasure A a.1) {y} := by
      rw [Measure.bind_apply hy κ.aemeasurable, lintegral_sum_measure, tsum_fintype]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [lintegral_smul_measure, smul_eq_mul, Measure.bind_apply hy κ.aemeasurable]
    let νS : ℝ≥0∞ := ∑ a : A, ν {a} * Measure.dirac a.1 {y}
    have hνS_eq : νS = ∑ a : A, ν {a} * κ.firstReturnMeasure A a.1 {y} := by
      by_cases hyA : y ∈ A
      · have hi := (invariant_iff_singleton.mp hν_inv) ⟨y, hyA⟩
        rw [tsum_fintype] at hi
        simp only [K, firstReturnKernel_apply_singleton] at hi
        rw [hi]
        refine (Finset.sum_eq_single ⟨y, hyA⟩ (fun a _ hne ↦ ?_) (by simp)).trans (by simp)
        have hne' : a.1 ≠ y := mt (fun h ↦ Subtype.ext h) hne
        simp [Measure.dirac_apply' _ hy, hne']
      · have h0 (a : A) : κ.firstReturnMeasure A a.1 {y} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hyA)
            (firstReturnMeasure_compl κ hA_meas a.1)
        have h1 (a : A) : a.1 ≠ y := fun h ↦ hyA (h ▸ a.2)
        simp [νS, h0, Measure.dirac_apply' _ hy, h1]
    have htele : νS + (κ ∘ₘ μ) {y} = νS + μ {y} := by
      rw [hbind, hμ_apply hy]
      conv_rhs => rw [hνS_eq]
      simp only [νS, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun a _ ↦ congrArg (ν {a} * ·) <| by
        simpa only [add_apply] using congrArg (fun m : Measure S ↦ m {y})
          (dirac_add_comp_excursionSetMeasure_eq κ hA_meas (hret_ae a.1 a.2))
    exact (ENNReal.add_right_inj (ENNReal.sum_lt_top.mpr fun a _ ↦
      ENNReal.mul_lt_top (measure_lt_top ν {a}) (measure_lt_top _ _)).ne).mp htele
  have hμ_ne : μ Set.univ ≠ 0 := fun h0 ↦ by
    have : μ A ≤ 0 := h0 ▸ measure_mono (Set.subset_univ A)
    simp [hμ_A] at this
  have : IsProbabilityMeasure ((μ Set.univ)⁻¹ • μ) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμ_ne (measure_ne_top μ Set.univ)]⟩
  exact (show κ.Invariant ((μ Set.univ)⁻¹ • μ) by
    rw [Invariant, Measure.comp_smul, hμ_inv.def]).isPositiveRecurrent_of_isIrreducible x₀

/-- **State-dependent Foster positive recurrence theorem (extended nonnegative form):**
for an irreducible Markov kernel `κ`, finite nonempty `A ⊆ S`, `0 < ε < ∞`, `n : S → ℕ` with
`0 < n x` outside `A`, and `V : S → ℝ≥0∞` satisfying
`ε * n x + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x` outside `A` and `κ.transitionOp V a ≠ ∞` for all
`a ∈ A`, every state of `κ` is positive recurrent. -/
theorem isPositiveRecurrent_of_stateDependentFoster [MeasurableSingletonClass S]
    [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite) (hAne : A.Nonempty)
    (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε_top : ε ≠ ∞) (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x)
    (V : S → ℝ≥0∞)
    (hdrift : ∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x)
    (hbound : ∀ a ∈ A, κ.transitionOp V a ≠ ∞) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  exact isPositiveRecurrent_of_forall_mem_meanSetReturnTime_lt_top κ A hA hAne
    (fun a ha ↦ meanSetReturnTime_lt_top_of_stateDependentFoster κ hA.countable.measurableSet
      hε0 hε_top Measurable.of_discrete hn_pos Measurable.of_discrete hdrift (hbound a ha))
    x₀

/-- **Existence and uniqueness of the invariant probability measure via state-dependent Foster's
criterion (extended nonnegative form).** -/
theorem existsUnique_invariant_probabilityMeasure_of_stateDependentFoster
    [MeasurableSingletonClass S] [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (ε : ℝ≥0∞) (hε0 : 0 < ε) (hε_top : ε ≠ ∞) (n : S → ℕ)
    (hn_pos : ∀ x ∉ A, 0 < n x) (V : S → ℝ≥0∞)
    (hdrift : ∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x)
    (hbound : ∀ a ∈ A, κ.transitionOp V a ≠ ∞) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨a, haA⟩ := hAne
  have hpos := isPositiveRecurrent_of_stateDependentFoster κ A hA ⟨a, haA⟩ ε hε0 hε_top n hn_pos V
    hdrift hbound a
  exact ⟨κ.excursionProbMeasure a,
    ⟨hpos.isProbabilityMeasure_excursionProbMeasure, hpos.invariant_excursionProbMeasure⟩,
    fun π ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure a⟩

omit κ [IsMarkovKernel κ] in
private lemma lintegral_ofReal_countable_eq [Countable S] [MeasurableSingletonClass S]
    (μ : Measure S) [IsFiniteMeasure μ] {V : S → ℝ} (hnonneg : ∀ x, 0 ≤ V x)
    (hs : Summable fun y ↦ μ.real {y} * V y) :
    ∫⁻ y, ENNReal.ofReal (V y) ∂μ = ENNReal.ofReal (∑' y, μ.real {y} * V y) := by
  rw [lintegral_countable']
  have hmul (y : S) : ENNReal.ofReal (V y) * μ {y} = ENNReal.ofReal (μ.real {y} * V y) := by
    rw [mul_comm, Measure.real_def, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ {y})]
  simp_rw [hmul]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg y))
    hs).symm

-- Philippe Robert, *Stochastic Networks and Queues* (2003), Theorem 8.6 (real `tsum` form).
/-- **State-dependent Foster positive recurrence theorem (real `tsum` form):** for an irreducible
Markov kernel `κ`, finite nonempty `A ⊆ S`, `ε > 0`, `n : S → ℕ` with `0 < n x` outside `A`, and
nonnegative `V : S → ℝ` with summable `n x`-step expectations outside `A` and summable `1`-step
expectations on `A` satisfying `ε * n x + ∑' y, ((κ ^ n x) x).real {y} * V y ≤ V x` outside `A`,
every state is positive recurrent. -/
theorem isPositiveRecurrent_of_stateDependentFoster_real [MeasurableSingletonClass S]
    [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite) (hAne : A.Nonempty)
    (ε : ℝ) (hε : 0 < ε) (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x) (V : S → ℝ)
    (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A, Summable (fun y ↦ ((κ ^ n x) x).real {y} * V y) ∧
      ε * (n x : ℝ) + ∑' y, ((κ ^ n x) x).real {y} * V y ≤ V x)
    (hbound : ∀ a ∈ A, Summable (fun y ↦ (κ a).real {y} * V y)) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  refine isPositiveRecurrent_of_stateDependentFoster κ A hA hAne (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top n hn_pos (fun y ↦ ENNReal.ofReal (V y))
    (fun x hx ↦ ?_) (fun a ha ↦ ?_) x₀
  · obtain ⟨hsumm, hle⟩ := hdrift x hx
    have hnn : 0 ≤ ∑' y, ((κ ^ n x) x).real {y} * V y :=
      tsum_nonneg fun y ↦ mul_nonneg ENNReal.toReal_nonneg (hnonneg y)
    rw [lintegral_ofReal_countable_eq ((κ ^ n x) x) hnonneg hsumm, ← ENNReal.ofReal_natCast (n x),
      ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_add (mul_nonneg hε.le (Nat.cast_nonneg _)) hnn]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [transitionOp_apply, lintegral_ofReal_countable_eq (κ a) hnonneg (hbound a ha)]
    exact ENNReal.ofReal_ne_top

/-- **Existence and uniqueness of the invariant probability measure (real `tsum` state-dependent
Foster criterion).** -/
theorem existsUnique_invariant_probabilityMeasure_of_stateDependentFoster_real
    [MeasurableSingletonClass S] [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x)
    (V : S → ℝ) (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A, Summable (fun y ↦ ((κ ^ n x) x).real {y} * V y) ∧
      ε * (n x : ℝ) + ∑' y, ((κ ^ n x) x).real {y} * V y ≤ V x)
    (hbound : ∀ a ∈ A, Summable (fun y ↦ (κ a).real {y} * V y)) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨a, haA⟩ := hAne
  have hpos := isPositiveRecurrent_of_stateDependentFoster_real κ A hA ⟨a, haA⟩ ε hε n hn_pos V
    hnonneg hdrift hbound a
  exact ⟨κ.excursionProbMeasure a,
    ⟨hpos.isProbabilityMeasure_excursionProbMeasure, hpos.invariant_excursionProbMeasure⟩,
    fun π ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure a⟩

/-- **State-dependent Foster positive recurrence theorem (bounded-below real `tsum` form).** -/
theorem isPositiveRecurrent_of_stateDependentFoster_bddBelow [MeasurableSingletonClass S]
    [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite) (hAne : A.Nonempty)
    (ε : ℝ) (hε : 0 < ε) (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x) (V : S → ℝ) (c : ℝ)
    (hbdd : ∀ x, c ≤ V x)
    (hdrift : ∀ x ∉ A, Summable (fun y ↦ ((κ ^ n x) x).real {y} * V y) ∧
      ε * (n x : ℝ) + ∑' y, ((κ ^ n x) x).real {y} * V y ≤ V x)
    (hbound : ∀ a ∈ A, Summable (fun y ↦ (κ a).real {y} * V y)) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  have hprob (η : Measure S) [IsProbabilityMeasure η] :
      Summable (fun y : S ↦ η.real {y}) ∧ ∑' y : S, η.real {y} = 1 := by
    have h1 : ∑' y : S, η {y} = 1 := by
      simpa only [Set.indicator_univ, measure_univ] using
        Measure.tsum_indicator_apply_singleton η Set.univ MeasurableSet.univ
    have hs := ENNReal.summable_toReal (h1 ▸ ENNReal.one_ne_top)
    refine ⟨hs, ENNReal.ofReal_eq_one.mp <| by
      rw [ENNReal.ofReal_tsum_of_nonneg (f := fun y ↦ η.real {y})
        (fun _ ↦ ENNReal.toReal_nonneg) hs]
      exact (tsum_congr fun y ↦ by
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top η {y})]).trans h1⟩
  refine isPositiveRecurrent_of_stateDependentFoster_real κ A hA hAne ε hε n hn_pos
    (fun x ↦ V x - c) (fun x ↦ sub_nonneg.mpr (hbdd x)) (fun x hx ↦ ?_) (fun a ha ↦ ?_) x₀
  · obtain ⟨hsumm, hle⟩ := hdrift x hx
    obtain ⟨hsp, hp1⟩ := hprob ((κ ^ n x) x)
    simp_rw [mul_sub]
    refine ⟨hsumm.sub (hsp.mul_right c), ?_⟩
    rw [hsumm.tsum_sub (hsp.mul_right c), tsum_mul_right, hp1, one_mul]
    linarith
  · simp_rw [mul_sub]
    exact (hbound a ha).sub ((hprob (κ a)).1.mul_right c)

/-- **State-dependent Foster positive recurrence theorem (Bochner-integral form):**
if `V : S → ℝ` is nonnegative, `V` is `(κ ^ n x) x`-integrable with
`ε * n x + ∫ y, V y ∂((κ ^ n x) x) ≤ V x` outside `A`, and `V` is `(κ a)`-integrable for every
`a ∈ A`, then every state is positive recurrent. -/
theorem isPositiveRecurrent_of_stateDependentFoster_integral [MeasurableSingletonClass S]
    [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite) (hAne : A.Nonempty)
    (ε : ℝ) (hε : 0 < ε) (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x) (V : S → ℝ)
    (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A, Integrable V ((κ ^ n x) x) ∧
      ε * (n x : ℝ) + ∫ y, V y ∂((κ ^ n x) x) ≤ V x)
    (hbound : ∀ a ∈ A, Integrable V (κ a)) (x₀ : S) :
    κ.IsPositiveRecurrent x₀ := by
  have : Countable S := countable_of_isIrreducible_count (κ := κ)
  refine isPositiveRecurrent_of_stateDependentFoster κ A hA hAne (ENNReal.ofReal ε)
    (ENNReal.ofReal_pos.mpr hε) ENNReal.ofReal_ne_top n hn_pos (fun y ↦ ENNReal.ofReal (V y))
    (fun x hx ↦ ?_) (fun a ha ↦ ?_) x₀
  · obtain ⟨hint, hle⟩ := hdrift x hx
    have hnn : 0 ≤ ∫ y, V y ∂((κ ^ n x) x) := integral_nonneg hnonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg),
      ← ENNReal.ofReal_natCast (n x), ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_add (mul_nonneg hε.le (Nat.cast_nonneg _)) hnn]
    exact ENNReal.ofReal_le_ofReal hle
  · rw [transitionOp_apply,
      ← ofReal_integral_eq_lintegral_ofReal (hbound a ha) (Eventually.of_forall hnonneg)]
    exact ENNReal.ofReal_ne_top

/-- **Existence and uniqueness of the invariant probability measure (Bochner-integral
state-dependent Foster criterion).** -/
theorem existsUnique_invariant_probabilityMeasure_of_stateDependentFoster_integral
    [MeasurableSingletonClass S] [κ.IsIrreducible Measure.count] (A : Set S) (hA : A.Finite)
    (hAne : A.Nonempty) (ε : ℝ) (hε : 0 < ε) (n : S → ℕ) (hn_pos : ∀ x ∉ A, 0 < n x)
    (V : S → ℝ) (hnonneg : ∀ x, 0 ≤ V x)
    (hdrift : ∀ x ∉ A, Integrable V ((κ ^ n x) x) ∧
      ε * (n x : ℝ) + ∫ y, V y ∂((κ ^ n x) x) ≤ V x)
    (hbound : ∀ a ∈ A, Integrable V (κ a)) :
    ∃! π : Measure S, IsProbabilityMeasure π ∧ κ.Invariant π := by
  obtain ⟨a, haA⟩ := hAne
  have hpos := isPositiveRecurrent_of_stateDependentFoster_integral κ A hA ⟨a, haA⟩ ε hε n hn_pos
    V hnonneg hdrift hbound a
  exact ⟨κ.excursionProbMeasure a,
    ⟨hpos.isProbabilityMeasure_excursionProbMeasure, hpos.invariant_excursionProbMeasure⟩,
    fun π ⟨hprob, hinv⟩ ↦ by have := hprob; exact hinv.eq_excursionProbMeasure a⟩

end StateDependentFoster

/-! ### 3. Closed-class positive recurrence transfer and transient nullity -/

section SubtypeAndTransient

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
  (κ : Kernel S S) [IsMarkovKernel κ]

/-- Restriction of a Markov kernel to a closed measurable set preserves `meanReturnTime`. -/
@[scoped simp, scoped grind =]
theorem meanReturnTime_subtype_state_dependent_foster {s : Set S} (hs : MeasurableSet s)
    [IsMarkovKernel (κ.subtype hs)] (x : s) :
    (κ.subtype hs).meanReturnTime x = κ.meanReturnTime x.val := by
  rw [meanReturnTime_def, meanReturnTime_def]
  have hrec (t : WithTop ℕ) : ENat.toENNReal t = t.recTopCoe ⊤ (fun n ↦ (n : ℝ≥0∞)) := by
    induction t using WithTop.recTopCoe <;> rfl
  simp_rw [hrec]
  have hpre : (Subtype.val ⁻¹' ({x.val} : Set S)) = ({x} : Set s) :=
    Set.ext fun y ↦ by simp [Subtype.ext_iff]
  have hl := lintegral_hittingAfter_markovChainLaw_subtype κ hs (Measure.dirac x)
    (measurableSet_singleton x.val) 1
  rwa [hpre, Measure.map_dirac (f := Subtype.val) x] at hl

/-- Under any finite `κ`-invariant measure `π`, every transient state `y` has `π {y} = 0`. -/
theorem Invariant.apply_singleton_eq_zero_of_isTransient {π : Measure S} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) {y : S} (hy : κ.IsTransient y) : π {y} = 0 := by
  by_contra hne
  have hdiag_lt : (∑' n : ℕ, (κ ^ n) y {y}) < ∞ :=
    lt_top_iff_ne_top.mpr (mt isRecurrent_iff_tsum_eq_top.mpr (isTransient_iff.mp hy))
  have hprob_le : markovChainLaw π κ {ω | hittingAfter (fun k ω ↦ ω k) {y} 0 ω ≠ ⊤} < ∞ :=
    lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top (markovChainLaw π κ) _)
  have hrhs_lt : (∑' n : ℕ, ((κ ^ n) ∘ₘ π) {y}) < ∞ := by
    rw [tsum_pow_comp_apply_singleton κ π y]
    exact ENNReal.mul_lt_top hprob_le hdiag_lt
  have hconst : (∑' n : ℕ, ((κ ^ n) ∘ₘ π) {y}) = ∞ := by
    simp_rw [hπ.pow_comp]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hne
  exact hrhs_lt.ne hconst

end SubtypeAndTransient

/-! ### 4. `[Nontrivial]` infinite-state positive and sharpness witnesses -/

section Witnesses

/-- Transition probabilities on `ℕ` for a two-step-decay chain whose `1`-step drift of `V x = x`
is `+1` at every odd state yet whose `2`-step drift is `-1/4`:
* `0 ↦ (1/2) δ₀ + (1/2) δ₁`,
* `2k + 1 ↦ δ_{2k+2}`,
* `2k + 2 ↦ (3/4) δ_{2k} + (1/4) δ_{2k+3}`. -/
noncomputable def twoStepDecayTransition (x y : ℕ) : ℝ :=
  if x = 0 then (if y = 0 then 1 / 2 else if y = 1 then 1 / 2 else 0)
  else if x % 2 = 1 then (if y = x + 1 then 1 else 0)
  else (if y = x - 2 then 3 / 4 else if y = x + 1 then 1 / 4 else 0)

private lemma twoStepDecayTransition_nonneg (x y : ℕ) : 0 ≤ twoStepDecayTransition x y := by
  dsimp [twoStepDecayTransition]
  split_ifs <;> norm_num

private lemma hasSum_twoStepDecayTransition (x : ℕ) :
    HasSum (twoStepDecayTransition x) 1 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hfin : (∑ y ∈ ({0, 1} : Finset ℕ), twoStepDecayTransition 0 y) = 1 := by
      simp [twoStepDecayTransition]; norm_num
    rw [← hfin]
    refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    simp [twoStepDecayTransition, hy.1, hy.2]
  · by_cases hxodd : x % 2 = 1
    · have hfin : (∑ y ∈ ({x + 1} : Finset ℕ), twoStepDecayTransition x y) = 1 := by
        simp [twoStepDecayTransition, hx0, hxodd]
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
      simp only [Finset.mem_singleton] at hy
      simp [twoStepDecayTransition, hx0, hxodd, hy]
    · have hne : x - 2 ≠ x + 1 := by omega
      have hfin : (∑ y ∈ ({x - 2, x + 1} : Finset ℕ), twoStepDecayTransition x y) = 1 := by
        rw [Finset.sum_pair hne]
        simp [twoStepDecayTransition, hx0, hxodd, hne.symm]; norm_num
      rw [← hfin]
      refine hasSum_sum_of_ne_finset_zero fun y hy ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
      simp [twoStepDecayTransition, hx0, hxodd, hy.1, hy.2]

private noncomputable def twoStepDecayPMF (x : ℕ) : PMF ℕ :=
  ⟨fun y ↦ ENNReal.ofReal (twoStepDecayTransition x y),
    CompleteLattice.summable.hasSum_iff.mpr (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (twoStepDecayTransition_nonneg x)
        (hasSum_twoStepDecayTransition x).summable,
        (hasSum_twoStepDecayTransition x).tsum_eq, ENNReal.ofReal_one])⟩

/-- Countable Markov kernel on `ℕ` realizing `twoStepDecayTransition`. -/
@[no_expose] noncomputable def twoStepDecayKernel : Kernel ℕ ℕ := Kernel.ofPMF twoStepDecayPMF

/-- `twoStepDecayKernel` is a Markov kernel on `ℕ`. -/
instance instIsMarkovKernelTwoStepDecayKernel : IsMarkovKernel twoStepDecayKernel :=
  inferInstanceAs (IsMarkovKernel (Kernel.ofPMF _))

/-- Boundary law of `twoStepDecayKernel` at `0`: `(1/2) δ₀ + (1/2) δ₁`. -/
@[simp, grind =]
theorem twoStepDecayKernel_apply_zero :
    twoStepDecayKernel 0 = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  ext s _
  rw [twoStepDecayKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_tsum, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
    Measure.dirac_apply' _ .of_discrete]
  have hsum : (∑' x : ℕ, s.indicator (fun y ↦ twoStepDecayPMF 0 y) x) =
      ∑ x ∈ ({0, 1} : Finset ℕ), s.indicator (fun y ↦ twoStepDecayPMF 0 y) x := by
    refine tsum_eq_sum fun x hx ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have h0 : twoStepDecayPMF 0 x = 0 := by
      change ENNReal.ofReal (twoStepDecayTransition 0 x) = 0
      simp [twoStepDecayTransition, hx.1, hx.2]
    by_cases hxs : x ∈ s <;> simp [hxs, h0]
  rw [hsum, Finset.sum_pair (by decide)]
  have hp0 : twoStepDecayPMF 0 0 = (2⁻¹ : ℝ≥0∞) := by
    change ENNReal.ofReal (twoStepDecayTransition 0 0) = 2⁻¹
    simp [twoStepDecayTransition, ENNReal.ofReal_inv_of_pos zero_lt_two]
  have hp1 : twoStepDecayPMF 0 1 = (2⁻¹ : ℝ≥0∞) := by
    change ENNReal.ofReal (twoStepDecayTransition 0 1) = 2⁻¹
    simp [twoStepDecayTransition, ENNReal.ofReal_inv_of_pos zero_lt_two]
  by_cases h0s : (0 : ℕ) ∈ s <;> by_cases h1s : (1 : ℕ) ∈ s <;> simp [h0s, h1s, hp0, hp1]

/-- Odd-state law of `twoStepDecayKernel`: deterministic step `x ↦ x + 1`. -/
@[simp, grind =]
theorem twoStepDecayKernel_apply_odd {x : ℕ} (hx : x % 2 = 1) :
    twoStepDecayKernel x = Measure.dirac (x + 1) := by
  have hx0 : x ≠ 0 := by omega
  ext s _
  rw [twoStepDecayKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_tsum,
    Measure.dirac_apply' _ .of_discrete]
  rw [tsum_eq_single (x + 1)]
  · have hpx : twoStepDecayPMF x (x + 1) = 1 := by
      change ENNReal.ofReal (twoStepDecayTransition x (x + 1)) = 1
      simp [twoStepDecayTransition, hx0, hx]
    by_cases hmem : x + 1 ∈ s <;> simp [hmem, hpx]
  · intro y hy
    have hy0 : twoStepDecayPMF x y = 0 := by
      change ENNReal.ofReal (twoStepDecayTransition x y) = 0
      simp [twoStepDecayTransition, hx0, hx, hy]
    by_cases hmem : y ∈ s <;> simp [hmem, hy0]

/-- Even nonzero-state law of `twoStepDecayKernel`: `(3/4) δ_{x-2} + (1/4) δ_{x+1}`. -/
@[simp, grind =]
theorem twoStepDecayKernel_apply_even {x : ℕ} (hx0 : x ≠ 0) (hx : x % 2 = 0) :
    twoStepDecayKernel x =
      (3 / 4 : ℝ≥0∞) • Measure.dirac (x - 2) + (1 / 4 : ℝ≥0∞) • Measure.dirac (x + 1) := by
  have hx1 : x % 2 ≠ 1 := by omega
  have hne : x - 2 ≠ x + 1 := by omega
  ext s _
  rw [twoStepDecayKernel, Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_tsum, add_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
    Measure.dirac_apply' _ .of_discrete]
  have hsum : (∑' y : ℕ, s.indicator (fun z ↦ twoStepDecayPMF x z) y) =
      ∑ y ∈ ({x - 2, x + 1} : Finset ℕ), s.indicator (fun z ↦ twoStepDecayPMF x z) y := by
    refine tsum_eq_sum fun y hy ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have h0 : twoStepDecayPMF x y = 0 := by
      change ENNReal.ofReal (twoStepDecayTransition x y) = 0
      simp [twoStepDecayTransition, hx0, hx1, hy.1, hy.2]
    by_cases hys : y ∈ s <;> simp [hys, h0]
  rw [hsum, Finset.sum_pair hne]
  have hpm : twoStepDecayPMF x (x - 2) = (3 / 4 : ℝ≥0∞) := by
    change ENNReal.ofReal (twoStepDecayTransition x (x - 2)) = 3 / 4
    simp [twoStepDecayTransition, hx0, hx1, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hpp : twoStepDecayPMF x (x + 1) = (1 / 4 : ℝ≥0∞) := by
    change ENNReal.ofReal (twoStepDecayTransition x (x + 1)) = 1 / 4
    simp [twoStepDecayTransition, hx0, hx1, hne.symm,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]
  by_cases hms : x - 2 ∈ s <;> by_cases hps : x + 1 ∈ s <;> simp [hms, hps, hpm, hpp]

/-- `twoStepDecayKernel` is irreducible with respect to counting measure on `ℕ`. -/
theorem isIrreducible_twoStepDecayKernel : twoStepDecayKernel.IsIrreducible Measure.count := by
  rw [isIrreducible_count_iff_forall_reaches]
  have hsucc (x : ℕ) : twoStepDecayKernel.Reaches x (x + 1) := reaches_of_pos <| by
    by_cases hx0 : x = 0
    · subst hx0; rw [twoStepDecayKernel_apply_zero, add_apply, smul_apply, smul_eq_mul]
      simp [ENNReal.ofNat_ne_top]
    · by_cases hxodd : x % 2 = 1
      · rw [twoStepDecayKernel_apply_odd hxodd]; simp
      · have hxeven : x % 2 = 0 := by omega
        rw [twoStepDecayKernel_apply_even hx0 hxeven, add_apply, smul_apply, smul_eq_mul]
        exact lt_of_lt_of_le (by simp) le_add_self
  have hto0 (x : ℕ) : twoStepDecayKernel.Reaches x 0 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Reaches.refl 0
      · by_cases hxodd : x % 2 = 1
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ x)
          have hstep1 : twoStepDecayKernel.Reaches (k + 1) (k + 2) := hsucc (k + 1)
          have hkeven : (k + 2) % 2 = 0 := by omega
          have hstep2 : twoStepDecayKernel.Reaches (k + 2) k := reaches_of_pos <| by
            rw [twoStepDecayKernel_apply_even (by omega) hkeven, add_apply, smul_apply, smul_eq_mul]
            simp only [show k + 2 - 2 = k by omega]
            exact lt_of_lt_of_le (by simp) le_self_add
          exact hstep1.trans (hstep2.trans (ih k (by omega)))
        · have hxeven : x % 2 = 0 := by omega
          have hstep : twoStepDecayKernel.Reaches x (x - 2) := reaches_of_pos <| by
            rw [twoStepDecayKernel_apply_even hx0 hxeven, add_apply, smul_apply, smul_eq_mul]
            exact lt_of_lt_of_le (by simp) le_self_add
          exact hstep.trans (ih (x - 2) (by omega))
  have h0to (y : ℕ) : twoStepDecayKernel.Reaches 0 y := by
    induction y with
    | zero => exact Reaches.refl 0
    | succ y ih => exact ih.trans (hsucc y)
  intro a b
  exact (hto0 a).trans (h0to b)

/-- **Positive `[Nontrivial]` infinite-state application of state-dependent Foster:**
with Lyapunov function `V x = x`, `twoStepDecayKernel` has positive 1-step drift `+1` at every
odd state (so 1-step Foster fails for `V`), yet satisfies state-dependent Foster drift outside `{0}`
with `n x = if x % 2 = 1 then 2 else 1` and `ε = 1 / 8`, hence every state is positive recurrent
and `twoStepDecayKernel` admits a unique invariant probability measure. -/
theorem isPositiveRecurrent_twoStepDecayKernel_of_foster :
    (∀ k : ℕ, (2 * k + 1 : ℝ≥0∞) <
        twoStepDecayKernel.transitionOp (fun x : ℕ ↦ (x : ℝ≥0∞)) (2 * k + 1)) ∧
      (∀ x : ℕ, twoStepDecayKernel.IsPositiveRecurrent x) ∧
      ∃! π : Measure ℕ, IsProbabilityMeasure π ∧ twoStepDecayKernel.Invariant π := by
  have := isIrreducible_twoStepDecayKernel
  let V : ℕ → ℝ≥0∞ := fun x ↦ (x : ℝ≥0∞)
  have hodd_fail (k : ℕ) :
      (2 * k + 1 : ℝ≥0∞) < twoStepDecayKernel.transitionOp V (2 * k + 1) := by
    rw [transitionOp_apply, twoStepDecayKernel_apply_odd (by omega), lintegral_dirac]
    dsimp [V]
    exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 1 + 1)
  let n : ℕ → ℕ := fun x ↦ if x % 2 = 1 then 2 else 1
  have hn_pos (x : ℕ) (_ : x ∉ ({0} : Set ℕ)) : 0 < n x := by dsimp [n]; split_ifs <;> omega
  have hpow2_odd (x : ℕ) (hx : x % 2 = 1) :
      (twoStepDecayKernel ^ 2) x =
        (3 / 4 : ℝ≥0∞) • Measure.dirac (x - 1) + (1 / 4 : ℝ≥0∞) • Measure.dirac (x + 2) := by
    have hsq : (twoStepDecayKernel ^ 2) = twoStepDecayKernel ∘ₖ twoStepDecayKernel := by
      rw [pow_two]; rfl
    rw [hsq, Kernel.comp_apply, twoStepDecayKernel_apply_odd hx,
      Measure.dirac_bind twoStepDecayKernel.measurable,
      twoStepDecayKernel_apply_even (by omega) (by omega)]
    simp [show x + 1 - 2 = x - 1 by omega, add_assoc]
  have hq8 : (1 / 8 : ℝ≥0∞) = ENNReal.ofReal (1 / 8 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hq1 : (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hq3 : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have hdrift (x : ℕ) (hx : x ∉ ({0} : Set ℕ)) :
      (1 / 8 : ℝ≥0∞) * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((twoStepDecayKernel ^ n x) x) ≤ V x := by
    have hx0 : x ≠ 0 := by simpa using hx
    by_cases hxodd : x % 2 = 1
    · have hnx : n x = 2 := by simp [n, hxodd]
      have h1x : 1 ≤ x := by omega
      rw [hnx, hpow2_odd x hxodd, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]
      have hcast_n : ((2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      have hcast_x : V x = ENNReal.ofReal (x : ℝ) := by simp [V]
      have hcast_xm : V (x - 1) = ENNReal.ofReal ((x : ℝ) - 1) := by
        dsimp [V]
        rw [← ENNReal.ofReal_natCast (x - 1), Nat.cast_sub h1x, Nat.cast_one]
      have hcast_xp : V (x + 2) = ENNReal.ofReal ((x : ℝ) + 2) := by
        dsimp [V]
        rw [← ENNReal.ofReal_natCast (x + 2), Nat.cast_add, Nat.cast_ofNat]
      have hx_ge1 : (0 : ℝ) ≤ (x : ℝ) - 1 :=
        sub_nonneg.mpr (by exact_mod_cast h1x : (1 : ℝ) ≤ x)
      rw [hcast_n, hcast_x, hcast_xm, hcast_xp, hq8, hq1, hq3,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hx_ge1) (by positivity),
        ← ENNReal.ofReal_add (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hx_ge1)
          (by positivity))]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · have hnx : n x = 1 := by simp [n, hxodd]
      have hxeven : x % 2 = 0 := by omega
      have h2x : 2 ≤ x := by omega
      rw [hnx, pow_one, twoStepDecayKernel_apply_even hx0 hxeven, lintegral_add_measure,
        lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
        smul_eq_mul, smul_eq_mul]
      have hcast_n : ((1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 1 := by simp
      have hcast_x : V x = ENNReal.ofReal (x : ℝ) := by simp [V]
      have hcast_xm : V (x - 2) = ENNReal.ofReal ((x : ℝ) - 2) := by
        dsimp [V]
        rw [← ENNReal.ofReal_natCast (x - 2), Nat.cast_sub h2x, Nat.cast_ofNat]
      have hcast_xp : V (x + 1) = ENNReal.ofReal ((x : ℝ) + 1) := by
        dsimp [V]
        rw [← ENNReal.ofReal_natCast (x + 1), Nat.cast_add, Nat.cast_one]
      have hx_ge2 : (0 : ℝ) ≤ (x : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast h2x : (2 : ℝ) ≤ x)
      rw [hcast_n, hcast_x, hcast_xm, hcast_xp, hq8, hq1, hq3,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (mul_nonneg (by norm_num) hx_ge2) (by positivity),
        ← ENNReal.ofReal_add (by norm_num) (add_nonneg (mul_nonneg (by norm_num) hx_ge2)
          (by positivity))]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbound (a : ℕ) (ha : a ∈ ({0} : Set ℕ)) : twoStepDecayKernel.transitionOp V a ≠ ∞ := by
    rw [Set.mem_singleton_iff.mp ha, transitionOp_apply, twoStepDecayKernel_apply_zero,
      lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, smul_eq_mul, smul_eq_mul]
    simp only [V, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one]
    exact ENNReal.inv_ne_top.mpr two_ne_zero
  exact ⟨hodd_fail,
    isPositiveRecurrent_of_stateDependentFoster twoStepDecayKernel {0} (Set.finite_singleton 0)
      (Set.singleton_nonempty 0) (1 / 8) (by norm_num) (by norm_num) n hn_pos V hdrift hbound,
    existsUnique_invariant_probabilityMeasure_of_stateDependentFoster twoStepDecayKernel {0}
      (Set.finite_singleton 0) (Set.singleton_nonempty 0) (1 / 8) (by norm_num) (by norm_num)
      n hn_pos V hdrift hbound⟩

/-- **Concrete `[Nontrivial]` infinite-state positive witness** separating state-dependent
multi-step Foster drift from 1-step Foster drift on `ℕ`. -/
theorem exists_infinite_isPositiveRecurrent_of_stateDependentFoster :
    Infinite ℕ ∧ Nontrivial ℕ ∧
      ∃ (κ : Kernel ℕ ℕ) (_ : IsMarkovKernel κ) (V : ℕ → ℝ≥0∞),
        (∀ k : ℕ, V (2 * k + 1) < κ.transitionOp V (2 * k + 1)) ∧
          ∀ x : ℕ, κ.IsPositiveRecurrent x := by
  refine ⟨inferInstance, inferInstance, twoStepDecayKernel, inferInstance, fun x ↦ (x : ℝ≥0∞),
    fun k ↦ ?_, isPositiveRecurrent_twoStepDecayKernel_of_foster.2.1⟩
  have h := isPositiveRecurrent_twoStepDecayKernel_of_foster.1 k
  exact_mod_cast h

/-- **Sharpness witness (`0 < n x` outside `A` cannot be dropped):**
taking `n x = 0` on `integerWalk (3/4)` trivially satisfies
`ε * n x + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x` for any `ε` and `V`, yet every state of
`integerWalk (3/4)` is transient (not positive recurrent). -/
theorem exists_zero_step_counterexample_stateDependentFoster :
    ∃ (κ : Kernel ℤ ℤ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (A : Set ℤ) (_ : A.Finite) (_ : A.Nonempty) (ε : ℝ≥0∞) (n : ℤ → ℕ) (V : ℤ → ℝ≥0∞),
      0 < ε ∧ ε ≠ ∞ ∧
      (∀ x ∉ A, ε * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x) ∧
      (∀ a ∈ A, κ.transitionOp V a ≠ ∞) ∧
      ∀ x : ℤ, ¬ κ.IsPositiveRecurrent x := by
  let p : unitInterval := ⟨3 / 4, by constructor <;> norm_num⟩
  have hirr := (integerWalk_isIrreducible_iff p).2 ⟨by norm_num [p], by norm_num [p]⟩
  refine ⟨integerWalk p, inferInstance, hirr, {0}, Set.finite_singleton 0,
    Set.singleton_nonempty 0, 1, fun _ ↦ 0, fun _ ↦ 0, zero_lt_one, ENNReal.one_ne_top,
    fun _ _ ↦ by simp, fun _ _ ↦ by simp [transitionOp_apply],
    integerWalk_not_isPositiveRecurrent p⟩

/-- **Sharpness witness (`0 < ε` cannot be weakened to `ε = 0`):**
on the symmetric integer walk `integerWalk (1/2)`, taking `ε = 0`, `n ≡ 1`, `V k = |k|` satisfies
`0 * n k + ∫⁻ y, V y ∂((κ ^ n k) k) ≤ V k` outside `{0}`, yet no state is positive recurrent. -/
theorem exists_zero_drift_counterexample_stateDependentFoster :
    ∃ (κ : Kernel ℤ ℤ) (_ : IsMarkovKernel κ) (_ : κ.IsIrreducible Measure.count)
      (A : Set ℤ) (_ : A.Finite) (_ : A.Nonempty) (n : ℤ → ℕ) (V : ℤ → ℝ≥0∞),
      (∀ x ∉ A, 0 < n x) ∧
      (∀ x ∉ A, (0 : ℝ≥0∞) * (n x : ℝ≥0∞) + ∫⁻ y, V y ∂((κ ^ n x) x) ≤ V x) ∧
      (∀ a ∈ A, κ.transitionOp V a ≠ ∞) ∧
      ∀ x : ℤ, ¬ κ.IsPositiveRecurrent x := by
  obtain ⟨κ, hmk, hirr, V, -, hdrift0, hbound0, -, hnot⟩ :=
    exists_zero_drift_recurrent_not_isPositiveRecurrent_integerWalk
  refine ⟨κ, hmk, hirr, {0}, Set.finite_singleton 0, Set.singleton_nonempty 0,
    fun _ ↦ 1, V, fun _ _ ↦ one_pos, fun x hx ↦ ?_, fun a ha ↦ ?_, hnot⟩
  · simpa only [zero_mul, zero_add, pow_one, transitionOp_apply] using hdrift0 x hx
  · rw [Set.mem_singleton_iff.mp ha]; exact hbound0

end Witnesses

end ProbabilityTheory.Kernel
