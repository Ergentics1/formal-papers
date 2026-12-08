module

public import PaperLib.InformationTheory.ChannelCapacity.CausalState

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chain Rules, Block Fano Bounds, and Time-Sharing for Causal-State Channels

Finite chain rules in base-$2$ bits (`condEntropyRVBits_pi_fin`, `entropyRVBits_pi_fin`),
non-asymptotic Fano bounds (`CausalStateBlockCode.condEntropyRVBits_msg_given_output_le`,
`CausalStateBlockCode.one_sub_blockAvgError_mul_logb_le`,
`CausalStateBlockCode.logb_div_le_of_blockAvgError_lt_one`,
`CausalStateBlockCode.blockAvgError_mul_logb_div_le`), normalized state-entropy ceiling
(`CausalStateBlockCode.blockESUReduction_le_entropyRVBits`), exact additive representations of
the single-letter causal-state mutual informations (`causalMessageMutualInfoBits_eq_sub`,
`causalJointInputStateMutualInfoBits_eq_sub`, `causalCondStateMutualInfoBits_eq_sum`,
`causalCondStateMutualInfoBits_eq_sum_channel`), and sigma time-sharing identities and bounds.

## Main declarations

- `InformationTheory.condEntropyRVBits_pi_fin`, `InformationTheory.entropyRVBits_pi_fin`.
- `InformationTheory.CausalStateBlockCode.condEntropyRVBits_msg_given_output_le`,
  `InformationTheory.CausalStateBlockCode.one_sub_blockAvgError_mul_logb_le`,
  `InformationTheory.CausalStateBlockCode.logb_div_le_of_blockAvgError_lt_one`,
  `InformationTheory.CausalStateBlockCode.blockAvgError_mul_logb_div_le`,
  `InformationTheory.CausalStateBlockCode.blockESUReduction_le_entropyRVBits`.
- `InformationTheory.causalMessageMutualInfoBits_eq_sub`,
  `InformationTheory.causalJointInputStateMutualInfoBits_eq_sub`,
  `InformationTheory.causalCondStateMutualInfoBits_eq_sum`,
  `InformationTheory.causalCondStateMutualInfoBits_eq_sum_channel`.
- `InformationTheory.condEntropyRVBits_sigma_bind`,
  `InformationTheory.condMutualInfoRVBits_sigma_bind`,
  `InformationTheory.condMutualInfoRVBits_sigma_bind_fst`,
  `InformationTheory.sum_mul_causalMessageMutualInfoBits_le_sigma`,
  `InformationTheory.sum_mul_causalJointInputStateMutualInfoBits_le_sigma`,
  `InformationTheory.causalCondStateMutualInfoBits_sigma_eq_sum`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma tsum_fintype_uncond {α β : Type*} [Fintype α] [AddCommMonoid β]
    [TopologicalSpace β] (f : α → β) : (∑' a, f a) = ∑ a : α, f a :=
  tsum_fintype (L := SummationFilter.unconditional α) f

/-! ### 1. Finite Chain Rules and Block Fano Bounds -/

section ChainRulesAndFano

/-- Conditional base-$2$ entropy chain rule over a finite vector of random variables:
$H_2(U^n \mid W) = \sum_{k=0}^{n-1} H_2(U_k \mid W, U^{<k})$. -/
theorem condEntropyRVBits_pi_fin {Ω γ : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] [Fintype γ] (P : PMF Ω)
    (U : ∀ k : Fin n, Ω → α k) (W : Ω → γ) :
    condEntropyRVBits P (fun ω (k : Fin n) ↦ U k ω) W =
      ∑ k : Fin n, condEntropyRVBits P (U k)
        (fun ω ↦ (W ω, fun j : Fin k.val ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω)) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact condEntropyRVBits_of_subsingleton_left P _ W
  | succ m ih =>
    let e : (∀ k : Fin (m + 1), α k) ≃
        α (Fin.last m) × (∀ j : Fin m, α (Fin.castSucc j)) := (Fin.snocEquiv α).symm
    have h1 : condEntropyRVBits P (fun ω (k : Fin (m + 1)) ↦ U k ω) W =
        condEntropyRVBits P
          (fun ω ↦ (U (Fin.last m) ω, fun j : Fin m ↦ U (Fin.castSucc j) ω)) W :=
      condEntropyRVBits_equiv_left P e _ _ (fun ω ↦ by ext <;> rfl) W
    rw [h1, condEntropyRVBits_prod_left P (U (Fin.last m))
      (fun ω (j : Fin m) ↦ U (Fin.castSucc j) ω) W,
      ih (fun j ↦ U (Fin.castSucc j)), Fin.sum_univ_castSucc]
    congr 1
    exact condEntropyRVBits_equiv_right P (Equiv.prodComm _ γ) _ _ _ (fun _ ↦ rfl)

/-- Unconditional base-$2$ entropy chain rule over a finite vector of random variables:
$H_2(U^n) = \sum_{k=0}^{n-1} H_2(U_k \mid U^{<k})$. -/
theorem entropyRVBits_pi_fin {Ω : Type*} {n : ℕ} {α : Fin n → Type*}
    [∀ k, Fintype (α k)] (P : PMF Ω) (U : ∀ k : Fin n, Ω → α k) :
    entropyRVBits P (fun ω (k : Fin n) ↦ U k ω) =
      ∑ k : Fin n, condEntropyRVBits P (U k)
        (fun ω (j : Fin k.val) ↦ U ⟨j.val, j.isLt.trans k.isLt⟩ ω) := by
  rw [← condEntropyRVBits_unit_right P (fun ω k ↦ U k ω), condEntropyRVBits_pi_fin]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact condEntropyRVBits_equiv_right P (Equiv.punitProd _) _ _ _ (fun _ ↦ rfl)

/-- Non-asymptotic Fano upper bound on conditional message equivocation in bits:
$H_2(M \mid Y^n) \le 1 + P_e(\mathcal{C})\, \log_2 M$. -/
theorem CausalStateBlockCode.condEntropyRVBits_msg_given_output_le
    {S X Y : Type*} [Fintype Y] {n M K : ℕ} (pS : PMF S) (pY : X → S → PMF Y)
    (hM : 0 < M) (C : CausalStateBlockCode S X Y n M K) :
    condEntropyRVBits (C.blockFullPMF pS pY hM) Prod.fst (fun z ↦ z.2.2.2) ≤
      1 + C.blockAvgError pS pY hM * Real.logb 2 M := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hM) with hM1 | hM2
  · subst hM1
    simp [condEntropyRVBits_of_subsingleton_left (C.blockFullPMF pS pY hM) Prod.fst]
  · let Ω := Fin M × Fin K × (Fin n → S) × (Fin n → Y)
    let _ : MeasurableSpace Ω := ⊤
    let _ : MeasurableSpace (Fin M) := ⊤
    let _ : MeasurableSpace (Fin n → Y) := ⊤
    have _ : MeasurableSingletonClass (Fin M) := ⟨fun _ ↦ trivial⟩
    have _ : MeasurableSingletonClass (Fin n → Y) := ⟨fun _ ↦ trivial⟩
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    let P := C.blockFullPMF pS pY hM
    have hbridge : condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) =
        condEntropyRVReal (Prod.fst : Ω → Fin M) (fun z : Ω ↦ z.2.2.2) P.toMeasure /
          Real.log 2 :=
      condEntropyRVBits_eq_condEntropyRVReal P Prod.fst (fun z ↦ z.2.2.2)
        measurable_from_top measurable_from_top
    have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P.toMeasure)
      (U := (Prod.fst : Ω → Fin M)) (V := fun z : Ω ↦ z.2.2.2)
      (by rw [Fintype.card_fin]; omega : 2 ≤ Fintype.card (Fin M))
      measurable_from_top.aemeasurable measurable_from_top.aemeasurable
      (measurable_from_top (f := C.decoder))
    have herr : P.toMeasure.real {ω : Ω | C.decoder ω.2.2.2 ≠ ω.1} =
        C.blockAvgError pS pY hM := by
      rw [CausalStateBlockCode.blockAvgError_def, Measure.real,
        PMF.toMeasure_apply _ (by trivial), PMF.toOuterMeasure_apply]
    have hM2r : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    have hmul : C.blockAvgError pS pY hM * Real.log ((M : ℝ) - 1) ≤
        C.blockAvgError pS pY hM * Real.log M :=
      mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith))
        (C.blockAvgError_nonneg pS pY hM)
    rw [Fintype.card_fin, herr] at hfano
    rw [hbridge, div_le_iff₀ hlog2]
    have hsub : condEntropyRVReal (Prod.fst : Ω → Fin M) (fun z : Ω ↦ z.2.2.2) P.toMeasure ≤
        Real.log 2 + C.blockAvgError pS pY hM * Real.log M := by linarith
    calc condEntropyRVReal (Prod.fst : Ω → Fin M) (fun z ↦ z.2.2.2) P.toMeasure
        ≤ Real.log 2 + C.blockAvgError pS pY hM * Real.log M := hsub
      _ = (1 + C.blockAvgError pS pY hM * Real.logb 2 M) * Real.log 2 := by
          rw [Real.logb]; field_simp [hlog2.ne']

/-- Non-asymptotic Fano lower bound on message mutual information:
$(1 - P_e(\mathcal{C})) \log_2 M \le I_2(M; Y^n) + 1$. -/
theorem CausalStateBlockCode.one_sub_blockAvgError_mul_logb_le
    {S X Y : Type*} [Fintype Y] {n M K : ℕ} (pS : PMF S) (pY : X → S → PMF Y)
    (hM : 0 < M) (C : CausalStateBlockCode S X Y n M K) :
    (1 - C.blockAvgError pS pY hM) * Real.logb 2 M ≤
      condMutualInfoRVBits (C.blockFullPMF pS pY hM) Prod.fst (fun z ↦ z.2.2.2)
        (fun _ ↦ ()) + 1 := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  let P := C.blockFullPMF pS pY hM
  have hHM : entropyRVBits P Prod.fst = Real.logb 2 M := by
    rw [entropyRVBits_def, C.map_msg_blockFullPMF pS pY hM,
      ← PMF.map_id (PMF.uniformFintype (Fin M)), ← entropyRVBits_def,
      entropyRVBits_uniformFintype_id, Fintype.card_fin]
  have hmi : condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) =
      entropyRVBits P Prod.fst - condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) := by
    rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
      condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) Prod.fst (fun z ↦ (z.2.2.2, ()))
        (fun z ↦ z.2.2.2) (fun _ ↦ rfl)]
  have hfano := C.condEntropyRVBits_msg_given_output_le pS pY hM
  linarith

/-- Fano rate ceiling for any block code with average decoding error below `1`:
$\frac{1}{n}\log_2 M \le \frac{\log_2 \lvert \mathcal{Y} \rvert + 1 / n}{1 - P_e(\mathcal{C})}$. -/
theorem CausalStateBlockCode.logb_div_le_of_blockAvgError_lt_one
    {S X Y : Type*} [Fintype Y] {n M K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pS : PMF S) (pY : X → S → PMF Y) (C : CausalStateBlockCode S X Y n M K)
    (herr : C.blockAvgError pS pY hM < 1) :
    Real.logb 2 M / (n : ℝ) ≤
      (Real.logb 2 (Fintype.card Y) + 1 / (n : ℝ)) / (1 - C.blockAvgError pS pY hM) := by
  let P := C.blockFullPMF pS pY hM
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1e_pos : 0 < 1 - C.blockAvgError pS pY hM := sub_pos.mpr herr
  have hfano := C.one_sub_blockAvgError_mul_logb_le pS pY hM
  have hmi_le : condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) ≤
      entropyRVBits P (fun z ↦ z.2.2.2) := by
    rw [condMutualInfoRVBits_comm, condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right]
    linarith [condEntropyRVBits_nonneg P (fun z ↦ z.2.2.2) (fun z ↦ (z.1, ()))]
  have hent_le : entropyRVBits P (fun z ↦ z.2.2.2) ≤
      (n : ℝ) * Real.logb 2 (Fintype.card Y) := by
    rw [entropyRVBits_pi_fin P (fun (t : Fin n) z ↦ z.2.2.2 t)]
    calc ∑ t : Fin n, condEntropyRVBits P (fun z ↦ z.2.2.2 t) _
        ≤ ∑ t : Fin n, entropyRVBits P (fun z ↦ z.2.2.2 t) :=
          Finset.sum_le_sum fun t _ ↦ condEntropyRVBits_le_entropyRVBits _ _ _
      _ ≤ ∑ _ : Fin n, Real.logb 2 (Fintype.card Y) :=
          Finset.sum_le_sum fun t _ ↦ entropyRVBits_le_logb_card _ _
      _ = (n : ℝ) * Real.logb 2 (Fintype.card Y) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hdiv : ((1 - C.blockAvgError pS pY hM) * Real.logb 2 M) / (n : ℝ) ≤
      ((n : ℝ) * Real.logb 2 (Fintype.card Y) + 1) / (n : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hn_pos.le
  rw [show ((n : ℝ) * Real.logb 2 (Fintype.card Y) + 1) / (n : ℝ) =
      Real.logb 2 (Fintype.card Y) + 1 / (n : ℝ) by field_simp [hn_pos.ne'],
    mul_div_assoc, mul_comm (1 - C.blockAvgError pS pY hM)] at hdiv
  rw [le_div_iff₀ h1e_pos]; exact hdiv

/-- Fano bound on the error-weighted normalized rate $P_e(\mathcal{C}) \frac{\log_2 M}{n}$,
showing vanishing as $P_e(\mathcal{C}) \to 0$. -/
theorem CausalStateBlockCode.blockAvgError_mul_logb_div_le
    {S X Y : Type*} [Fintype Y] {n M K : ℕ} (hn : 0 < n) (hM : 0 < M)
    (pS : PMF S) (pY : X → S → PMF Y) (C : CausalStateBlockCode S X Y n M K)
    (herr : C.blockAvgError pS pY hM < 1) :
    C.blockAvgError pS pY hM * Real.logb 2 M / (n : ℝ) ≤
      C.blockAvgError pS pY hM *
        ((Real.logb 2 (Fintype.card Y) + 1 / (n : ℝ)) / (1 - C.blockAvgError pS pY hM)) := by
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (C.logb_div_le_of_blockAvgError_lt_one hn hM pS pY herr)
    (C.blockAvgError_nonneg pS pY hM)

private lemma entropyRVBits_pi_const {α : Type*} [Fintype α] (n : ℕ) (p : PMF α) :
    entropyRVBits (PMF.pi fun _ : Fin n ↦ p) id = (n : ℝ) * entropyRVBits p id := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [entropyRVBits_def, entropyRVBits_def, PMF.map_id, PMF.map_id, pmfShannonEntropyReal_def,
    show (∑ x : Fin n → α, Real.negMulLog ((PMF.pi fun _ : Fin n ↦ p) x).toReal) =
      Real.log 2 * pmfEntropyBase 2 (PMF.pi fun _ : Fin n ↦ p) by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2.ne'],
    pmfEntropyBase_pi 2 (fun _ : Fin n ↦ p), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, pmfEntropyBase_def, Nat.cast_ofNat,
    pmfShannonEntropyReal_def]
  field_simp [hlog2.ne']

/-- Normalized block ESU reduction never exceeds single-letter state entropy:
$\Delta(\mathcal{C}) \le H_2(S)$. -/
theorem CausalStateBlockCode.blockESUReduction_le_entropyRVBits
    {S X Y : Type*} [Fintype S] [Fintype Y] {n M K : ℕ}
    (pS : PMF S) (pY : X → S → PMF Y) (hM : 0 < M)
    (C : CausalStateBlockCode S X Y n M K) :
    C.blockESUReduction pS pY hM ≤ entropyRVBits pS id := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [CausalStateBlockCode.blockESUReduction_def, entropyRVBits_nonneg]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [CausalStateBlockCode.blockESUReduction_def, div_le_iff₀ hn_pos]
    let P := C.blockStateOutputPMF pS pY hM
    have hmi : condMutualInfoRVBits P Prod.fst Prod.snd (fun _ ↦ ()) ≤
        entropyRVBits P Prod.fst := by
      rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right]
      linarith [condEntropyRVBits_nonneg P Prod.fst (fun z ↦ (z.2, ()))]
    have hstate : P.map Prod.fst = PMF.pi (fun _ : Fin n ↦ pS) := by
      dsimp [P]
      rw [CausalStateBlockCode.blockStateOutputPMF_def, PMF.map_comp]
      exact C.map_state_blockFullPMF pS pY hM
    have hent : entropyRVBits P Prod.fst = (n : ℝ) * entropyRVBits pS id := by
      rw [entropyRVBits_def, hstate, ← PMF.map_id (PMF.pi fun _ : Fin n ↦ pS),
        ← entropyRVBits_def, entropyRVBits_pi_const]
    linarith

end ChainRulesAndFano

/-! ### 2. Single-Letter Mutual Information Formulas and Time-Sharing -/

section MutualInfoFormulas

private lemma sum_mul_log_div_eq_mul_entropy {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (q : ι → ℝ) :
    (∑ i : ι, (c * q i) * Real.log (c / (c * q i))) = c * ∑ i : ι, Real.negMulLog (q i) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hqi : q i = 0
  · simp [hqi]
  · rw [div_mul_eq_div_div, div_self hc.ne', one_div, Real.log_inv, Real.negMulLog]; ring

private lemma pmf_bind_map_apply {α β : Type*} (q : PMF β) (W : β → PMF α) (a : α) (b : β) :
    (q.bind fun b' ↦ (W b').map fun a' ↦ (a', b')) (a, b) = q b * W b a := by
  classical
  rw [PMF.bind_apply, tsum_eq_single b]
  · rw [PMF.map_apply, tsum_eq_single a]
    · simp
    · intro a' ha'; simp [ha'.symm]
  · intro b' hb'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun a' ↦ by simp [hb'.symm], mul_zero]

private lemma pmf_bind_map_fst_apply {α β : Type*} (q : PMF α) (W : α → PMF β)
    (a : α) (b : β) :
    (q.bind fun a' ↦ (W a').map fun b' ↦ (a', b')) (a, b) = q a * W a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b]
    · simp
    · intro b' hb'; simp [hb'.symm]
  · intro a' ha'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b' ↦ by simp [ha'.symm], mul_zero]

private lemma sigma_bind_apply {ι : Type*} {Ω' : ι → Type*} (q : PMF ι)
    (P : ∀ i, PMF (Ω' i)) (i : ι) (ω : Ω' i) :
    (q.bind fun j ↦ (P j).map (Sigma.mk j)) ⟨i, ω⟩ = q i * P i ω := by
  classical
  rw [PMF.bind_apply, tsum_eq_single i]
  · rw [PMF.map_apply, tsum_eq_single ω]
    · simp
    · intro ω' hω'; simp [hω'.symm]
  · intro j hj
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun ω' ↦ by
      split_ifs with h
      · exact absurd (congrArg Sigma.fst h).symm hj
      · rfl, mul_zero]

private lemma pmf_bind_map_snd {α β : Type*} (q : PMF β) (W : β → PMF α) :
    (q.bind fun b ↦ (W b).map fun a ↦ (a, b)).map Prod.snd = q := by
  rw [PMF.map_bind]
  have h : (fun b : β ↦ ((W b).map fun a ↦ (a, b)).map Prod.snd) = PMF.pure := funext fun b ↦ by
    rw [PMF.map_comp, show Prod.snd ∘ (fun a : α ↦ (a, b)) = Function.const α b from rfl,
      PMF.map_const]
  rw [h, PMF.bind_pure]

private lemma pmf_bind_map_fst {α β : Type*} (q : PMF β) (W : β → PMF α) :
    (q.bind fun b ↦ (W b).map fun a ↦ (a, b)).map Prod.fst = q.bind W := by
  rw [PMF.map_bind]; congr 1; funext b
  rw [PMF.map_comp, show Prod.fst ∘ (fun a : α ↦ (a, b)) = id from rfl, PMF.map_id]

private lemma pmfCondEntropyReal_bind_map {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF β) (W : β → PMF α) :
    pmfCondEntropyReal (q.bind fun b ↦ (W b).map fun a ↦ (a, b)) =
      ∑ b : β, (q b).toReal * pmfShannonEntropyReal (W b) := by
  rw [pmfCondEntropyReal_def, pmf_bind_map_snd]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  simp_rw [pmf_bind_map_apply, ENNReal.toReal_mul]
  by_cases hb : (q b).toReal = 0
  · simp [hb]
  · have hb_pos : 0 < (q b).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hb)
    rw [sum_mul_log_div_eq_mul_entropy hb_pos (fun a ↦ (W b a).toReal), pmfShannonEntropyReal_def]

private lemma condEntropyRVBits_bind_map {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF β) (W : β → PMF α) :
    condEntropyRVBits (q.bind fun b ↦ (W b).map fun a ↦ (a, b)) Prod.fst Prod.snd =
      (∑ b : β, (q b).toReal * pmfShannonEntropyReal (W b)) / Real.log 2 := by
  rw [condEntropyRVBits_def, show (fun ω : α × β ↦ (ω.1, ω.2)) = id from rfl,
    PMF.map_id, pmfCondEntropyReal_bind_map]

private lemma condMutualInfoRVBits_bind_map {α β : Type*} [Fintype α] [Fintype β]
    (q : PMF β) (W : β → PMF α) :
    condMutualInfoRVBits (q.bind fun b ↦ (W b).map fun a ↦ (a, b))
        Prod.fst Prod.snd (fun _ ↦ ()) =
      (pmfShannonEntropyReal (q.bind W) -
        ∑ b : β, (q b).toReal * pmfShannonEntropyReal (W b)) / Real.log 2 := by
  let J := q.bind fun b ↦ (W b).map fun a ↦ (a, b)
  rw [condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
    condEntropyRVBits_equiv_right J (Equiv.prodPUnit β) Prod.fst
      (fun z ↦ (z.2, ())) Prod.snd (fun _ ↦ rfl),
    entropyRVBits_def, pmf_bind_map_fst, condEntropyRVBits_bind_map, sub_div]

private lemma map_outputAux_causalStateJointPMF {S U X Y : Type*}
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.2.2.2, z.2.1)) =
      pU.bind fun u ↦ (causalStateEffChannel pS pX pY u).map fun y ↦ (y, u) := by
  rw [causalStateJointPMF_def, PMF.bind_comm pS pU, PMF.map_bind]
  congr 1; funext u; rw [PMF.map_bind, causalStateEffChannel_def, PMF.map_bind]
  congr 1; funext s; rw [PMF.map_bind, PMF.map_bind]
  congr 1; funext x; rw [PMF.map_comp]; rfl

private lemma causalStateJointPMF_map_y_xs {S U X Y : Type*}
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun w ↦ (w.2.2.2, (w.2.2.1, w.1))) =
      ((causalStateJointPMF pS pU pX pY).map fun w ↦ (w.2.2.1, w.1)).bind fun xs ↦
        (pY xs.1 xs.2).map fun y ↦ (y, xs) := by
  rw [causalStateJointPMF_def, PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  congr 1; funext s; rw [PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  congr 1; funext u; rw [PMF.map_bind, PMF.map_bind, PMF.bind_bind]
  congr 1; funext x
  rw [PMF.map_comp, PMF.map_comp,
    show (fun w : S × U × X × Y ↦ (w.2.2.1, w.1)) ∘ (fun y ↦ (s, u, x, y)) =
      Function.const Y (x, s) from rfl, PMF.map_const, PMF.pure_bind]
  rfl

/-- Explicit entropy-difference representation of `causalMessageMutualInfoBits`:
$I_2(U; Y) = (H_{\mathbb{R}}(Y) - \sum_u p_U(u) H_{\mathbb{R}}(W_{\mathrm{eff}}(\cdot \mid u)))
/ \log 2$. -/
theorem causalMessageMutualInfoBits_eq_sub {S U X Y : Type*} [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalMessageMutualInfoBits pS pU pX pY =
      (pmfShannonEntropyReal (causalStateOutputPMF pS pU pX pY) -
        ∑ u : U, (pU u).toReal * pmfShannonEntropyReal (causalStateEffChannel pS pX pY u)) /
          Real.log 2 := by
  let P := causalStateJointPMF pS pU pX pY
  rw [causalMessageMutualInfoBits_def, condMutualInfoRVBits_comm,
    condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
    condEntropyRVBits_equiv_right P (Equiv.prodPUnit U) (fun z ↦ z.2.2.2)
      (fun z ↦ (z.2.1, ())) (fun z ↦ z.2.1) (fun _ ↦ rfl),
    entropyRVBits_def, ← causalStateOutputPMF_def, condEntropyRVBits_def,
    map_outputAux_causalStateJointPMF, pmfCondEntropyReal_bind_map, sub_div]

/-- Explicit entropy-difference representation of `causalJointInputStateMutualInfoBits` in terms of
the `(X, S)`-marginal $m(x, s) = \sum_u p_U(u) p_S(s) p_X(x \mid u, s)$:
$I_2(X, S; Y) = (H_{\mathbb{R}}(Y) - \sum_{x, s} m(x, s) H_{\mathbb{R}}(p_Y(\cdot \mid x, s))) /
\log 2$. -/
theorem causalJointInputStateMutualInfoBits_eq_sub {S U X Y : Type*}
    [Fintype S] [Fintype U] [Fintype X] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalJointInputStateMutualInfoBits pS pU pX pY =
      (pmfShannonEntropyReal (causalStateOutputPMF pS pU pX pY) -
        ∑ x : X, ∑ s : S,
          (∑ u : U, (pU u).toReal * (pS s).toReal * (pX u s x).toReal) *
            pmfShannonEntropyReal (pY x s)) / Real.log 2 := by
  let P := causalStateJointPMF pS pU pX pY
  have hXS : ∀ x s, (P.map (fun z ↦ (z.2.2.1, z.1))) (x, s) =
      pS s * ∑ u : U, pU u * pX u s x := fun x s ↦ by
    have hmap : P.map (fun z ↦ (z.2.2.1, z.1)) =
        pS.bind fun s' ↦ (pU.bind fun u ↦ pX u s').map fun x' ↦ (x', s') := by
      dsimp only [P]; rw [causalStateJointPMF_def, PMF.map_bind]
      congr 1; funext s'; rw [PMF.map_bind, PMF.map_bind]
      congr 1; funext u; rw [PMF.map_bind]
      have hx : (fun x' : X ↦ ((pY x' s').map fun y ↦ (s', u, x', y)).map
          (fun z ↦ (z.2.2.1, z.1))) = fun x' ↦ PMF.pure (x', s') := funext fun x' ↦ by
        rw [PMF.map_comp, show (fun z : S × U × X × Y ↦ (z.2.2.1, z.1)) ∘
            (fun y ↦ (s', u, x', y)) = Function.const Y (x', s') from rfl, PMF.map_const]
      rw [hx]; exact PMF.bind_pure_comp _ _
    rw [hmap, pmf_bind_map_apply, PMF.bind_apply, tsum_fintype_uncond]
  have hcond : condEntropyRVBits P (fun z ↦ z.2.2.2) (fun z ↦ (z.2.2.1, z.1)) =
      (∑ x : X, ∑ s : S,
        (∑ u : U, (pU u).toReal * (pS s).toReal * (pX u s x).toReal) *
          pmfShannonEntropyReal (pY x s)) / Real.log 2 := by
    rw [condEntropyRVBits_def, causalStateJointPMF_map_y_xs, pmfCondEntropyReal_bind_map,
      Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hXS x s, ENNReal.toReal_mul,
      ENNReal.toReal_sum
        (fun u _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
      Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [ENNReal.toReal_mul]; ring
  rw [causalJointInputStateMutualInfoBits_def, condMutualInfoRVBits_comm,
    condMutualInfoRVBits_eq_cond_sub, condEntropyRVBits_unit_right,
    condEntropyRVBits_equiv_right P (Equiv.prodPUnit (X × S)) (fun z ↦ z.2.2.2)
      (fun z ↦ ((z.2.2.1, z.1), ())) (fun z ↦ (z.2.2.1, z.1)) (fun _ ↦ rfl),
    entropyRVBits_def, ← causalStateOutputPMF_def, hcond, sub_div]

private lemma map_outputStateAux_causalStateJointPMF {S U X Y : Type*}
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    (causalStateJointPMF pS pU pX pY).map (fun z ↦ (z.2.2.2, (z.1, z.2.1))) =
      (pS.bind fun s ↦ pU.map fun u ↦ (s, u)).bind fun su ↦
        ((pX su.2 su.1).bind fun x ↦ pY x su.1).map fun y ↦ (y, su) := by
  rw [causalStateJointPMF_def, PMF.map_bind, PMF.bind_bind]
  congr 1; funext s; rw [PMF.map_bind, PMF.bind_map]
  congr 1; funext u; dsimp only [Function.comp_apply]; rw [PMF.map_bind, PMF.map_bind]
  congr 1; funext x; rw [PMF.map_comp]; rfl

/-- Single-letter decomposition of `causalCondStateMutualInfoBits`:
$I_2(S; Y \mid U) = \sum_u p_U(u)\, I_2(S; Y \mid U = u)$, where the `u`-th summand is the
state-to-output mutual information across $s \mapsto (p_X(\cdot \mid u, s) \gg\!= p_Y(\cdot \mid
\cdot, s))$. -/
theorem causalCondStateMutualInfoBits_eq_sum {S U X Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalCondStateMutualInfoBits pS pU pX pY =
      ∑ u : U, (pU u).toReal *
        condMutualInfoRVBits
          (pS.bind fun s ↦ ((pX u s).bind fun x ↦ pY x s).map fun y ↦ (s, y))
          Prod.fst Prod.snd (fun _ ↦ ()) := by
  let P := causalStateJointPMF pS pU pX pY
  have hfirst : condEntropyRVBits P (fun z ↦ z.2.2.2) (fun z ↦ z.2.1) =
      (∑ u : U, (pU u).toReal * pmfShannonEntropyReal (causalStateEffChannel pS pX pY u)) /
        Real.log 2 := by
    rw [condEntropyRVBits_def, map_outputAux_causalStateJointPMF, pmfCondEntropyReal_bind_map]
  have hsecond : condEntropyRVBits P (fun z ↦ z.2.2.2) (fun z ↦ (z.1, z.2.1)) =
      (∑ u : U, (pU u).toReal * ∑ s : S,
        (pS s).toReal * pmfShannonEntropyReal ((pX u s).bind fun x ↦ pY x s)) / Real.log 2 := by
    rw [condEntropyRVBits_def, map_outputStateAux_causalStateJointPMF, pmfCondEntropyReal_bind_map,
      Fintype.sum_prod_type]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [pmf_bind_map_fst_apply, ENNReal.toReal_mul]; ring
  rw [causalCondStateMutualInfoBits_def, condMutualInfoRVBits_comm,
    condMutualInfoRVBits_eq_cond_sub, hfirst, hsecond, ← sub_div, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hswap : (pS.bind fun s ↦ ((pX u s).bind fun x ↦ pY x s).map fun y ↦ (s, y)) =
      (pS.bind fun s ↦ ((pX u s).bind fun x ↦ pY x s).map fun y ↦ (y, s)).map Prod.swap := by
    rw [PMF.map_bind]; congr 1; funext s; rw [PMF.map_comp]; rfl
  have hcomm : condMutualInfoRVBits
        (pS.bind fun s ↦ ((pX u s).bind fun x ↦ pY x s).map fun y ↦ (s, y))
        Prod.fst Prod.snd (fun _ ↦ ()) =
      condMutualInfoRVBits
        (pS.bind fun s ↦ ((pX u s).bind fun x ↦ pY x s).map fun y ↦ (y, s))
        Prod.snd Prod.fst (fun _ ↦ ()) := by
    rw [hswap]; simp only [condMutualInfoRVBits_def, condEntropyRVBits_def, PMF.map_comp]; rfl
  rw [hcomm, condMutualInfoRVBits_comm,
    condMutualInfoRVBits_bind_map pS (fun s ↦ (pX u s).bind fun x ↦ pY x s)]
  simp only [causalStateEffChannel_def, ← mul_sub, mul_div_assoc]

private lemma condMutualInfoRVBits_bind_map_eq_channelMutualInfo {α β : Type*}
    [Fintype α] [Fintype β] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass β] (q : PMF α) (W : α → PMF β) :
    condMutualInfoRVBits (q.bind fun a ↦ (W a).map fun b ↦ (a, b))
        Prod.fst Prod.snd (fun _ ↦ ()) =
      (PaperLib.InformationTheory.channelMutualInfo q.toMeasure
        (discreteChannelToKernel W)).toReal / Real.log 2 := by
  let P := q.bind fun a ↦ (W a).map fun b ↦ (a, b)
  have hcompProd : q.toMeasure ⊗ₘ discreteChannelToKernel W = P.toMeasure := by
    ext s hs
    rw [Measure.compProd_apply hs, PMF.toMeasure_bind_apply _ _ s hs, lintegral_fintype,
      tsum_fintype_uncond]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [discreteChannelToKernel_apply,
      PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), mul_comm]
    congr 1
    rw [← PMF.toMeasure_map (Prod.mk a) _ measurable_prodMk_left,
      Measure.map_apply measurable_prodMk_left hs]
  have hfst : P.map Prod.fst = q := by
    rw [PMF.map_bind, show (fun a : α ↦ ((W a).map fun b ↦ (a, b)).map Prod.fst) = PMF.pure from
      funext fun a ↦ by
        rw [PMF.map_comp, show Prod.fst ∘ (fun b : β ↦ (a, b)) = Function.const β a from rfl,
          PMF.map_const], PMF.bind_pure]
  have hsnd : P.map Prod.snd = q.bind W := by
    rw [PMF.map_bind]; congr 1; funext a
    rw [PMF.map_comp, show Prod.snd ∘ (fun b : β ↦ (a, b)) = id from rfl, PMF.map_id]
  rw [PaperLib.InformationTheory.channelMutualInfo_def, hcompProd,
    condMutualInfoRVBits_of_subsingleton_cond, entropyRVBits_def, entropyRVBits_def,
    entropyRVBits_def, show (fun ω : α × β ↦ (ω.1, ω.2)) = id from rfl, PMF.map_id,
    toReal_mutualInfo_eq]
  have hm1 : P.toMeasure.fst = q.toMeasure := by
    change P.toMeasure.map Prod.fst = q.toMeasure; rw [PMF.toMeasure_map _ _ measurable_fst, hfst]
  have hm2 : P.toMeasure.snd = (q.bind W).toMeasure := by
    change P.toMeasure.map Prod.snd = _; rw [PMF.toMeasure_map _ _ measurable_snd, hsnd]
  rw [hfst, hsnd, hm1, hm2, shannonEntropyReal_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def, pmfShannonEntropyReal_def,
    pmfShannonEntropyReal_def]; ring

/-- Measure-theoretic channel-mutual-information decomposition of `causalCondStateMutualInfoBits`:
$I_2(S; Y \mid U) = \sum_u p_U(u)\, I(p_S, W_u) / \log 2$ for the effective state-to-output
channel $W_u(y \mid s) = \sum_x p_X(x \mid u, s)\, p_Y(y \mid x, s)$. -/
theorem causalCondStateMutualInfoBits_eq_sum_channel {S U X Y : Type*}
    [Fintype S] [Fintype U] [Fintype Y]
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (pS : PMF S) (pU : PMF U) (pX : U → S → PMF X) (pY : X → S → PMF Y) :
    causalCondStateMutualInfoBits pS pU pX pY =
      ∑ u : U, (pU u).toReal *
        ((PaperLib.InformationTheory.channelMutualInfo pS.toMeasure
          (discreteChannelToKernel fun s ↦ (pX u s).bind fun x ↦ pY x s)).toReal /
            Real.log 2) := by
  rw [causalCondStateMutualInfoBits_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [condMutualInfoRVBits_bind_map_eq_channelMutualInfo pS
    (fun s ↦ (pX u s).bind fun x ↦ pY x s)]

/-- Conditional entropy under a sigma mixture `q.bind (fun i ↦ (P i).map (Sigma.mk i))` when
conditioning on `(i, C i ω)`:
$H_2(F \mid I, C) = \sum_i q(i)\, H_{2, P_i}(F_i \mid C_i)$. -/
theorem condEntropyRVBits_sigma_bind {ι : Type*} [Fintype ι] {Ω' : ι → Type*}
    {α γ : Type*} [Fintype α] [Fintype γ] (q : PMF ι) (P : ∀ i, PMF (Ω' i))
    (F : ∀ i, Ω' i → α) (C : ∀ i, Ω' i → γ) :
    condEntropyRVBits (q.bind fun i ↦ (P i).map (Sigma.mk i))
        (fun z ↦ F z.1 z.2) (fun z ↦ (z.1, C z.1 z.2)) =
      ∑ i : ι, (q i).toReal * condEntropyRVBits (P i) (F i) (C i) := by
  classical
  let Q := q.bind fun i ↦ (P i).map (Sigma.mk i)
  let J := Q.map fun z ↦ (F z.1 z.2, (z.1, C z.1 z.2))
  have hJ_apply : ∀ a i c,
      J (a, (i, c)) = q i * ((P i).map fun ω ↦ (F i ω, C i ω)) (a, c) := fun a i c ↦ by
    dsimp only [J, Q]; rw [PMF.map_bind, PMF.bind_apply, tsum_eq_single i]
    · rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      exact congrArg (q i * ·) (tsum_congr fun ω ↦ by simp [Prod.mk.injEq])
    · intro i' hi'; rw [PMF.map_comp, PMF.map_apply,
        tsum_eq_zero_iff.mpr fun ω ↦ by simp [hi'.symm], mul_zero]
  have hJsnd_apply : ∀ i c, (J.map Prod.snd) (i, c) = q i * ((P i).map (C i)) c := fun i c ↦ by
    dsimp only [J, Q]; rw [PMF.map_comp, PMF.map_bind, PMF.bind_apply, tsum_eq_single i]
    · rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      exact congrArg (q i * ·) (tsum_congr fun ω ↦ by simp [Prod.mk.injEq])
    · intro i' hi'; rw [PMF.map_comp, PMF.map_apply,
        tsum_eq_zero_iff.mpr fun ω ↦ by simp [hi'.symm], mul_zero]
  have hpmf : pmfCondEntropyReal J =
      ∑ i : ι, (q i).toReal * pmfCondEntropyReal ((P i).map fun ω ↦ (F i ω, C i ω)) := by
    rw [pmfCondEntropyReal_def, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [hJ_apply, hJsnd_apply, ENNReal.toReal_mul]
    by_cases hqi : (q i).toReal = 0
    · simp [hqi]
    · rw [pmfCondEntropyReal_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hmap_c : ((P i).map fun ω ↦ (F i ω, C i ω)).map Prod.snd c = ((P i).map (C i)) c := by
        rw [PMF.map_comp]; rfl
      rw [hmap_c, mul_div_mul_left _ _ hqi]; ring
  rw [condEntropyRVBits_def, show Q.map (fun z ↦ (F z.1 z.2, (z.1, C z.1 z.2))) = J from rfl,
    hpmf, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [condEntropyRVBits_def, mul_div_assoc]

/-- Conditional mutual information under a sigma mixture `q.bind (fun i ↦ (P i).map (Sigma.mk i))`
when conditioning on `(i, C i ω)`:
$I_2(A; B \mid I, C) = \sum_i q(i)\, I_{2, P_i}(A_i; B_i \mid C_i)$. -/
theorem condMutualInfoRVBits_sigma_bind {ι : Type*} [Fintype ι] {Ω' : ι → Type*}
    {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (q : PMF ι) (P : ∀ i, PMF (Ω' i))
    (A : ∀ i, Ω' i → α) (B : ∀ i, Ω' i → β) (C : ∀ i, Ω' i → γ) :
    condMutualInfoRVBits (q.bind fun i ↦ (P i).map (Sigma.mk i))
        (fun z ↦ A z.1 z.2) (fun z ↦ B z.1 z.2) (fun z ↦ (z.1, C z.1 z.2)) =
      ∑ i : ι, (q i).toReal * condMutualInfoRVBits (P i) (A i) (B i) (C i) := by
  simp only [condMutualInfoRVBits_def, condEntropyRVBits_sigma_bind q P A C,
    condEntropyRVBits_sigma_bind q P B C,
    condEntropyRVBits_sigma_bind q P (fun i ω ↦ (A i ω, B i ω)) C,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Conditional mutual information under a sigma mixture when conditioning on `Sigma.fst`:
$I_2(A; B \mid I) = \sum_i q(i)\, I_{2, P_i}(A_i; B_i)$. -/
theorem condMutualInfoRVBits_sigma_bind_fst {ι : Type*} [Fintype ι] {Ω' : ι → Type*}
    {α β : Type*} [Fintype α] [Fintype β] (q : PMF ι) (P : ∀ i, PMF (Ω' i))
    (A : ∀ i, Ω' i → α) (B : ∀ i, Ω' i → β) :
    condMutualInfoRVBits (q.bind fun i ↦ (P i).map (Sigma.mk i))
        (fun z ↦ A z.1 z.2) (fun z ↦ B z.1 z.2) Sigma.fst =
      ∑ i : ι, (q i).toReal * condMutualInfoRVBits (P i) (A i) (B i) (fun _ ↦ ()) := by
  let Q := q.bind fun i ↦ (P i).map (Sigma.mk i)
  have h1 := condMutualInfoRVBits_comp_equiv_right Q (Equiv.prodPUnit ι)
    (fun z ↦ A z.1 z.2) (fun z ↦ B z.1 z.2) (fun z ↦ (z.1, ()))
  change condMutualInfoRVBits Q (fun z ↦ A z.1 z.2) (fun z ↦ B z.1 z.2) Sigma.fst = _ at h1
  rw [h1]; exact condMutualInfoRVBits_sigma_bind q P A B (fun _ _ ↦ ())

private lemma sum_mul_pmfShannonEntropyReal_le_bind {ι α : Type*} [Fintype ι] [Fintype α]
    (q : PMF ι) (P : ι → PMF α) :
    ∑ i : ι, (q i).toReal * pmfShannonEntropyReal (P i) ≤ pmfShannonEntropyReal (q.bind P) := by
  let J := q.bind fun i ↦ (P i).map fun a ↦ (a, i)
  have hle := condEntropyRVBits_le_entropyRVBits J Prod.fst Prod.snd
  rw [condEntropyRVBits_bind_map, entropyRVBits_def, pmf_bind_map_fst,
    div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)] at hle
  exact hle

private lemma causalStateEffChannel_sigma {S X Y ι : Type*} {U_t : ι → Type*}
    (pS : PMF S) (pX_t : ∀ i, U_t i → S → PMF X) (pY : X → S → PMF Y) (i : ι) (u : U_t i) :
    causalStateEffChannel pS (fun (v : Σ i, U_t i) s ↦ pX_t v.1 v.2 s) pY ⟨i, u⟩ =
      causalStateEffChannel pS (pX_t i) pY u := by
  simp only [causalStateEffChannel_def]

private lemma causalStateOutputPMF_sigma {S X Y ι : Type*}
    (pS : PMF S) (q : PMF ι) {U_t : ι → Type*} (pU_t : ∀ i, PMF (U_t i))
    (pX_t : ∀ i, U_t i → S → PMF X) (pY : X → S → PMF Y) :
    causalStateOutputPMF pS (q.bind fun i ↦ (pU_t i).map (Sigma.mk i))
        (fun u s ↦ pX_t u.1 u.2 s) pY =
      q.bind fun i ↦ causalStateOutputPMF pS (pU_t i) (pX_t i) pY := by
  rw [causalStateOutputPMF_eq_channelOutputPMF, PMF.bind_bind]
  congr 1; funext i; rw [PMF.bind_map, causalStateOutputPMF_eq_channelOutputPMF]
  congr 1; funext u; exact causalStateEffChannel_sigma pS pX_t pY i u

/-- Time-sharing lower bound for `causalMessageMutualInfoBits` over a sigma auxiliary alphabet
`Σ i : ι, U_t i`: $\sum_i q(i)\, I_2(U_i; Y_i) \le I_2(U; Y)$. -/
theorem sum_mul_causalMessageMutualInfoBits_le_sigma {S X Y ι : Type*}
    [Fintype ι] {U_t : ι → Type*} [∀ i, Fintype (U_t i)] [Fintype Y]
    (pS : PMF S) (q : PMF ι) (pU_t : ∀ i, PMF (U_t i))
    (pX_t : ∀ i, U_t i → S → PMF X) (pY : X → S → PMF Y) :
    ∑ i : ι, (q i).toReal * causalMessageMutualInfoBits pS (pU_t i) (pX_t i) pY ≤
      causalMessageMutualInfoBits pS (q.bind fun i ↦ (pU_t i).map (Sigma.mk i))
        (fun u s ↦ pX_t u.1 u.2 s) pY := by
  let pU_sig := q.bind fun i ↦ (pU_t i).map (Sigma.mk i)
  let pX_sig : (Σ i, U_t i) → S → PMF X := fun u s ↦ pX_t u.1 u.2 s
  have hconc := sum_mul_pmfShannonEntropyReal_le_bind q
    (fun i ↦ causalStateOutputPMF pS (pU_t i) (pX_t i) pY)
  have hcond : ∑ u : Σ i, U_t i, (pU_sig u).toReal *
        pmfShannonEntropyReal (causalStateEffChannel pS pX_sig pY u) =
      ∑ i : ι, (q i).toReal * ∑ u : U_t i, (pU_t i u).toReal *
        pmfShannonEntropyReal (causalStateEffChannel pS (pX_t i) pY u) := by
    rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [sigma_bind_apply q pU_t i u, ENNReal.toReal_mul, causalStateEffChannel_sigma]; ring
  simp_rw [causalMessageMutualInfoBits_eq_sub, ← mul_div_assoc, ← Finset.sum_div]
  rw [causalStateOutputPMF_sigma, hcond, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith

/-- Time-sharing lower bound for `causalJointInputStateMutualInfoBits` over a sigma auxiliary
alphabet `Σ i : ι, U_t i`: $\sum_i q(i)\, I_2(X_i, S; Y_i) \le I_2(X, S; Y)$. -/
theorem sum_mul_causalJointInputStateMutualInfoBits_le_sigma {S X Y ι : Type*}
    [Fintype S] [Fintype X] [Fintype Y] [Fintype ι] {U_t : ι → Type*} [∀ i, Finite (U_t i)]
    (pS : PMF S) (q : PMF ι) (pU_t : ∀ i, PMF (U_t i))
    (pX_t : ∀ i, U_t i → S → PMF X) (pY : X → S → PMF Y) :
    ∑ i : ι, (q i).toReal * causalJointInputStateMutualInfoBits pS (pU_t i) (pX_t i) pY ≤
      causalJointInputStateMutualInfoBits pS (q.bind fun i ↦ (pU_t i).map (Sigma.mk i))
        (fun u s ↦ pX_t u.1 u.2 s) pY := by
  let _ : ∀ i, Fintype (U_t i) := fun i ↦ Fintype.ofFinite (U_t i)
  let pU_sig := q.bind fun i ↦ (pU_t i).map (Sigma.mk i)
  let pX_sig : (Σ i, U_t i) → S → PMF X := fun u s ↦ pX_t u.1 u.2 s
  have hconc := sum_mul_pmfShannonEntropyReal_le_bind q
    (fun i ↦ causalStateOutputPMF pS (pU_t i) (pX_t i) pY)
  have hcond : ∑ x : X, ∑ s : S,
        (∑ u : Σ i, U_t i, (pU_sig u).toReal * (pS s).toReal * (pX_sig u s x).toReal) *
          pmfShannonEntropyReal (pY x s) =
      ∑ i : ι, (q i).toReal * ∑ x : X, ∑ s : S,
        (∑ u : U_t i, (pU_t i u).toReal * (pS s).toReal * (pX_t i u s x).toReal) *
          pmfShannonEntropyReal (pY x s) := by
    have hinner : ∀ x s,
        (∑ u : Σ i, U_t i, (pU_sig u).toReal * (pS s).toReal * (pX_sig u s x).toReal) *
          pmfShannonEntropyReal (pY x s) =
        ∑ i : ι, (q i).toReal *
          ((∑ u : U_t i, (pU_t i u).toReal * (pS s).toReal * (pX_t i u s x).toReal) *
            pmfShannonEntropyReal (pY x s)) := fun x s ↦ by
      rw [Fintype.sum_sigma, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm : ∑ u : U_t i,
            (pU_sig ⟨i, u⟩).toReal * (pS s).toReal * (pX_sig ⟨i, u⟩ s x).toReal =
          (q i).toReal *
            ∑ u : U_t i, (pU_t i u).toReal * (pS s).toReal * (pX_t i u s x).toReal := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [sigma_bind_apply q pU_t i u, ENNReal.toReal_mul]; ring
      rw [hterm]; ring
    simp_rw [hinner]; conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; conv_rhs => arg 2; ext x; rw [Finset.mul_sum]
  simp_rw [causalJointInputStateMutualInfoBits_eq_sub, ← mul_div_assoc, ← Finset.sum_div]
  rw [causalStateOutputPMF_sigma, hcond, div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)]
  simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith

/-- Exact time-sharing identity for `causalCondStateMutualInfoBits` over a sigma auxiliary
alphabet `Σ i : ι, U_t i`:
$I_2(S; Y \mid U) = \sum_i q(i)\, I_2(S; Y \mid U_i)$. -/
theorem causalCondStateMutualInfoBits_sigma_eq_sum {S X Y ι : Type*}
    [Fintype S] [Fintype Y] [Fintype ι] {U_t : ι → Type*} [∀ i, Fintype (U_t i)]
    (pS : PMF S) (q : PMF ι) (pU_t : ∀ i, PMF (U_t i))
    (pX_t : ∀ i, U_t i → S → PMF X) (pY : X → S → PMF Y) :
    causalCondStateMutualInfoBits pS (q.bind fun i ↦ (pU_t i).map (Sigma.mk i))
        (fun u s ↦ pX_t u.1 u.2 s) pY =
      ∑ i : ι, (q i).toReal * causalCondStateMutualInfoBits pS (pU_t i) (pX_t i) pY := by
  rw [causalCondStateMutualInfoBits_eq_sum, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [causalCondStateMutualInfoBits_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [sigma_bind_apply q pU_t i u, ENNReal.toReal_mul]; ring

end MutualInfoFormulas

end InformationTheory

end
