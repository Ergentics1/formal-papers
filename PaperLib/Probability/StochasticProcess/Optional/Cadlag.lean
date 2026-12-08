module

public import PaperLib.Probability.StochasticProcess.Optional.Basic

import PaperLib.Probability.StochasticProcess.Optional.Hierarchy
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.Progressive

/-!
# Càdlàg Stopping-Ray Generation, Left-Limit Predictability, and Jump Processes

This module establishes strong optionality of arbitrary pseudo-metrizable càdlàg adapted processes
on `ℝ≥0` over raw filtrations, proves stopping-time-ray and `⟦σ, τ⟦`-interval generation of
`MeasureTheory.Filtration.optional` on `ℝ≥0` under `[ℱ.IsRightContinuous]` via oscillatory
stopping-time exit sequences, and develops pathwise left-limit and jump processes
(`MeasureTheory.leftLimProcess`, `MeasureTheory.jumpProcess`): left-continuity and raw-filtration
strong predictability of `leftLimProcess`, raw-filtration strong optionality of `jumpProcess`,
finiteness of large jumps on `[0, T]`, and global countability of jump times.

## Main declarations

* `MeasureTheory.StronglyAdapted.isStronglyOptional_of_isCadlag`,
  `MeasureTheory.StronglyAdapted.stronglyMeasurable_stoppingRaySigma_of_isCadlag`,
  `MeasureTheory.Filtration.optional_eq_stoppingRaySigma_nnreal`,
  `MeasureTheory.Filtration.optional_eq_generateFrom_stochasticIntervalIco_nnreal`: strong
  optionality on `ℝ≥0` and stopping-ray / `⟦σ, τ⟦` generation under right-continuity.
* `MeasureTheory.leftLimProcess`, `MeasureTheory.jumpProcess`, `MeasureTheory.leftLimProcess_bot`,
  `MeasureTheory.jumpProcess_bot`, `MeasureTheory.leftLimProcess_add_jumpProcess`,
  `MeasureTheory.jumpProcess_eq_zero_of_continuousAt`,
  `MeasureTheory.IsCadlag.isLeftContinuous_leftLim`,
  `MeasureTheory.StronglyAdapted.leftLimProcess_of_isCadlag`,
  `MeasureTheory.StronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag`,
  `MeasureTheory.StronglyAdapted.isStronglyOptional_jumpProcess_of_isCadlag`: left-limit
  predictability and jump optionality on raw filtrations.
* `MeasureTheory.finite_jump_ge_of_isCadlag`,
  `MeasureTheory.finite_jumpProcess_dist_ge_of_isCadlag`,
  `MeasureTheory.countable_jump_ne_of_isCadlag`, `MeasureTheory.countable_jumpProcess_ne_zero`,
  `MeasureTheory.exists_isCadlag_jumpProcess_ne_zero_and_eq_zero`: finiteness of large jumps on
  `[0, T]`, global countability of jump times, and nontrivial jump-process separation witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal Topology

namespace MeasureTheory

section OptionalCadlag

variable {Ω ι E : Type*} {m : MeasurableSpace Ω}

/-! ### Stopping-time-ray generation of `ℱ.optional` on `ℝ≥0` under `[ℱ.IsRightContinuous]` -/

section CadlagStoppingRayGeneration

/-- On `ℝ≥0`, every strongly `ℱ`-adapted càdlàg process into an arbitrary pseudo-metrizable space
is strongly `ℱ`-optional on the **raw** filtration `ℱ` (without right-continuity, completeness,
or separability of `E`). -/
theorem StronglyAdapted.isStronglyOptional_of_isCadlag [TopologicalSpace E]
    [PseudoMetrizableSpace E] {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    IsStronglyOptional ℱ X := by
  borelize E
  have hsep : IsSeparable (range (Function.uncurry X)) := by
    have hS : IsSeparable (⋃ k : ℕ, range (X (denseSeq ℝ≥0 k))) :=
      IsSeparable.iUnion fun k ↦ (hX (denseSeq ℝ≥0 k)).isSeparable_range
    refine hS.closure.mono ?_
    rintro _ ⟨⟨t, ω⟩, rfl⟩
    have hgt : t < t + 1 := lt_add_of_pos_right t zero_lt_one
    have : (𝓝[>] t).NeBot := nhdsGT_neBot_of_exists_gt ⟨t + 1, hgt⟩
    refine mem_closure_iff_nhds.mpr fun V hV ↦ ?_
    obtain ⟨u, htu, huV⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
      ((hc ω).isRightContinuous t hV)
    obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr htu)
    exact ⟨X (denseSeq ℝ≥0 k) ω, huV hk, mem_iUnion.mpr ⟨k, mem_range_self ω⟩⟩
  exact stronglyMeasurable_iff_measurable_separable.mpr
    ⟨Adapted.isOptional_of_isCadlag (fun t ↦ (hX t).measurable) hc, hsep⟩

private theorem stronglyMeasurable_stoppedValue_nnreal [TopologicalSpace E]
    [PseudoMetrizableSpace E] {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : IsStronglyProgressive ℱ X) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValue X τ) := by
  borelize E
  refine stronglyMeasurable_iff_measurable_separable.mpr ⟨measurable_stoppedValue hX hτ,
    (IsSeparable.iUnion fun n : ℕ ↦
      (stronglyMeasurable_stoppedValue_of_le hX (hτ.min_const (n : ℝ≥0))
        fun _ ↦ min_le_right _ _).isSeparable_range.union
      (hX.stronglyAdapted (⊤ : WithTop ℝ≥0).untopA).isSeparable_range).mono fun _ ⟨ω, hω⟩ ↦ ?_⟩
  subst hω; cases h : τ ω with
  | top => exact mem_iUnion.mpr ⟨0, Or.inr ⟨ω, by simp [stoppedValue, h]⟩⟩
  | coe t =>
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact mem_iUnion.mpr ⟨n, Or.inl ⟨ω, by
      simp only [stoppedValue, h, min_eq_left (WithTop.coe_le_coe.mpr hn)]⟩⟩

private noncomputable def cadlagExitAtom [PseudoMetricSpace E]
    (X : ℝ≥0 → Ω → E) (ε : ℝ) (σ : Ω → WithTop ℝ≥0) (k : ℕ) : Ω → WithTop ℝ≥0 :=
  eventStoppingTime (fun _ ↦ ((denseSeq ℝ≥0 k : ℝ≥0) : WithTop ℝ≥0))
    {ω' | σ ω' ≤ denseSeq ℝ≥0 k ∧ ε < dist (X (denseSeq ℝ≥0 k) ω')
      (stoppedValue X (fun z ↦ min (σ z) (denseSeq ℝ≥0 k)) ω')}

private noncomputable def cadlagExitStep [PseudoMetricSpace E]
    (X : ℝ≥0 → Ω → E) (ε : ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  ⨅ k : ℕ, cadlagExitAtom X ε σ k ω

private lemma le_cadlagExitStep [PseudoMetricSpace E]
    (X : ℝ≥0 → Ω → E) (ε : ℝ) (σ : Ω → WithTop ℝ≥0) (ω : Ω) :
    σ ω ≤ cadlagExitStep X ε σ ω := by
  refine le_iInf fun k ↦ ?_; classical
  by_cases h : ω ∈ {ω' | σ ω' ≤ denseSeq ℝ≥0 k ∧ ε < dist (X (denseSeq ℝ≥0 k) ω')
      (stoppedValue X (fun z ↦ min (σ z) (denseSeq ℝ≥0 k)) ω')}
  · rw [cadlagExitAtom, eventStoppingTime_of_mem h]; exact h.1
  · rw [cadlagExitAtom, eventStoppingTime_of_notMem h]; exact le_top

private noncomputable def cadlagExitSeq [PseudoMetricSpace E]
    (X : ℝ≥0 → Ω → E) (ε : ℝ) : ℕ → Ω → WithTop ℝ≥0
  | 0 => fun _ ↦ (0 : ℝ≥0)
  | j + 1 => cadlagExitStep X ε (cadlagExitSeq X ε j)

private lemma isStoppingTime_cadlagExitSeq [PseudoMetricSpace E]
    {ℱ : Filtration ℝ≥0 m} [ℱ.IsRightContinuous] {X : ℝ≥0 → Ω → E} (hX : StronglyAdapted ℱ X)
    (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω)) (ε : ℝ) :
    ∀ j : ℕ, IsStoppingTime ℱ (cadlagExitSeq X ε j)
  | 0 => isStoppingTime_const ℱ 0
  | j + 1 => by
    borelize E; have hσ := isStoppingTime_cadlagExitSeq hX hc ε j
    have hprog := hX.isStronglyProgressive_of_isRightContinuous hc
    exact IsStoppingTime.iInf fun k ↦ isStoppingTime_eventStoppingTime_const ℱ (denseSeq ℝ≥0 k)
      ((hσ _).inter (((hX _).dist (stronglyMeasurable_stoppedValue_of_le hprog
        (hσ.min_const (denseSeq ℝ≥0 k)) fun _ ↦ min_le_right _ _)).measurable
          isOpen_Ioi.measurableSet))

private lemma dist_le_of_lt_cadlagExitStep [PseudoMetricSpace E]
    {X : ℝ≥0 → Ω → E} (hc : ∀ ω, IsRightContinuous (fun t ↦ X t ω))
    {ε : ℝ} {σ : Ω → WithTop ℝ≥0} {t : ℝ≥0} {ω : Ω}
    (hσt : σ ω ≤ t) (hlt : (t : WithTop ℝ≥0) < cadlagExitStep X ε σ ω) :
    dist (stoppedValue X σ ω) (X t ω) ≤ ε := by
  rw [dist_comm]; by_contra! hdist
  obtain ⟨v, htv, hvstep⟩ := WithTop.lt_iff_exists_coe_btwn.mp hlt
  have hopen : IsOpen {x : E | ε < dist x (stoppedValue X σ ω)} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have htv' : t < v := WithTop.coe_lt_coe.mp htv
  obtain ⟨w, htw, hw⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' htv').mp
    (Filter.inter_mem ((hc ω t) (hopen.mem_nhds hdist)) (Ioo_mem_nhdsGT htv'))
  obtain ⟨k, hk⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr htw)
  have hqk : ε < dist (X (denseSeq ℝ≥0 k) ω) (stoppedValue X σ ω) := (hw hk).1
  have hσq : σ ω ≤ denseSeq ℝ≥0 k := hσt.trans (WithTop.coe_le_coe.mpr (hw hk).2.1.le)
  have hmem : ω ∈ {ω' | σ ω' ≤ denseSeq ℝ≥0 k ∧ ε < dist (X (denseSeq ℝ≥0 k) ω')
      (stoppedValue X (fun z ↦ min (σ z) (denseSeq ℝ≥0 k)) ω')} :=
    ⟨hσq, by simpa only [stoppedValue, min_eq_left hσq] using hqk⟩
  have hatom : cadlagExitAtom X ε σ k ω = denseSeq ℝ≥0 k := eventStoppingTime_of_mem hmem
  exact (((iInf_le _ k).trans_eq hatom).trans_lt
    ((WithTop.coe_lt_coe.mpr (hw hk).2.2).trans hvstep)).false

private lemma cadlagExitSeq_diverges [PseudoMetricSpace E]
    {X : ℝ≥0 → Ω → E} (hc : ∀ ω, IsCadlag (fun t ↦ X t ω))
    {ε : ℝ} (hε : 0 < ε) (ω : Ω) (T : ℝ≥0) :
    ∃ j : ℕ, (T : WithTop ℝ≥0) < cadlagExitSeq X ε j ω := by
  by_contra! hle
  let u : ℕ → ℝ≥0 := fun j ↦ (cadlagExitSeq X ε j ω).untopA
  have hcoe (j : ℕ) : (u j : WithTop ℝ≥0) = cadlagExitSeq X ε j ω := by
    cases hseq : cadlagExitSeq X ε j ω with
    | top => exact False.elim (ne_top_of_le_ne_top WithTop.coe_ne_top (hle j) hseq)
    | coe x => dsimp only [u]; rw [hseq]; rfl
  have hex_atom (j : ℕ) {b : ℝ≥0} (hb : cadlagExitSeq X ε (j + 1) ω < b) :
      ∃ v : ℝ≥0, u j ≤ v ∧ v < b ∧ ε < dist (X v ω) (X (u j) ω) := by
    obtain ⟨k, hk⟩ := iInf_lt_iff.mp hb
    by_cases hmem : ω ∈ {ω' | cadlagExitSeq X ε j ω' ≤ denseSeq ℝ≥0 k ∧
        ε < dist (X (denseSeq ℝ≥0 k) ω')
          (stoppedValue X (fun z ↦ min (cadlagExitSeq X ε j z) (denseSeq ℝ≥0 k)) ω')}
    · rw [cadlagExitAtom, eventStoppingTime_of_mem hmem] at hk
      have hmin : min (cadlagExitSeq X ε j ω) (denseSeq ℝ≥0 k) = u j :=
        (min_eq_left hmem.1).trans (hcoe j).symm
      have hval : stoppedValue X (fun z ↦ min (cadlagExitSeq X ε j z) (denseSeq ℝ≥0 k)) ω =
          X (u j) ω := by simp only [stoppedValue, hmin]; rfl
      exact ⟨denseSeq ℝ≥0 k, WithTop.coe_le_coe.mp ((hcoe j).trans_le hmem.1),
        WithTop.coe_lt_coe.mp hk, hval ▸ hmem.2⟩
    · rw [cadlagExitAtom, eventStoppingTime_of_notMem hmem] at hk
      exact False.elim (not_top_lt hk)
  have hu_strict (j : ℕ) : u j < u (j + 1) := by
    refine lt_of_le_of_ne (WithTop.coe_le_coe.mp (by
      rw [hcoe j, hcoe (j + 1)]; exact le_cadlagExitStep X ε (cadlagExitSeq X ε j) ω)) fun heq ↦ ?_
    have hgt : u j < u j + 1 := lt_add_of_pos_right (u j) zero_lt_one
    have hball := (isOpen_lt (continuous_id.dist continuous_const) continuous_const).mem_nhds
      (by simp [hε] : dist (X (u j) ω) (X (u j) ω) < ε)
    obtain ⟨δ, huδ, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hgt).mp
      (Filter.inter_mem ((hc ω).isRightContinuous (u j) hball) (Ioo_mem_nhdsGT hgt))
    obtain ⟨v, huv, hvδ, hvdist⟩ := hex_atom j (b := δ)
      (by rw [← hcoe (j + 1), ← heq]; exact WithTop.coe_lt_coe.mpr huδ)
    rcases eq_or_lt_of_le huv with rfl | hlt_v
    · simp [hε.not_gt] at hvdist
    · exact hvdist.not_ge (hsub ⟨hlt_v, hvδ⟩).1.le
  have hmono : StrictMono u := strictMono_nat_of_lt_succ hu_strict
  have hbdd : BddAbove (range u) :=
    ⟨T, by rintro _ ⟨j, rfl⟩; exact WithTop.coe_le_coe.mp ((hcoe j).trans_le (hle j))⟩
  let u_star : ℝ≥0 := ⨆ j, u j
  have hu_lt_star (j : ℕ) : u j < u_star :=
    (hmono (Nat.lt_succ_self j)).trans_le (le_ciSup hbdd (j + 1))
  have hutend : Tendsto u atTop (𝓝[<] u_star) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_atTop_ciSup hmono.monotone hbdd, .of_forall hu_lt_star⟩
  choose v hv1 hv2 hvdist using fun j ↦ hex_atom j (b := u (j + 2))
    (by rw [← hcoe (j + 1)]; exact WithTop.coe_lt_coe.mpr (hu_strict (j + 1)))
  have hvtend : Tendsto v atTop (𝓝[<] u_star) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
      (tendsto_atTop_ciSup hmono.monotone hbdd)
      ((tendsto_atTop_ciSup hmono.monotone hbdd).comp (tendsto_add_atTop_nat 2))
      hv1 (fun j ↦ (hv2 j).le), .of_forall fun j ↦ (hv2 j).trans (hu_lt_star (j + 2))⟩
  obtain ⟨j, hj⟩ := (((((hc ω).tendsto_nhdsLT_leftLim u_star).comp hvtend).dist
    (((hc ω).tendsto_nhdsLT_leftLim u_star).comp hutend)).eventually
      (by simpa [dist_self] using gt_mem_nhds hε)).exists
  exact (hvdist j).not_gt hj

/-- Under `[ℱ.IsRightContinuous]` on `ℝ≥0`, every strongly `ℱ`-adapted càdlàg process into a
pseudometric space is strongly measurable with respect to `ℱ.stoppingRaySigma`. -/
theorem StronglyAdapted.stronglyMeasurable_stoppingRaySigma_of_isCadlag [PseudoMetricSpace E]
    {ℱ : Filtration ℝ≥0 m} [ℱ.IsRightContinuous] {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    StronglyMeasurable[ℱ.stoppingRaySigma] (Function.uncurry X) := by
  classical
  borelize E
  have hprog := hX.isStronglyProgressive_of_isRightContinuous fun ω ↦ (hc ω).isRightContinuous
  let ε : ℕ → ℝ := fun k ↦ 1 / (k + 1 : ℝ)
  have hex (k : ℕ) (p : ℝ≥0 × Ω) :
      ∃ j : ℕ, (p.1 : WithTop ℝ≥0) < cadlagExitSeq X (ε k) (j + 1) p.2 := by
    obtain ⟨j, hj⟩ := cadlagExitSeq_diverges hc (Nat.one_div_pos_of_nat (α := ℝ)) p.2 p.1
    cases j with
    | zero => exact False.elim (hj.not_ge (WithTop.coe_le_coe.mpr (bot_le : (0 : ℝ≥0) ≤ p.1)))
    | succ j => exact ⟨j, hj⟩
  let idx (k : ℕ) (p : ℝ≥0 × Ω) : ℕ := Nat.find (hex k p)
  have hidx_mem (k : ℕ) (p : ℝ≥0 × Ω) :
      p ∈ stochasticIntervalIco (cadlagExitSeq X (ε k) (idx k p))
        (cadlagExitSeq X (ε k) (idx k p + 1)) := by
    refine ⟨?_, Nat.find_spec (hex k p)⟩; cases h0 : idx k p with
    | zero => exact WithTop.coe_le_coe.mpr (bot_le : (0 : ℝ≥0) ≤ p.1)
    | succ j =>
      exact le_of_not_gt (Nat.find_min (hex k p) (show j < idx k p from h0 ▸ Nat.lt_succ_self j))
  have hmono_seq (k : ℕ) (ω : Ω) : Monotone (fun j ↦ cadlagExitSeq X (ε k) j ω) :=
    monotone_nat_of_le_succ fun j ↦ le_cadlagExitStep X (ε k) (cadlagExitSeq X (ε k) j) ω
  have hidx_eq (k j : ℕ) (p : ℝ≥0 × Ω)
      (hp : p ∈ stochasticIntervalIco (cadlagExitSeq X (ε k) j)
        (cadlagExitSeq X (ε k) (j + 1))) : idx k p = j :=
    le_antisymm (Nat.find_min' (hex k p) hp.2) (by
      by_contra! hlt
      exact (Nat.find_spec (hex k p)).not_ge ((hmono_seq k p.2 (Nat.succ_le_of_lt hlt)).trans hp.1))
  let approx (k : ℕ) (p : ℝ≥0 × Ω) : E := stoppedValue X (cadlagExitSeq X (ε k) (idx k p)) p.2
  have hm_approx (k : ℕ) : StronglyMeasurable[ℱ.stoppingRaySigma] (approx k) := by
    have hst (j : ℕ) := isStoppingTime_cadlagExitSeq hX (fun ω ↦ (hc ω).isRightContinuous) (ε k) j
    refine stronglyMeasurable_iff_measurable_separable.mpr ⟨fun A hA ↦ ?_,
      (IsSeparable.iUnion fun j ↦
        (stronglyMeasurable_stoppedValue_nnreal hprog (hst j)).isSeparable_range).mono
        fun _ ⟨p, hp⟩ ↦ hp ▸ mem_iUnion.mpr ⟨idx k p, mem_range_self p.2⟩⟩
    exact (show approx k ⁻¹' A = ⋃ j : ℕ, stochasticIntervalIco (cadlagExitSeq X (ε k) j)
        (cadlagExitSeq X (ε k) (j + 1)) ∩
        (univ ×ˢ (stoppedValue X (cadlagExitSeq X (ε k) j) ⁻¹' A)) by
      ext p; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_prod, mem_univ, true_and]
      exact ⟨fun hp ↦ ⟨idx k p, hidx_mem k p, hp⟩,
        fun ⟨j, hpj, hpA⟩ ↦ by simpa only [approx, hidx_eq k j p hpj] using hpA⟩) ▸
      .iUnion fun j ↦
        (hst j).measurableSet_stoppingRaySigma_stochasticIntervalIco_inter (hst (j + 1))
          ((stronglyMeasurable_stoppedValue_nnreal hprog (hst j)).measurable hA)
  refine stronglyMeasurable_of_tendsto atTop hm_approx (tendsto_pi_nhds.mpr fun p ↦ ?_)
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun k hk ↦ (dist_le_of_lt_cadlagExitStep (fun ω ↦ (hc ω).isRightContinuous)
    (hidx_mem k p).1 (hidx_mem k p).2).trans_lt ?_⟩
  dsimp [ε]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k + 1)]
  linarith [(div_lt_iff₀ hδ).mp hN,
    mul_lt_mul_of_pos_right ((Nat.cast_le.mpr hk).trans_lt (lt_add_one (k : ℝ))) hδ]

/-- **Stopping-time-ray generation of the optional σ-algebra on `ℝ≥0`**: when `ℱ` is right-
continuous, `ℱ.optional` coincides with `ℱ.stoppingRaySigma`. -/
theorem Filtration.optional_eq_stoppingRaySigma_nnreal (ℱ : Filtration ℝ≥0 m)
    [ℱ.IsRightContinuous] : ℱ.optional = ℱ.stoppingRaySigma :=
  le_antisymm
    (ℱ.optional_le_iff.mpr fun _ hX hc ↦
      ((stronglyAdapted_iff_adapted.mpr hX).stronglyMeasurable_stoppingRaySigma_of_isCadlag
        hc).measurable)
    ℱ.stoppingRaySigma_le_optional

/-- Under `[ℱ.IsRightContinuous]` on `ℝ≥0`, `ℱ.optional` is equivalently generated by all
left-closed right-open stochastic intervals `⟦σ, τ⟦` of `ℱ`-stopping times. -/
theorem Filtration.optional_eq_generateFrom_stochasticIntervalIco_nnreal (ℱ : Filtration ℝ≥0 m)
    [ℱ.IsRightContinuous] :
    ℱ.optional = MeasurableSpace.generateFrom
      {s | ∃ σ τ, IsStoppingTime ℱ σ ∧ IsStoppingTime ℱ τ ∧ s = stochasticIntervalIco σ τ} := by
  rw [ℱ.optional_eq_stoppingRaySigma_nnreal]
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨τ, hτ, rfl⟩
    have heq : stochasticIntervalIci τ = ⋃ n : ℕ,
        stochasticIntervalIco τ (fun _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) := by
      ext ⟨t, ω⟩; simp only [mem_stochasticIntervalIci, mem_iUnion, mem_stochasticIntervalIco]
      refine ⟨fun h ↦ ?_, fun ⟨_, h, _⟩ ↦ h⟩
      obtain ⟨n, hn⟩ := exists_nat_gt t
      exact ⟨n, h, WithTop.coe_lt_coe.mpr hn⟩
    rw [heq]
    exact .iUnion fun n ↦ MeasurableSpace.measurableSet_generateFrom
      ⟨τ, fun _ ↦ (n : ℝ≥0), hτ, isStoppingTime_const ℱ n, rfl⟩
  · rintro _ ⟨σ, τ, hσ, hτ, rfl⟩
    exact hσ.measurableSet_stoppingRaySigma_stochasticIntervalIco hτ

end CadlagStoppingRayGeneration

/-! ### Left-limit predictability, jump optionality, and thinness of jump times -/

section LeftLimitsAndJumps

section LinearOrder

variable [LinearOrder ι] [TopologicalSpace E]

/-- The pathwise **left-limit process** `X₋(t, ω) = Function.leftLim (X · ω) t`. -/
noncomputable def leftLimProcess (X : ι → Ω → E) : ι → Ω → E :=
  fun t ω ↦ Function.leftLim (fun s ↦ X s ω) t

/-- The pathwise **jump process** `ΔX(t, ω) = X(t, ω) - X₋(t, ω)` of `X : ι → Ω → E`. -/
noncomputable def jumpProcess [Sub E] (X : ι → Ω → E) : ι → Ω → E :=
  fun t ω ↦ X t ω - leftLimProcess X t ω

/-- Definitional expansion of `leftLimProcess`. -/
theorem leftLimProcess_def (X : ι → Ω → E) :
    leftLimProcess X = fun t ω ↦ Function.leftLim (fun s ↦ X s ω) t := rfl

/-- Definitional expansion of `jumpProcess`. -/
theorem jumpProcess_def [Sub E] (X : ι → Ω → E) :
    jumpProcess X = fun t ω ↦ X t ω - leftLimProcess X t ω := rfl

/-- Pointwise evaluation of `leftLimProcess`. -/
@[simp, grind =]
theorem leftLimProcess_apply (X : ι → Ω → E) (t : ι) (ω : Ω) :
    leftLimProcess X t ω = Function.leftLim (fun s ↦ X s ω) t := rfl

/-- Pointwise evaluation of `jumpProcess`. -/
@[simp, grind =]
theorem jumpProcess_apply [Sub E] (X : ι → Ω → E) (t : ι) (ω : Ω) :
    jumpProcess X t ω = X t ω - leftLimProcess X t ω := rfl

/-- At the bottom index `⊥`, `leftLimProcess X ⊥ ω = X ⊥ ω`. -/
theorem leftLimProcess_bot [OrderBot ι] (X : ι → Ω → E) (ω : Ω) :
    leftLimProcess X ⊥ ω = X ⊥ ω := leftLim_eq_of_isBot isBot_bot

/-- At the bottom index `⊥`, the jump vanishes: `jumpProcess X ⊥ ω = 0`. -/
theorem jumpProcess_bot [OrderBot ι] [AddGroup E] (X : ι → Ω → E) (ω : Ω) :
    jumpProcess X ⊥ ω = 0 := by
  rw [jumpProcess_apply, leftLimProcess_bot, sub_self]

/-- Additive decomposition `X(t, ω) = X₋(t, ω) + ΔX(t, ω)`. -/
theorem leftLimProcess_add_jumpProcess [AddCommGroup E] (X : ι → Ω → E) (t : ι) (ω : Ω) :
    leftLimProcess X t ω + jumpProcess X t ω = X t ω := by
  rw [jumpProcess_apply, add_sub_cancel]

/-- At any continuity point of the sample path `X · ω` in a `T2Space`, the jump vanishes. -/
theorem jumpProcess_eq_zero_of_continuousAt [TopologicalSpace ι] [OrderTopology ι] [T2Space E]
    [AddGroup E] {X : ι → Ω → E} {t : ι} {ω : Ω} (hcont : ContinuousAt (fun s ↦ X s ω) t) :
    jumpProcess X t ω = 0 := by
  rw [jumpProcess_apply, leftLimProcess_apply, hcont.continuousWithinAt.leftLim_eq, sub_self]

/-- For any càdlàg function into a regular (`T3Space`) topological space, its strict left-limit
function `Function.leftLim f` is everywhere left-continuous. -/
theorem IsCadlag.isLeftContinuous_leftLim [TopologicalSpace ι] [OrderTopology ι] [T3Space E]
    {f : ι → E} (hf : IsCadlag f) : IsLeftContinuous (Function.leftLim f) := fun t ↦
  (continuousWithinAt_leftLim_Iic (hf.tendsto_nhdsLT_leftLim t)).mono Iio_subset_Iic_self

end LinearOrder

/-- On `ℝ≥0`, the left-limit process `leftLimProcess X` of a strongly adapted càdlàg process into
a pseudometrizable space is strongly adapted on the **raw** filtration `ℱ`. -/
theorem StronglyAdapted.leftLimProcess_of_isCadlag [TopologicalSpace E] [PseudoMetrizableSpace E]
    {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    StronglyAdapted ℱ (leftLimProcess X) := by
  intro t; by_cases ht : t = 0
  · subst ht; exact (funext (leftLimProcess_bot X) : leftLimProcess X (0 : ℝ≥0) = X 0) ▸ hX 0
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht
    have htend : Tendsto (fun n : ℕ ↦ t - 1 / (n + 1 : ℝ≥0)) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa only [tsub_zero] using (tendsto_const_nhds (x := t)).sub
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)),
          .of_forall fun _ ↦ tsub_lt_self ht_pos (by positivity)⟩
    exact stronglyMeasurable_of_tendsto atTop
      (fun n : ℕ ↦
        (hX (t - 1 / (n + 1 : ℝ≥0))).mono (ℱ.mono (tsub_lt_self ht_pos (by positivity)).le))
      (tendsto_pi_nhds.mpr fun ω ↦ ((hc ω).tendsto_nhdsLT_leftLim t).comp htend)

/-- On `ℝ≥0`, the left-limit process `leftLimProcess X` of a strongly adapted càdlàg process into
a metrizable space is strongly predictable on the **raw** filtration `ℱ`. -/
theorem StronglyAdapted.isStronglyPredictable_leftLimProcess_of_isCadlag [TopologicalSpace E]
    [MetrizableSpace E] {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    IsStronglyPredictable ℱ (leftLimProcess X) :=
  (hX.leftLimProcess_of_isCadlag hc).isStronglyPredictable_of_isLeftContinuous
    fun ω ↦ (hc ω).isLeftContinuous_leftLim

/-- On `ℝ≥0`, the jump process `jumpProcess X` of a strongly adapted càdlàg process into any
metrizable topological additive group (or space with continuous subtraction) is strongly optional
on the **raw** filtration `ℱ`, without right-continuity or completeness of `ℱ`. -/
theorem StronglyAdapted.isStronglyOptional_jumpProcess_of_isCadlag [TopologicalSpace E]
    [MetrizableSpace E] [Sub E] [ContinuousSub E] {ℱ : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → E}
    (hX : StronglyAdapted ℱ X) (hc : ∀ ω, IsCadlag (fun t ↦ X t ω)) :
    IsStronglyOptional ℱ (jumpProcess X) :=
  (hX.isStronglyOptional_of_isCadlag hc).sub
    (hX.isStronglyPredictable_leftLimProcess_of_isCadlag hc).isStronglyOptional

/-- **Finiteness of large jumps on compact horizons**: for any càdlàg path `f : ℝ≥0 → E` into a
pseudometric space, any horizon `T : ℝ≥0`, and any threshold `ε > 0`, the set
`{t ∈ Icc 0 T | ε ≤ dist (f t) (Function.leftLim f t)}` is finite. -/
theorem finite_jump_ge_of_isCadlag [PseudoMetricSpace E] {f : ℝ≥0 → E} (hf : IsCadlag f)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc 0 T | ε ≤ dist (f t) (Function.leftLim f t)}.Finite := by
  by_contra hinf
  have : Infinite {t ∈ Icc 0 T | ε ≤ dist (f t) (Function.leftLim f t)} :=
    Set.infinite_coe_iff.mpr hinf
  have hosc (t : ℝ≥0) (ht : 0 < t) (hge : ε ≤ dist (f t) (Function.leftLim f t))
      {a : ℝ≥0} (hat : a < t) :
      ∃ s, a < s ∧ s < t ∧ ε / 2 < dist (f t) (f s) := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hev : ∀ᶠ s in 𝓝[<] t, s ∈ Ioo a t ∧ dist (f s) (Function.leftLim f t) < ε / 2 :=
      Filter.inter_mem (Ioo_mem_nhdsLT hat)
        (hf.tendsto_nhdsLT_leftLim t (Metric.ball_mem_nhds _ (half_pos hε)))
    obtain ⟨s, ⟨has, hst⟩, hds⟩ := hev.exists
    exact ⟨s, has, hst, by linarith [dist_triangle (f t) (f s) (Function.leftLim f t)]⟩
  obtain ⟨g, hmono | hanti⟩ :=
    Infinite.exists_strictMono_or_strictAnti {t ∈ Icc 0 T | ε ≤ dist (f t) (Function.leftLim f t)}
  · let u : ℕ → ℝ≥0 := fun n ↦ (g n).1
    have hu_mono : StrictMono u := fun _ _ hij ↦ hmono hij
    have hu_bdd : BddAbove (range u) := ⟨T, by rintro _ ⟨n, rfl⟩; exact (g n).2.1.2⟩
    let u_star : ℝ≥0 := ⨆ n, u n
    have hu_lt (n : ℕ) : u n < u_star :=
      (hu_mono (Nat.lt_succ_self n)).trans_le (le_ciSup hu_bdd (n + 1))
    have hutend : Tendsto u atTop (𝓝[<] u_star) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_atTop_ciSup hu_mono.monotone hu_bdd, .of_forall hu_lt⟩
    choose v hv1 hv2 hvdist using fun n : ℕ ↦
      hosc (u (n + 1)) ((bot_le : (0 : ℝ≥0) ≤ u n).trans_lt (hu_mono (Nat.lt_succ_self n)))
        (g (n + 1)).2.2 (hu_mono (Nat.lt_succ_self n))
    have hvtend : Tendsto v atTop (𝓝[<] u_star) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
        (tendsto_atTop_ciSup hu_mono.monotone hu_bdd)
        ((tendsto_atTop_ciSup hu_mono.monotone hu_bdd).comp (tendsto_add_atTop_nat 1))
        (fun n ↦ (hv1 n).le) (fun n ↦ (hv2 n).le),
        .of_forall fun n ↦ (hv2 n).trans (hu_lt (n + 1))⟩
    obtain ⟨n, hn⟩ := ((((hf.tendsto_nhdsLT_leftLim u_star).comp
      (hutend.comp (tendsto_add_atTop_nat 1))).dist
      ((hf.tendsto_nhdsLT_leftLim u_star).comp hvtend)).eventually
        (by simpa [dist_self] using gt_mem_nhds (half_pos hε))).exists
    exact (hvdist n).not_gt hn
  · let u : ℕ → ℝ≥0 := fun n ↦ (g n).1
    have hu_anti : StrictAnti u := fun _ _ hij ↦ hanti hij
    have hu_bdd : BddBelow (range u) := ⟨0, fun _ _ ↦ bot_le⟩
    let u_star : ℝ≥0 := ⨅ n, u n
    have hstar_lt (n : ℕ) : u_star < u n :=
      (ciInf_le hu_bdd (n + 1)).trans_lt (hu_anti (Nat.lt_succ_self n))
    have hutend : Tendsto u atTop (𝓝[>] u_star) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_atTop_ciInf hu_anti.antitone hu_bdd,
        .of_forall hstar_lt⟩
    choose v hv1 hv2 hvdist using fun n : ℕ ↦
      hosc (u n) ((bot_le : (0 : ℝ≥0) ≤ u_star).trans_lt (hstar_lt n))
        (g n).2.2 (hu_anti (Nat.lt_succ_self n))
    have hvtend : Tendsto v atTop (𝓝[>] u_star) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le
        ((tendsto_atTop_ciInf hu_anti.antitone hu_bdd).comp (tendsto_add_atTop_nat 1))
        (tendsto_atTop_ciInf hu_anti.antitone hu_bdd)
        (fun n ↦ (hv1 n).le) (fun n ↦ (hv2 n).le),
        .of_forall fun n ↦ (hstar_lt (n + 1)).trans (hv1 n)⟩
    obtain ⟨n, hn⟩ := ((((hf.isRightContinuous u_star).tendsto.comp hutend).dist
      ((hf.isRightContinuous u_star).tendsto.comp hvtend)).eventually
        (by simpa [dist_self] using gt_mem_nhds (half_pos hε))).exists
    exact (hvdist n).not_gt hn

/-- **Finiteness of large `jumpProcess` times on `[0, T]`** with respect to any translation-
invariant metric (`[AddCommGroup E] [IsIsometricVAdd E E]`). -/
theorem finite_jumpProcess_dist_ge_of_isCadlag [PseudoMetricSpace E] [AddCommGroup E]
    [IsIsometricVAdd E E] {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag (fun t ↦ X t ω))
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc 0 T | ε ≤ dist (jumpProcess X t ω) 0}.Finite := by
  have heq : {t ∈ Icc 0 T | ε ≤ dist (jumpProcess X t ω) 0} =
      {t ∈ Icc 0 T | ε ≤ dist (X t ω) (Function.leftLim (fun s ↦ X s ω) t)} := by
    ext t
    have htr := dist_add_right (X t ω - Function.leftLim (fun s ↦ X s ω) t) 0
      (Function.leftLim (fun s ↦ X s ω) t)
    rw [sub_add_cancel, zero_add] at htr
    simp [jumpProcess_apply, htr]
  rw [heq]
  exact finite_jump_ge_of_isCadlag hc T hε

/-- **Countability of discontinuity times of a càdlàg path**: for any càdlàg map `f : ℝ≥0 → E`
into a metrizable space, `{t : ℝ≥0 | f t ≠ Function.leftLim f t}` is countable. -/
theorem countable_jump_ne_of_isCadlag [TopologicalSpace E] [MetrizableSpace E]
    {f : ℝ≥0 → E} (hf : IsCadlag f) :
    {t : ℝ≥0 | f t ≠ Function.leftLim f t}.Countable := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have hcov : {t : ℝ≥0 | f t ≠ Function.leftLim f t} ⊆
      ⋃ p : ℕ × ℕ,
        {t ∈ Icc (0 : ℝ≥0) p.1 | 1 / (p.2 + 1 : ℝ) ≤ dist (f t) (Function.leftLim f t)} := by
    intro t ht
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.mpr ht)
    exact mem_iUnion.mpr ⟨(N, m), ⟨bot_le, hN⟩, hm.le⟩
  exact (countable_iUnion fun p : ℕ × ℕ ↦
    (finite_jump_ge_of_isCadlag hf p.1 (Nat.one_div_pos_of_nat (α := ℝ))).countable).mono hcov

/-- **Countability of jump times `{t : ℝ≥0 | jumpProcess X t ω ≠ 0}`** for any càdlàg path into a
metrizable additive group. -/
theorem countable_jumpProcess_ne_zero [TopologicalSpace E] [MetrizableSpace E] [AddGroup E]
    {X : ℝ≥0 → Ω → E} {ω : Ω} (hc : IsCadlag (fun t ↦ X t ω)) :
    {t : ℝ≥0 | jumpProcess X t ω ≠ 0}.Countable := by
  simpa only [jumpProcess_apply, leftLimProcess_apply, sub_ne_zero] using
    countable_jump_ne_of_isCadlag hc

/-- **Non-tautology witness for `leftLimProcess` and `jumpProcess`**: on `ℝ≥0` with nontrivial
sample space `ℝ`, the step process `X t _ = (Set.Ici (1 : ℝ≥0)).indicator 1 t` is càdlàg with
`leftLimProcess X 1 ω = 0`, `jumpProcess X 1 ω = 1`, and jump set `{1}`, whereas the continuous
process `Y t ω = (t : ℝ) + ω` is càdlàg with identically zero jump process. -/
theorem exists_isCadlag_jumpProcess_ne_zero_and_eq_zero :
    (∃ X : ℝ≥0 → ℝ → ℝ, (∀ ω, IsCadlag (fun t ↦ X t ω)) ∧
      (∀ ω, leftLimProcess X 1 ω = 0 ∧ jumpProcess X 1 ω = 1) ∧
      (∀ ω, {t : ℝ≥0 | jumpProcess X t ω ≠ 0} = {1})) ∧
    (∃ Y : ℝ≥0 → ℝ → ℝ, (∀ ω, IsCadlag (fun t ↦ Y t ω)) ∧
      (∀ t ω, jumpProcess Y t ω = 0) ∧ Y 0 ≠ Y 1) := by
  let f : ℝ≥0 → ℝ := (Ici (1 : ℝ≥0)).indicator (1 : ℝ≥0 → ℝ)
  have hf_cadlag : IsCadlag f := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · by_cases ht : (1 : ℝ≥0) ≤ t
      · have hev : f =ᶠ[𝓝[>] t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
          exact indicator_of_mem (ht.trans hs.le) _
        have hft : f t = 1 := indicator_of_mem ht (1 : ℝ≥0 → ℝ)
        rw [ContinuousWithinAt, hft]
        exact tendsto_const_nhds.congr' hev.symm
      · push Not at ht
        have hev : f =ᶠ[𝓝[>] t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s (hs : s < 1)
          exact indicator_of_notMem (not_le_of_gt hs) _
        have hft : f t = 0 := indicator_of_notMem (not_le_of_gt ht) (1 : ℝ≥0 → ℝ)
        rw [ContinuousWithinAt, hft]
        exact tendsto_const_nhds.congr' hev.symm
    · by_cases ht : (1 : ℝ≥0) < t
      · refine ⟨1, ?_⟩
        have hev : f =ᶠ[𝓝[<] t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s (hs : 1 < s)
          exact indicator_of_mem hs.le _
        exact tendsto_const_nhds.congr' hev.symm
      · push Not at ht
        refine ⟨0, ?_⟩
        have hev : f =ᶠ[𝓝[<] t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < t)
          exact indicator_of_notMem (not_le_of_gt (hs.trans_le ht)) _
        exact tendsto_const_nhds.congr' hev.symm
  have hlim1 : Function.leftLim f 1 = 0 := by
    have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
    have hev : f =ᶠ[𝓝[<] (1 : ℝ≥0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
      exact indicator_of_notMem (not_le_of_gt hs) _
    exact leftLim_eq_of_tendsto (tendsto_const_nhds.congr' hev.symm)
  have hf_cont_ne : ∀ t : ℝ≥0, t ≠ 1 → ContinuousAt f t := fun t ht ↦ by
    rcases lt_or_gt_of_ne ht with hlt | hgt
    · have hev : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 1)
        exact indicator_of_notMem (not_le_of_gt hs) _
      exact continuousAt_const.congr hev.symm
    · have hev : f =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 < s)
        exact indicator_of_mem hs.le _
      exact continuousAt_const.congr hev.symm
  refine ⟨⟨fun t _ ↦ f t, fun _ ↦ hf_cadlag, fun ω ↦ ?_, fun ω ↦ ?_⟩,
    ⟨fun t ω ↦ (t : ℝ) + ω, fun ω ↦ (NNReal.continuous_coe.add continuous_const).isCadlag,
      fun t ω ↦ jumpProcess_eq_zero_of_continuousAt
        (NNReal.continuous_coe.add continuous_const).continuousAt, fun h01 ↦ ?_⟩⟩
  · have h1 : f 1 = 1 := indicator_of_mem le_rfl (1 : ℝ≥0 → ℝ)
    simp [hlim1, h1]
  · ext t
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hne ↦ by_contra fun ht ↦
        hne (jumpProcess_eq_zero_of_continuousAt (hf_cont_ne t ht)),
      fun ht ↦ ?_⟩
    subst ht
    have h1 : f 1 = 1 := indicator_of_mem le_rfl (1 : ℝ≥0 → ℝ)
    simp [hlim1, h1]
  · have h := congr_fun h01 0
    norm_num at h

end LeftLimitsAndJumps

end OptionalCadlag

end MeasureTheory
