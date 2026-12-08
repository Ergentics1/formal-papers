/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.DirectIntegralFactor

/-!
# Dominating Cantor Measure, Borel Selection, and Central Projection Densities

This module constructs a finite dominating Borel measure on `CantorSpace`, proves Choquet
null-measurability for analytic sets in finite outer-regular Borel measure spaces, establishes
measurable selection for Borel sets in `CantorSpace × (ℕ → ℕ → ℂ)`, constructs a countable
SOT-dense sequence of central projections for any von Neumann algebra on a separable Hilbert
space, and realizes SOT limits of central projections as indicator multipliers on fiber densities.
-/

@[expose] public section

open scoped CompactlySupported ENNReal InnerProductSpace Topology
open Filter MeasureTheory TopologicalSpace

namespace VonNeumannAlgebra

section FactorDisintegration

/-- Weighted dense sequence in a separable Hilbert space `H` for constructing a finite
dominating Borel measure on `CantorSpace`. -/
noncomputable def domWeightVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H] (n : ℕ) : H :=
  ((2 : ℝ)⁻¹ ^ (n + 1) / (1 + ‖TopologicalSpace.denseSeq H n‖)) •
    TopologicalSpace.denseSeq H n

theorem domWeightVec_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H] (n : ℕ) :
    domWeightVec (H := H) n =
      ((2 : ℝ)⁻¹ ^ (n + 1) / (1 + ‖TopologicalSpace.denseSeq H n‖)) •
        TopologicalSpace.denseSeq H n := rfl

private lemma norm_domWeightVec_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [SeparableSpace H] (n : ℕ) :
    ‖domWeightVec (H := H) n‖ ≤ (2 : ℝ)⁻¹ ^ (n + 1) := by
  dsimp only [domWeightVec]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 : ‖TopologicalSpace.denseSeq H n‖ / (1 + ‖TopologicalSpace.denseSeq H n‖) ≤ 1 :=
    (div_le_one (by positivity : 0 < 1 + ‖TopologicalSpace.denseSeq H n‖)).mpr (by linarith)
  calc ((2 : ℝ)⁻¹ ^ (n + 1) / (1 + ‖TopologicalSpace.denseSeq H n‖)) *
        ‖TopologicalSpace.denseSeq H n‖
      = (2 : ℝ)⁻¹ ^ (n + 1) *
          (‖TopologicalSpace.denseSeq H n‖ /
            (1 + ‖TopologicalSpace.denseSeq H n‖)) := by ring
    _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (2 : ℝ)⁻¹ ^ (n + 1) := mul_one _

/-- Universal finite Borel measure on `CantorSpace` dominating `cantorMeasure z hz hcomm w` for
every vector `w : H`. -/
noncomputable def domMeasure {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i) :
    Measure CantorSpace :=
  Measure.sum (fun n : ℕ ↦ cantorMeasure z hz hcomm (domWeightVec (H := H) n))

theorem domMeasure_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i) :
    domMeasure z hz hcomm =
      Measure.sum (fun n : ℕ ↦ cantorMeasure z hz hcomm (domWeightVec (H := H) n)) := rfl

lemma isFiniteMeasure_domMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i) :
    IsFiniteMeasure (domMeasure z hz hcomm) := by
  refine ⟨?_⟩
  rw [domMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : ∀ n : ℕ, cantorMeasure z hz hcomm (domWeightVec (H := H) n) Set.univ ≤
      ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 1)) := fun n ↦ by
    rw [cantorMeasure_univ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle := pow_le_pow_left₀ (norm_nonneg _) (norm_domWeightVec_le (H := H) n) 2
    refine hle.trans_eq ?_
    rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
    norm_num
  have hsum_fin : (∑' n : ℕ, ENNReal.ofReal ((4 : ℝ)⁻¹ ^ (n + 1))) < ⊤ := by
    have hgeom : Summable (fun n : ℕ ↦ (4 : ℝ)⁻¹ ^ (n + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h ↦ Nat.succ.inj h)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  exact (tsum_le_tsum hterm).trans_lt hsum_fin

lemma cantorMeasure_ac_domMeasure {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [SeparableSpace H] (z : ℕ → H →L[ℂ] H)
    (hz : ∀ n, IsStarProjection (z n)) (hcomm : ∀ i j, z i * z j = z j * z i) (w : H) :
    cantorMeasure z hz hcomm w ≪ domMeasure z hz hcomm := by
  intro S hS
  have hdw : ∀ n : ℕ, cantorMeasure z hz hcomm (domWeightVec (H := H) n) S = 0 := fun n ↦ by
    by_contra hne
    have hpos : 0 < cantorMeasure z hz hcomm (domWeightVec (H := H) n) S :=
      pos_iff_ne_zero.mpr hne
    have hle : cantorMeasure z hz hcomm (domWeightVec (H := H) n) S ≤
        domMeasure z hz hcomm S := by
      dsimp only [domMeasure]
      exact (Measure.le_sum (fun m ↦ cantorMeasure z hz hcomm (domWeightVec (H := H) m)) n) S
    rw [hS] at hle
    exact hpos.not_ge hle
  have hds : ∀ n : ℕ, cantorMeasure z hz hcomm (TopologicalSpace.denseSeq H n) S = 0 := fun n ↦ by
    let c : ℂ := ((1 + ‖TopologicalSpace.denseSeq H n‖) * (2 : ℝ) ^ (n + 1) : ℝ)
    have heq : TopologicalSpace.denseSeq H n = c • domWeightVec (H := H) n := by
      have h_coe_smul : ∀ (r : ℝ) (v : H), (r : ℂ) • v = r • v := fun r v ↦ by
        have : (r : ℂ) = r • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
        rw [this, smul_assoc, one_smul]
      dsimp only [domWeightVec, c]
      rw [h_coe_smul, smul_smul]
      have hne1 : (1 + ‖TopologicalSpace.denseSeq H n‖ : ℝ) ≠ 0 := by positivity
      have hreal : (1 + ‖TopologicalSpace.denseSeq H n‖) * (2 : ℝ) ^ (n + 1) *
          ((2 : ℝ)⁻¹ ^ (n + 1) / (1 + ‖TopologicalSpace.denseSeq H n‖)) = 1 := by
        rw [inv_pow]
        field_simp [hne1]
      rw [hreal, one_smul]
    rw [heq]
    exact (cantorMeasure_ac_smul z hz hcomm c Measure.AbsolutelyContinuous.rfl) (hdw n)
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  have hε2 : 0 < Real.sqrt ((ε : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp
    (TopologicalSpace.denseRange_denseSeq H) w (Real.sqrt ((ε : ℝ) / 2)) hε2
  have hw_split : w = TopologicalSpace.denseSeq H n + (w - TopologicalSpace.denseSeq H n) := by
    abel
  have hle := cantorMeasure_add_le z hz hcomm
    (TopologicalSpace.denseSeq H n) (w - TopologicalSpace.denseSeq H n) S
  rw [← hw_split, hds n, mul_zero, zero_add] at hle
  have hdiff_le : cantorMeasure z hz hcomm (w - TopologicalSpace.denseSeq H n) S ≤
      ENNReal.ofReal (‖w - TopologicalSpace.denseSeq H n‖ ^ 2) := by
    refine (measure_mono (Set.subset_univ S)).trans ?_
    rw [cantorMeasure_univ]
  refine hle.trans ((by gcongr : 2 * cantorMeasure z hz hcomm
    (w - TopologicalSpace.denseSeq H n) S ≤
    2 * ENNReal.ofReal (‖w - TopologicalSpace.denseSeq H n‖ ^ 2)).trans ?_)
  have hsq : ‖w - TopologicalSpace.denseSeq H n‖ ^ 2 ≤ (ε : ℝ) / 2 := by
    rw [dist_eq_norm] at hn
    exact (le_of_lt (lt_of_lt_of_eq (pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero)
      (Real.sq_sqrt (by positivity))))
  have h2sq : 2 * ENNReal.ofReal (‖w - TopologicalSpace.denseSeq H n‖ ^ 2) ≤
      2 * ENNReal.ofReal ((ε : ℝ) / 2) := by
    gcongr
  refine h2sq.trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
    show (2 : ℝ) * ((ε : ℝ) / 2) = (ε : ℝ) by ring, ENNReal.ofReal_coe_nnreal]

private lemma analyticSet_eq_empty_or_exists_nat_nat {α : Type*} [TopologicalSpace α]
    {s : Set α} (hs : AnalyticSet s) :
    s = ∅ ∨ ∃ f : (ℕ → ℕ) → α, Continuous f ∧ Set.range f = s := by
  rcases analyticSet_iff_exists_polishSpace_range.mp hs with ⟨β, _, _, f, hf_cont, hf_range⟩
  rcases isEmpty_or_nonempty β with hβ | hβ
  · left; rw [← hf_range, Set.range_eq_empty]
  · obtain ⟨g, hg_cont, hg_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
    right
    exact ⟨f ∘ g, hf_cont.comp hg_cont, by rw [hg_surj.range_comp, hf_range]⟩

private lemma analyticSet_exists_compact_nat_rect {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [μ.OuterRegular]
    {f : (ℕ → ℕ) → α} (hf_cont : Continuous f) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b : ℕ → ℕ, μ (Set.range f) ≤ μ (f '' {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b i}) + ε := by
  have hstep : ∀ (n : ℕ) (b : Fin n → ℕ) (δ : ℝ≥0∞), 0 < δ →
      μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) ≤
        ⨆ k : ℕ, μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k}) →
      ∃ k : ℕ, μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) ≤
        μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k}) + δ := by
    intro n b δ hδ hsup
    by_contra hnot
    push Not at hnot
    have hle : ∀ k : ℕ, μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k}) + δ ≤
        μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) := fun k ↦ (hnot k).le
    have hfin : μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) ≠ ⊤ := (measure_lt_top μ _).ne
    have h1 : (⨆ k : ℕ, μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k})) + δ ≤
        μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) := by
      rw [ENNReal.iSup_add]
      exact iSup_le hle
    have h4 : μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) + δ ≤
        (⨆ k : ℕ, μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k})) + δ :=
      add_le_add hsup le_rfl
    exact (ENNReal.lt_add_right hfin hδ.ne').not_ge (h4.trans h1)
  have htree : ∀ (n : ℕ) (b : Fin n → ℕ), μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) =
        ⨆ k : ℕ, μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k}) :=
    fun n b ↦ by
    have hunion : f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i} =
        ⋃ k : ℕ, f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k} := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨α, hα, rfl⟩
        exact ⟨α n, α, ⟨hα, le_rfl⟩, rfl⟩
      · rintro ⟨k, α, ⟨hα, _⟩, rfl⟩
        exact ⟨α, hα, rfl⟩
    have hmono : Monotone fun k : ℕ ↦
        f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k} := by
      intro k₁ k₂ hk x hx
      rcases hx with ⟨α, ⟨hα, hk₁⟩, rfl⟩
      exact ⟨α, ⟨hα, hk₁.trans hk⟩, rfl⟩
    rw [hunion, measure_iUnion_eq_iSup_accumulate]
    congr 1; ext k
    rw [Set.accumulate_def]
    congr 1; ext x
    simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj, hx⟩ ↦ hmono hj hx, fun hx ↦ ⟨k, le_rfl, hx⟩⟩
  let nextB : ∀ (n : ℕ) (b : Fin n → ℕ),
      {k : ℕ // μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ b i}) ≤
        μ (f '' {α : ℕ → ℕ | (∀ i : Fin n, α i.1 ≤ b i) ∧ α n ≤ k}) +
          ε / 2 ^ (n + 1)} := fun n b ↦ by
      classical
      have hex := hstep n b (ε / 2 ^ (n + 1)) (ENNReal.div_pos hε.ne' (by simp))
        (htree n b).le
      exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let pref : ∀ n : ℕ, Fin n → ℕ := Nat.rec Fin.elim0 fun n p ↦ Fin.snoc p (nextB n p).1
  have hb_all : ∀ n : ℕ,
      μ (Set.range f) ≤
        μ (f '' {α : ℕ → ℕ | ∀ i : Fin n, α i.1 ≤ pref n i}) +
          ∑ j ∈ Finset.range n, ε / 2 ^ (j + 1) := by
    intro n
    induction n with
    | zero =>
        have huniv : {α : ℕ → ℕ | ∀ i : Fin 0, α i.1 ≤ pref 0 i} = Set.univ := by
          ext α; simp
        rw [huniv, Set.image_univ, Finset.range_zero, Finset.sum_empty, add_zero]
    | succ n ih =>
        have hstep_n := (nextB n (pref n)).2
        have hsnoc : {α : ℕ → ℕ | ∀ i : Fin (n + 1), α i.1 ≤ pref (n + 1) i} =
            {α : ℕ → ℕ |
              (∀ i : Fin n, α i.1 ≤ pref n i) ∧ α n ≤ (nextB n (pref n)).1} := by
          ext α
          simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ', Fin.val_castSucc, Fin.val_last,
            pref, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hsnoc, Finset.sum_range_succ, ← add_assoc]
        exact ih.trans ((add_le_add hstep_n le_rfl).trans_eq (by ring))
  let bseq : ℕ → ℕ := fun n ↦ (pref (n + 1)) (Fin.last n)
  have hpref_eq : ∀ (n : ℕ) (i : Fin n), pref n i = bseq i.1 := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [bseq]
        · dsimp only [pref]
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact ih j
  let K₀ : Set (ℕ → ℕ) := {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ bseq i}
  have hK₀_comp : IsCompact K₀ := by
    have heq : K₀ = Set.pi Set.univ fun i ↦ Set.Iic (bseq i) := by
      ext α; simp only [K₀, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Iic]
    rw [heq]
    exact isCompact_univ_pi fun i ↦ Set.Finite.isCompact (Set.finite_le_nat (bseq i))
  let K : Set α := f '' K₀
  have hK_comp : IsCompact K := hK₀_comp.image hf_cont
  suffices h : μ (Set.range f) ≤ μ K + ε from ⟨bseq, h⟩
  rw [← tsub_le_iff_right, K.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U ↦ le_iInf fun hKU ↦ le_iInf fun hU_open ↦ ?_
  rw [tsub_le_iff_right]
  have hcov : K₀ ⊆ f ⁻¹' U := fun α hα ↦ hKU ⟨α, hα, rfl⟩
  have hN_exists : ∃ N : ℕ, {α : ℕ → ℕ | ∀ i < N, α i ≤ bseq i} ⊆ f ⁻¹' U := by
    have hcyl : ∀ α ∈ K₀, ∃ m : ℕ,
        {γ : ℕ → ℕ | ∀ i < m, γ i = α i} ⊆ f ⁻¹' U := fun α hα ↦ by
      have hopen : IsOpen (f ⁻¹' U) := hU_open.preimage hf_cont
      rw [isOpen_pi_iff] at hopen
      obtain ⟨I, _, hI_mem, hI_sub⟩ := hopen α (hcov hα)
      refine ⟨I.sup (· + 1), fun γ hγ ↦ hI_sub fun i hi ↦ ?_⟩
      have him : i < I.sup (· + 1) :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := (· + 1)) hi)
      rw [hγ i him]
      exact (hI_mem i hi).2
    choose m hm using fun α : K₀ ↦ hcyl α.1 α.2
    let C : K₀ → Set (ℕ → ℕ) :=
      fun α ↦ {γ : ℕ → ℕ | ∀ i < m α, γ i = α.1 i}
    have hC_open : ∀ α : K₀, IsOpen (C α) := fun α ↦ by
      have : C α =
          {γ : ℕ → ℕ | ∀ i ∈ Finset.range (m α), γ i ∈ ({α.1 i} : Set ℕ)} := by
        ext γ; simp [C, Finset.mem_range]
      rw [this]
      exact isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ isOpen_discrete _
    obtain ⟨t, ht⟩ := hK₀_comp.elim_finite_subcover C hC_open fun α hα ↦
      Set.mem_iUnion.mpr ⟨⟨α, hα⟩, fun i _ ↦ rfl⟩
    let N : ℕ := t.sup m
    refine ⟨N, fun γ hγ ↦ ?_⟩
    let γ' : ℕ → ℕ := fun i ↦ if i < N then γ i else 0
    have hγ'K₀ : γ' ∈ K₀ := fun i ↦ by
      dsimp only [γ']
      split_ifs with h
      · exact hγ i h
      · exact Nat.zero_le _
    obtain ⟨α, hαt, hγ'C⟩ := Set.mem_iUnion₂.mp (ht hγ'K₀)
    refine hm α (fun i hi ↦ ?_)
    have hiN : i < N := lt_of_lt_of_le hi (Finset.le_sup hαt)
    simpa [γ', hiN] using hγ'C i hi
  obtain ⟨N, hN⟩ := hN_exists
  have hsub_N : f '' {α : ℕ → ℕ | ∀ i : Fin N, α i.1 ≤ pref N i} ⊆ U := by
    rintro _ ⟨α, hα, rfl⟩
    refine hN fun i hi ↦ ?_
    simpa [hpref_eq N ⟨i, hi⟩] using hα ⟨i, hi⟩
  have hsum_le : ∑ j ∈ Finset.range N, ε / 2 ^ (j + 1) ≤ ε := by
    have hgeom : ∀ M : ℕ,
        ∑ j ∈ Finset.range M, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) ≤ 1 := fun M ↦ by
      induction M with
      | zero => simp
      | succ n _ =>
          rw [Finset.sum_range_succ]
          have htail : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) +
              ((2 : ℝ≥0∞)⁻¹) ^ k = 1 := fun k ↦ by
            induction k with
            | zero => simp
            | succ k ihk =>
                rw [Finset.sum_range_succ, add_assoc]
                have hhalf : ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) + ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) =
                    ((2 : ℝ≥0∞)⁻¹) ^ k := by
                  rw [← two_mul, pow_succ', ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num)
                    (by norm_num), one_mul]
                rw [hhalf, ihk]
          have hle_pow : ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
            rw [pow_succ]
            exact mul_le_of_le_one_right' (by norm_num)
          exact (add_le_add le_rfl hle_pow).trans_eq (htail n)
    calc ∑ j ∈ Finset.range N, ε / 2 ^ (j + 1)
        = ∑ j ∈ Finset.range N, ε * ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [div_eq_mul_inv, ENNReal.inv_pow]
      _ = ε * ∑ j ∈ Finset.range N, ((2 : ℝ≥0∞)⁻¹) ^ (j + 1) := by
          rw [← Finset.mul_sum]
      _ ≤ ε * 1 := by gcongr; exact hgeom N
      _ = ε := mul_one ε
  exact (hb_all N).trans (add_le_add (measure_mono hsub_N) hsum_le)

private lemma analyticSet_exists_compact_measure_ge {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] [μ.OuterRegular]
    {s : Set α} (hs : AnalyticSet s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set α, K ⊆ s ∧ IsCompact K ∧ μ s ≤ μ K + ε := by
  rcases analyticSet_eq_empty_or_exists_nat_nat hs with rfl | ⟨f, hf_cont, rfl⟩
  · exact ⟨∅, Set.Subset.rfl, isCompact_empty, by simp⟩
  obtain ⟨bseq, hb⟩ := analyticSet_exists_compact_nat_rect (μ := μ) hf_cont hε
  let K₀ : Set (ℕ → ℕ) := {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ bseq i}
  have hK₀_comp : IsCompact K₀ := by
    have heq : K₀ = Set.pi Set.univ fun i ↦ Set.Iic (bseq i) := by
      ext α; simp only [K₀, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Iic]
    rw [heq]
    exact isCompact_univ_pi fun i ↦ Set.Finite.isCompact (Set.finite_le_nat (bseq i))
  exact ⟨f '' K₀, Set.image_subset_range f K₀, hK₀_comp.image hf_cont, hb⟩

lemma analyticSet_nullMeasurableSet {α : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [BorelSpace α] {μ : Measure α} [IsFiniteMeasure μ] [μ.OuterRegular]
    {s : Set α} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  have hK : ∀ n : ℕ,
      ∃ K : Set α, K ⊆ s ∧ IsCompact K ∧ μ s ≤ μ K + ((n + 1 : ℝ≥0∞)⁻¹) :=
    fun n ↦ analyticSet_exists_compact_measure_ge hs (ENNReal.inv_pos.mpr (by simp))
  choose K hKs hK_comp hK_le using hK
  let B : Set α := ⋃ n : ℕ, K n
  have hBs : B ⊆ s := Set.iUnion_subset hKs
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun n ↦ (hK_comp n).measurableSet
  have hdiff0 : μ (toMeasurable μ s \ B) = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
    have hKn : μ (K n) ≤ μ B := measure_mono (Set.subset_iUnion K n)
    have hB_fin : μ B ≠ ⊤ := (measure_lt_top μ B).ne
    have hBn_le : μ (toMeasurable μ s) ≤ μ B + ((n + 1 : ℝ≥0∞)⁻¹) := by
      rw [measure_toMeasurable]
      exact (hK_le n).trans (add_le_add hKn le_rfl)
    have hsub_eq : μ (toMeasurable μ s \ B) + μ B = μ (toMeasurable μ s) := by
      rw [← measure_union disjoint_sdiff_self_left hB_meas, Set.sdiff_union_of_subset
        (hBs.trans (subset_toMeasurable μ s))]
    have hle_inv : μ (toMeasurable μ s \ B) ≤ (n + 1 : ℝ≥0∞)⁻¹ := by
      have hsum : μ (toMeasurable μ s \ B) + μ B ≤ (n + 1 : ℝ≥0∞)⁻¹ + μ B := by
        rw [hsub_eq, add_comm ((n + 1 : ℝ≥0∞)⁻¹)]; exact hBn_le
      exact ENNReal.le_of_add_le_add_right hB_fin hsum
    have hn1 : (n + 1 : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)
    exact hle_inv.trans (hn1.trans hn.le)
  have hs_ae : s =ᵐ[μ] B := by
    refine ae_iff.mpr ?_
    refine measure_mono_null (fun x hx ↦ ?_) hdiff0
    simp only [Set.mem_ofPred_eq] at hx
    by_cases hxs : x ∈ s <;> by_cases hxB : x ∈ B
    · exact absurd ⟨fun _ ↦ hxB, fun _ ↦ hxs⟩ hx
    · exact ⟨subset_toMeasurable μ s hxs, hxB⟩
    · exact absurd (hBs hxB) hxs
    · exact absurd ⟨fun h ↦ absurd h hxs, fun h ↦ absurd h hxB⟩ hx
  exact hB_meas.nullMeasurableSet.congr hs_ae.symm

private lemma measurable_selector_compact_rect (b : ℕ → ℕ)
    (π : (ℕ → ℕ) → CantorSpace) (hπ : Continuous π) :
    ∃ s : CantorSpace → (ℕ → ℕ), Measurable s ∧
      ∀ x ∈ π '' {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b i},
        (∀ i : ℕ, s x i ≤ b i) ∧ π (s x) = x := by
  classical
  let K₀ : Set (ℕ → ℕ) := {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b i}
  have hK₀_comp : IsCompact K₀ := by
    have heq : K₀ = Set.pi Set.univ fun i ↦ Set.Iic (b i) := by
      ext α; simp only [K₀, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_Iic]
    rw [heq]
    exact isCompact_univ_pi fun i ↦ Set.Finite.isCompact (Set.finite_le_nat (b i))
  let slice : ∀ n : ℕ, (Fin n → ℕ) → Set (ℕ → ℕ) := fun n p ↦
    {α : ℕ → ℕ | α ∈ K₀ ∧ ∀ i : Fin n, α i.1 = p i}
  let C : ∀ n : ℕ, (Fin n → ℕ) → Set CantorSpace := fun n p ↦ π '' slice n p
  have hC_meas : ∀ (n : ℕ) (p : Fin n → ℕ), MeasurableSet (C n p) := fun n p ↦ by
    have hsl_cl : IsClosed {α : ℕ → ℕ | ∀ i : Fin n, α i.1 = p i} := by
      have heq : {α : ℕ → ℕ | ∀ i : Fin n, α i.1 = p i} =
          ⋂ i : Fin n, (fun α : ℕ → ℕ ↦ α i.1) ⁻¹' {p i} := by
        ext α; simp
      rw [heq]
      exact isClosed_iInter fun i ↦ (isClosed_discrete {p i}).preimage (continuous_apply i.1)
    have hsl_comp : IsCompact (slice n p) := hK₀_comp.inter_right hsl_cl
    exact (hsl_comp.image hπ).isClosed.measurableSet
  let step : CantorSpace → ∀ n : ℕ, (Fin n → ℕ) → Fin (n + 1) → ℕ := fun x n p ↦
    Fin.snoc p
      (if h : ∃ k : ℕ, k ≤ b n ∧ x ∈ C (n + 1) (Fin.snoc p k) then Nat.find h else 0)
  let pref : CantorSpace → ∀ n : ℕ, Fin n → ℕ :=
    fun x ↦ Nat.rec Fin.elim0 fun n p ↦ step x n p
  have hpref_succ : ∀ x n, pref x (n + 1) = step x n (pref x n) := fun _ _ ↦ rfl
  have hpref_meas : ∀ (n : ℕ) (p : Fin n → ℕ),
      MeasurableSet {x : CantorSpace | pref x n = p} := by
    intro n
    induction n with
    | zero =>
        intro p
        have heq : {x : CantorSpace | pref x 0 = p} = Set.univ := by
          ext x; simp [Subsingleton.elim _ p]
        rw [heq]
        exact MeasurableSet.univ
    | succ n ih =>
        intro q
        let p₀ : Fin n → ℕ := Fin.init q
        let k₀ : ℕ := q (Fin.last n)
        have hsnoc_iff : ∀ x : CantorSpace,
            pref x (n + 1) = q ↔ pref x n = p₀ ∧
              (if h : ∃ k : ℕ, k ≤ b n ∧ x ∈ C (n + 1) (Fin.snoc p₀ k)
                then Nat.find h else 0) = k₀ := fun x ↦ by
          rw [hpref_succ]
          dsimp only [step]
          constructor
          · intro hq
            have hp0 : pref x n = p₀ := by
              ext i
              have h1 := congrFun hq i.castSucc
              rw [Fin.snoc_castSucc] at h1
              exact h1
            refine ⟨hp0, ?_⟩
            have hlast := congrFun hq (Fin.last n)
            simpa [hp0, k₀, Fin.snoc_last] using hlast
          · rintro ⟨hp0, hk0⟩
            rw [hp0, hk0]
            exact Fin.snoc_init_self q
        by_cases hk0 : k₀ = 0
        · have heq : {x : CantorSpace | pref x (n + 1) = q} =
              {x : CantorSpace | pref x n = p₀} ∩
                (C (n + 1) (Fin.snoc p₀ 0) ∪
                  (⋃ k ∈ Finset.range (b n + 1), C (n + 1) (Fin.snoc p₀ k))ᶜ) := by
            ext x
            rw [Set.mem_ofPred_eq, hsnoc_iff x]
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
              Set.mem_iUnion, Finset.mem_range, hk0]
            refine and_congr_right fun _ ↦ ?_
            split_ifs with h
            · constructor
              · intro h0
                left
                have hsp := Nat.find_spec h
                simpa [h0] using hsp.2
              · rintro (hx0 | hno)
                · exact Nat.eq_zero_of_le_zero (Nat.find_min' h ⟨Nat.zero_le _, hx0⟩)
                · exfalso
                  obtain ⟨k, hkb, hxk⟩ := h
                  exact hno ⟨k, Nat.lt_succ_of_le hkb, hxk⟩
            · constructor
              · intro _
                right
                rintro ⟨k, hk, hxk⟩
                exact h ⟨k, Nat.lt_succ_iff.mp hk, hxk⟩
              · intro _; rfl
          rw [heq]
          refine (ih p₀).inter ((hC_meas (n + 1) _).union ?_)
          exact (MeasurableSet.biUnion (Finset.range (b n + 1)).countable_toSet
            fun k _ ↦ hC_meas _ _).compl
        · have heq : {x : CantorSpace | pref x (n + 1) = q} =
              {x : CantorSpace | pref x n = p₀} ∩
                ({x : CantorSpace | k₀ ≤ b n} ∩ C (n + 1) (Fin.snoc p₀ k₀) ∩
                  (⋂ j ∈ Finset.range k₀, (C (n + 1) (Fin.snoc p₀ j))ᶜ)) := by
            ext x
            rw [Set.mem_ofPred_eq, hsnoc_iff x]
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
              Set.mem_compl_iff]
            refine and_congr_right fun _ ↦ ?_
            split_ifs with h
            · constructor
              · intro hfind
                have hsp := Nat.find_spec h
                rw [hfind] at hsp
                refine ⟨⟨hsp.1, hsp.2⟩, fun j hj hxj ↦ ?_⟩
                have hmin : k₀ ≤ j := hfind ▸ Nat.find_min' h ⟨hj.le.trans hsp.1, hxj⟩
                omega
              · rintro ⟨⟨hkb, hxk⟩, hmin⟩
                exact le_antisymm (Nat.find_min' h ⟨hkb, hxk⟩)
                  (not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec h).2)
            · constructor
              · intro h0; exact False.elim (hk0 h0.symm)
              · rintro ⟨⟨hkb, hxk⟩, _⟩
                exact False.elim (h ⟨k₀, hkb, hxk⟩)
          rw [heq]
          refine (ih p₀).inter
            (((MeasurableSet.const (k₀ ≤ b n)).inter (hC_meas _ _)).inter ?_)
          exact MeasurableSet.biInter (Finset.range k₀).countable_toSet fun j _ ↦
            (hC_meas _ _).compl
  let s : CantorSpace → (ℕ → ℕ) := fun x n ↦ pref x (n + 1) (Fin.last n)
  have hs_meas : Measurable s := by
    rw [measurable_pi_iff]
    intro n
    refine measurable_to_countable' fun k ↦ ?_
    have heq : (fun x : CantorSpace ↦ s x n) ⁻¹' {k} =
        ⋃ (q : {q : Fin (n + 1) → ℕ // q (Fin.last n) = k}),
          {x : CantorSpace | pref x (n + 1) = q.1} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Subtype.exists]
      exact ⟨fun hk ↦ ⟨pref x (n + 1), hk, rfl⟩, fun ⟨q, hq, hxq⟩ ↦ by
        dsimp only [s]; rw [hxq]; exact hq⟩
    rw [heq]
    exact MeasurableSet.iUnion fun q ↦ hpref_meas (n + 1) q.1
  have hpref_ext : ∀ (x : CantorSpace) (n : ℕ) (i : Fin n),
      pref x n i = s x i.1 := fun x n ↦ by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rfl
        · rw [hpref_succ]; dsimp only [step]
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact ih j
  have hpref_bdd : ∀ (x : CantorSpace) (n : ℕ) (i : Fin n),
      pref x n i ≤ b i.1 := fun x n ↦ by
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
        intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [hpref_succ]; dsimp only [step]
          rw [Fin.snoc_last, Fin.val_last]
          split_ifs with h
          · exact (Nat.find_spec h).1
          · exact Nat.zero_le _
        · rw [hpref_succ]; dsimp only [step]
          rw [Fin.snoc_castSucc, Fin.val_castSucc]
          exact ih j
  refine ⟨s, hs_meas, fun x hx ↦ ?_⟩
  have hmem : ∀ n : ℕ, x ∈ C n (pref x n) := fun n ↦ by
    induction n with
    | zero =>
        rcases hx with ⟨α, hα, rfl⟩
        exact ⟨α, ⟨hα, fun i ↦ Fin.elim0 i⟩, rfl⟩
    | succ n ih =>
        rcases ih with ⟨α, ⟨hαK, hαp⟩, rfl⟩
        have hex :
            ∃ k : ℕ, k ≤ b n ∧ π α ∈ C (n + 1) (Fin.snoc (pref (π α) n) k) := by
          refine ⟨α n, hαK n, α, ⟨hαK, fun i ↦ ?_⟩, rfl⟩
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp
          · simp [Fin.snoc_castSucc, hαp j]
        rw [hpref_succ]; dsimp only [step]
        split_ifs
        exact (Nat.find_spec hex).2
  have hsK : ∀ i : ℕ, s x i ≤ b i := fun i ↦ by
    simpa [s] using hpref_bdd x (i + 1) (Fin.last i)
  refine ⟨hsK, ?_⟩
  choose α hα_slice hα_eq using hmem
  have htend : Tendsto α atTop (𝓝 (s x)) := by
    rw [tendsto_pi_nhds]
    intro i
    refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn ↦ ?_
    have h1 := (hα_slice n).2 ⟨i, hn⟩
    simpa [hpref_ext x n ⟨i, hn⟩] using h1
  have hcont : Tendsto (fun n ↦ π (α n)) atTop (𝓝 (π (s x))) :=
    (hπ.tendsto (s x)).comp htend
  have hconst : Tendsto (fun n ↦ π (α n)) atTop (𝓝 x) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hα_eq n).symm)
  exact tendsto_nhds_unique hcont hconst

lemma measurable_selection_cantor_matrix (μ : Measure CantorSpace) [IsFiniteMeasure μ]
    {B : Set (CantorSpace × (ℕ → ℕ → ℂ))} (hB : MeasurableSet B) :
    ∃ (E : Set CantorSpace) (σ : CantorSpace → (ℕ → ℕ → ℂ)),
      MeasurableSet E ∧ Measurable σ ∧ E ⊆ Prod.fst '' B ∧
      μ (toMeasurable μ (Prod.fst '' B) \ E) = 0 ∧
      ∀ x ∈ E, (x, σ x) ∈ B := by
  classical
  have : PolishSpace Bool :=
    (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
      (f := fun b : Bool ↦ if b then (1 : ℝ) else 0) continuous_of_discreteTopology
      (fun a b h ↦ by cases a <;> cases b <;> simp at h ⊢)
      (fun s _ ↦ (Set.toFinite _).isClosed)).polishSpace
  by_cases hBne : B.Nonempty
  · have hBan : AnalyticSet B := hB.analyticSet
    rcases analyticSet_eq_empty_or_exists_nat_nat hBan with h_empty | ⟨f, hf_cont, hf_range⟩
    · exact absurd (h_empty ▸ hBne) Set.not_nonempty_empty
    let π : (ℕ → ℕ) → CantorSpace := fun α ↦ (f α).1
    let g : (ℕ → ℕ) → (ℕ → ℕ → ℂ) := fun α ↦ (f α).2
    have hπ_cont : Continuous π := continuous_fst.comp hf_cont
    have hg_meas : Measurable g := (continuous_snd.comp hf_cont).measurable
    have hK_ex : ∀ k : ℕ, ∃ b : ℕ → ℕ,
        μ (Set.range π) ≤
          μ (π '' {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b i}) + ((k + 1 : ℝ≥0∞)⁻¹) :=
      fun k ↦
        analyticSet_exists_compact_nat_rect (μ := μ) hπ_cont (ENNReal.inv_pos.mpr (by simp))
    choose b hb using hK_ex
    have hs_ex : ∀ k : ℕ, ∃ s : CantorSpace → (ℕ → ℕ), Measurable s ∧
        ∀ x ∈ π '' {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b k i},
          (∀ i : ℕ, s x i ≤ b k i) ∧ π (s x) = x := fun k ↦
      measurable_selector_compact_rect (b k) π hπ_cont
    choose s hs_meas hs_prop using hs_ex
    let K : ℕ → Set CantorSpace :=
      fun k ↦ π '' {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b k i}
    have hK_meas : ∀ k : ℕ, MeasurableSet (K k) := fun k ↦ by
      have hK₀ : IsCompact {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b k i} := by
        have heq : {α : ℕ → ℕ | ∀ i : ℕ, α i ≤ b k i} =
            Set.pi Set.univ fun i ↦ Set.Iic (b k i) := by
          ext α; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
            Set.mem_Iic]
        rw [heq]
        exact isCompact_univ_pi fun i ↦ Set.Finite.isCompact (Set.finite_le_nat (b k i))
      exact (hK₀.image hπ_cont).isClosed.measurableSet
    let E : Set CantorSpace := ⋃ k : ℕ, K k
    have hE_meas : MeasurableSet E := MeasurableSet.iUnion hK_meas
    have hfst_eq : Set.range π = Prod.fst '' B := by
      ext x
      simp only [Set.mem_range, Set.mem_image, Prod.exists, π, ← hf_range]
      constructor
      · rintro ⟨α, rfl⟩; exact ⟨(f α).1, (f α).2, ⟨α, rfl⟩, rfl⟩
      · rintro ⟨_, y, ⟨α, hα⟩, rfl⟩; exact ⟨α, congrArg Prod.fst hα⟩
    have hE_sub : E ⊆ Prod.fst '' B := by
      rw [← hfst_eq]
      exact Set.iUnion_subset fun k ↦ Set.image_subset_range _ _
    have hdiff0 : μ (toMeasurable μ (Prod.fst '' B) \ E) = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
      rw [zero_add]
      obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_pos.mpr hε).ne'
      have hKk : μ (K k) ≤ μ E := measure_mono (Set.subset_iUnion K k)
      have hE_fin : μ E ≠ ⊤ := (measure_lt_top μ E).ne
      have hEk_le :
          μ (toMeasurable μ (Prod.fst '' B)) ≤ μ E + ((k + 1 : ℝ≥0∞)⁻¹) := by
        rw [measure_toMeasurable, ← hfst_eq]
        exact (hb k).trans (add_le_add hKk le_rfl)
      have hsub_eq : μ (toMeasurable μ (Prod.fst '' B) \ E) + μ E =
          μ (toMeasurable μ (Prod.fst '' B)) := by
        rw [← measure_union disjoint_sdiff_self_left hE_meas, Set.sdiff_union_of_subset
          (hE_sub.trans (subset_toMeasurable μ _))]
      have hle_inv : μ (toMeasurable μ (Prod.fst '' B) \ E) ≤ (k + 1 : ℝ≥0∞)⁻¹ := by
        have hsum : μ (toMeasurable μ (Prod.fst '' B) \ E) + μ E ≤
            (k + 1 : ℝ≥0∞)⁻¹ + μ E := by
          rw [hsub_eq, add_comm ((k + 1 : ℝ≥0∞)⁻¹)]; exact hEk_le
        exact ENNReal.le_of_add_le_add_right hE_fin hsum
      have hk1 : (k + 1 : ℝ≥0∞)⁻¹ ≤ (k : ℝ≥0∞)⁻¹ := by
        by_cases hk0 : k = 0
        · subst hk0; simp
        · exact ENNReal.inv_le_inv.mpr (by norm_cast; omega)
      exact hle_inv.trans (hk1.trans hk.le)
    let σ : CantorSpace → (ℕ → ℕ → ℂ) := fun x ↦
      if hx : ∃ k : ℕ, x ∈ K k then g (s (Nat.find hx) x) else fun _ _ ↦ 0
    have hσ_meas : Measurable σ := by
      intro U hU
      let piece : ℕ → Set CantorSpace := fun k ↦ K k \ ⋃ j ∈ Finset.range k, K j
      have hpiece_meas : ∀ k : ℕ, MeasurableSet (piece k) := fun k ↦
        (hK_meas k).diff (MeasurableSet.biUnion (Finset.range k).countable_toSet
          fun j _ ↦ hK_meas j)
      have hpre : σ ⁻¹' U =
          (⋃ k : ℕ, piece k ∩ (g ∘ s k) ⁻¹' U) ∪
            (Eᶜ ∩ (fun _ : CantorSpace ↦ (fun _ _ : ℕ ↦ (0 : ℂ))) ⁻¹' U) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_compl_iff, Function.comp_apply]
        by_cases hx : ∃ k : ℕ, x ∈ K k
        · have hxE : x ∈ E := Set.mem_iUnion.mpr hx
          simp only [hxE, not_true_eq_false, false_and, or_false]
          dsimp only [σ]
          split_ifs
          constructor
          · intro hmem
            refine ⟨Nat.find hx, ⟨Nat.find_spec hx, ?_⟩, hmem⟩
            simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
            intro j hj
            exact Nat.find_min hx hj
          · rintro ⟨k, ⟨hxk, hmin⟩, hmem⟩
            have hfind_eq : Nat.find hx = k := by
              refine le_antisymm (Nat.find_min' hx hxk) (not_lt.mp fun hlt ↦ ?_)
              simp only [Set.mem_iUnion, Finset.mem_range, not_exists] at hmin
              exact hmin (Nat.find hx) hlt (Nat.find_spec hx)
            simpa [hfind_eq] using hmem
        · have hnxE : x ∉ E := fun h ↦ hx (Set.mem_iUnion.mp h)
          simp only [hnxE, not_false_eq_true, true_and]
          dsimp only [σ]
          split_ifs
          constructor
          · intro hmem; right; exact hmem
          · rintro (⟨k, ⟨hxk, _⟩, _⟩ | hmem)
            · exact False.elim (hx ⟨k, hxk⟩)
            · exact hmem
      rw [hpre]
      refine (MeasurableSet.iUnion fun k ↦
        (hpiece_meas k).inter ((hg_meas.comp (hs_meas k)) hU)).union ?_
      exact hE_meas.compl.inter (measurable_const hU)
    refine ⟨E, σ, hE_meas, hσ_meas, hE_sub, hdiff0, fun x hxE ↦ ?_⟩
    have hx : ∃ k : ℕ, x ∈ K k := Set.mem_iUnion.mp hxE
    have hπ_eq : π (s (Nat.find hx) x) = x := (hs_prop (Nat.find hx) x (Nat.find_spec hx)).2
    have hmem_range : (π (s (Nat.find hx) x), g (s (Nat.find hx) x)) ∈ B := by
      rw [← hf_range]
      exact ⟨s (Nat.find hx) x, rfl⟩
    dsimp only [σ]
    split_ifs
    simpa [hπ_eq] using hmem_range
  · have hBe : B = ∅ := Set.not_nonempty_iff_eq_empty.mp hBne
    refine ⟨∅, fun _ _ _ ↦ 0, MeasurableSet.empty, measurable_const, by simp [hBe],
      by simp [hBe], fun x hx ↦ False.elim hx⟩

private lemma isStarProjection_norm_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (q : H →L[ℂ] H)
    (hq : IsStarProjection q) (w : H) :
    ‖q w‖ ≤ ‖w‖ := by
  have hsq : ‖q w‖ ^ 2 ≤ ‖w‖ * ‖q w‖ := by
    have hin : (⟪q w, q w⟫_ℂ).re = (⟪w, q w⟫_ℂ).re := by
      have h1 : ⟪q w, q w⟫_ℂ = ⟪w, (ContinuousLinearMap.adjoint q * q) w⟫_ℂ := by
        change ⟪q w, q w⟫_ℂ = ⟪w, ContinuousLinearMap.adjoint q (q w)⟫_ℂ
        rw [ContinuousLinearMap.adjoint_inner_right]
      have h2 : ContinuousLinearMap.adjoint q * q = q := by
        change star q * q = q
        rw [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
      rw [h1, h2]
    change RCLike.re ⟪q w, q w⟫_ℂ = (⟪w, q w⟫_ℂ).re at hin
    rw [inner_self_eq_norm_sq] at hin
    rw [hin]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm w (q w))
  by_cases h0 : ‖q w‖ = 0
  · rw [h0]; exact norm_nonneg w
  · have hpos : 0 < ‖q w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : ‖q w‖ * ‖q w‖ ≤ ‖w‖ * ‖q w‖ := by simpa [sq] using hsq
    exact le_of_mul_le_mul_right hmul hpos

/-- For any von Neumann algebra `N` on a separable Hilbert space `H`, there exists a countable
sequence `z : ℕ → H →L[ℂ] H` of central projections of `N` that is SOT-dense in the set of
all central projections of `N`. -/
lemma countable_centralProj_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] (N : VonNeumannAlgebra H) :
    ∃ z : ℕ → H →L[ℂ] H,
      (∀ n, z n ∈ N) ∧ (∀ n, IsStarProjection (z n)) ∧
      (∀ n, ∀ a ∈ N, z n * a = a * z n) ∧ (∀ i j, z i * z j = z j * z i) ∧
      (∀ p : H →L[ℂ] H, p ∈ N → IsStarProjection p → (∀ a ∈ N, p * a = a * p) →
        ∃ n_k : ℕ → ℕ, ∀ w : H,
          Tendsto (fun k ↦ z (n_k k) w) atTop (𝓝 (p w))) := by
  classical
  let Z : Set (H →L[ℂ] H) := {p | p ∈ N ∧ IsStarProjection p ∧ ∀ a ∈ N, p * a = a * p}
  have h1Z : (1 : H →L[ℂ] H) ∈ Z :=
    ⟨N.one_mem, ⟨mul_one 1, ContinuousLinearMap.adjoint_id⟩,
      fun a _ ↦ (one_mul a).trans (mul_one a).symm⟩
  let Φ : (H →L[ℂ] H) → (ℕ → H) := fun T k ↦ T (TopologicalSpace.denseSeq H k)
  let Y : Set (ℕ → H) := Φ '' Z
  have : Nonempty Y := ⟨⟨Φ 1, 1, h1Z, rfl⟩⟩
  have : SecondCountableTopology H := UniformSpace.secondCountable_of_separable H
  have : SecondCountableTopology (ℕ → H) := inferInstance
  have : SecondCountableTopology Y := inferInstance
  have : SeparableSpace Y := inferInstance
  let d : ℕ → Y := TopologicalSpace.denseSeq Y
  have hz_ex : ∀ n : ℕ, ∃ p ∈ Z, Φ p = (d n).1 := fun n ↦ (d n).2
  choose z hzZ hzΦ using hz_ex
  refine ⟨z, fun n ↦ (hzZ n).1, fun n ↦ (hzZ n).2.1, fun n ↦ (hzZ n).2.2,
    fun i j ↦ (hzZ i).2.2 (z j) (hzZ j).1, fun p hpN hpProj hpCent ↦ ?_⟩
  let yp : Y := ⟨Φ p, p, ⟨hpN, hpProj, hpCent⟩, rfl⟩
  have hyp_cl : yp ∈ closure (Set.range d) := by
    rw [(TopologicalSpace.denseRange_denseSeq Y).closure_eq]
    exact Set.mem_univ yp
  obtain ⟨yk, hyk_mem, hyk_tend⟩ := mem_closure_iff_seq_limit.mp hyp_cl
  choose nk hnk_eq using hyk_mem
  have hnk_coord : ∀ m : ℕ, Tendsto (fun k ↦ z (nk k) (TopologicalSpace.denseSeq H m)) atTop
      (𝓝 (p (TopologicalSpace.denseSeq H m))) := fun m ↦ by
    have hcont : Continuous (fun y : Y ↦ y.1 m) :=
      (continuous_apply m).comp continuous_subtype_val
    have hcomp := (hcont.tendsto yp).comp hyk_tend
    refine hcomp.congr' (Eventually.of_forall fun k ↦ ?_)
    have hm_eq := congrArg (fun y : Y ↦ y.1 m) (hnk_eq k)
    exact ((congrFun (hzΦ (nk k)) m).trans hm_eq).symm
  refine ⟨nk, fun w ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq H) w (ε / 3)
    (by positivity)
  rw [dist_comm, dist_eq_norm, norm_sub_rev] at hm
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hnk_coord m) (ε / 3) (by positivity)
  refine ⟨K, fun k hk ↦ ?_⟩
  have h1 : ‖z (nk k) (w - TopologicalSpace.denseSeq H m)‖ < ε / 3 :=
    (isStarProjection_norm_apply_le (z (nk k)) (hzZ (nk k)).2.1 _).trans_lt hm
  have h2 : ‖z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)‖ <
      ε / 3 := by
    simpa [dist_eq_norm] using hK k hk
  have h3 : ‖p (TopologicalSpace.denseSeq H m - w)‖ < ε / 3 := by
    have hnorm : ‖TopologicalSpace.denseSeq H m - w‖ =
        ‖w - TopologicalSpace.denseSeq H m‖ := by
      rw [norm_sub_rev]
    exact (isStarProjection_norm_apply_le p hpProj _).trans_lt (hnorm ▸ hm)
  have hsplit : z (nk k) w - p w =
      z (nk k) (w - TopologicalSpace.denseSeq H m) +
        (z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)) +
        p (TopologicalSpace.denseSeq H m - w) := by
    rw [map_sub, map_sub]; abel
  rw [dist_eq_norm, hsplit]
  calc ‖z (nk k) (w - TopologicalSpace.denseSeq H m) +
        (z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)) +
        p (TopologicalSpace.denseSeq H m - w)‖
      ≤ ‖z (nk k) (w - TopologicalSpace.denseSeq H m) +
          (z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m))‖ +
          ‖p (TopologicalSpace.denseSeq H m - w)‖ := norm_add_le _ _
    _ ≤ ‖z (nk k) (w - TopologicalSpace.denseSeq H m)‖ +
          ‖z (nk k) (TopologicalSpace.denseSeq H m) - p (TopologicalSpace.denseSeq H m)‖ +
          ‖p (TopologicalSpace.denseSeq H m - w)‖ := add_le_add (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add h1 h2) h3
    _ = ε := by ring

private lemma cylProj_mul_bit_of_lt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) :
    ∀ (m : ℕ) {k : ℕ} (hk : k < m) (b : Fin m → Bool),
      cylProj z m b * z k = if b ⟨k, hk⟩ then cylProj z m b else 0
  | 0, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | m + 1, k, hk, b => by
      have hcomm_op : (if b (Fin.last m) then z m else 1 - z m) * z k =
          z k * (if b (Fin.last m) then z m else 1 - z m) := by
        cases b (Fin.last m)
        · simp [sub_mul, mul_sub, hcomm m k]
        · simp [hcomm m k]
      change (cylProj z m (Fin.init b) * (if b (Fin.last m) then z m else 1 - z m)) * z k = _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk_lt | rfl
      · rw [mul_assoc, hcomm_op, ← mul_assoc,
          cylProj_mul_bit_of_lt z hz hcomm m hk_lt (Fin.init b)]
        have hidx : b ⟨k, hk⟩ = Fin.init b ⟨k, hk_lt⟩ := rfl
        rw [hidx]
        cases Fin.init b ⟨k, hk_lt⟩
        · simp
        · simp [cylProj_succ_def]
      · have hlast : (⟨k, hk⟩ : Fin (k + 1)) = Fin.last k := rfl
        rw [hlast, mul_assoc]
        cases hbk : b (Fin.last k)
        · have h0 : (1 - z k) * z k = 0 := by
            rw [sub_mul, one_mul, (hz k).isIdempotentElem.eq, sub_self]
          simp [h0]
        · simp [hbk, cylProj_succ_def, (hz k).isIdempotentElem.eq]

private lemma cantorCyl_split (m : ℕ) (b : Fin m → Bool) :
    cantorCyl m b =
      cantorCyl (m + 1) (Fin.snoc b true) ∪ cantorCyl (m + 1) (Fin.snoc b false) := by
  ext x
  simp only [Set.mem_union, mem_cantorCyl]
  constructor
  · intro hx
    cases hxm : x m
    · right
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hxm]
      · simp [Fin.snoc_castSucc, hx j]
    · left
      intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [hxm]
      · simp [Fin.snoc_castSucc, hx j]
  · rintro (hx | hx) i
    · simpa [Fin.snoc_castSucc] using hx (Fin.castSucc i)
    · simpa [Fin.snoc_castSucc] using hx (Fin.castSucc i)

private lemma cantorCyl_disjoint_snoc (m : ℕ) (b : Fin m → Bool) :
    Disjoint (cantorCyl (m + 1) (Fin.snoc b true)) (cantorCyl (m + 1) (Fin.snoc b false)) := by
  rw [Set.disjoint_left]
  intro x ht hf
  have h1 := ht (Fin.last m)
  have h2 := hf (Fin.last m)
  simp only [Fin.val_last, Fin.snoc_last] at h1 h2
  rw [h1] at h2
  cases h2

lemma fiberDensity_cyl_bit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    (u v : H) (hu : cantorMeasure z hz hcomm u ≪ μ) (hv : cantorMeasure z hz hcomm v ≪ μ)
    (k : ℕ) :
    fiberDensity z hz hcomm μ (z k u) v =ᵐ[μ]
      fun x ↦ (if x k then (1 : ℂ) else 0) * fiberDensity z hz hcomm μ u v x := by
  have hzku : cantorMeasure z hz hcomm (z k u) ≪ μ :=
    (cantorMeasure_ac_of_comm z hz hcomm u (z k) (fun n ↦ hcomm k n)).trans hu
  have hmeas_bit : Measurable (fun x : CantorSpace ↦ if x k then (1 : ℂ) else 0) :=
    Measurable.ite (measurableSet_eq_fun (continuous_apply k).measurable measurable_const)
      measurable_const measurable_const
  have hint_rhs : Integrable
      (fun x ↦ (if x k then (1 : ℂ) else 0) * fiberDensity z hz hcomm μ u v x) μ := by
    refine ((integrable_fiberDensity z hz hcomm hu hv).bdd_mul (c := 1)
      (hmeas_bit.aestronglyMeasurable (μ := μ)) (Eventually.of_forall fun x ↦ ?_))
    cases x k <;> simp
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hzku hv) hint_rhs fun m b ↦ ?_
  have hgen : ∀ d m (b : Fin m → Bool), m + d ≥ k + 1 →
      ∫ x in cantorCyl m b, fiberDensity z hz hcomm μ (z k u) v x ∂μ =
      ∫ x in cantorCyl m b,
        (if x k then (1 : ℂ) else 0) * fiberDensity z hz hcomm μ u v x ∂μ := by
    intro d
    induction d with
    | zero =>
        intro m b hm
        have hk : k < m := by omega
        have hconst : Set.EqOn
            (fun x ↦ (if x k then (1 : ℂ) else 0) * fiberDensity z hz hcomm μ u v x)
            (fun x ↦ (if b ⟨k, hk⟩ then (1 : ℂ) else 0) * fiberDensity z hz hcomm μ u v x)
            (cantorCyl m b) := fun x hx ↦ by
          have hxk : x k = b ⟨k, hk⟩ := hx ⟨k, hk⟩
          dsimp only
          rw [hxk]
        rw [setIntegral_congr_fun (isClopen_cantorCyl m b).2.measurableSet hconst]
        rw [integral_const_mul, setIntegral_fiberDensity_cyl z hz hcomm hzku hv m b,
          setIntegral_fiberDensity_cyl z hz hcomm hu hv m b]
        have hcomp : cylProj z m b (z k u) = (cylProj z m b * z k) u := rfl
        rw [hcomp, cylProj_mul_bit_of_lt z hz hcomm m hk b]
        cases hbk : b ⟨k, hk⟩ <;> simp
    | succ d ih =>
        intro m b hm
        rw [cantorCyl_split m b]
        rw [setIntegral_union (cantorCyl_disjoint_snoc m b)
            (isClopen_cantorCyl (m + 1) _).2.measurableSet
            (integrable_fiberDensity z hz hcomm hzku hv).integrableOn
            (integrable_fiberDensity z hz hcomm hzku hv).integrableOn,
          setIntegral_union (cantorCyl_disjoint_snoc m b)
            (isClopen_cantorCyl (m + 1) _).2.measurableSet
            hint_rhs.integrableOn hint_rhs.integrableOn,
          ih (m + 1) (Fin.snoc b true) (by omega),
          ih (m + 1) (Fin.snoc b false) (by omega)]
  exact hgen (k + 1) m b (by omega)

lemma integral_norm_fiberDensity_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i) {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    {u v : H} (hu : cantorMeasure z hz hcomm u ≪ μ) (hv : cantorMeasure z hz hcomm v ≪ μ) :
    ∫ x, ‖fiberDensity z hz hcomm μ u v x‖ ∂μ ≤ ‖u‖ * ‖v‖ := by
  have hint_uv := integrable_fiberDensity z hz hcomm hu hv
  have hint_u := integrable_cantorRealDensity z hz hcomm u hu
  have hint_v := integrable_cantorRealDensity z hz hcomm v hv
  have hint_du : ∫ x, cantorRealDensity z hz hcomm μ u x ∂μ = ‖u‖ ^ 2 := by
    have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
      (cantorCyl_zero Fin.elim0).symm
    rw [← setIntegral_univ, huniv, setIntegral_cantorRealDensity_cyl z hz hcomm u hu 0 Fin.elim0,
      cylProj_zero]
    change ‖u‖ ^ 2 = ‖u‖ ^ 2
    rfl
  have hint_dv : ∫ x, cantorRealDensity z hz hcomm μ v x ∂μ = ‖v‖ ^ 2 := by
    have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
      (cantorCyl_zero Fin.elim0).symm
    rw [← setIntegral_univ, huniv, setIntegral_cantorRealDensity_cyl z hz hcomm v hv 0 Fin.elim0,
      cylProj_zero]
    change ‖v‖ ^ 2 = ‖v‖ ^ 2
    rfl
  have hbd : ∀ t : ℝ, 0 < t →
      ∫ x, ‖fiberDensity z hz hcomm μ u v x‖ ∂μ ≤
        (2 * t)⁻¹ * ‖u‖ ^ 2 + (t / 2) * ‖v‖ ^ 2 := fun t ht ↦ by
    have hpt : (fun x ↦ ‖fiberDensity z hz hcomm μ u v x‖) ≤ᵐ[μ]
        (fun x ↦ (2 * t)⁻¹ * cantorRealDensity z hz hcomm μ u x +
          (t / 2) * cantorRealDensity z hz hcomm μ v x) := by
      filter_upwards [fiberDensity_norm_sq_le z hz hcomm hu hv] with x hx
      have ha : 0 ≤ cantorRealDensity z hz hcomm μ u x :=
        cantorRealDensity_nonneg z hz hcomm μ u x
      have hb : 0 ≤ cantorRealDensity z hz hcomm μ v x :=
        cantorRealDensity_nonneg z hz hcomm μ v x
      have hsq : 4 * ‖fiberDensity z hz hcomm μ u v x‖ ^ 2 ≤
          (t⁻¹ * cantorRealDensity z hz hcomm μ u x +
            t * cantorRealDensity z hz hcomm μ v x) ^ 2 := by
        have h1 : 4 * (cantorRealDensity z hz hcomm μ u x *
            cantorRealDensity z hz hcomm μ v x) ≤
            (t⁻¹ * cantorRealDensity z hz hcomm μ u x +
              t * cantorRealDensity z hz hcomm μ v x) ^ 2 := by
          have hmul : (t⁻¹ * cantorRealDensity z hz hcomm μ u x -
              t * cantorRealDensity z hz hcomm μ v x) ^ 2 ≥ 0 := sq_nonneg _
          have hcancel : t⁻¹ * cantorRealDensity z hz hcomm μ u x *
              (t * cantorRealDensity z hz hcomm μ v x) =
              cantorRealDensity z hz hcomm μ u x * cantorRealDensity z hz hcomm μ v x := by
            field_simp [ht.ne']
          nlinarith
        linarith
      have hnonneg_rhs : 0 ≤ t⁻¹ * cantorRealDensity z hz hcomm μ u x +
          t * cantorRealDensity z hz hcomm μ v x := by positivity
      have h2f : 2 * ‖fiberDensity z hz hcomm μ u v x‖ ≤
          t⁻¹ * cantorRealDensity z hz hcomm μ u x +
            t * cantorRealDensity z hz hcomm μ v x := by
        nlinarith [norm_nonneg (fiberDensity z hz hcomm μ u v x)]
      have hdiv : ‖fiberDensity z hz hcomm μ u v x‖ ≤
          (t⁻¹ * cantorRealDensity z hz hcomm μ u x +
            t * cantorRealDensity z hz hcomm μ v x) / 2 := by linarith
      refine hdiv.trans_eq ?_
      ring
    have hint_rhs : Integrable (fun x ↦ (2 * t)⁻¹ * cantorRealDensity z hz hcomm μ u x +
        (t / 2) * cantorRealDensity z hz hcomm μ v x) μ :=
      (hint_u.const_mul _).add (hint_v.const_mul _)
    calc ∫ x, ‖fiberDensity z hz hcomm μ u v x‖ ∂μ
        ≤ ∫ x, ((2 * t)⁻¹ * cantorRealDensity z hz hcomm μ u x +
            (t / 2) * cantorRealDensity z hz hcomm μ v x) ∂μ :=
          integral_mono_ae hint_uv.norm hint_rhs hpt
      _ = (2 * t)⁻¹ * (∫ x, cantorRealDensity z hz hcomm μ u x ∂μ) +
            (t / 2) * (∫ x, cantorRealDensity z hz hcomm μ v x ∂μ) := by
          rw [integral_add (hint_u.const_mul _) (hint_v.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = (2 * t)⁻¹ * ‖u‖ ^ 2 + (t / 2) * ‖v‖ ^ 2 := by rw [hint_du, hint_dv]
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have ht : 0 < ε / (‖v‖ ^ 2 + 1) := by positivity
    refine (hbd _ ht).trans ?_
    simp only [hu0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    calc (ε / (‖v‖ ^ 2 + 1) / 2) * ‖v‖ ^ 2
        ≤ (ε / (‖v‖ ^ 2 + 1)) * (‖v‖ ^ 2 + 1) :=
          mul_le_mul (by linarith [div_nonneg hε.le (by positivity : 0 ≤ ‖v‖ ^ 2 + 1)])
            (by linarith) (sq_nonneg ‖v‖) (div_nonneg hε.le (by positivity))
      _ = ε := div_mul_cancel₀ ε (by positivity)
  · by_cases hv0 : ‖v‖ = 0
    · rw [hv0, mul_zero]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      have ht : 0 < ‖u‖ ^ 2 / ε := by positivity
      refine (hbd _ ht).trans ?_
      simp only [hv0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have heq : (2 * (‖u‖ ^ 2 / ε))⁻¹ * ‖u‖ ^ 2 = ε / 2 := by
        field_simp [hu0, hε.ne']
      linarith
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      refine (hbd (‖u‖ / ‖v‖) (div_pos hu_pos hv_pos)).trans_eq ?_
      field_simp [hu0, hv0]
      ring

lemma fiberDensity_centralProj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [SeparableSpace H] {_N : VonNeumannAlgebra H}
    (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i)
    (p : H →L[ℂ] H) (_hp : IsStarProjection p)
    (nk : ℕ → ℕ) (hnk : ∀ w : H, Tendsto (fun k ↦ z (nk k) w) atTop (𝓝 (p w))) :
    ∃ E : Set CantorSpace, MeasurableSet E ∧
      ∀ u v : H,
        fiberDensity z hz hcomm (domMeasure z hz hcomm) (p u) v =ᵐ[domMeasure z hz hcomm]
          fun x ↦ Set.indicator E (fun _ ↦ (1 : ℂ)) x *
            fiberDensity z hz hcomm (domMeasure z hz hcomm) u v x := by
  classical
  let μ := domMeasure z hz hcomm
  have : IsFiniteMeasure μ := isFiniteMeasure_domMeasure z hz hcomm
  let χ : ℕ → CantorSpace → ℝ := fun n x ↦ if x n then 1 else 0
  have hsub_fib : ∀ (a b : ℕ) (u v : H),
      cantorMeasure z hz hcomm u ≪ μ → cantorMeasure z hz hcomm v ≪ μ →
      fiberDensity z hz hcomm μ ((z a - z b) u) v =ᵐ[μ]
        fun x ↦ ((χ a x - χ b x : ℝ) : ℂ) * fiberDensity z hz hcomm μ u v x := by
    intro a b u v hu hv
    have hzau : cantorMeasure z hz hcomm (z a u) ≪ μ :=
      (cantorMeasure_ac_of_comm z hz hcomm u (z a) (fun n ↦ hcomm a n)).trans hu
    have hzbu : cantorMeasure z hz hcomm (z b u) ≪ μ :=
      (cantorMeasure_ac_of_comm z hz hcomm u (z b) (fun n ↦ hcomm b n)).trans hu
    have hneg_bu : cantorMeasure z hz hcomm (-z b u) ≪ μ := by
      simpa using (cantorMeasure_ac_smul z hz hcomm (-1 : ℂ) hzbu)
    have heq_sub : (z a - z b) u = z a u + -z b u := by
      simp [sub_eq_add_neg]
    rw [heq_sub]
    filter_upwards [fiberDensity_add_left z hz hcomm hzau hneg_bu hv,
      fiberDensity_smul_left z hz hcomm (-1 : ℂ) hzbu hv,
      fiberDensity_cyl_bit z hz hcomm u v hu hv a,
      fiberDensity_cyl_bit z hz hcomm u v hu hv b] with x hadd hsmul hca hcb
    have hneg_simp : (-1 : ℂ) • z b u = -z b u := by simp
    rw [hneg_simp] at hsmul
    rw [hadd, hsmul, hca, hcb]
    dsimp only [χ]
    cases x a <;> cases x b <;> simp
  have hS_meas : ∀ a b : ℕ, MeasurableSet {x : CantorSpace | x a ≠ x b} := fun a b ↦ by
    have heq : {x : CantorSpace | x a ≠ x b} =
        {x : CantorSpace | (x a = true ∧ x b = false) ∨ (x a = false ∧ x b = true)} := by
      ext x; cases hxa : x a <;> cases hxb : x b <;> simp [hxa, hxb]
    rw [heq]
    have hm_t : ∀ i : ℕ, MeasurableSet {x : CantorSpace | x i = true} := fun i ↦
      measurableSet_eq_fun (continuous_apply i).measurable measurable_const
    have hm_f : ∀ i : ℕ, MeasurableSet {x : CantorSpace | x i = false} := fun i ↦
      measurableSet_eq_fun (continuous_apply i).measurable measurable_const
    exact ((hm_t a).inter (hm_f b)).union ((hm_f a).inter (hm_t b))
  have h_diff_meas : ∀ a b m : ℕ,
      cantorMeasure z hz hcomm (domWeightVec (H := H) m) {x : CantorSpace | x a ≠ x b} =
        ENNReal.ofReal (‖(z a - z b) (domWeightVec (H := H) m)‖ ^ 2) := fun a b m ↦ by
    let w : H := domWeightVec (H := H) m
    have : IsFiniteMeasure (cantorMeasure z hz hcomm w) :=
      isFiniteMeasure_cantorMeasure z hz hcomm w
    have hw : cantorMeasure z hz hcomm w ≪ μ := cantorMeasure_ac_domMeasure z hz hcomm w
    have hzab : cantorMeasure z hz hcomm ((z a - z b) w) ≪ μ :=
      cantorMeasure_ac_domMeasure z hz hcomm _
    have hcomm_ab : ∀ n, (z a - z b) * z n = z n * (z a - z b) := fun n ↦ by
      rw [sub_mul, mul_sub, hcomm a n, hcomm b n]
    have hadj_ab : ContinuousLinearMap.adjoint (z a - z b) = z a - z b := by
      rw [map_sub]
      change star (z a) - star (z b) = z a - z b
      rw [(hz a).isSelfAdjoint.star_eq, (hz b).isSelfAdjoint.star_eq]
    have hcomm_op := fiberDensity_comm_op z hz hcomm hzab hw (z a - z b) hcomm_ab
    rw [hadj_ab] at hcomm_op
    have h_ae : (fun x ↦ (Set.indicator {x : CantorSpace | x a ≠ x b}
        (fun _ ↦ (1 : ℝ)) x * cantorRealDensity z hz hcomm μ w x : ℂ)) =ᵐ[μ]
        (fun x ↦ (cantorRealDensity z hz hcomm μ ((z a - z b) w) x : ℂ)) := by
      filter_upwards [hcomm_op.symm, hsub_fib a b ((z a - z b) w) w hzab hw,
        hsub_fib a b w w hw hw, fiberDensity_self_eq z hz hcomm hzab,
        fiberDensity_self_eq z hz hcomm hw] with x h1 h2 h3 h4 h5
      rw [← h4, h1, h2, h3, h5]
      dsimp only [χ]
      cases hxa : x a <;> cases hxb : x b <;> simp [hxa, hxb]
    have hI_l : ∫ x in {x : CantorSpace | x a ≠ x b},
        cantorRealDensity z hz hcomm μ w x ∂μ =
        ∫ x, Set.indicator {x : CantorSpace | x a ≠ x b} (fun _ ↦ (1 : ℝ)) x *
          cantorRealDensity z hz hcomm μ w x ∂μ := by
      rw [← integral_indicator (hS_meas a b)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ {x : CantorSpace | x a ≠ x b} <;> simp [hx]
    have hI_r : ∫ x, cantorRealDensity z hz hcomm μ ((z a - z b) w) x ∂μ =
        ‖(z a - z b) w‖ ^ 2 := by
      have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
        (cantorCyl_zero Fin.elim0).symm
      rw [← setIntegral_univ, huniv,
        setIntegral_cantorRealDensity_cyl z hz hcomm ((z a - z b) w) hzab 0 Fin.elim0,
        cylProj_zero]
      change ‖(z a - z b) w‖ ^ 2 = ‖(z a - z b) w‖ ^ 2
      rfl
    have hI_eq : ∫ x, Set.indicator {x : CantorSpace | x a ≠ x b} (fun _ ↦ (1 : ℝ)) x *
        cantorRealDensity z hz hcomm μ w x ∂μ =
        ∫ x, cantorRealDensity z hz hcomm μ ((z a - z b) w) x ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [h_ae] with x hx
      rw [← Complex.ofReal_mul] at hx
      exact Complex.ofReal_inj.mp hx
    have hmeas_cm : (cantorMeasure z hz hcomm w {x : CantorSpace | x a ≠ x b}).toReal =
        ‖(z a - z b) w‖ ^ 2 := by
      have hint := setIntegral_toReal_rnDeriv_mul hw (f := fun _ ↦ (1 : ℝ)) (hS_meas a b)
      simp only [mul_one] at hint
      change ∫ x in {x : CantorSpace | x a ≠ x b}, cantorRealDensity z hz hcomm μ w x ∂μ =
        ∫ _ in {x : CantorSpace | x a ≠ x b}, (1 : ℝ) ∂cantorMeasure z hz hcomm w at hint
      rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at hint
      rw [← hint, hI_l, hI_eq, hI_r]
    have hfin : cantorMeasure z hz hcomm w {x : CantorSpace | x a ≠ x b} ≠ ⊤ :=
      (measure_lt_top _ _).ne
    rw [← ENNReal.ofReal_toReal hfin, hmeas_cm]
  have hμ_diff : ∀ a b : ℕ, μ {x : CantorSpace | x a ≠ x b} =
      ∑' m : ℕ,
        ENNReal.ofReal (‖(z a - z b) (domWeightVec (H := H) m)‖ ^ 2) := fun a b ↦ by
    dsimp only [μ, domMeasure]
    rw [Measure.sum_apply _ (hS_meas a b)]
    exact tsum_congr fun m ↦ h_diff_meas a b m
  have hμ_cauchy : ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ K : ℕ, ∀ i j : ℕ, K ≤ i → K ≤ j →
        μ {x : CantorSpace | x (nk i) ≠ x (nk j)} < ε := fun ε hε ↦ by
    obtain ⟨M, hM⟩ : ∃ M : ℕ, (∑' m : ℕ, if M ≤ m then
        ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1)) else 0) < ε / 2 := by
      have hfin_geom : ∑' m : ℕ, ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1)) ≠ ⊤ := by
        have hg : Summable (fun m : ℕ ↦ 4 * (4 : ℝ)⁻¹ ^ (m + 1)) :=
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
            (fun _ _ h ↦ Nat.succ.inj h)).mul_left 4
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hg]
        exact ENNReal.ofReal_ne_top
      obtain ⟨s, hs⟩ := ((tendsto_order.1
        (ENNReal.tendsto_tsum_compl_atTop_zero hfin_geom)).2 (ε / 2)
        (ENNReal.div_pos hε.ne' (by simp))).exists
      refine ⟨s.sup (· + 1), ?_⟩
      have hsub : {m : ℕ | s.sup (· + 1) ≤ m} ⊆ (s : Set ℕ)ᶜ := fun m hm hms ↦ by
        have hlt : m < s.sup (· + 1) :=
          Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Finset.le_sup (f := (· + 1)) hms)
        exact absurd hlt (not_lt.mpr hm)
      have hL : (∑' m : ℕ, if s.sup (· + 1) ≤ m then
            ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1)) else 0) =
          ∑' m : ℕ, ({m : ℕ | s.sup (· + 1) ≤ m} : Set ℕ).indicator
            (fun m ↦ ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1))) m := by
        refine tsum_congr fun m ↦ ?_
        split_ifs with hm
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]
      have hle_ind : (∑' m : ℕ, ({m : ℕ | s.sup (· + 1) ≤ m} : Set ℕ).indicator
            (fun m ↦ ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1))) m) ≤
          ∑' m : ℕ, ((s : Set ℕ)ᶜ).indicator
            (fun m ↦ ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1))) m := by
        refine tsum_le_tsum fun m ↦ ?_
        by_cases hm : m ∈ {m : ℕ | s.sup (· + 1) ≤ m}
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hsub hm)]
        · rw [Set.indicator_of_notMem hm]
          positivity
      rw [← tsum_subtype ((s : Set ℕ)ᶜ)
          (fun m ↦ ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1)))]
        at hle_ind
      exact (hL.trans_le hle_ind).trans_lt hs
    have hε_real : 0 < ((ε / 2).toReal) ∨ ε = ⊤ := by
      by_cases htop : ε = ⊤
      · right; exact htop
      · left
        exact ENNReal.toReal_pos (ENNReal.div_pos hε.ne' (by simp)).ne'
          (ENNReal.div_lt_top htop (by simp)).ne
    have hfin_K : ∃ K : ℕ, ∀ i j : ℕ, K ≤ i → K ≤ j →
        ∑ m ∈ Finset.range M,
          ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2) < ε / 2 := by
      by_cases hM0 : M = 0
      · subst hM0
        exact ⟨0, fun _ _ _ _ ↦ by
          rw [Finset.range_zero, Finset.sum_empty]
          exact ENNReal.div_pos hε.ne' (by simp)⟩
      rcases hε_real with hεr | rfl
      · have hδ : 0 < Real.sqrt (((ε / 2).toReal) / (2 * M)) / 2 := by positivity
        have hK_each : ∀ m ∈ Finset.range M, ∃ K : ℕ, ∀ i ≥ K,
            ‖z (nk i) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m)‖ <
              Real.sqrt (((ε / 2).toReal) / (2 * M)) / 2 := fun m _ ↦ by
          obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hnk (domWeightVec (H := H) m))
            (Real.sqrt (((ε / 2).toReal) / (2 * M)) / 2) hδ
          exact ⟨K, fun i hi ↦ by simpa [dist_eq_norm] using hK i hi⟩
        choose Km hKm using fun m : Finset.range M ↦ hK_each m.1 m.2
        let K := Finset.univ.sup (fun m : Finset.range M ↦ Km m)
        refine ⟨K, fun i j hi hj ↦ ?_⟩
        have hsum_real : ∑ m ∈ Finset.range M,
            ‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2 < (ε / 2).toReal := by
          have hterm : ∀ m ∈ Finset.range M,
              ‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2 <
                (ε / 2).toReal / M := fun m hm ↦ by
            have hiK : Km ⟨m, hm⟩ ≤ i := (Finset.le_sup (Finset.mem_univ _)).trans hi
            have hjK : Km ⟨m, hm⟩ ≤ j := (Finset.le_sup (Finset.mem_univ _)).trans hj
            have h1 := hKm ⟨m, hm⟩ i hiK
            have h2 := hKm ⟨m, hm⟩ j hjK
            have htri : ‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ <
                Real.sqrt (((ε / 2).toReal) / (2 * M)) := by
              have hsp : (z (nk i) - z (nk j)) (domWeightVec (H := H) m) =
                  (z (nk i) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m)) -
                  (z (nk j) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m)) := by
                simp only [sub_apply]; abel
              rw [hsp]
              calc ‖(z (nk i) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m)) -
                      (z (nk j) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m))‖
                  ≤ ‖z (nk i) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m)‖ +
                    ‖z (nk j) (domWeightVec (H := H) m) - p (domWeightVec (H := H) m)‖ :=
                    norm_sub_le _ _
                _ < Real.sqrt (((ε / 2).toReal) / (2 * M)) / 2 +
                    Real.sqrt (((ε / 2).toReal) / (2 * M)) / 2 := add_lt_add h1 h2
                _ = Real.sqrt (((ε / 2).toReal) / (2 * M)) := add_halves _
            have hsq := pow_lt_pow_left₀ htri (norm_nonneg _) two_ne_zero
            rw [Real.sq_sqrt (by positivity)] at hsq
            exact hsq.trans (by
              have hMpos : (0 : ℝ) < M := by positivity
              rw [div_lt_div_iff₀ (by positivity) hMpos]
              nlinarith)
          have hne_range : (Finset.range M).Nonempty := Finset.nonempty_range_iff.mpr hM0
          calc ∑ m ∈ Finset.range M, ‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2
              < ∑ _m ∈ Finset.range M, ((ε / 2).toReal / M) :=
                Finset.sum_lt_sum_of_nonempty hne_range hterm
            _ = (M : ℝ) * ((ε / 2).toReal / M) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            _ = (ε / 2).toReal := mul_div_cancel₀ _ (by positivity)
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
        refine (ENNReal.ofReal_lt_ofReal_iff hεr).mpr hsum_real |>.trans_le ?_
        exact ENNReal.ofReal_toReal_le
      · refine ⟨0, fun i j _ _ ↦ ?_⟩
        simp only [ENNReal.top_div, ENNReal.ofNat_ne_top, ↓reduceIte]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
    obtain ⟨K, hK⟩ := hfin_K
    refine ⟨K, fun i j hi hj ↦ ?_⟩
    rw [hμ_diff (nk i) (nk j)]
    have hsplit :
        (∑' m : ℕ,
          ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2)) =
        (∑ m ∈ Finset.range M,
          ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2)) +
        (∑' m : ℕ, if M ≤ m then
          ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2) else 0) := by
      rw [← sum_add_tsum_compl (f := fun m ↦
        ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2))
        (Finset.range M)]
      congr 1
      rw [tsum_subtype ((Finset.range M : Finset ℕ) : Set ℕ)ᶜ
        (fun m ↦ ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2))]
      refine tsum_congr fun m ↦ ?_
      have hm_iff : m ∈ ((Finset.range M : Finset ℕ) : Set ℕ)ᶜ ↔ M ≤ m := by
        simp
      by_cases hm : M ≤ m <;> simp [hm]
    have htail : (∑' m : ℕ, if M ≤ m then
          ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2) else 0) ≤
        (∑' m : ℕ, if M ≤ m then ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1)) else 0) := by
      refine tsum_le_tsum fun m ↦ ?_
      by_cases hm : M ≤ m
      · simp only [hm, ↓reduceIte]
        refine ENNReal.ofReal_le_ofReal ?_
        have hnorm : ‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ≤
            2 * ‖domWeightVec (H := H) m‖ := by
          have h1 := isStarProjection_norm_apply_le (z (nk i)) (hz (nk i))
            (domWeightVec (H := H) m)
          have h2 := isStarProjection_norm_apply_le (z (nk j)) (hz (nk j))
            (domWeightVec (H := H) m)
          change ‖z (nk i) (domWeightVec (H := H) m) -
            z (nk j) (domWeightVec (H := H) m)‖ ≤ _
          linarith [norm_sub_le (z (nk i) (domWeightVec (H := H) m))
            (z (nk j) (domWeightVec (H := H) m))]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        have hdw := pow_le_pow_left₀ (norm_nonneg _) (norm_domWeightVec_le (H := H) m) 2
        have h4 : ((2 : ℝ)⁻¹ ^ (m + 1)) ^ 2 = (4 : ℝ)⁻¹ ^ (m + 1) := by
          rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]; norm_num
        nlinarith
      · simp [hm]
    have hlt_sum : (∑ m ∈ Finset.range M,
          ENNReal.ofReal (‖(z (nk i) - z (nk j)) (domWeightVec (H := H) m)‖ ^ 2)) +
        (∑' m : ℕ, if M ≤ m then ENNReal.ofReal (4 * (4 : ℝ)⁻¹ ^ (m + 1)) else 0) <
        ε / 2 + ε / 2 := ENNReal.add_lt_add (hK i j hi hj) hM
    rw [hsplit]
    exact (add_le_add le_rfl htail).trans_lt (hlt_sum.trans_eq (ENNReal.add_halves ε))
  have hJ_ex : ∀ k : ℕ, ∃ J : ℕ, ∀ i ≥ J, ∀ j ≥ J,
      μ {x : CantorSpace | x (nk i) ≠ x (nk j)} < ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) :=
    fun k ↦ by
      obtain ⟨J, hJ⟩ :=
        hμ_cauchy (((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) (ENNReal.pow_pos (by simp) _)
      exact ⟨J, fun i hi j hj ↦ hJ i j hi hj⟩
  choose J₀ hJ₀ using hJ_ex
  let J : ℕ → ℕ := Nat.rec (J₀ 0) fun k Jk ↦ max (Jk + 1) (J₀ (k + 1))
  have hJ_mono : StrictMono J := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (J k)) (le_max_left _ _)
  have hJ_ge : ∀ k : ℕ, J₀ k ≤ J k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  have hA_sum :
      ∑' k : ℕ, μ {x : CantorSpace | x (nk (J (k + 1))) ≠ x (nk (J k))} ≠ ⊤ := by
    have hterm : ∀ k : ℕ, μ {x : CantorSpace | x (nk (J (k + 1))) ≠ x (nk (J k))} ≤
        ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := fun k ↦
      (hJ₀ k (J (k + 1)) ((hJ_ge k).trans (hJ_mono.monotone (Nat.le_succ k)))
        (J k) (hJ_ge k)).le
    have hfin : (∑' k : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) < ⊤ := by
      have heq2 : (fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (k + 1)) =
          fun k ↦ ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (k + 1)) := by
        ext k
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      have hs2 : Summable (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) := by
        simpa only [pow_succ'] using
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
      rw [heq2, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs2]
      exact ENNReal.ofReal_lt_top
    exact ((tsum_le_tsum hterm).trans_lt hfin).ne
  have h_ev_const : ∀ᵐ x ∂μ, ∃ K : ℕ, ∀ k ≥ K, x (nk (J k)) = x (nk (J K)) := by
    have hbc := ae_eventually_notMem hA_sum
    filter_upwards [hbc] with x hx
    rw [eventually_atTop] at hx
    obtain ⟨K, hK⟩ := hx
    refine ⟨K, fun k hk ↦ ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction d with
    | zero => rfl
    | succ d ih =>
        have hstep := hK (K + d) (Nat.le_add_right K d)
        simp only [not_not] at hstep
        rw [← add_assoc, hstep, ih (Nat.le_add_right K d)]
  let E : Set CantorSpace := ⋃ K : ℕ, ⋂ k ≥ K, {x : CantorSpace | x (nk (J k)) = true}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun K ↦ MeasurableSet.biInter (Set.to_countable _) fun k _ ↦
      measurableSet_eq_fun (continuous_apply (nk (J k))).measurable measurable_const
  refine ⟨E, hE_meas, fun u v ↦ ?_⟩
  have hu : cantorMeasure z hz hcomm u ≪ μ := cantorMeasure_ac_domMeasure z hz hcomm u
  have hv : cantorMeasure z hz hcomm v ≪ μ := cantorMeasure_ac_domMeasure z hz hcomm v
  have hpu : cantorMeasure z hz hcomm (p u) ≪ μ := cantorMeasure_ac_domMeasure z hz hcomm (p u)
  have hint_E : Integrable (fun x ↦ Set.indicator E (fun _ ↦ (1 : ℂ)) x *
      fiberDensity z hz hcomm μ u v x) μ := by
    have hE_ind : Measurable (fun x : CantorSpace ↦ Set.indicator E (fun _ ↦ (1 : ℂ)) x) :=
      measurable_const.indicator hE_meas
    refine ((integrable_fiberDensity z hz hcomm hu hv).bdd_mul (c := 1)
      (hE_ind.aestronglyMeasurable (μ := μ)) (Eventually.of_forall fun x ↦ ?_))
    by_cases hx : x ∈ E <;> simp [hx]
  refine ae_eq_of_forall_cantorCyl_setIntegral_eq
    (integrable_fiberDensity z hz hcomm hpu hv) hint_E fun m b ↦ ?_
  have hdiff_int (k : ℕ) :
      ‖∫ x in cantorCyl m b, (fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
        fiberDensity z hz hcomm μ (p u) v x) ∂μ‖ ≤
        ‖z (nk (J k)) u - p u‖ * ‖v‖ := by
    have hzk_u : cantorMeasure z hz hcomm (z (nk (J k)) u) ≪ μ :=
      cantorMeasure_ac_domMeasure z hz hcomm _
    have h1 : Integrable (fiberDensity z hz hcomm μ (z (nk (J k)) u) v) μ :=
      integrable_fiberDensity z hz hcomm hzk_u hv
    have h2 : Integrable (fiberDensity z hz hcomm μ (p u) v) μ :=
      integrable_fiberDensity z hz hcomm hpu hv
    have hsub : fiberDensity z hz hcomm μ (z (nk (J k)) u - p u) v =ᵐ[μ]
        fun x ↦ fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
          fiberDensity z hz hcomm μ (p u) v x := by
      have hneg : cantorMeasure z hz hcomm (-p u) ≪ μ := by
        simpa using (cantorMeasure_ac_smul z hz hcomm (-1 : ℂ)
          Measure.AbsolutelyContinuous.rfl).trans hpu
      filter_upwards [fiberDensity_add_left z hz hcomm hzk_u hneg hv,
        fiberDensity_smul_left z hz hcomm (-1 : ℂ) hpu hv] with x ha hs
      simp only [sub_eq_add_neg, ha]
      have hns : (-1 : ℂ) • p u = -p u := by simp
      rw [hns] at hs
      rw [hs]
      simp
    have hnorm_sub : ∫ x, ‖fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
        fiberDensity z hz hcomm μ (p u) v x‖ ∂μ ≤ ‖z (nk (J k)) u - p u‖ * ‖v‖ := by
      rw [integral_congr_ae
        (Filter.EventuallyEq.symm (hsub.mono fun x hx ↦ congrArg norm hx))]
      exact integral_norm_fiberDensity_le z hz hcomm
        (cantorMeasure_ac_domMeasure z hz hcomm _) hv
    calc ‖∫ x in cantorCyl m b, (fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
            fiberDensity z hz hcomm μ (p u) v x) ∂μ‖
        ≤ ∫ x in cantorCyl m b, ‖fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
            fiberDensity z hz hcomm μ (p u) v x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
            fiberDensity z hz hcomm μ (p u) v x‖ ∂μ :=
          setIntegral_le_integral (h1.sub h2).norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
      _ ≤ ‖z (nk (J k)) u - p u‖ * ‖v‖ := hnorm_sub
  have hLHS : Tendsto (fun k ↦ ∫ x in cantorCyl m b,
      fiberDensity z hz hcomm μ (z (nk (J k)) u) v x ∂μ) atTop
      (𝓝 (∫ x in cantorCyl m b, fiberDensity z hz hcomm μ (p u) v x ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    by_cases hv0 : ‖v‖ = 0
    · refine ⟨0, fun k _ ↦ ?_⟩
      have hzk_u : cantorMeasure z hz hcomm (z (nk (J k)) u) ≪ μ :=
        cantorMeasure_ac_domMeasure z hz hcomm _
      rw [dist_eq_norm, ← integral_sub
        (integrable_fiberDensity z hz hcomm hzk_u hv).integrableOn
        (integrable_fiberDensity z hz hcomm hpu hv).integrableOn]
      have hdi := hdiff_int k
      rw [hv0, mul_zero] at hdi
      exact hdi.trans_lt hε
    · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      have htend_u : Tendsto (fun k ↦ z (nk (J k)) u) atTop (𝓝 (p u)) :=
        (hnk u).comp hJ_mono.tendsto_atTop
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend_u (ε / (2 * ‖v‖)) (by positivity)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hzk_u : cantorMeasure z hz hcomm (z (nk (J k)) u) ≪ μ :=
        cantorMeasure_ac_domMeasure z hz hcomm _
      rw [dist_eq_norm, ← integral_sub
        (integrable_fiberDensity z hz hcomm hzk_u hv).integrableOn
        (integrable_fiberDensity z hz hcomm hpu hv).integrableOn]
      have hku : ‖z (nk (J k)) u - p u‖ < ε / (2 * ‖v‖) := by
        simpa [dist_eq_norm] using hK k hk
      calc ‖∫ x in cantorCyl m b, (fiberDensity z hz hcomm μ (z (nk (J k)) u) v x -
              fiberDensity z hz hcomm μ (p u) v x) ∂μ‖
          ≤ ‖z (nk (J k)) u - p u‖ * ‖v‖ := hdiff_int k
        _ < (ε / (2 * ‖v‖)) * ‖v‖ := mul_lt_mul_of_pos_right hku hv_pos
        _ = ε / 2 := by field_simp [hv0]
        _ < ε := by linarith
  have hRHS : Tendsto (fun k ↦ ∫ x in cantorCyl m b,
      (if x (nk (J k)) then (1 : ℂ) else 0) * fiberDensity z hz hcomm μ u v x ∂μ) atTop
      (𝓝 (∫ x in cantorCyl m b,
        Set.indicator E (fun _ ↦ (1 : ℂ)) x * fiberDensity z hz hcomm μ u v x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x ↦ ‖fiberDensity z hz hcomm μ u v x‖)
      (fun k ↦ (((Measurable.ite (measurableSet_eq_fun
        (continuous_apply (nk (J k))).measurable measurable_const)
        measurable_const measurable_const).aestronglyMeasurable.mul
        (integrable_fiberDensity z hz hcomm hu hv).aestronglyMeasurable)).restrict)
      (integrable_fiberDensity z hz hcomm hu hv).norm.integrableOn
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [norm_mul]; cases x (nk (J k)) <;> simp)
      ?_
    rw [ae_restrict_iff' (isClopen_cantorCyl m b).2.measurableSet]
    filter_upwards [h_ev_const] with x ⟨K, hK⟩ _
    have hbit : ∀ k ≥ K, (if x (nk (J k)) then (1 : ℂ) else 0) =
        Set.indicator E (fun _ ↦ (1 : ℂ)) x := fun k hk ↦ by
      cases hxK : x (nk (J K))
      · have hnotE : x ∉ E := by
          intro hxE
          obtain ⟨K', hK'⟩ := Set.mem_iUnion.mp hxE
          have hk' : x (nk (J (max K K'))) = true := by
            have h1 := Set.mem_iInter.mp hK' (max K K')
            exact Set.mem_iInter.mp h1 (le_max_right K K')
          have hk'' := hK (max K K') (le_max_left K K')
          rw [hk'', hxK] at hk'
          cases hk'
        have hxk := hK k hk
        rw [hxK] at hxk
        simp [hxk, hnotE]
      · have hxE : x ∈ E := Set.mem_iUnion.mpr
          ⟨K, Set.mem_iInter.mpr fun k' ↦ Set.mem_iInter.mpr fun hk' ↦ by
            change x (nk (J k')) = true
            rw [hK k' hk', hxK]⟩
        have hxk := hK k hk
        rw [hxK] at hxk
        simp [hxk, hxE]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    rw [hbit k hk]
  have heq_seq : ∀ k : ℕ,
      ∫ x in cantorCyl m b, fiberDensity z hz hcomm μ (z (nk (J k)) u) v x ∂μ =
        ∫ x in cantorCyl m b, (if x (nk (J k)) then (1 : ℂ) else 0) *
          fiberDensity z hz hcomm μ u v x ∂μ := fun k ↦
    setIntegral_congr_ae (isClopen_cantorCyl m b).2.measurableSet
      ((fiberDensity_cyl_bit z hz hcomm u v hu hv (nk (J k))).mono fun x hx _ ↦ hx)
  exact tendsto_nhds_unique hLHS (hRHS.congr fun k ↦ (heq_seq k).symm)

end FactorDisintegration

end VonNeumannAlgebra
