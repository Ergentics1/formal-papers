module

public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.UniformOn
public import PaperLib.Combinatorics.SimpleGraph.LabeledConnected

import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Binomial and Uniform Erdős–Rényi Random Graph Models

This module constructs the foundational binomial and uniform Erdős–Rényi random graph probability
measures on `SimpleGraph V`:

1. **Arbitrary-vertex binomial random graph measure**: pushforward
   `SimpleGraph.binomialRandomMeasure` of `setBer(Sym2.diagSetᶜ, p)` along
   `SimpleGraph.fromEdgeSet` over any vertex type `V`, agreeing with Mathlib's
   `SimpleGraph.binomialRandom V p` (`G(V, p)`) when `[Countable V]`, together with boundary Dirac
   laws at `p = 0`, `p = 1`, and `[Subsingleton V]`.
2. **Uniform `m`-edge Erdős–Rényi model**: finite-vertex `m`-edge fiber cardinality
   `((Fintype.card V).choose 2).choose m`, the uniform measure `SimpleGraph.uniformRandom V m`,
   exact `ℝ≥0∞` and real event and singleton formulas, and Dirac boundary laws at `m = 0` and
   `m = (Fintype.card V).choose 2` (re-exporting `SimpleGraph.natCard_simpleGraph` from
   `PaperLib.Combinatorics.SimpleGraph.LabeledConnected`).

## Main declarations

- `SimpleGraph.binomialRandomMeasure`, `SimpleGraph.binomialRandomMeasure_def`,
  `SimpleGraph.binomialRandomMeasure_apply`,
  `SimpleGraph.instIsProbabilityMeasureBinomialRandomMeasure`,
  `SimpleGraph.binomialRandomMeasure_eq_binomialRandom`,
  `SimpleGraph.binomialRandomMeasure_zero`, `SimpleGraph.binomialRandomMeasure_one`,
  `SimpleGraph.binomialRandomMeasure_of_subsingleton`,
  `SimpleGraph.binomialRandom_of_subsingleton`: arbitrary-vertex binomial random graph law and
  degenerate boundary laws.
- `SimpleGraph.uniformRandom`, `SimpleGraph.uniformRandom_def`,
  `SimpleGraph.natCard_edgeSet_ncard_eq`, `SimpleGraph.ncard_setOf_edgeSet_ncard_eq`,
  `SimpleGraph.isProbabilityMeasure_uniformRandom`, `SimpleGraph.uniformRandom_eq_zero_of_lt`,
  `SimpleGraph.uniformRandom_apply`, `SimpleGraph.uniformRandom_real_apply`,
  `SimpleGraph.uniformRandom_singleton`, `SimpleGraph.uniformRandom_real_singleton`,
  `SimpleGraph.uniformRandom_zero`, `SimpleGraph.uniformRandom_choose_two`: finite-vertex fiber
  cardinalities and the uniform `m`-edge Erdős–Rényi random graph law.
-/

@[expose] public section

namespace SimpleGraph

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

private lemma countable_sym2 (V : Type*) [Countable V] : Countable (Sym2 V) :=
  Function.Surjective.countable (Quot.exists_rep (α := V × V) (r := Sym2.Rel V))

private lemma card_filter_not_isDiag (V : Type*) [Fintype V] [DecidableEq V] :
    #((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)) = (Fintype.card V).choose 2 := by
  rw [← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag))
    (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp), Sym2.card_subtype_not_diag]

/-! ### 1. Binomial and uniform random graph models -/

section Models

/-- The binomial random graph probability measure on `SimpleGraph V` for an arbitrary (possibly
uncountable) vertex type `V` and edge probability `p : unitInterval`, defined as the pushforward of
`setBer(Sym2.diagSetᶜ, p)` along `SimpleGraph.fromEdgeSet`. On countable vertex types this
coincides with Mathlib's `SimpleGraph.binomialRandom V p` (`G(V, p)`). -/
noncomputable def binomialRandomMeasure (V : Type*) (p : unitInterval) :
    Measure (SimpleGraph V) :=
  setBer(Sym2.diagSetᶜ, p).map fromEdgeSet

/-- Definitional unfolding of `SimpleGraph.binomialRandomMeasure`. -/
theorem binomialRandomMeasure_def (V : Type*) (p : unitInterval) :
    binomialRandomMeasure V p = setBer(Sym2.diagSetᶜ, p).map fromEdgeSet := rfl

/-- Evaluation of `binomialRandomMeasure V p` on a measurable graph property `S`. -/
theorem binomialRandomMeasure_apply {V : Type*} (p : unitInterval) {S : Set (SimpleGraph V)}
    (hS : MeasurableSet S) :
    binomialRandomMeasure V p S = setBer(Sym2.diagSetᶜ, p) (fromEdgeSet ⁻¹' S) :=
  Measure.map_apply measurable_fromEdgeSet hS

/-- `binomialRandomMeasure V p` is a probability measure over any vertex type `V`. -/
instance instIsProbabilityMeasureBinomialRandomMeasure (V : Type*) (p : unitInterval) :
    IsProbabilityMeasure (binomialRandomMeasure V p) :=
  ⟨by rw [binomialRandomMeasure_def, Measure.map_apply measurable_fromEdgeSet .univ,
        Set.preimage_univ, measure_univ]⟩

/-- On a countable vertex type `V`, `binomialRandomMeasure V p` coincides with Mathlib's
`SimpleGraph.binomialRandom V p` (`G(V, p)`). -/
theorem binomialRandomMeasure_eq_binomialRandom (V : Type*) [Countable V] (p : unitInterval) :
    binomialRandomMeasure V p = G(V, p) :=
  (binomialRandom_eq_map V p).symm

/-- At `p = 0`, `binomialRandomMeasure V 0` is the Dirac point mass at the edgeless graph `⊥`. -/
@[simp, grind =]
theorem binomialRandomMeasure_zero (V : Type*) :
    binomialRandomMeasure V 0 = Measure.dirac ⊥ := by
  simp [binomialRandomMeasure_def]

/-- At `p = 1`, `binomialRandomMeasure V 1` is the Dirac point mass at the complete graph `⊤`. -/
@[simp, grind =]
theorem binomialRandomMeasure_one (V : Type*) :
    binomialRandomMeasure V 1 = Measure.dirac ⊤ := by
  simp [binomialRandomMeasure_def]

/-- When `V` has at most one vertex (`[Subsingleton V]`), `binomialRandomMeasure V p` is the Dirac
point mass at `⊥` for all `p : unitInterval`. -/
@[simp]
theorem binomialRandomMeasure_of_subsingleton (V : Type*) [Subsingleton V] (p : unitInterval) :
    binomialRandomMeasure V p = Measure.dirac ⊥ := by
  have : Countable (Sym2 V) := countable_sym2 V
  have hempty : (Sym2.diagSetᶜ : Set (Sym2 V)) = ∅ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp [Subsingleton.elim u v]
  rw [binomialRandomMeasure_def, hempty, setBernoulli_empty,
    Measure.map_dirac' measurable_fromEdgeSet, fromEdgeSet_empty]

/-- When `V` has at most one vertex (`[Subsingleton V]`), Mathlib's `G(V, p)` is the Dirac point
mass at `⊥` for all `p : unitInterval`. -/
@[simp]
theorem binomialRandom_of_subsingleton (V : Type*) [Subsingleton V] (p : unitInterval) :
    G(V, p) = Measure.dirac ⊥ := by
  rw [← binomialRandomMeasure_eq_binomialRandom, binomialRandomMeasure_of_subsingleton]

/-- The uniform `m`-edge Erdős–Rényi random graph measure on `SimpleGraph V`, defined as the
uniform probability measure `ProbabilityTheory.uniformOn` supported on
`{G : SimpleGraph V | G.edgeSet.ncard = m}`. -/
noncomputable def uniformRandom (V : Type*) (m : ℕ) : Measure (SimpleGraph V) :=
  ProbabilityTheory.uniformOn {G : SimpleGraph V | G.edgeSet.ncard = m}

/-- Definitional unfolding of `SimpleGraph.uniformRandom`. -/
theorem uniformRandom_def (V : Type*) (m : ℕ) :
    uniformRandom V m = ProbabilityTheory.uniformOn {G : SimpleGraph V | G.edgeSet.ncard = m} := rfl

private noncomputable def edgeCountEquivPowersetCard (V : Type*) [Fintype V] [DecidableEq V]
    (m : ℕ) :
    {G : SimpleGraph V // G.edgeSet.ncard = m} ≃
      ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)).powersetCard m where
  toFun G := ⟨(G.1.edgeSet.toFinite).toFinset, Finset.mem_powersetCard.mpr ⟨fun e he ↦ by
    simpa using G.1.not_isDiag_of_mem_edgeSet ((Set.Finite.mem_toFinset _).mp he), by
    rw [← Set.ncard_eq_toFinset_card G.1.edgeSet G.1.edgeSet.toFinite, G.2]⟩⟩
  invFun E := ⟨fromEdgeSet (E.1 : Set (Sym2 V)), by
    have hdisj : Disjoint (E.1 : Set (Sym2 V)) Sym2.diagSet := by
      rw [Set.disjoint_left]
      intro e he
      exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp E.2).1 he)).2
    rw [edgeSet_fromEdgeSet, hdisj.sdiff_eq_left, Set.ncard_coe_finset,
      (Finset.mem_powersetCard.mp E.2).2]⟩
  left_inv G := Subtype.ext (by simp)
  right_inv E := Subtype.ext <| by
    ext e
    simp only [Set.Finite.mem_toFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    simpa using (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp E.2).1 he)).2

/-- On a finite vertex type `V`, the subtype `{G : SimpleGraph V // G.edgeSet.ncard = m}` of
`m`-edge simple graphs has cardinality `((Fintype.card V).choose 2).choose m`. -/
theorem natCard_edgeSet_ncard_eq {V : Type*} [Fintype V] (m : ℕ) :
    Nat.card {G : SimpleGraph V // G.edgeSet.ncard = m} =
      ((Fintype.card V).choose 2).choose m := by
  classical
  let U : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hU : #U = (Fintype.card V).choose 2 := card_filter_not_isDiag V
  rw [Nat.card_congr (edgeCountEquivPowersetCard V m), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, hU]

/-- On a finite vertex type `V`, the fiber `{G : SimpleGraph V | G.edgeSet.ncard = m}` has `ncard`
equal to `((Fintype.card V).choose 2).choose m`. -/
@[simp]
theorem ncard_setOf_edgeSet_ncard_eq {V : Type*} [Fintype V] (m : ℕ) :
    {G : SimpleGraph V | G.edgeSet.ncard = m}.ncard = ((Fintype.card V).choose 2).choose m := by
  rw [← Nat.card_coe_set_eq]
  exact natCard_edgeSet_ncard_eq m

private lemma edgeSet_ncard_le_choose_two {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard ≤ (Fintype.card V).choose 2 := by
  classical
  have htop : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  rw [← htop]
  exact Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)

/-- Whenever `m ≤ (Fintype.card V).choose 2`, `uniformRandom V m` is a probability measure. -/
theorem isProbabilityMeasure_uniformRandom {V : Type*} [Fintype V] {m : ℕ}
    (hm : m ≤ (Fintype.card V).choose 2) :
    IsProbabilityMeasure (uniformRandom V m) := by
  classical
  have hfin : {G : SimpleGraph V | G.edgeSet.ncard = m}.Finite := Set.toFinite _
  have hne : {G : SimpleGraph V | G.edgeSet.ncard = m}.Nonempty := by
    rw [← Set.ncard_pos hfin, ncard_setOf_edgeSet_ncard_eq]
    exact Nat.choose_pos hm
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn hfin hne

/-- When `(Fintype.card V).choose 2 < m`, the `m`-edge fiber is empty and
`uniformRandom V m = 0`. -/
theorem uniformRandom_eq_zero_of_lt {V : Type*} [Fintype V] {m : ℕ}
    (hm : (Fintype.card V).choose 2 < m) :
    uniformRandom V m = 0 := by
  have hempty : {G : SimpleGraph V | G.edgeSet.ncard = m} = ∅ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact ((edgeSet_ncard_le_choose_two G).trans_lt hm).ne
  simp [uniformRandom_def, hempty]

/-- Exact `ℝ≥0∞` event probability under `uniformRandom V m` on a finite vertex type `V`. -/
theorem uniformRandom_apply {V : Type*} [Fintype V] (m : ℕ) (A : Set (SimpleGraph V)) :
    uniformRandom V m A =
      ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ≥0∞) /
        (((Fintype.card V).choose 2).choose m : ℝ≥0∞) := by
  classical
  by_cases hm : m ≤ (Fintype.card V).choose 2
  · let S : Set (SimpleGraph V) := {G | G.edgeSet.ncard = m}
    have hfinS : S.Finite := Set.toFinite S
    have hfinA : A.Finite := Set.toFinite A
    have hfinSA : (S ∩ A).Finite := hfinS.inter_of_left A
    have hinter : #(hfinS.toFinset ∩ hfinA.toFinset) = {G ∈ A | G.edgeSet.ncard = m}.ncard := by
      have htf : hfinS.toFinset ∩ hfinA.toFinset = hfinSA.toFinset :=
        (Set.Finite.toFinset_inter hfinS hfinA (h := hfinSA)).symm
      rw [htf, ← Set.ncard_eq_toFinset_card (S ∩ A) hfinSA]
      congr 1; ext G; simp [S, and_comm]
    have hcardS : #hfinS.toFinset = ((Fintype.card V).choose 2).choose m := by
      rw [← Set.ncard_eq_toFinset_card S hfinS, ncard_setOf_edgeSet_ncard_eq]
    rw [uniformRandom_def]
    change ProbabilityTheory.uniformOn S A = _
    conv_lhs => rw [← Set.Finite.coe_toFinset hfinS, ← Set.Finite.coe_toFinset hfinA]
    rw [ProbabilityTheory.uniformOn_apply_finset, hinter, hcardS]
  · rw [uniformRandom_eq_zero_of_lt (lt_of_not_ge hm), Nat.choose_eq_zero_of_lt (lt_of_not_ge hm)]
    have hempty : {G ∈ A | G.edgeSet.ncard = m} = ∅ := by
      ext G
      simp only [Set.mem_sep_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hG
      exact hm (hG ▸ edgeSet_ncard_le_choose_two G)
    simp [hempty]

/-- Exact real event probability under `uniformRandom V m` on a finite vertex type `V`. -/
theorem uniformRandom_real_apply {V : Type*} [Fintype V] (m : ℕ) (A : Set (SimpleGraph V)) :
    (uniformRandom V m).real A =
      ({G ∈ A | G.edgeSet.ncard = m}.ncard : ℝ) /
        (((Fintype.card V).choose 2).choose m : ℝ) := by
  rw [measureReal_def, uniformRandom_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]

/-- Singleton `ℝ≥0∞` point mass of `uniformRandom V m` at `G₀ : SimpleGraph V`. -/
@[simp]
theorem uniformRandom_singleton {V : Type*} [Fintype V] (m : ℕ) (G₀ : SimpleGraph V) :
    uniformRandom V m {G₀} =
      if G₀.edgeSet.ncard = m then ((((Fintype.card V).choose 2).choose m : ℝ≥0∞))⁻¹ else 0 := by
  rw [uniformRandom_apply]
  split_ifs with hG
  · have heq : {G ∈ ({G₀} : Set (SimpleGraph V)) | G.edgeSet.ncard = m} = {G₀} := by
      ext G; simp +contextual [hG]
    rw [heq, Set.ncard_singleton, Nat.cast_one, one_div]
  · have heq : {G ∈ ({G₀} : Set (SimpleGraph V)) | G.edgeSet.ncard = m} = ∅ := by
      ext G; simp +contextual [hG]
    rw [heq, Set.ncard_empty, Nat.cast_zero, ENNReal.zero_div]

/-- Singleton real point mass of `uniformRandom V m` at `G₀ : SimpleGraph V`. -/
@[simp]
theorem uniformRandom_real_singleton {V : Type*} [Fintype V] (m : ℕ) (G₀ : SimpleGraph V) :
    (uniformRandom V m).real {G₀} =
      if G₀.edgeSet.ncard = m then ((((Fintype.card V).choose 2).choose m : ℝ))⁻¹ else 0 := by
  rw [measureReal_def, uniformRandom_singleton]
  split_ifs <;> simp

private lemma uniformOn_singleton_eq_dirac {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (ω : Ω) :
    ProbabilityTheory.uniformOn {ω} = Measure.dirac ω := by
  classical
  ext t ht
  rw [ProbabilityTheory.uniformOn_singleton, Measure.dirac_apply' _ ht, Set.indicator_apply]
  simp

/-- At `m = 0` on a finite vertex type `V`, `uniformRandom V 0` is the Dirac mass at `⊥`. -/
@[simp, grind =]
theorem uniformRandom_zero (V : Type*) [Finite V] :
    uniformRandom V 0 = Measure.dirac ⊥ := by
  have heq : {G : SimpleGraph V | G.edgeSet.ncard = 0} = {⊥} := by
    ext G
    simp [Set.not_infinite.mpr G.edgeSet.toFinite]
  rw [uniformRandom_def, heq, uniformOn_singleton_eq_dirac]

/-- At `m = (Fintype.card V).choose 2`, `uniformRandom V ((Fintype.card V).choose 2)` is the Dirac
mass at the complete graph `⊤`. -/
@[simp]
theorem uniformRandom_choose_two (V : Type*) [Fintype V] :
    uniformRandom V ((Fintype.card V).choose 2) = Measure.dirac ⊤ := by
  classical
  have htop : (Sym2.diagSetᶜ : Set (Sym2 V)).ncard = (Fintype.card V).choose 2 := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
  have heq : {G : SimpleGraph V | G.edgeSet.ncard = (Fintype.card V).choose 2} = {⊤} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← edgeSet_inj, edgeSet_top]
    refine ⟨fun hcard ↦ Set.eq_of_subset_of_ncard_le G.edgeSet_subset_compl_diagSet
      (htop.trans hcard.symm).le (Set.toFinite _), fun h ↦ h ▸ htop⟩
  rw [uniformRandom_def, heq, uniformOn_singleton_eq_dirac]

end Models

end SimpleGraph
