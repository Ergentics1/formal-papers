module

public import PaperLib.Combinatorics.Hypergraph.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Vertex Covers, Matchings, LP Rounding, and Murakami–Uno Minimal Transversals

This module develops vertex covers (transversals / hitting sets), weak and strong independent sets,
matchings, inclusion-maximal matchings, fractional linear-programming vertex-cover relaxations,
threshold rounding, and the Murakami–Uno critical-hyperedge characterization of inclusion-minimal
transversals for undirected set-based hypergraphs (`Hypergraph V`).

## Main declarations

- `Hypergraph.IsVertexCover`, `Hypergraph.IsWeakIndep`, `Hypergraph.IsStrongIndep`,
  `Hypergraph.vertexCoverNum`: vertex covers, weak independent sets (containing no hyperedge),
  strong independent sets (intersecting every hyperedge in at most one vertex), and the extended
  vertex-cover number `τ(H) : ℕ∞`.
- `Hypergraph.IsMatching`, `Hypergraph.IsMaximalMatching`, `Hypergraph.matchingNum`:
  pairwise-disjoint hyperedge matchings, inclusion-maximal matchings, and the extended matching
  number `ν(H) : ℕ∞`.
- `Hypergraph.IsFracVertexCover`, `Hypergraph.fracVertexCoverCost`,
  `Hypergraph.thresholdCover`: fractional vertex covers on finite ground types, their total weight,
  and `1/r`-threshold rounding sets.
- `Hypergraph.isStrongIndep_iff_primalGraph_isIndepSet`,
  `Hypergraph.IsStrongIndep.isWeakIndep`,
  `Hypergraph.IsUniform.isStrongIndep_iff_isWeakIndep`,
  `Hypergraph.isVertexCover_compl_iff_isWeakIndep`,
  `Hypergraph.isWeakIndep_compl_iff_isVertexCover`,
  `Hypergraph.isVertexCover_compl_iff_isStrongIndep_of_isUniform_two`,
  `Hypergraph.isStrongIndep_compl_iff_isVertexCover_of_isUniform_two`,
  `Hypergraph.exists_isVertexCover_iff_hasNonemptyEdges`,
  `Hypergraph.IsMatching.encard_le_of_isVertexCover`,
  `Hypergraph.matchingNum_le_vertexCoverNum`,
  `Hypergraph.IsMaximalMatching.isVertexCover_sUnion`,
  `Hypergraph.IsMaximalMatching.vertexCoverNum_le_mul_encard`,
  `Hypergraph.IsMatching.ncard_le_fracVertexCoverCost`,
  `Hypergraph.IsFracVertexCover.isVertexCover_thresholdCover`,
  `Hypergraph.IsFracVertexCover.ncard_thresholdCover_le`: strong/weak independence comparisons,
  complement duality, weak matching-cover duality, maximal-matching `r`-approximation, fractional
  LP weak duality, and `1/r`-threshold rounding bounds.
- `Hypergraph.IsMinimalVertexCover`, `Hypergraph.critEdges`,
  `Hypergraph.SatisfiesMurakamiUno`,
  `Hypergraph.isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno`,
  `Hypergraph.IsVertexCover.exists_isMinimalVertexCover_subset`,
  `Hypergraph.starHypergraphFinThree`: inclusion-minimal vertex covers, Murakami–Uno critical
  hyperedges, the Murakami–Uno minimality characterization, finite shrinking and antichain
  upper-closure duality, and strict separation witnesses on `Fin 3`.
-/

@[expose] public section

open scoped Finset

namespace Hypergraph

section Definitions

variable {V : Type*}

/-- A subset `T : Set V` is a *vertex cover* (or *transversal* / *hitting set*) of `H` if every
hyperedge `e ∈ E(H)` has nonempty intersection with `T`. -/
def IsVertexCover (H : Hypergraph V) (T : Set V) : Prop :=
  ∀ e ∈ E(H), (e ∩ T).Nonempty

/-- Definitional unfolding of `Hypergraph.IsVertexCover`. -/
lemma isVertexCover_def (H : Hypergraph V) (T : Set V) :
    H.IsVertexCover T ↔ ∀ e ∈ E(H), (e ∩ T).Nonempty := Iff.rfl

/-- Characterization of `Hypergraph.IsVertexCover` via nonempty intersection with every
hyperedge. -/
@[grind =]
theorem isVertexCover_iff {H : Hypergraph V} {T : Set V} :
    H.IsVertexCover T ↔ ∀ e ∈ E(H), (e ∩ T).Nonempty := Iff.rfl

/-- Every vertex subset `T` is vacuously a vertex cover of the empty hypergraph `⊥`. -/
@[simp]
theorem bot_isVertexCover (T : Set V) : (⊥ : Hypergraph V).IsVertexCover T := by
  simp [isVertexCover_iff]

/-- Every vertex subset `T` is vacuously a vertex cover of `trivialOn s`. -/
@[simp]
theorem trivialOn_isVertexCover (s T : Set V) : (trivialOn s).IsVertexCover T := by
  simp [isVertexCover_iff]

/-- Vertex covers are upward-closed under set inclusion. -/
theorem IsVertexCover.mono {H : Hypergraph V} {T T' : Set V} (hT : H.IsVertexCover T)
    (hTT' : T ⊆ T') : H.IsVertexCover T' :=
  fun e he ↦ (hT e he).mono (Set.inter_subset_inter_right e hTT')

/-- Restricting any vertex cover `T` to `V(H)` preserves the vertex-cover property. -/
theorem IsVertexCover.inter_vertexSet {H : Hypergraph V} {T : Set V} (hT : H.IsVertexCover T) :
    H.IsVertexCover (T ∩ V(H)) := by
  intro e he
  have heq : e ∩ (T ∩ V(H)) = e ∩ T := by
    ext x
    simp only [Set.mem_inter_iff]
    exact ⟨fun ⟨hx, hxT, _⟩ ↦ ⟨hx, hxT⟩,
      fun ⟨hx, hxT⟩ ↦ ⟨hx, hxT, H.mem_vertexSet_of_mem_edgeSet he hx⟩⟩
  rw [heq]
  exact hT e he

/-- A subset `I : Set V` is a *weak independent set* (or *independent set* / *stable set*) of `H`
if no hyperedge `e ∈ E(H)` is contained in `I`. -/
def IsWeakIndep (H : Hypergraph V) (I : Set V) : Prop :=
  ∀ e ∈ E(H), ¬ e ⊆ I

/-- Definitional unfolding of `Hypergraph.IsWeakIndep`. -/
lemma isWeakIndep_def (H : Hypergraph V) (I : Set V) :
    H.IsWeakIndep I ↔ ∀ e ∈ E(H), ¬ e ⊆ I := Iff.rfl

/-- Characterization of `Hypergraph.IsWeakIndep` via containing no hyperedge of `H`. -/
@[grind =]
theorem isWeakIndep_iff {H : Hypergraph V} {I : Set V} :
    H.IsWeakIndep I ↔ ∀ e ∈ E(H), ¬ e ⊆ I := Iff.rfl

/-- Every vertex subset `I` is vacuously a weak independent set of the empty hypergraph `⊥`. -/
@[simp]
theorem bot_isWeakIndep (I : Set V) : (⊥ : Hypergraph V).IsWeakIndep I := by
  simp [isWeakIndep_iff]

/-- Every vertex subset `I` is vacuously a weak independent set of `trivialOn s`. -/
@[simp]
theorem trivialOn_isWeakIndep (s I : Set V) : (trivialOn s).IsWeakIndep I := by
  simp [isWeakIndep_iff]

/-- Weak independent sets are downward-closed under set inclusion. -/
theorem IsWeakIndep.anti {H : Hypergraph V} {I I' : Set V} (hsub : I' ⊆ I)
    (hI : H.IsWeakIndep I) : H.IsWeakIndep I' :=
  fun e he heI' ↦ hI e he (heI'.trans hsub)

/-- A subset `I : Set V` is a *strong independent set* (or *strongly stable set*) of `H` if every
hyperedge `e ∈ E(H)` intersects `I` in at most one vertex (`(e ∩ I).Subsingleton`). -/
def IsStrongIndep (H : Hypergraph V) (I : Set V) : Prop :=
  ∀ e ∈ E(H), (e ∩ I).Subsingleton

/-- Definitional unfolding of `Hypergraph.IsStrongIndep`. -/
lemma isStrongIndep_def (H : Hypergraph V) (I : Set V) :
    H.IsStrongIndep I ↔ ∀ e ∈ E(H), (e ∩ I).Subsingleton := Iff.rfl

/-- Characterization of `Hypergraph.IsStrongIndep` via subsingleton intersection with every
hyperedge of `H`. -/
@[grind =]
theorem isStrongIndep_iff {H : Hypergraph V} {I : Set V} :
    H.IsStrongIndep I ↔ ∀ e ∈ E(H), (e ∩ I).Subsingleton := Iff.rfl

/-- Every vertex subset `I` is vacuously a strong independent set of the empty hypergraph `⊥`. -/
@[simp]
theorem bot_isStrongIndep (I : Set V) : (⊥ : Hypergraph V).IsStrongIndep I := by
  simp [isStrongIndep_iff]

/-- Every vertex subset `I` is vacuously a strong independent set of `trivialOn s`. -/
@[simp]
theorem trivialOn_isStrongIndep (s I : Set V) : (trivialOn s).IsStrongIndep I := by
  simp [isStrongIndep_iff]

/-- The empty set `∅` is a strong independent set of every hypergraph `H`. -/
@[simp]
theorem isStrongIndep_empty (H : Hypergraph V) : H.IsStrongIndep ∅ := by
  simp [isStrongIndep_iff]

/-- Every singleton `{v}` is a strong independent set of every hypergraph `H`. -/
@[simp]
theorem isStrongIndep_singleton (H : Hypergraph V) (v : V) : H.IsStrongIndep {v} :=
  fun _ _ ↦ Set.subsingleton_singleton.anti Set.inter_subset_right

/-- Strong independent sets are downward-closed under set inclusion. -/
theorem IsStrongIndep.anti {H : Hypergraph V} {I I' : Set V} (hsub : I' ⊆ I)
    (hI : H.IsStrongIndep I) : H.IsStrongIndep I' :=
  fun e he ↦ (hI e he).anti (Set.inter_subset_inter_right e hsub)

/-- A subset `I : Set V` is a strong independent set of `H` if and only if `I` is an independent
set of the Gaifman primal graph `H.primalGraph`. -/
theorem isStrongIndep_iff_primalGraph_isIndepSet (H : Hypergraph V) (I : Set V) :
    H.IsStrongIndep I ↔ H.primalGraph.IsIndepSet I := by
  rw [isStrongIndep_iff, SimpleGraph.isIndepSet_iff]
  constructor
  · intro hI u hu v hv huv hadj
    obtain ⟨_, e, he, hue, hve⟩ := hadj
    exact huv (hI e he ⟨hue, hu⟩ ⟨hve, hv⟩)
  · intro hI e he u hu v hv
    by_contra huv
    exact hI hu.2 hv.2 huv ⟨huv, e, he, hu.1, hv.1⟩

/-- Every strong independent set of a hypergraph whose hyperedges all have cardinality at least `2`
is a weak independent set. -/
theorem IsStrongIndep.isWeakIndep {H : Hypergraph V} {I : Set V}
    (h2 : ∀ e ∈ E(H), e.Nontrivial) (hI : H.IsStrongIndep I) : H.IsWeakIndep I :=
  fun e he heI ↦ (h2 e he).not_subsingleton (Set.inter_eq_left.mpr heI ▸ hI e he)

/-- On a `2`-uniform hypergraph, strong independent sets and weak independent sets coincide. -/
theorem IsUniform.isStrongIndep_iff_isWeakIndep {H : Hypergraph V} (hU : H.IsUniform 2)
    {I : Set V} : H.IsStrongIndep I ↔ H.IsWeakIndep I := by
  refine ⟨fun hI ↦ hI.isWeakIndep (fun e he ↦ ?_), fun hI e he ↦ ?_⟩
  · exact (Set.one_lt_ncard_iff_nontrivial_and_finite.mp (by rw [hU.ncard_eq he]; omega)).1
  · have : Finite (e ∩ I : Set V) := ((hU.finite_of_mem he).subset Set.inter_subset_left).to_subtype
    have hlt : (e ∩ I).ncard < e.ncard := Set.ncard_lt_ncard
      (Set.inter_subset_left.ssubset_of_ne fun heq ↦ hI e he (heq ▸ Set.inter_subset_right))
      (hU.finite_of_mem he)
    rw [hU.ncard_eq he] at hlt
    exact Set.ncard_le_one_iff_subsingleton.mp (by omega)

/-- The *extended vertex-cover number* `τ(H) : ℕ∞`: the infimum of `T.encard` over all vertex covers
`T` of `H` (equal to `⊤` when `H` admits no vertex cover, i.e., when `∅ ∈ E(H)`). -/
noncomputable def vertexCoverNum (H : Hypergraph V) : ℕ∞ :=
  sInf (Set.encard '' {T : Set V | H.IsVertexCover T})

/-- Definitional unfolding of `Hypergraph.vertexCoverNum`. -/
lemma vertexCoverNum_def (H : Hypergraph V) :
    H.vertexCoverNum = sInf (Set.encard '' {T : Set V | H.IsVertexCover T}) := rfl

/-- The extended vertex-cover number is at most `T.encard` for every vertex cover `T` of `H`. -/
theorem IsVertexCover.vertexCoverNum_le_encard {H : Hypergraph V} {T : Set V}
    (hT : H.IsVertexCover T) : H.vertexCoverNum ≤ T.encard :=
  sInf_le (Set.mem_image_of_mem Set.encard hT)

/-- The empty hypergraph `⊥` has extended vertex-cover number `0`. -/
@[simp]
theorem bot_vertexCoverNum : (⊥ : Hypergraph V).vertexCoverNum = 0 :=
  nonpos_iff_eq_zero.mp <|
    Set.encard_empty ▸ (bot_isVertexCover (∅ : Set V)).vertexCoverNum_le_encard

/-- The edgeless hypergraph `trivialOn s` has extended vertex-cover number `0`. -/
@[simp]
theorem trivialOn_vertexCoverNum (s : Set V) : (trivialOn s).vertexCoverNum = 0 :=
  nonpos_iff_eq_zero.mp <|
    Set.encard_empty ▸ (trivialOn_isVertexCover s (∅ : Set V)).vertexCoverNum_le_encard

/-- A hyperedge family `M : Set (Set V)` is a *matching* of `H` if `M ⊆ E(H)` and distinct members
of `M` are disjoint. -/
def IsMatching (H : Hypergraph V) (M : Set (Set V)) : Prop :=
  M ⊆ E(H) ∧ M.Pairwise Disjoint

/-- Definitional unfolding of `Hypergraph.IsMatching`. -/
lemma isMatching_def (H : Hypergraph V) (M : Set (Set V)) :
    H.IsMatching M ↔ M ⊆ E(H) ∧ M.Pairwise Disjoint := Iff.rfl

/-- Characterization of `Hypergraph.IsMatching` via hyperedge containment and pairwise
disjointness. -/
@[grind =]
theorem isMatching_iff {H : Hypergraph V} {M : Set (Set V)} :
    H.IsMatching M ↔ M ⊆ E(H) ∧ M.Pairwise Disjoint := Iff.rfl

/-- The empty family `∅` is a matching of every hypergraph `H`. -/
@[simp]
theorem isMatching_empty (H : Hypergraph V) : H.IsMatching ∅ :=
  ⟨Set.empty_subset _, Set.pairwise_empty _⟩

/-- Matchings are downward-closed under set inclusion. -/
theorem IsMatching.subset {H : Hypergraph V} {M M' : Set (Set V)} (hM : H.IsMatching M)
    (hsub : M' ⊆ M) : H.IsMatching M' :=
  ⟨hsub.trans hM.1, hM.2.mono hsub⟩

/-- A hyperedge family `M : Set (Set V)` is an *inclusion-maximal matching* of `H` if `M` is
maximal among matchings of `H` under inclusion. -/
def IsMaximalMatching (H : Hypergraph V) (M : Set (Set V)) : Prop :=
  Maximal H.IsMatching M

/-- Definitional unfolding of `Hypergraph.IsMaximalMatching`. -/
lemma isMaximalMatching_def (H : Hypergraph V) (M : Set (Set V)) :
    H.IsMaximalMatching M ↔ Maximal H.IsMatching M := Iff.rfl

/-- Characterization of `Hypergraph.IsMaximalMatching` via being a matching with no proper
matching superset. -/
theorem isMaximalMatching_iff {H : Hypergraph V} {M : Set (Set V)} :
    H.IsMaximalMatching M ↔ H.IsMatching M ∧ ∀ ⦃M'⦄, H.IsMatching M' → M ⊆ M' → M = M' :=
  maximal_subset_iff

/-- Every inclusion-maximal matching is a matching. -/
theorem IsMaximalMatching.isMatching {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMaximalMatching M) : H.IsMatching M :=
  hM.prop

/-- The *extended matching number* `ν(H) : ℕ∞`: the supremum of `M.encard` over all matchings `M`
of `H`. -/
noncomputable def matchingNum (H : Hypergraph V) : ℕ∞ :=
  sSup (Set.encard '' {M : Set (Set V) | H.IsMatching M})

/-- Definitional unfolding of `Hypergraph.matchingNum`. -/
lemma matchingNum_def (H : Hypergraph V) :
    H.matchingNum = sSup (Set.encard '' {M : Set (Set V) | H.IsMatching M}) := rfl

/-- Every matching `M` of `H` has extended cardinality at most `H.matchingNum`. -/
theorem IsMatching.encard_le_matchingNum {H : Hypergraph V} {M : Set (Set V)}
    (hM : H.IsMatching M) : M.encard ≤ H.matchingNum :=
  le_sSup (Set.mem_image_of_mem Set.encard hM)

/-- The empty hypergraph `⊥` has extended matching number `0`. -/
@[simp]
theorem bot_matchingNum : (⊥ : Hypergraph V).matchingNum = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨M, hM, rfl⟩
  have hM0 : M = ∅ := Set.subset_empty_iff.mp hM.1
  simp [hM0]

/-- The edgeless hypergraph `trivialOn s` has extended matching number `0`. -/
@[simp]
theorem trivialOn_matchingNum (s : Set V) : (trivialOn s).matchingNum = 0 := by
  refine le_antisymm (sSup_le ?_) zero_le
  rintro _ ⟨M, hM, rfl⟩
  have hM0 : M = ∅ := Set.subset_empty_iff.mp hM.1
  simp [hM0]

/-- For `r : ℕ` and a vertex weight `w : V → ℝ`, the *`1/r`-threshold rounding* is
`{v : V | 1 ≤ (r : ℝ) * w v}`. -/
def thresholdCover (r : ℕ) (w : V → ℝ) : Set V :=
  {v : V | 1 ≤ (r : ℝ) * w v}

/-- Definitional unfolding of `Hypergraph.thresholdCover`. -/
lemma thresholdCover_def (r : ℕ) (w : V → ℝ) :
    thresholdCover r w = {v : V | 1 ≤ (r : ℝ) * w v} := rfl

/-- Membership characterization for the `1/r`-threshold rounding set `thresholdCover r w`. -/
@[simp, grind =]
theorem mem_thresholdCover_iff {r : ℕ} {w : V → ℝ} {v : V} :
    v ∈ thresholdCover r w ↔ 1 ≤ (r : ℝ) * w v := Iff.rfl

end Definitions

section FractionalDefinitions

variable {V : Type*} [Fintype V]

/-- On a finite ground type `V`, a weight `w : V → ℝ` is a *fractional vertex cover* of `H` if
`0 ≤ w v` for every `v : V` and the weight summed over every hyperedge `e ∈ E(H)` is at least
`1`. -/
def IsFracVertexCover (H : Hypergraph V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧
    ∀ e ∈ E(H), 1 ≤ ∑ v ∈ @Finset.filter V (· ∈ e) (Classical.decPred _) Finset.univ, w v

/-- Definitional unfolding of `Hypergraph.IsFracVertexCover`. -/
lemma isFracVertexCover_def (H : Hypergraph V) (w : V → ℝ) :
    H.IsFracVertexCover w ↔
      (∀ v, 0 ≤ w v) ∧
        ∀ e ∈ E(H),
          1 ≤ ∑ v ∈ @Finset.filter V (· ∈ e) (Classical.decPred _) Finset.univ, w v := Iff.rfl

/-- Characterization of `IsFracVertexCover` using `(Set.toFinite e).toFinset` for hyperedges. -/
theorem isFracVertexCover_iff_sum_toFinset {H : Hypergraph V} {w : V → ℝ} :
    H.IsFracVertexCover w ↔
      (∀ v, 0 ≤ w v) ∧ ∀ e ∈ E(H), 1 ≤ ∑ v ∈ (Set.toFinite e).toFinset, w v := by
  rw [isFracVertexCover_def]
  refine and_congr_right' (forall₂_congr fun e _ ↦ ?_)
  have heq : @Finset.filter V (· ∈ e) (Classical.decPred _) Finset.univ =
      (Set.toFinite e).toFinset := by
    ext v
    simp [@Finset.mem_filter _ _ (Classical.decPred _)]
  rw [heq]

/-- Characterization of `IsFracVertexCover` using `Finset.univ.filter (· ∈ e)` when membership in
hyperedges is decidable. -/
theorem isFracVertexCover_iff_filter {H : Hypergraph V} {w : V → ℝ}
    [∀ e : Set V, DecidablePred (· ∈ e)] :
    H.IsFracVertexCover w ↔
      (∀ v, 0 ≤ w v) ∧ ∀ e ∈ E(H), 1 ≤ ∑ v ∈ Finset.univ.filter (· ∈ e), w v := by
  rw [isFracVertexCover_iff_sum_toFinset]
  refine and_congr_right' (forall₂_congr fun e _ ↦ ?_)
  have heq : (Set.toFinite e).toFinset = Finset.univ.filter (· ∈ e) := by
    ext v
    simp
  rw [heq]

/-- Every fractional vertex cover assigns nonnegative weight to each vertex. -/
theorem IsFracVertexCover.nonneg {H : Hypergraph V} {w : V → ℝ} (hw : H.IsFracVertexCover w)
    (v : V) : 0 ≤ w v :=
  hw.1 v

/-- Every fractional vertex cover assigns total weight at least `1` to each hyperedge. -/
theorem IsFracVertexCover.one_le_sum_toFinset {H : Hypergraph V} {w : V → ℝ}
    (hw : H.IsFracVertexCover w) {e : Set V} (he : e ∈ E(H)) :
    1 ≤ ∑ v ∈ (Set.toFinite e).toFinset, w v :=
  (isFracVertexCover_iff_sum_toFinset.mp hw).2 e he

/-- The *fractional vertex-cover cost* of a vertex weight `w : V → ℝ`: the total weight
`∑ v : V, w v`. -/
def fracVertexCoverCost (w : V → ℝ) : ℝ :=
  ∑ v : V, w v

/-- Definitional unfolding of `Hypergraph.fracVertexCoverCost`. -/
lemma fracVertexCoverCost_def (w : V → ℝ) :
    fracVertexCoverCost w = ∑ v : V, w v := rfl

/-- The fractional cost of any fractional vertex cover is nonnegative. -/
theorem IsFracVertexCover.fracVertexCoverCost_nonneg {H : Hypergraph V} {w : V → ℝ}
    (hw : H.IsFracVertexCover w) : 0 ≤ fracVertexCoverCost w :=
  Finset.sum_nonneg fun v _ ↦ hw.nonneg v

end FractionalDefinitions

section DualityAndApproximation

variable {V : Type*}

/-- **Complement duality between vertex covers and weak independent sets.** For every `I : Set V`,
the complement `Iᶜ` is a vertex cover of `H` if and only if `I` is a weak independent set of
`H`. -/
theorem isVertexCover_compl_iff_isWeakIndep (H : Hypergraph V) (I : Set V) :
    H.IsVertexCover Iᶜ ↔ H.IsWeakIndep I := by
  simp only [isVertexCover_iff, isWeakIndep_iff]
  refine forall₂_congr fun e _ ↦ ?_
  constructor
  · rintro ⟨x, hxe, hxI⟩ hsub
    exact hxI (hsub hxe)
  · intro hnsub
    by_contra hemp
    exact hnsub fun x hxe ↦ by_contra fun hxI ↦ hemp ⟨x, hxe, hxI⟩

/-- Dual complement equivalence: `Tᶜ` is a weak independent set of `H` if and only if `T` is a
vertex cover of `H`. -/
theorem isWeakIndep_compl_iff_isVertexCover (H : Hypergraph V) (T : Set V) :
    H.IsWeakIndep Tᶜ ↔ H.IsVertexCover T := by
  rw [← isVertexCover_compl_iff_isWeakIndep, compl_compl]

/-- When every hyperedge of `H` has cardinality at least `2`, the complement of any strong
independent set is a vertex cover of `H`. (The converse fails on hyperedges of size `≥ 3`.) -/
theorem IsStrongIndep.isVertexCover_compl {H : Hypergraph V} {I : Set V}
    (h2 : ∀ e ∈ E(H), e.Nontrivial) (hI : H.IsStrongIndep I) : H.IsVertexCover Iᶜ :=
  (isVertexCover_compl_iff_isWeakIndep H I).mpr (hI.isWeakIndep h2)

/-- **Complement duality for strong independent sets on `2`-uniform hypergraphs.** When `H` is
`2`-uniform, `Iᶜ` is a vertex cover of `H` if and only if `I` is a strong independent set of
`H`. -/
theorem isVertexCover_compl_iff_isStrongIndep_of_isUniform_two {H : Hypergraph V}
    (hU : H.IsUniform 2) (I : Set V) :
    H.IsVertexCover Iᶜ ↔ H.IsStrongIndep I :=
  (isVertexCover_compl_iff_isWeakIndep H I).trans hU.isStrongIndep_iff_isWeakIndep.symm

/-- Dual complement equivalence on `2`-uniform hypergraphs: `Tᶜ` is a strong independent set of `H`
if and only if `T` is a vertex cover of `H`. -/
theorem isStrongIndep_compl_iff_isVertexCover_of_isUniform_two {H : Hypergraph V}
    (hU : H.IsUniform 2) (T : Set V) :
    H.IsStrongIndep Tᶜ ↔ H.IsVertexCover T := by
  rw [← isVertexCover_compl_iff_isStrongIndep_of_isUniform_two hU, compl_compl]

/-- The vertex set `V(H)` covers `H` if and only if every hyperedge of `H` is nonempty. -/
theorem isVertexCover_vertexSet_iff_hasNonemptyEdges (H : Hypergraph V) :
    H.IsVertexCover V(H) ↔ H.HasNonemptyEdges := by
  rw [isVertexCover_iff, hasNonemptyEdges_def]
  refine forall₂_congr fun e he ↦ ?_
  rw [Set.inter_eq_self_of_subset_left (H.subset_vertexSet_of_mem_edgeSet he)]

/-- A hypergraph `H` admits at least one vertex cover if and only if it has nonempty hyperedges. -/
theorem exists_isVertexCover_iff_hasNonemptyEdges (H : Hypergraph V) :
    (∃ T, H.IsVertexCover T) ↔ H.HasNonemptyEdges := by
  refine ⟨?_, fun hne ↦ ⟨V(H), (H.isVertexCover_vertexSet_iff_hasNonemptyEdges).mpr hne⟩⟩
  rintro ⟨T, hT⟩
  rw [hasNonemptyEdges_def]
  exact fun e he ↦ (hT e he).mono Set.inter_subset_left

/-- **Weak matching–transversal duality (pointwise).** Every matching `M` and every vertex cover `T`
of `H` satisfy `M.encard ≤ T.encard`. -/
theorem IsMatching.encard_le_of_isVertexCover {H : Hypergraph V} {M : Set (Set V)} {T : Set V}
    (hM : H.IsMatching M) (hT : H.IsVertexCover T) : M.encard ≤ T.encard := by
  have hne : ∀ e : M, (e.1 ∩ T).Nonempty := fun e ↦ hT e.1 (hM.1 e.2)
  let f : M → T := fun e ↦ ⟨(hne e).choose, ((hne e).choose_spec).2⟩
  have hfinj : Function.Injective f := by
    intro e₁ e₂ heq
    have hx₁ : (f e₁ : V) ∈ e₁.1 := ((hne e₁).choose_spec).1
    have hx₁₂ : (f e₂ : V) ∈ e₂.1 := ((hne e₂).choose_spec).1
    rw [← Subtype.ext_iff.mp heq] at hx₁₂
    by_contra hne_e
    have hdisj : Disjoint e₁.1 e₂.1 := hM.2 e₁.2 e₂.2 (Subtype.coe_ne_coe.mpr hne_e)
    exact Set.disjoint_left.mp hdisj hx₁ hx₁₂
  exact ENat.card_le_card_of_injective hfinj

/-- **Weak matching–transversal duality (`ℕ∞` invariants).** For every hypergraph `H`,
`H.matchingNum ≤ H.vertexCoverNum`. -/
theorem matchingNum_le_vertexCoverNum (H : Hypergraph V) :
    H.matchingNum ≤ H.vertexCoverNum := by
  rw [matchingNum_def, vertexCoverNum_def]
  refine sSup_le ?_
  rintro _ ⟨M, hM, rfl⟩
  refine le_sInf ?_
  rintro _ ⟨T, hT, rfl⟩
  exact hM.encard_le_of_isVertexCover hT

/-- **Maximal-matching cover property.** When `H` has nonempty hyperedges, the union `⋃₀ M` of any
inclusion-maximal matching `M` of `H` is a vertex cover of `H`. -/
theorem IsMaximalMatching.isVertexCover_sUnion {H : Hypergraph V} {M : Set (Set V)}
    (hne : H.HasNonemptyEdges) (hM : H.IsMaximalMatching M) : H.IsVertexCover (⋃₀ M) := by
  rw [isVertexCover_iff]
  intro e he
  by_contra hdisj_union
  rw [Set.not_nonempty_iff_eq_empty] at hdisj_union
  have he_notMem : e ∉ M := by
    intro heM
    have hesub : e ⊆ e ∩ ⋃₀ M := Set.subset_inter Set.Subset.rfl (Set.subset_sUnion_of_mem heM)
    have hemp : e = ∅ := Set.subset_empty_iff.mp (hdisj_union ▸ hesub)
    exact (hasNonemptyEdges_iff_empty_notMem.mp hne) (hemp ▸ he)
  have hdisj_M : ∀ f ∈ M, Disjoint e f := by
    intro f hf
    rw [Set.disjoint_iff_inter_eq_empty]
    refine Set.subset_empty_iff.mp ?_
    rw [← hdisj_union]
    exact Set.inter_subset_inter_right e (Set.subset_sUnion_of_mem hf)
  have hM_ins : H.IsMatching (insert e M) := by
    refine ⟨Set.insert_subset he hM.prop.1, ?_⟩
    rw [Set.pairwise_insert_of_symm]
    exact ⟨hM.prop.2, fun f hf _ ↦ hdisj_M f hf⟩
  exact he_notMem (hM.mem_of_prop_insert hM_ins)

/-- For any inclusion-maximal matching `M` of a hypergraph `H` with nonempty hyperedges,
`H.vertexCoverNum ≤ (⋃₀ M).encard`. -/
theorem IsMaximalMatching.vertexCoverNum_le_encard_sUnion {H : Hypergraph V} {M : Set (Set V)}
    (hne : H.HasNonemptyEdges) (hM : H.IsMaximalMatching M) :
    H.vertexCoverNum ≤ (⋃₀ M).encard :=
  (hM.isVertexCover_sUnion hne).vertexCoverNum_le_encard

/-- Extended-cardinality union bound for families of sets of rank at most `r`: if every `e ∈ M` is
finite with `e.ncard ≤ r`, then `(⋃₀ M).encard ≤ (r : ℕ∞) * M.encard`. -/
theorem encard_sUnion_le_mul_encard {M : Set (Set V)} {r : ℕ}
    (hr : ∀ e ∈ M, e.Finite ∧ e.ncard ≤ r) :
    (⋃₀ M).encard ≤ (r : ℕ∞) * M.encard := by
  obtain hM | hM := M.finite_or_infinite
  · rw [Set.sUnion_eq_biUnion]
    calc
      (⋃ e ∈ M, e).encard ≤ ∑ᶠ e ∈ M, e.encard := hM.encard_biUnion_le id
      _ = ∑ e ∈ hM.toFinset, e.encard := finsum_mem_eq_finite_toFinset_sum _ hM
      _ ≤ ∑ _ ∈ hM.toFinset, (r : ℕ∞) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have heM : e ∈ M := (Set.Finite.mem_toFinset hM).mp he
        rw [← (hr e heM).1.cast_ncard_eq]
        exact Nat.cast_le.mpr (hr e heM).2
      _ = (r : ℕ∞) * M.encard := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, hM.encard_eq_coe_toFinset_card]
  · rw [hM.encard_eq]
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · have h0 : ⋃₀ M = ∅ := by
        rw [Set.sUnion_eq_empty]
        intro e he
        have he0 : e.ncard = 0 := Nat.eq_zero_of_le_zero (hr e he).2
        exact (Set.ncard_eq_zero (hr e he).1).mp he0
      simp [h0]
    · rw [ENat.mul_top (Nat.cast_ne_zero.mpr hrpos.ne')]
      exact le_top

/-- **Maximal-matching `r`-approximation bound.** If `H` has nonempty hyperedges and `M` is an
inclusion-maximal matching of `H` whose edges are finite of cardinality at most `r`, then
`H.vertexCoverNum ≤ (r : ℕ∞) * M.encard`. -/
theorem IsMaximalMatching.vertexCoverNum_le_mul_encard {H : Hypergraph V} {M : Set (Set V)} {r : ℕ}
    (hne : H.HasNonemptyEdges) (hM : H.IsMaximalMatching M)
    (hr : ∀ e ∈ M, e.Finite ∧ e.ncard ≤ r) :
    H.vertexCoverNum ≤ (r : ℕ∞) * M.encard :=
  (hM.vertexCoverNum_le_encard_sUnion hne).trans (encard_sUnion_le_mul_encard hr)

end DualityAndApproximation

section FractionalRounding

variable {V : Type*} [Fintype V]

/-- **Fractional LP weak duality.** On a finite ground type `V`, every matching `M` and every
fractional vertex cover `w` of `H` satisfy `(M.ncard : ℝ) ≤ fracVertexCoverCost w`. -/
theorem IsMatching.ncard_le_fracVertexCoverCost {H : Hypergraph V} {M : Set (Set V)} {w : V → ℝ}
    (hM : H.IsMatching M) (hw : H.IsFracVertexCover w) :
    (M.ncard : ℝ) ≤ fracVertexCoverCost w := by
  classical
  have hMf : M.Finite := Set.toFinite M
  let M₀ : Finset (Set V) := hMf.toFinset
  have hdisj : (M₀ : Set (Set V)).PairwiseDisjoint (fun e : Set V ↦ (Set.toFinite e).toFinset) := by
    intro e₁ he₁ e₂ he₂ hne
    change Disjoint (Set.toFinite e₁).toFinset (Set.toFinite e₂).toFinset
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have he₁M : e₁ ∈ M := (Set.Finite.mem_toFinset hMf).mp he₁
    have he₂M : e₂ ∈ M := (Set.Finite.mem_toFinset hMf).mp he₂
    exact Set.disjoint_left.mp (hM.2 he₁M he₂M hne)
      ((Set.Finite.mem_toFinset _).mp hv₁) ((Set.Finite.mem_toFinset _).mp hv₂)
  calc
    (M.ncard : ℝ) = ∑ _ ∈ M₀, (1 : ℝ) := by
      rw [Set.ncard_eq_toFinset_card M hMf, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ M₀, ∑ v ∈ (Set.toFinite e).toFinset, w v := by
      refine Finset.sum_le_sum fun e he ↦ ?_
      exact hw.one_le_sum_toFinset (hM.1 ((Set.Finite.mem_toFinset hMf).mp he))
    _ = ∑ v ∈ M₀.biUnion (fun e ↦ (Set.toFinite e).toFinset), w v :=
      (Finset.sum_biUnion hdisj).symm
    _ ≤ fracVertexCoverCost w := Finset.sum_le_univ_sum_of_nonneg hw.1

/-- **`1/r`-threshold rounding feasibility.** On a finite ground type `V`, if `H` has nonempty
hyperedges of cardinality at most `r` (`1 ≤ r`), then for every fractional vertex cover `w` of `H`,
`thresholdCover r w` is a vertex cover of `H`. -/
theorem IsFracVertexCover.isVertexCover_thresholdCover {H : Hypergraph V} {w : V → ℝ} {r : ℕ}
    (hne : H.HasNonemptyEdges) (hr1 : 1 ≤ r) (hr : ∀ e ∈ E(H), e.ncard ≤ r)
    (hw : H.IsFracVertexCover w) : H.IsVertexCover (thresholdCover r w) := by
  rw [isVertexCover_iff]
  intro e he
  have hef : e.Finite := Set.toFinite e
  let e₀ : Finset V := hef.toFinset
  have he_ne : e₀.Nonempty :=
    (Set.Finite.toFinset_nonempty hef).mpr (hasNonemptyEdges_def H |>.mp hne e he)
  have hrpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
  have hsum_ge : (e₀.card : ℝ) ≤ ∑ v ∈ e₀, (r : ℝ) * w v := by
    have hcard_le : (e₀.card : ℝ) ≤ (r : ℝ) := by
      rw [← Set.ncard_eq_toFinset_card e hef]
      exact Nat.cast_le.mpr (hr e he)
    calc
      (e₀.card : ℝ) ≤ (r : ℝ) * 1 := by rw [mul_one]; exact hcard_le
      _ ≤ (r : ℝ) * ∑ v ∈ e₀, w v :=
        mul_le_mul_of_nonneg_left (hw.one_le_sum_toFinset he) hrpos.le
      _ = ∑ v ∈ e₀, (r : ℝ) * w v := Finset.mul_sum _ _ _
  by_contra hmiss
  have hall_lt : ∀ v ∈ e₀, (r : ℝ) * w v < 1 := by
    intro v hv
    by_contra hge
    have hv_e : v ∈ e := (Set.Finite.mem_toFinset hef).mp hv
    have hv_T : v ∈ thresholdCover r w := mem_thresholdCover_iff.mpr (not_lt.mp hge)
    exact hmiss ⟨v, hv_e, hv_T⟩
  have hsum_lt : ∑ v ∈ e₀, (r : ℝ) * w v < ∑ _ ∈ e₀, (1 : ℝ) :=
    Finset.sum_lt_sum_of_nonempty he_ne hall_lt
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_lt
  exact (not_lt_of_ge hsum_ge) hsum_lt

/-- **`1/r`-threshold rounding cardinality bound.** On a finite ground type `V`, for every
`r : ℕ` and every fractional vertex cover `w` of `H`,
`((thresholdCover r w).ncard : ℝ) ≤ (r : ℝ) * fracVertexCoverCost w`. -/
theorem IsFracVertexCover.ncard_thresholdCover_le {H : Hypergraph V} {w : V → ℝ} {r : ℕ}
    (hw : H.IsFracVertexCover w) :
    ((thresholdCover r w).ncard : ℝ) ≤ (r : ℝ) * fracVertexCoverCost w := by
  have hTf : (thresholdCover r w).Finite := Set.toFinite _
  let T₀ : Finset V := hTf.toFinset
  have hrw_nonneg : ∀ v : V, 0 ≤ (r : ℝ) * w v :=
    fun v ↦ mul_nonneg (Nat.cast_nonneg r) (hw.nonneg v)
  calc
    ((thresholdCover r w).ncard : ℝ) = ∑ _ ∈ T₀, (1 : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hTf, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ T₀, (r : ℝ) * w v := by
      refine Finset.sum_le_sum fun v hv ↦ ?_
      exact mem_thresholdCover_iff.mp ((Set.Finite.mem_toFinset hTf).mp hv)
    _ ≤ ∑ v : V, (r : ℝ) * w v := Finset.sum_le_univ_sum_of_nonneg hrw_nonneg
    _ = (r : ℝ) * fracVertexCoverCost w := by
      rw [← Finset.mul_sum, fracVertexCoverCost_def]

end FractionalRounding

section MurakamiUno

variable {V : Type*}

/-- A subset `T : Set V` is an *inclusion-minimal vertex cover* (or *minimal transversal*) of `H`
if `T` is minimal among vertex covers of `H` under inclusion. -/
def IsMinimalVertexCover (H : Hypergraph V) (T : Set V) : Prop :=
  Minimal H.IsVertexCover T

/-- Definitional unfolding of `Hypergraph.IsMinimalVertexCover`. -/
lemma isMinimalVertexCover_def (H : Hypergraph V) (T : Set V) :
    H.IsMinimalVertexCover T ↔ Minimal H.IsVertexCover T := Iff.rfl

/-- Characterization of `Hypergraph.IsMinimalVertexCover` via being a vertex cover with no proper
vertex-cover subset. -/
theorem isMinimalVertexCover_iff {H : Hypergraph V} {T : Set V} :
    H.IsMinimalVertexCover T ↔ H.IsVertexCover T ∧ ∀ ⦃T'⦄, H.IsVertexCover T' → T' ⊆ T → T = T' :=
  minimal_subset_iff

/-- Every inclusion-minimal vertex cover is a vertex cover. -/
theorem IsMinimalVertexCover.isVertexCover {H : Hypergraph V} {T : Set V}
    (hT : H.IsMinimalVertexCover T) : H.IsVertexCover T :=
  hT.prop

/-- The set of *Murakami–Uno critical hyperedges* for `v : V` relative to `Y : Set V` in `H`:
`{e ∈ E(H) | e ∩ Y = {v}}`. -/
def critEdges (H : Hypergraph V) (v : V) (Y : Set V) : Set (Set V) :=
  {e ∈ E(H) | e ∩ Y = {v}}

/-- Definitional unfolding of `Hypergraph.critEdges`. -/
lemma critEdges_def (H : Hypergraph V) (v : V) (Y : Set V) :
    H.critEdges v Y = {e ∈ E(H) | e ∩ Y = {v}} := rfl

/-- Membership characterization for the Murakami–Uno critical hyperedges `H.critEdges v Y`. -/
@[simp, grind =]
theorem mem_critEdges_iff {H : Hypergraph V} {v : V} {Y e : Set V} :
    e ∈ H.critEdges v Y ↔ e ∈ E(H) ∧ e ∩ Y = {v} := Iff.rfl

/-- A subset `Y : Set V` *satisfies the Murakami–Uno minimality condition* in `H` if every vertex
`v ∈ Y` has at least one critical hyperedge relative to `Y`. -/
def SatisfiesMurakamiUno (H : Hypergraph V) (Y : Set V) : Prop :=
  ∀ v ∈ Y, (H.critEdges v Y).Nonempty

/-- Definitional unfolding of `Hypergraph.SatisfiesMurakamiUno`. -/
lemma satisfiesMurakamiUno_def (H : Hypergraph V) (Y : Set V) :
    H.SatisfiesMurakamiUno Y ↔ ∀ v ∈ Y, (H.critEdges v Y).Nonempty := Iff.rfl

/-- Characterization of `Hypergraph.SatisfiesMurakamiUno` via nonemptiness of `H.critEdges v Y`
for every `v ∈ Y`. -/
@[grind =]
theorem satisfiesMurakamiUno_iff {H : Hypergraph V} {Y : Set V} :
    H.SatisfiesMurakamiUno Y ↔ ∀ v ∈ Y, (H.critEdges v Y).Nonempty := Iff.rfl

/-- The empty set `∅` vacuously satisfies the Murakami–Uno minimality condition in every
hypergraph `H`. -/
@[simp]
theorem satisfiesMurakamiUno_empty (H : Hypergraph V) : H.SatisfiesMurakamiUno ∅ := by
  simp [satisfiesMurakamiUno_iff]

/-- The Murakami–Uno minimality condition is downward-closed under set inclusion. -/
theorem SatisfiesMurakamiUno.anti {H : Hypergraph V} {Y' Y : Set V} (hsub : Y' ⊆ Y)
    (hY : H.SatisfiesMurakamiUno Y) : H.SatisfiesMurakamiUno Y' := by
  rw [satisfiesMurakamiUno_iff] at hY ⊢
  intro v hv'
  obtain ⟨e, heH, heY⟩ := hY v (hsub hv')
  have hv_e : v ∈ e := ((heY.symm.subset) (Set.mem_singleton v)).1
  refine ⟨e, heH, Set.Subset.antisymm ?_ ?_⟩
  · calc
      e ∩ Y' ⊆ e ∩ Y := Set.inter_subset_inter_right e hsub
      _ = {v} := heY
  · exact Set.singleton_subset_iff.mpr ⟨hv_e, hv'⟩

/-- Every set satisfying the Murakami–Uno condition is contained in `⋃₀ E(H)`. -/
theorem SatisfiesMurakamiUno.subset_sUnion_edgeSet {H : Hypergraph V} {Y : Set V}
    (hY : H.SatisfiesMurakamiUno Y) : Y ⊆ ⋃₀ E(H) := by
  intro v hv
  obtain ⟨e, heH, heY⟩ := hY v hv
  have hv_e : v ∈ e := ((heY.symm.subset) (Set.mem_singleton v)).1
  exact Set.mem_sUnion_of_mem hv_e heH

/-- Every set satisfying the Murakami–Uno condition is contained in `V(H)`. -/
theorem SatisfiesMurakamiUno.subset_vertexSet {H : Hypergraph V} {Y : Set V}
    (hY : H.SatisfiesMurakamiUno Y) : Y ⊆ V(H) :=
  hY.subset_sUnion_edgeSet.trans H.sUnion_edgeSet_subset_vertexSet

/-- **Murakami–Uno characterization of inclusion-minimal vertex covers.** A subset `T : Set V` is
an inclusion-minimal vertex cover of `H` if and only if `T` is a vertex cover of `H` and `T`
satisfies the Murakami–Uno critical-hyperedge condition. -/
theorem isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno {H : Hypergraph V}
    {T : Set V} :
    H.IsMinimalVertexCover T ↔ H.IsVertexCover T ∧ H.SatisfiesMurakamiUno T := by
  rw [isMinimalVertexCover_def,
    Set.minimal_iff_forall_sdiff_singleton fun {A B} hB hBA ↦ hB.mono hBA,
    satisfiesMurakamiUno_iff]
  refine and_congr_right fun hT ↦ forall₂_congr fun v hv ↦ ?_
  simp only [isVertexCover_iff, not_forall, exists_prop]
  refine exists_congr fun e ↦ and_congr_right fun heH ↦ ?_
  rw [Set.not_nonempty_iff_eq_empty]
  constructor
  · intro hdiff
    refine Set.Subset.antisymm ?_ ?_
    · intro x hx
      by_contra hxv
      have hmem : x ∈ e ∩ (T \ {v}) := ⟨hx.1, hx.2, hxv⟩
      rw [hdiff] at hmem
      exact hmem
    · obtain ⟨w, hw⟩ := hT e heH
      have hwv : w = v := by
        by_contra hwv
        have hmem : w ∈ e ∩ (T \ {v}) := ⟨hw.1, hw.2, hwv⟩
        rw [hdiff] at hmem
        exact hmem
      rw [← hwv]
      exact Set.singleton_subset_iff.mpr hw
  · intro heT
    ext x
    simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hxe hxT hxv
    have hx_sing : x ∈ ({v} : Set V) := heT ▸ ⟨hxe, hxT⟩
    exact hxv (Set.mem_singleton_iff.mp hx_sing)

/-- Every inclusion-minimal vertex cover satisfies the Murakami–Uno condition. -/
theorem IsMinimalVertexCover.satisfiesMurakamiUno {H : Hypergraph V} {T : Set V}
    (hT : H.IsMinimalVertexCover T) : H.SatisfiesMurakamiUno T :=
  (isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno.mp hT).2

/-- Every inclusion-minimal vertex cover is contained in `V(H)`. -/
theorem IsMinimalVertexCover.subset_vertexSet {H : Hypergraph V} {T : Set V}
    (hT : H.IsMinimalVertexCover T) : T ⊆ V(H) :=
  hT.satisfiesMurakamiUno.subset_vertexSet

/-- **Finite shrinking to an inclusion-minimal vertex cover.** If `T` is a vertex cover of `H` such
that `T ∩ V(H)` is finite, then `T ∩ V(H)` contains an inclusion-minimal vertex cover `T'` of
`H`. -/
theorem IsVertexCover.exists_isMinimalVertexCover_subset {H : Hypergraph V} {T : Set V}
    (hT : H.IsVertexCover T) (hfin : (T ∩ V(H)).Finite) :
    ∃ T', T' ⊆ T ∩ V(H) ∧ H.IsMinimalVertexCover T' := by
  let S : Set (Set V) := {X : Set V | X ⊆ T ∩ V(H) ∧ H.IsVertexCover X}
  have hSfin : S.Finite := hfin.powerset.subset fun X hX ↦ hX.1
  have hSne : S.Nonempty := ⟨T ∩ V(H), Set.Subset.rfl, hT.inter_vertexSet⟩
  obtain ⟨T', hT'⟩ := hSfin.exists_minimal hSne
  refine ⟨T', hT'.prop.1, ?_⟩
  rw [isMinimalVertexCover_iff]
  refine ⟨hT'.prop.2, fun X hX hXT' ↦ ?_⟩
  have hXV : X ∩ V(H) ∈ S :=
    ⟨Set.inter_subset_left.trans (hXT'.trans hT'.prop.1), hX.inter_vertexSet⟩
  have hXV_eq : T' = X ∩ V(H) :=
    hT'.eq_of_superset hXV (Set.inter_subset_left.trans hXT')
  exact Set.Subset.antisymm (hXV_eq ▸ Set.inter_subset_left) hXT'

/-- Every inclusion-minimal vertex cover of `H` lies in `𝒫 V(H)`. -/
theorem setOf_isMinimalVertexCover_subset_powerset_vertexSet (H : Hypergraph V) :
    {T : Set V | H.IsMinimalVertexCover T} ⊆ 𝒫 V(H) :=
  fun _ hT ↦ IsMinimalVertexCover.subset_vertexSet hT

/-- The family of inclusion-minimal vertex covers of `H` forms an antichain under `⊆`. -/
theorem isAntichain_setOf_isMinimalVertexCover (H : Hypergraph V) :
    IsAntichain (· ⊆ ·) {T : Set V | H.IsMinimalVertexCover T} :=
  setOfPred_minimal_antichain H.IsVertexCover

/-- When `V(H)` is finite, `H` has only finitely many inclusion-minimal vertex covers. -/
theorem finite_setOf_isMinimalVertexCover {H : Hypergraph V} (hV : V(H).Finite) :
    {T : Set V | H.IsMinimalVertexCover T}.Finite :=
  hV.powerset.subset H.setOf_isMinimalVertexCover_subset_powerset_vertexSet

/-- **Upper-closure duality for minimal transversals.** When `V(H)` is finite, the upward closure
in `𝒫(V)` of the inclusion-minimal vertex covers of `H` equals the set of all vertex covers of
`H`. -/
theorem upwardClosure_isMinimalVertexCover_eq_setOf_isVertexCover {H : Hypergraph V}
    (hV : V(H).Finite) :
    {X : Set V | ∃ T, H.IsMinimalVertexCover T ∧ T ⊆ X} = {X : Set V | H.IsVertexCover X} := by
  ext X
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun hX ↦ ?_⟩
  · rintro ⟨T, hT, hTX⟩
    exact hT.isVertexCover.mono hTX
  · have hfin : (X ∩ V(H)).Finite := hV.subset Set.inter_subset_right
    obtain ⟨T, hTsub, hTmin⟩ := hX.exists_isMinimalVertexCover_subset hfin
    exact ⟨T, hTmin, hTsub.trans Set.inter_subset_left⟩

end MurakamiUno

section SeparationWitnesses

/-- The `2`-uniform star hypergraph on `Fin 3` with vertex set `Set.univ` and hyperedges
`{{0, 1}, {0, 2}}`, serving as a canonical strict-separation witness for minimal vs. minimum
transversals and Murakami–Uno sets. -/
def starHypergraphFinThree : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0, 1}, {0, 2}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `starHypergraphFinThree` is `Set.univ`. -/
@[simp]
theorem starHypergraphFinThree_vertexSet : V(starHypergraphFinThree) = Set.univ := rfl

/-- The hyperedge set of `starHypergraphFinThree` is `{{0, 1}, {0, 2}}`. -/
@[simp]
theorem starHypergraphFinThree_edgeSet : E(starHypergraphFinThree) = {{0, 1}, {0, 2}} := rfl

private lemma isVertexCover_starHypergraphFinThree_iff_mem (T : Set (Fin 3)) :
    starHypergraphFinThree.IsVertexCover T ↔ 0 ∈ T ∨ (1 ∈ T ∧ 2 ∈ T) := by
  simp only [isVertexCover_iff, starHypergraphFinThree_edgeSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, Set.Nonempty, Set.mem_inter_iff]
  constructor
  · rintro ⟨⟨x, hx₁, hxT⟩, ⟨y, hy₁, hyT⟩⟩
    rcases hx₁ with rfl | rfl
    · exact Or.inl hxT
    · rcases hy₁ with rfl | rfl
      · exact Or.inl hyT
      · exact Or.inr ⟨hxT, hyT⟩
  · rintro (h0 | ⟨h1, h2⟩)
    · exact ⟨⟨0, Or.inl rfl, h0⟩, ⟨0, Or.inl rfl, h0⟩⟩
    · exact ⟨⟨1, Or.inr rfl, h1⟩, ⟨2, Or.inr rfl, h2⟩⟩

/-- **Minimal transversals of `starHypergraphFinThree`.** The inclusion-minimal vertex covers of
`starHypergraphFinThree` are `{0}` and `{1, 2}`. -/
theorem isMinimalVertexCover_starHypergraphFinThree_iff (T : Set (Fin 3)) :
    starHypergraphFinThree.IsMinimalVertexCover T ↔ T = {0} ∨ T = {1, 2} := by
  simp only [isMinimalVertexCover_iff, isVertexCover_starHypergraphFinThree_iff_mem]
  constructor
  · rintro ⟨hcov, hmin⟩
    rcases hcov with h0 | ⟨h1, h2⟩
    · exact Or.inl (hmin (Or.inl (Set.mem_singleton 0)) (Set.singleton_subset_iff.mpr h0))
    · exact Or.inr (hmin (Or.inr ⟨by simp, by simp⟩) (Set.pair_subset_iff.mpr ⟨h1, h2⟩))
  · rintro (rfl | rfl)
    · refine ⟨Or.inl (by simp), fun X hX hsub ↦ ?_⟩
      rcases hX with h0 | ⟨h1, _⟩
      · exact Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr h0) |> Eq.symm
      · have h10 : (1 : Fin 3) = 0 := hsub h1
        exact absurd h10 (by decide)
    · refine ⟨Or.inr ⟨by simp, by simp⟩, fun X hX hsub ↦ ?_⟩
      rcases hX with h0 | ⟨h1, h2⟩
      · have h012 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hsub h0
        simp at h012
      · exact Set.Subset.antisymm (Set.pair_subset_iff.mpr ⟨h1, h2⟩) hsub

/-- **Minimum-cardinality vertex covers of `starHypergraphFinThree`.** A subset `T : Set (Fin 3)`
is a vertex cover of cardinality `1` of `starHypergraphFinThree` if and only if `T = {0}`. -/
theorem isVertexCover_and_encard_eq_one_starHypergraphFinThree_iff (T : Set (Fin 3)) :
    (starHypergraphFinThree.IsVertexCover T ∧ T.encard = 1) ↔ T = {0} := by
  rw [isVertexCover_starHypergraphFinThree_iff_mem, Set.encard_eq_one]
  constructor
  · rintro ⟨hcov, x, rfl⟩
    rcases hcov with h0 | ⟨h1, h2⟩
    · rw [Set.mem_singleton_iff.mp h0]
    · have h12 : (1 : Fin 3) = 2 :=
        (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
      exact absurd h12 (by decide)
  · rintro rfl
    exact ⟨Or.inl (Set.mem_singleton 0), 0, rfl⟩

/-- The extended vertex-cover number of `starHypergraphFinThree` is `1`. -/
@[simp]
theorem vertexCoverNum_starHypergraphFinThree :
    starHypergraphFinThree.vertexCoverNum = 1 := by
  refine le_antisymm ?_ ?_
  · have h0 : starHypergraphFinThree.IsVertexCover {0} :=
      (isVertexCover_starHypergraphFinThree_iff_mem {0}).mpr (Or.inl (Set.mem_singleton 0))
    simpa using h0.vertexCoverNum_le_encard
  · rw [vertexCoverNum_def]
    refine le_sInf ?_
    rintro _ ⟨T, hT, rfl⟩
    rw [Set.one_le_encard_iff_nonempty]
    rcases (isVertexCover_starHypergraphFinThree_iff_mem T).mp hT with h0 | ⟨h1, _⟩
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩

/-- **Strict separation between `SatisfiesMurakamiUno` and `IsVertexCover`.** On
`starHypergraphFinThree`, `{1}` satisfies the Murakami–Uno condition but is not a vertex cover. -/
theorem satisfiesMurakamiUno_and_not_isVertexCover_starHypergraphFinThree :
    starHypergraphFinThree.SatisfiesMurakamiUno {1} ∧
      ¬ starHypergraphFinThree.IsVertexCover {1} := by
  refine ⟨?_, ?_⟩
  · rw [satisfiesMurakamiUno_iff]
    intro v hv
    rw [Set.mem_singleton_iff.mp hv]
    refine ⟨{0, 1}, Or.inl rfl, ?_⟩
    ext x
    fin_cases x <;> simp
  · rw [isVertexCover_starHypergraphFinThree_iff_mem]
    simp

/-- **Strict separation between `IsVertexCover` and `IsMinimalVertexCover`.** On
`starHypergraphFinThree`, `{0, 1}` is a vertex cover that is not inclusion-minimal. -/
theorem isVertexCover_and_not_isMinimalVertexCover_starHypergraphFinThree :
    starHypergraphFinThree.IsVertexCover {0, 1} ∧
      ¬ starHypergraphFinThree.IsMinimalVertexCover {0, 1} := by
  refine ⟨?_, ?_⟩
  · rw [isVertexCover_starHypergraphFinThree_iff_mem]
    exact Or.inl (by simp)
  · rw [isMinimalVertexCover_starHypergraphFinThree_iff]
    rintro (h | h)
    · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ (by simp : (1 : Fin 3) ∈ ({0, 1} : Set _))
      simp at h1
    · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) :=
        h ▸ (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _))
      simp at h0

/-- Non-vacuity witnesses on `Fin 3` for `IsStrongIndep`, `IsMaximalMatching`, and
`IsFracVertexCover`. -/
theorem exists_isStrongIndep_isMaximalMatching_isFracVertexCover_fin_three :
    ∃ (I : Set (Fin 3)) (M : Set (Set (Fin 3))) (w : Fin 3 → ℝ),
      starHypergraphFinThree.IsStrongIndep I ∧
        ¬ starHypergraphFinThree.IsStrongIndep {0, 1} ∧
        starHypergraphFinThree.IsMaximalMatching M ∧
        ¬ starHypergraphFinThree.IsMatching {{0, 1}, {0, 2}} ∧
        starHypergraphFinThree.IsFracVertexCover w ∧
        ¬ starHypergraphFinThree.IsFracVertexCover (fun _ ↦ 0) := by
  refine ⟨{1, 2}, {{0, 1}}, fun v ↦ if v = 0 then (1 : ℝ) else 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isStrongIndep_iff]
    rintro e (rfl | rfl) x hx y hy
    · rcases hx.1 with rfl | rfl
      · simp at hx
      · rcases hy.1 with rfl | rfl
        · simp at hy
        · rfl
    · rcases hx.1 with rfl | rfl
      · simp at hx
      · rcases hy.1 with rfl | rfl
        · simp at hy
        · rfl
  · intro hstrong
    have h01 : (0 : Fin 3) = 1 :=
      hstrong {0, 1} (Or.inl rfl) ⟨Or.inl rfl, Or.inl rfl⟩ ⟨Or.inr rfl, Or.inr rfl⟩
    exact absurd h01 (by decide)
  · rw [isMaximalMatching_iff]
    refine ⟨⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.pairwise_singleton _ _⟩, ?_⟩
    intro M' hM' hsub
    refine Set.Subset.antisymm hsub fun e he ↦ ?_
    rcases hM'.1 he with rfl | rfl
    · exact Set.mem_singleton _
    · exfalso
      have h01_mem : ({0, 1} : Set (Fin 3)) ∈ M' := hsub (Set.mem_singleton _)
      have hne : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := by
        intro h
        have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
          h ▸ (by simp : (1 : Fin 3) ∈ ({0, 1} : Set _))
        simp at h1
      have hdisj := hM'.2 h01_mem he hne
      exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _)) (by simp)
  · rw [isMatching_iff]
    rintro ⟨_, hpair⟩
    have hne : ({0, 1} : Set (Fin 3)) ≠ {0, 2} := by
      intro h
      have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) :=
        h ▸ (by simp : (1 : Fin 3) ∈ ({0, 1} : Set _))
      simp at h1
    have hdisj := hpair (Or.inl rfl) (Or.inr rfl) hne
    exact Set.disjoint_left.mp hdisj (by simp : (0 : Fin 3) ∈ ({0, 1} : Set _)) (by simp)
  · rw [isFracVertexCover_iff_sum_toFinset]
    refine ⟨fun v ↦ by split_ifs <;> norm_num, ?_⟩
    rintro e (rfl | rfl)
    · have heq : (Set.toFinite ({0, 1} : Set (Fin 3))).toFinset = {0, 1} := by ext x; simp
      rw [heq, Finset.sum_pair (by decide)]
      norm_num
    · have heq : (Set.toFinite ({0, 2} : Set (Fin 3))).toFinset = {0, 2} := by ext x; simp
      rw [heq, Finset.sum_pair (by decide)]
      norm_num
  · rw [isFracVertexCover_iff_sum_toFinset]
    rintro ⟨_, hsum⟩
    have h1 := hsum {0, 1} (Or.inl rfl)
    rw [Finset.sum_const_zero] at h1
    exact absurd h1 (by norm_num)

/-- Negative `[Nontrivial]` witness on `Fin 3` for `SatisfiesMurakamiUno`: `{0, 1}` fails the
Murakami–Uno minimality condition on `starHypergraphFinThree`. -/
theorem not_satisfiesMurakamiUno_starHypergraphFinThree :
    ¬ starHypergraphFinThree.SatisfiesMurakamiUno {0, 1} := by
  intro hmu
  exact isVertexCover_and_not_isMinimalVertexCover_starHypergraphFinThree.2
    (isMinimalVertexCover_iff_isVertexCover_and_satisfiesMurakamiUno.mpr
      ⟨isVertexCover_and_not_isMinimalVertexCover_starHypergraphFinThree.1, hmu⟩)

/-- Positive and negative `[Nontrivial]` separation witnesses on `Fin 4` for `IsMaximalMatching`:
on the two disjoint `2`-edges `{{0, 1}, {2, 3}}`, the full edge set is an inclusion-maximal
matching whereas the nonempty matching `{{0, 1}}` is not maximal. -/
theorem exists_isMaximalMatching_and_not_isMaximalMatching_fin_four :
    ∃ (H : Hypergraph (Fin 4)) (M₁ M₂ : Set (Set (Fin 4))),
      M₁.Nonempty ∧ M₂.Nonempty ∧
      H.IsMaximalMatching M₁ ∧ H.IsMatching M₂ ∧ ¬ H.IsMaximalMatching M₂ := by
  let H : Hypergraph (Fin 4) :=
    { vertexSet := Set.univ
      edgeSet := {{0, 1}, {2, 3}}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hdisj : Disjoint ({0, 1} : Set (Fin 4)) {2, 3} := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact absurd h (by decide)
  have hM₁ : H.IsMatching E(H) := by
    refine ⟨Set.Subset.rfl, ?_⟩
    rintro e₁ (rfl | rfl) e₂ (rfl | rfl) hne
    · exact (hne rfl).elim
    · exact hdisj
    · exact hdisj.symm
    · exact (hne rfl).elim
  refine ⟨H, E(H), {{0, 1}}, ⟨{0, 1}, Or.inl rfl⟩, ⟨{0, 1}, rfl⟩,
    isMaximalMatching_iff.mpr ⟨hM₁, fun _ hM' hsub ↦ Set.Subset.antisymm hsub hM'.1⟩,
    ⟨Set.singleton_subset_iff.mpr (Or.inl rfl), Set.pairwise_singleton _ _⟩, ?_⟩
  intro hmax
  have heq : ({{0, 1}} : Set (Set (Fin 4))) = E(H) :=
    (isMaximalMatching_iff.mp hmax).2 hM₁ (Set.singleton_subset_iff.mpr (Or.inl rfl))
  have h23 : ({2, 3} : Set (Fin 4)) = {0, 1} := by
    have hm : ({2, 3} : Set (Fin 4)) ∈ ({{0, 1}} : Set (Set (Fin 4))) := heq ▸ Or.inr rfl
    exact Set.mem_singleton_iff.mp hm
  have h2 : (2 : Fin 4) ∈ ({0, 1} : Set (Fin 4)) := h23 ▸ (by simp : (2 : Fin 4) ∈ ({2, 3} : Set _))
  simp at h2

/-- **Strict separation between weak and strong independence on a `3`-uniform hypergraph.**
On the single `3`-edge hypergraph `({0, 1, 2}, {{0, 1, 2}})`, `{0, 1}` is a weak independent set
whose complement `{2}` is a vertex cover, yet `{0, 1}` is not a strong independent set (while
`{0}` is strongly independent). -/
theorem exists_isWeakIndep_and_not_isStrongIndep_fin_three :
    ∃ (H : Hypergraph (Fin 3)),
      H.IsUniform 3 ∧
        H.IsWeakIndep {0, 1} ∧
        H.IsVertexCover ({0, 1} : Set (Fin 3))ᶜ ∧
        ¬ H.IsStrongIndep {0, 1} ∧
        H.IsStrongIndep {0} := by
  let H : Hypergraph (Fin 3) :=
    { vertexSet := Set.univ
      edgeSet := {Set.univ}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  have hweak : H.IsWeakIndep {0, 1} := by
    rw [isWeakIndep_iff]
    rintro _ rfl hsub
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hsub (Set.mem_univ 2)
    simp at h2
  refine ⟨H, ?_, hweak, (H.isVertexCover_compl_iff_isWeakIndep {0, 1}).mpr hweak, ?_,
    H.isStrongIndep_singleton 0⟩
  · rintro _ rfl
    exact ⟨Set.finite_univ, by simp⟩
  · intro hstrong
    have h01 : (0 : Fin 3) = 1 :=
      hstrong Set.univ rfl ⟨Set.mem_univ 0, Or.inl rfl⟩ ⟨Set.mem_univ 1, Or.inr rfl⟩
    exact absurd h01 (by decide)

end SeparationWitnesses

end Hypergraph
