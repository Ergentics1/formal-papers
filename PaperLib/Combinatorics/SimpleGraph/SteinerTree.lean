module

public import PaperLib.Combinatorics.SimpleGraph.SteinerDistance.Basic
public import PaperLib.Optimization.Combinatorial.SteinerTree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

import Mathlib.Tactic.FinCases

/-!
# Steiner Subtrees and Edge-Cut Separation in Trees

This module bridges `PaperLib.SimpleGraph.steinerDist`
(`PaperLib.Combinatorics.SimpleGraph.SteinerDistance.Basic`),
`SimpleGraph.subtreeHull` (`PaperLib.Combinatorics.SimpleGraph.SubtreeHull`),
`SimpleGraph.IsSteinerTree` (`PaperLib.Optimization.Combinatorial.SteinerTree`), and
`SimpleGraph.edgeSide` (`TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide`) for trees:

1. **Steiner tree characterization and uniqueness on `SimpleGraph.subtreeHull`**:
   - In any tree `T`, `T.subtreeHull U` is a `T.IsSteinerTree U` for nonempty `U`
     (`IsTree.isSteinerTree_subtreeHull`), is contained in every connected subgraph `H` of `T`
     spanning `U` (`IsTree.subtreeHull_le_of_connected`), has finite edge set when `U` is finite
     (`IsTree.finite_edgeSet_subtreeHull`), attains `PaperLib.SimpleGraph.steinerDist T U` in
     `Finset.card` form (`IsTree.steinerDist_eq_card_edgeFinset'_subtreeHull`), and is uniquely
     determined among connected subgraphs spanning `U` with minimum edge cardinality
     (`IsTree.eq_subtreeHull_of_connected_of_ncard_eq`,
     `IsTree.eq_subtreeHull_of_connected_of_card_eq`).
2. **Edge-cut separation characterization in finite trees**:
   an edge `s(u, v)` of a finite tree `T` belongs to `T.subtreeHull U` if and only if `U` meets
   both `T.edgeSide u v` and `T.edgeSide v u` (`IsTree.mem_edgeSet_subtreeHull_iff`,
   `IsTree.mem_edgeFinset'_subtreeHull_iff`, `IsTree.mem_edgeFinset'_subtreeHull_sym2_iff`),
   yielding the separating-edge count formula `IsTree.steinerDist_eq_card_separating_edges` and
   the indexed-tuple API `IsTree.mem_edgeFinset'_subtreeHull_range_iff`,
   `IsTree.steinerDist_range_eq_card_edgeFinset'`, and
   `IsTree.steinerDist_range_eq_card_separating_edges`.
3. **Concrete positive and sharpness witnesses**: on `pathGraph 4` (`Fin 4`), `U = {0, 2, 3}` has
   Steiner distance `3`, uses all three path edges, and pulls the non-terminal vertex `1` into
   `(pathGraph 4).subtreeHull U`; off trees, `cycleGraph 3` (`Fin 3`) is not a tree and admits
   two distinct inclusion-minimal connected subgraphs containing `{0, 1}` as well as two distinct
   minimum-cardinality connected subgraphs spanning `Set.univ`.

## Main declarations

- `SimpleGraph.IsTree.isSteinerTree_subtreeHull`,
  `SimpleGraph.IsTree.subtreeHull_le_of_connected`,
  `SimpleGraph.IsTree.finite_edgeSet_subtreeHull`,
  `SimpleGraph.IsTree.steinerDist_eq_card_edgeFinset'_subtreeHull`,
  `SimpleGraph.IsTree.eq_subtreeHull_of_connected_of_ncard_eq`,
  `SimpleGraph.IsTree.eq_subtreeHull_of_connected_of_card_eq`.
- `SimpleGraph.IsTree.mem_edgeSet_subtreeHull_iff`,
  `SimpleGraph.IsTree.mem_edgeFinset'_subtreeHull_iff`,
  `SimpleGraph.IsTree.steinerDist_eq_card_separating_edges`,
  `SimpleGraph.IsTree.mem_edgeFinset'_subtreeHull_sym2_iff`,
  `SimpleGraph.IsTree.mem_edgeFinset'_subtreeHull_of_mem_edgeSet`,
  `SimpleGraph.IsTree.mem_edgeFinset'_subtreeHull_forall_iff`,
  `SimpleGraph.IsTree.mem_edgeFinset'_subtreeHull_range_iff`,
  `SimpleGraph.IsTree.steinerDist_range_eq_card_edgeFinset'`,
  `SimpleGraph.IsTree.steinerDist_range_eq_card_separating_edges`.
- `SimpleGraph.steinerDist_pathGraph_four_witness`,
  `SimpleGraph.not_isTree_cycleGraph_three_witness`,
  `SimpleGraph.exists_two_minimal_connected_subgraphs_cycleGraph_three`,
  `SimpleGraph.exists_two_min_card_connected_subgraphs_cycleGraph_three`.
-/

public section

namespace SimpleGraph

/-! ### Steiner Subtree Properties and Uniqueness on `subtreeHull` -/

section SteinerSubtree

variable {V : Type*}

/-- In a tree `T`, `T.subtreeHull U` is a `T.IsSteinerTree U` for any nonempty `U`. -/
theorem IsTree.isSteinerTree_subtreeHull {T : SimpleGraph V} (hT : T.IsTree) {U : Set V}
    (hU : U.Nonempty) : T.IsSteinerTree U (T.subtreeHull U) :=
  ⟨(hT.isSubtreeHullOf_subtreeHull hU).1.isTree, (hT.isSubtreeHullOf_subtreeHull hU).2.1⟩

/-- In a tree `T`, every connected subgraph `H` containing `U` contains `T.subtreeHull U`. -/
theorem IsTree.subtreeHull_le_of_connected {T : SimpleGraph V} (hT : T.IsTree) {U : Set V}
    {H : T.Subgraph} (hH : H.Connected) (hU : U ⊆ H.verts) :
    T.subtreeHull U ≤ H :=
  subtreeHull_le_of_isSubtree
    ((Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic H).mpr hH) hU

/-- In a tree `T`, `(T.subtreeHull U).edgeSet` is finite whenever `U` is finite. -/
theorem IsTree.finite_edgeSet_subtreeHull {T : SimpleGraph V} (hT : T.IsTree) {U : Set V}
    (hU : U.Finite) : (T.subtreeHull U).edgeSet.Finite := by
  have hverts : (T.subtreeHull U).verts.Finite := (hT.finite_verts_subtreeHull_iff U).mpr hU
  have : Finite (T.subtreeHull U).verts := hverts.to_subtype
  rw [← (T.subtreeHull U).image_coe_edgeSet_coe]
  exact (Set.toFinite (T.subtreeHull U).coe.edgeSet).image _

/-- In a finite tree `T`, the Steiner distance of any nonempty subset `U` equals
`(T.subtreeHull U).edgeFinset'.card`. -/
theorem IsTree.steinerDist_eq_card_edgeFinset'_subtreeHull [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {U : Set V} (hU : U.Nonempty) :
    PaperLib.SimpleGraph.steinerDist T U = (T.subtreeHull U).edgeFinset'.card := by
  rw [PaperLib.SimpleGraph.IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull hT hU (Set.toFinite U),
    ← (T.subtreeHull U).coe_edgeFinset', Set.ncard_coe_finset]

private lemma finite_verts_of_connected_of_finite_edgeSet {G : SimpleGraph V}
    {H : G.Subgraph} (hH : H.Connected) (hfin : H.edgeSet.Finite) :
    H.verts.Finite := by
  obtain ⟨r, hr⟩ := hH.nonempty
  have hsub : H.verts ⊆ insert r (⋃ e ∈ H.edgeSet, (e : Set V)) := by
    intro v hv
    obtain ⟨w⟩ := hH ⟨r, hr⟩ ⟨v, hv⟩
    suffices key : ∀ {a b : H.verts}, H.coe.Walk a b →
        a.1 ∈ insert r (⋃ e ∈ H.edgeSet, (e : Set V)) →
        b.1 ∈ insert r (⋃ e ∈ H.edgeSet, (e : Set V)) from
      key w (Or.inl rfl)
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _z hadj _ ih =>
      intro _
      exact ih (Or.inr (Set.mem_biUnion (hadj : s(x.1, y.1) ∈ H.edgeSet)
        (Sym2.mem_mk_right x.1 y.1)))
  refine ((hfin.biUnion fun e _ ↦ ?_).insert r).subset hsub
  induction e using Sym2.ind with | _ a b =>
  have hpair : (s(a, b) : Set V) = {a, b} := by
    ext x
    simp
  rw [hpair]
  exact (Set.finite_singleton b).insert a

/-- Uniqueness of the minimum-edge connected subgraph spanning `U` in a tree `T` (`Set.ncard`
form). -/
theorem IsTree.eq_subtreeHull_of_connected_of_ncard_eq {T : SimpleGraph V} (hT : T.IsTree)
    {U : Set V} (hU : U.Nonempty) {H : T.Subgraph} (hH : H.Connected) (hUH : U ⊆ H.verts)
    (hfin : H.edgeSet.Finite) (hcard : H.edgeSet.ncard = PaperLib.SimpleGraph.steinerDist T U) :
    H = T.subtreeHull U := by
  have hHverts : H.verts.Finite := finite_verts_of_connected_of_finite_edgeSet hH hfin
  have hUfin : U.Finite := hHverts.subset hUH
  rw [PaperLib.SimpleGraph.IsTree.steinerDist_eq_ncard_edgeSet_subtreeHull hT hU hUfin] at hcard
  have hle : T.subtreeHull U ≤ H := hT.subtreeHull_le_of_connected hH hUH
  have hedge : (T.subtreeHull U).edgeSet = H.edgeSet :=
    Set.eq_of_subset_of_ncard_le (Subgraph.edgeSet_mono hle) hcard.le hfin
  have hverts : H.verts = (T.subtreeHull U).verts := by
    refine le_antisymm ?_ hle.1
    intro v hv
    obtain ⟨r, hrU⟩ := hU
    have hrS : r ∈ (T.subtreeHull U).verts := T.subset_verts_subtreeHull U hrU
    obtain ⟨w⟩ := hH ⟨r, hUH hrU⟩ ⟨v, hv⟩
    suffices key : ∀ {a b : H.verts},
        H.coe.Walk a b → a.1 ∈ (T.subtreeHull U).verts → b.1 ∈ (T.subtreeHull U).verts from
      key w hrS
    intro a b q
    induction q with
    | nil => exact id
    | @cons x y _z hadj _ ih =>
      intro _hx
      apply ih
      have hadjH : s(x.1, y.1) ∈ H.edgeSet := hadj
      rw [← hedge, Subgraph.mem_edgeSet] at hadjH
      exact (T.subtreeHull U).edge_vert hadjH.symm
  ext u v
  · rw [hverts]
  · rw [← Subgraph.mem_edgeSet (G' := H), ← Subgraph.mem_edgeSet (G' := T.subtreeHull U), hedge]

/-- Uniqueness of the minimum-edge connected subgraph spanning `U` in a finite tree `T`
(`Finset.card` form). -/
theorem IsTree.eq_subtreeHull_of_connected_of_card_eq [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {U : Set V} (hU : U.Nonempty) {H : T.Subgraph} (hH : H.Connected)
    (hUH : U ⊆ H.verts) (hcard : H.edgeFinset'.card = PaperLib.SimpleGraph.steinerDist T U) :
    H = T.subtreeHull U := by
  refine hT.eq_subtreeHull_of_connected_of_ncard_eq hU hH hUH (Set.toFinite H.edgeSet) ?_
  rw [← H.coe_edgeFinset', Set.ncard_coe_finset, hcard]

end SteinerSubtree

/-! ### Edge-Cut Characterization in Finite Trees -/

section EdgeCutCharacterization

variable {V : Type*} [Fintype V]

private lemma IsTree.mem_edgeSet_pathSubgraph_iff {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (huv : T.Adj u v) (s t : V) :
    s(u, v) ∈ (hT.pathSubgraph s t).edgeSet ↔
      (s ∈ T.edgeSide u v ∧ t ∈ T.edgeSide v u) ∨
        (s ∈ T.edgeSide v u ∧ t ∈ T.edgeSide u v) := by
  classical
  have hbr : T.IsBridge s(u, v) := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv
  have hcompl : (T.edgeSide u v)ᶜ = T.edgeSide v u :=
    hbr.compl_edgeSide hT.connected.preconnected
  have hnot_iff : ∀ z : V, z ∉ T.edgeSide u v ↔ z ∈ T.edgeSide v u := fun z ↦ by
    rw [← Finset.mem_compl, hcompl]
  rw [hT.pathSubgraph_def, Walk.mem_edges_toSubgraph]
  rcases (hT.connected.preconnected u s).mem_edgeSide_or_mem_edgeSide (v := v) with hs | hs
  · rw [(hT.uniquePath_isPath s t).mem_edges_iff_notMem_edgeSide hT.isAcyclic hs, hnot_iff t]
    have hns : ¬ (s ∈ T.edgeSide v u ∧ t ∈ T.edgeSide u v) := fun ⟨hs', _⟩ ↦
      Finset.disjoint_left.mp hbr.disjoint_edgeSide hs hs'
    tauto
  · have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
    have hcompl' : (T.edgeSide v u)ᶜ = T.edgeSide u v :=
      hbr'.compl_edgeSide hT.connected.preconnected
    have hnot_iff' : ∀ z : V, z ∉ T.edgeSide v u ↔ z ∈ T.edgeSide u v := fun z ↦ by
      rw [← Finset.mem_compl, hcompl']
    rw [Sym2.eq_swap, (hT.uniquePath_isPath s t).mem_edges_iff_notMem_edgeSide hT.isAcyclic hs,
      hnot_iff' t]
    have hns : ¬ (s ∈ T.edgeSide u v ∧ t ∈ T.edgeSide v u) := fun ⟨hs', _⟩ ↦
      Finset.disjoint_left.mp hbr.disjoint_edgeSide hs' hs
    tauto

/-- **Edge-cut characterization of Steiner subtrees in finite trees (`edgeSet` form)**: an edge
`s(u, v)` of a finite tree `T` belongs to `T.subtreeHull U` iff `U` intersects both
`T.edgeSide u v` and `T.edgeSide v u`. -/
theorem IsTree.mem_edgeSet_subtreeHull_iff {T : SimpleGraph V} (hT : T.IsTree) {U : Set V}
    (hU : U.Nonempty) {u v : V} (huv : T.Adj u v) :
    s(u, v) ∈ (T.subtreeHull U).edgeSet ↔
      (∃ x ∈ U, x ∈ T.edgeSide u v) ∧ (∃ y ∈ U, y ∈ T.edgeSide v u) := by
  constructor
  · intro he
    rcases U.subsingleton_or_nontrivial with hsub | hnt
    · obtain ⟨r, hr⟩ := hU
      have hUr : U = {r} := hsub.eq_singleton_of_mem hr
      rw [hUr, T.subtreeHull_singleton r] at he
      simp at he
    · obtain ⟨r, hr⟩ := hU
      rw [hT.subtreeHull_eq_biSup_diff_pathSubgraph hnt hr] at he
      simp only [Subgraph.edgeSet_iSup, Set.mem_iUnion] at he
      obtain ⟨w, hw, hew⟩ := he
      rcases (hT.mem_edgeSet_pathSubgraph_iff huv r w).mp hew with ⟨hr1, hw2⟩ | ⟨hr2, hw1⟩
      · exact ⟨⟨r, hr, hr1⟩, ⟨w, hw.1, hw2⟩⟩
      · exact ⟨⟨w, hw.1, hw1⟩, ⟨r, hr, hr2⟩⟩
  · rintro ⟨⟨x, hxU, hx⟩, ⟨y, hyU, hy⟩⟩
    have hle : hT.pathSubgraph x y ≤ T.subtreeHull U :=
      hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_subtreeHull hU)
        (T.subset_verts_subtreeHull U hxU) (T.subset_verts_subtreeHull U hyU)
    exact Subgraph.edgeSet_mono hle
      ((hT.mem_edgeSet_pathSubgraph_iff huv x y).mpr (Or.inl ⟨hx, hy⟩))

/-- **Edge-cut characterization of Steiner subtrees in finite trees (`edgeFinset'` form)**: an edge
`s(u, v)` of a finite tree `T` belongs to `(T.subtreeHull U).edgeFinset'` iff `U` intersects both
`T.edgeSide u v` and `T.edgeSide v u`. -/
theorem IsTree.mem_edgeFinset'_subtreeHull_iff {T : SimpleGraph V} (hT : T.IsTree)
    {U : Set V} (hU : U.Nonempty) {u v : V} (huv : T.Adj u v) :
    s(u, v) ∈ (T.subtreeHull U).edgeFinset' ↔
      (∃ x ∈ U, x ∈ T.edgeSide u v) ∧ (∃ y ∈ U, y ∈ T.edgeSide v u) := by
  rw [Subgraph.mem_edgeFinset', hT.mem_edgeSet_subtreeHull_iff hU huv]

/-- Unordered-pair (`Sym2.lift`) characterization of edge membership in
`(T.subtreeHull U).edgeFinset'` for a finite tree `T`. -/
theorem IsTree.mem_edgeFinset'_subtreeHull_sym2_iff {T : SimpleGraph V} (hT : T.IsTree)
    {U : Set V} (hU : U.Nonempty) (e : Sym2 V) :
    e ∈ (T.subtreeHull U).edgeFinset' ↔
      e ∈ T.edgeSet ∧
        Sym2.lift
          ⟨fun u v ↦ (∃ x ∈ U, x ∈ T.edgeSide u v) ∧ (∃ y ∈ U, y ∈ T.edgeSide v u),
            fun _ _ ↦ propext and_comm⟩ e := by
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.lift_mk, mem_edgeSet]
  constructor
  · intro he
    have hadj : T.Adj u v := (T.subtreeHull U).edgeSet_subset (Subgraph.mem_edgeFinset'.mp he)
    exact ⟨hadj, (hT.mem_edgeFinset'_subtreeHull_iff hU hadj).mp he⟩
  · rintro ⟨hadj, hsep⟩
    exact (hT.mem_edgeFinset'_subtreeHull_iff hU hadj).mpr hsep

open scoped Classical in
/-- **Separating-edge count formula**: in a finite tree `T`,
`PaperLib.SimpleGraph.steinerDist T U` equals the number of edges `e = s(u, v) ∈ T.edgeFinset`
whose two sides `T.edgeSide u v` and `T.edgeSide v u` both meet `U`. -/
theorem IsTree.steinerDist_eq_card_separating_edges {T : SimpleGraph V} [Fintype T.edgeSet]
    (hT : T.IsTree) {U : Set V} (hU : U.Nonempty) :
    PaperLib.SimpleGraph.steinerDist T U =
      (T.edgeFinset.filter fun e ↦
        Sym2.lift
          ⟨fun u v ↦ (∃ x ∈ U, x ∈ T.edgeSide u v) ∧ (∃ y ∈ U, y ∈ T.edgeSide v u),
            fun _ _ ↦ propext and_comm⟩ e).card := by
  rw [hT.steinerDist_eq_card_edgeFinset'_subtreeHull hU]
  congr 1
  ext e
  rw [Finset.mem_filter, mem_edgeFinset]
  exact hT.mem_edgeFinset'_subtreeHull_sym2_iff hU e

/-- For an edge `e ∈ T.edgeSet` of a finite tree `T`, `e ∈ (T.subtreeHull U).edgeFinset'` iff
`U` intersects both sides of `e` via `Sym2.lift`. -/
theorem IsTree.mem_edgeFinset'_subtreeHull_of_mem_edgeSet {T : SimpleGraph V}
    (hT : T.IsTree) {U : Set V} (hU : U.Nonempty) {e : Sym2 V} (he : e ∈ T.edgeSet) :
    e ∈ (T.subtreeHull U).edgeFinset' ↔
      Sym2.lift
        ⟨fun u v ↦ (∃ x ∈ U, x ∈ T.edgeSide u v) ∧ (∃ y ∈ U, y ∈ T.edgeSide v u),
          fun _ _ ↦ propext and_comm⟩ e := by
  rw [hT.mem_edgeFinset'_subtreeHull_sym2_iff hU e, and_iff_right he]

/-- Universal endpoint-pair characterization of edge membership in
`(T.subtreeHull U).edgeFinset'` for a finite tree `T`. -/
theorem IsTree.mem_edgeFinset'_subtreeHull_forall_iff {T : SimpleGraph V} (hT : T.IsTree)
    {U : Set V} (hU : U.Nonempty) (e : Sym2 V) :
    e ∈ (T.subtreeHull U).edgeFinset' ↔
      e ∈ T.edgeSet ∧
        ∀ u v, e = s(u, v) →
          (∃ x ∈ U, x ∈ T.edgeSide u v) ∧ (∃ y ∈ U, y ∈ T.edgeSide v u) := by
  rw [hT.mem_edgeFinset'_subtreeHull_sym2_iff hU e]
  induction e using Sym2.ind with | _ a b =>
  rw [Sym2.lift_mk]
  refine and_congr_right' ⟨fun h u v heq ↦ ?_, fun h ↦ h a b rfl⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · exact h.symm

/-- Tuple Steiner subtree edge-cut characterization: for `i : Fin k → V` (`1 ≤ k`), `s(u, v)`
belongs to `(T.subtreeHull (Set.range i)).edgeFinset'` iff `i` visits both `T.edgeSide u v` and
`T.edgeSide v u`. -/
theorem IsTree.mem_edgeFinset'_subtreeHull_range_iff {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k → V) {u v : V} (huv : T.Adj u v) :
    s(u, v) ∈ (T.subtreeHull (Set.range i)).edgeFinset' ↔
      (∃ j₁ : Fin k, i j₁ ∈ T.edgeSide u v) ∧ (∃ j₂ : Fin k, i j₂ ∈ T.edgeSide v u) := by
  have hne : (Set.range i).Nonempty := ⟨i ⟨0, hk⟩, Set.mem_range_self _⟩
  rw [hT.mem_edgeFinset'_subtreeHull_iff hne huv]
  simp only [Set.mem_range, exists_exists_eq_and]

/-- Tuple Steiner distance formula: for `i : Fin k → V` (`1 ≤ k`) in a finite tree `T`,
`PaperLib.SimpleGraph.steinerDist T (Set.range i)` equals
`(T.subtreeHull (Set.range i)).edgeFinset'.card`. -/
theorem IsTree.steinerDist_range_eq_card_edgeFinset' {T : SimpleGraph V} (hT : T.IsTree)
    {k : ℕ} (hk : 1 ≤ k) (i : Fin k → V) :
    PaperLib.SimpleGraph.steinerDist T (Set.range i) =
      (T.subtreeHull (Set.range i)).edgeFinset'.card :=
  hT.steinerDist_eq_card_edgeFinset'_subtreeHull ⟨i ⟨0, hk⟩, Set.mem_range_self _⟩

open scoped Classical in
/-- **Tuple separating-edge count formula**: for `i : Fin k → V` (`1 ≤ k`) in a finite tree `T`,
`PaperLib.SimpleGraph.steinerDist T (Set.range i)` equals the number of edges
`e = s(u, v) ∈ T.edgeFinset` such that `i` visits both `T.edgeSide u v` and `T.edgeSide v u`. -/
theorem IsTree.steinerDist_range_eq_card_separating_edges {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) {k : ℕ} (hk : 1 ≤ k) (i : Fin k → V) :
    PaperLib.SimpleGraph.steinerDist T (Set.range i) =
      (T.edgeFinset.filter fun e ↦
        Sym2.lift
          ⟨fun u v ↦
            (∃ j₁ : Fin k, i j₁ ∈ T.edgeSide u v) ∧
              (∃ j₂ : Fin k, i j₂ ∈ T.edgeSide v u),
            fun _ _ ↦ propext and_comm⟩ e).card := by
  rw [hT.steinerDist_eq_card_separating_edges ⟨i ⟨0, hk⟩, Set.mem_range_self _⟩]
  congr 1
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [Finset.mem_filter, Sym2.lift_mk, Set.mem_range, exists_exists_eq_and]

end EdgeCutCharacterization

/-! ### Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness on `pathGraph 4` (`Fin 4`)**: `pathGraph 4` is a tree, the Steiner distance
of `{0, 2, 3}` is `3`, all three path edges belong to `(pathGraph 4).subtreeHull {0, 2, 3}`, and
the non-terminal Steiner vertex `1` belongs to its vertex set. -/
theorem steinerDist_pathGraph_four_witness :
    (pathGraph 4).IsTree ∧
      PaperLib.SimpleGraph.steinerDist (pathGraph 4) ({0, 2, 3} : Set (Fin 4)) = 3 ∧
      s((0 : Fin 4), 1) ∈ ((pathGraph 4).subtreeHull ({0, 2, 3} : Set (Fin 4))).edgeFinset' ∧
      s((1 : Fin 4), 2) ∈ ((pathGraph 4).subtreeHull ({0, 2, 3} : Set (Fin 4))).edgeFinset' ∧
      s((2 : Fin 4), 3) ∈ ((pathGraph 4).subtreeHull ({0, 2, 3} : Set (Fin 4))).edgeFinset' ∧
      (1 : Fin 4) ∈ ((pathGraph 4).subtreeHull ({0, 2, 3} : Set (Fin 4))).verts := by
  have hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  let U : Set (Fin 4) := {0, 2, 3}
  have hU : U.Nonempty := ⟨0, by simp [U]⟩
  have hadj01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have hadj12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have hadj23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have he01 : s((0 : Fin 4), 1) ∈ ((pathGraph 4).subtreeHull U).edgeFinset' := by
    rw [hT.mem_edgeFinset'_subtreeHull_iff hU hadj01]
    refine ⟨⟨0, by simp [U], self_mem_edgeSide _ _ _⟩, ⟨2, by simp [U], ?_⟩⟩
    rw [mem_edgeSide]
    exact Adj.reachable (deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩)
  have he12 : s((1 : Fin 4), 2) ∈ ((pathGraph 4).subtreeHull U).edgeFinset' := by
    rw [hT.mem_edgeFinset'_subtreeHull_iff hU hadj12]
    refine ⟨⟨0, by simp [U], ?_⟩, ⟨2, by simp [U], self_mem_edgeSide _ _ _⟩⟩
    rw [mem_edgeSide]
    exact Adj.reachable (deleteEdges_adj.mpr ⟨by simp [pathGraph_adj], by decide⟩)
  have he23 : s((2 : Fin 4), 3) ∈ ((pathGraph 4).subtreeHull U).edgeFinset' := by
    rw [hT.mem_edgeFinset'_subtreeHull_iff hU hadj23]
    exact ⟨⟨2, by simp [U], self_mem_edgeSide _ _ _⟩, ⟨3, by simp [U], self_mem_edgeSide _ _ _⟩⟩
  have h1verts : (1 : Fin 4) ∈ ((pathGraph 4).subtreeHull U).verts :=
    ((pathGraph 4).subtreeHull U).edge_vert (Subgraph.mem_edgeFinset'.mp he01).symm
  have hdist : PaperLib.SimpleGraph.steinerDist (pathGraph 4) U = 3 := by
    rw [hT.steinerDist_eq_card_edgeFinset'_subtreeHull hU]
    have hfilt : ((pathGraph 4).subtreeHull U).edgeFinset' = (pathGraph 4).edgeFinset := by
      refine Finset.Subset.antisymm ((pathGraph 4).subtreeHull U).edgeFinset'_subset ?_
      intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with | _ a b =>
      rw [mem_edgeSet, pathGraph_adj] at he
      fin_cases a <;> fin_cases b <;> simp at he
      · exact he01
      · rw [Sym2.eq_swap]; exact he01
      · exact he12
      · rw [Sym2.eq_swap]; exact he12
      · exact he23
      · rw [Sym2.eq_swap]; exact he23
    have hc := hT.card_edgeFinset
    rw [← hfilt, Fintype.card_fin] at hc
    omega
  exact ⟨hT, hdist, he01, he12, he23, h1verts⟩

/-- **Sharpness witness (`cycleGraph 3` is not a tree)**: `cycleGraph 3` (`Fin 3`) fails
`SimpleGraph.IsTree`. -/
theorem not_isTree_cycleGraph_three_witness : ¬ (cycleGraph 3).IsTree := by
  intro h
  have hc := h.isAcyclic.ncard_edgeSet_add_one_le_card
  rw [← coe_edgeFinset, Set.ncard_coe_finset] at hc
  have he : (cycleGraph 3).edgeFinset.card = 3 := by decide
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  omega

/-- **Sharpness witness for uniqueness off trees (`cycleGraph 3`, terminal set `{0, 1}`)**:
`cycleGraph 3` admits two distinct `≤`-minimal connected subgraphs containing `{0, 1}`: the single
edge `0 — 1` (of edge cardinality `1 = PaperLib.SimpleGraph.steinerDist (cycleGraph 3) {0, 1}`) and
the two-edge path `0 — 2 — 1` (of edge cardinality `2`). -/
theorem exists_two_minimal_connected_subgraphs_cycleGraph_three :
    ∃ H₁ H₂ : (cycleGraph 3).Subgraph,
      H₁ ≠ H₂ ∧
      H₁.Connected ∧ ({0, 1} : Set (Fin 3)) ⊆ H₁.verts ∧ H₁.edgeFinset'.card = 1 ∧
      (∀ H' ≤ H₁, H'.Connected → ({0, 1} : Set (Fin 3)) ⊆ H'.verts → H' = H₁) ∧
      H₂.Connected ∧ ({0, 1} : Set (Fin 3)) ⊆ H₂.verts ∧ H₂.edgeFinset'.card = 2 ∧
      (∀ H' ≤ H₂, H'.Connected → ({0, 1} : Set (Fin 3)) ⊆ H'.verts → H' = H₂) := by
  have hadj01 : (cycleGraph 3).Adj 0 1 := by decide
  have hadj02 : (cycleGraph 3).Adj 0 2 := by decide
  have hadj21 : (cycleGraph 3).Adj 2 1 := by decide
  let H₁ : (cycleGraph 3).Subgraph := (cycleGraph 3).subgraphOfAdj hadj01
  let H₂ : (cycleGraph 3).Subgraph :=
    (cycleGraph 3).subgraphOfAdj hadj02 ⊔ (cycleGraph 3).subgraphOfAdj hadj21
  refine ⟨H₁, H₂, ?_, Subgraph.subgraphOfAdj_connected hadj01, by simp [H₁], ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro h
    have hmem : s((0 : Fin 3), 2) ∈ H₂.edgeSet := by simp [H₂]
    rw [← h] at hmem
    simp [H₁] at hmem
  · have h1 : H₁.edgeFinset' = {s(0, 1)} := by
      ext e
      simp [H₁]
    rw [h1, Finset.card_singleton]
  · intro H' hle hH' hsub
    have hverts : H'.verts = H₁.verts := by
      refine le_antisymm hle.1 ?_
      simp only [H₁, subgraphOfAdj_verts]
      exact hsub
    refine le_antisymm hle ⟨hverts.symm.le, fun a b hab ↦ ?_⟩
    have ha : a ∈ H₁.verts := H₁.edge_vert hab
    have hb : b ∈ H₁.verts := H₁.edge_vert hab.symm
    simp only [H₁, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    obtain ⟨w⟩ := hH' ⟨0, hsub (by simp)⟩ ⟨1, hsub (by simp)⟩
    rcases w with _ | ⟨hxy, _⟩
    rename_i y _
    have hy : y = ⟨1, hsub (by simp)⟩ := by
      have hyH1 : y.1 ∈ H₁.verts := hle.1 y.2
      simp only [H₁, subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hyH1
      rcases hyH1 with hy0 | hy1
      · exact absurd (Subtype.ext hy0.symm) hxy.ne
      · exact Subtype.ext hy1
    subst hy
    have h01 : H'.Adj 0 1 := hxy
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab.ne
    · exact h01
    · exact h01.symm
    · exact absurd rfl hab.ne
  · exact Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected hadj02).preconnected
      (Subgraph.subgraphOfAdj_connected hadj21).preconnected ⟨2, by simp⟩
  · intro x hx
    rcases hx with rfl | rfl <;> simp [H₂]
  · have h2 : H₂.edgeFinset' = {s(0, 2), s(2, 1)} := by
      ext e
      simp [H₂, or_comm]
    rw [h2, Finset.card_pair (by decide)]
  · intro H' hle hH' hsub
    obtain ⟨w01⟩ := hH' ⟨0, hsub (by simp)⟩ ⟨1, hsub (by simp)⟩
    have h02 : H'.Adj 0 2 := by
      rcases w01 with _ | ⟨hxy, _⟩
      rename_i y _
      rcases y with ⟨y, hy⟩
      have hyH2 : H₂.Adj 0 y := hle.2 hxy
      have hy2 : y = 2 := by
        fin_cases y <;> simp_all [H₂]
      subst hy2
      exact hxy
    obtain ⟨w10⟩ := hH' ⟨1, hsub (by simp)⟩ ⟨0, hsub (by simp)⟩
    have h12 : H'.Adj 1 2 := by
      rcases w10 with _ | ⟨hxy, _⟩
      rename_i y _
      rcases y with ⟨y, hy⟩
      have hyH2 : H₂.Adj 1 y := hle.2 hxy
      have hy2 : y = 2 := by
        fin_cases y <;> simp_all [H₂]
      subst hy2
      exact hxy
    have h21 : H'.Adj 2 1 := h12.symm
    have hverts : H'.verts = H₂.verts := by
      refine le_antisymm hle.1 fun v hv ↦ ?_
      simp only [H₂, Subgraph.verts_sup, subgraphOfAdj_verts, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hv
      rcases hv with (rfl | rfl) | (rfl | rfl)
      · exact hsub (by simp)
      · exact H'.edge_vert h02.symm
      · exact H'.edge_vert h02.symm
      · exact hsub (by simp)
    refine le_antisymm hle ⟨hverts.symm.le, fun a b hab ↦ ?_⟩
    simp only [H₂, Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq_iff] at hab
    rcases hab with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact h02
    · exact h02.symm
    · exact h21
    · exact h12

/-- **Sharpness witness for minimum-cardinality Steiner trees off trees (`cycleGraph 3`, terminal
set `Set.univ`)**: `cycleGraph 3` admits two distinct connected subgraphs containing `Set.univ`
both attaining the minimum edge cardinality
`2 = PaperLib.SimpleGraph.steinerDist (cycleGraph 3) Set.univ`. -/
theorem exists_two_min_card_connected_subgraphs_cycleGraph_three :
    ∃ H₁ H₂ : (cycleGraph 3).Subgraph,
      H₁ ≠ H₂ ∧
      H₁.Connected ∧ Set.univ ⊆ H₁.verts ∧
      H₁.edgeFinset'.card = PaperLib.SimpleGraph.steinerDist (cycleGraph 3) Set.univ ∧
      H₂.Connected ∧ Set.univ ⊆ H₂.verts ∧
      H₂.edgeFinset'.card = PaperLib.SimpleGraph.steinerDist (cycleGraph 3) Set.univ := by
  have hadj01 : (cycleGraph 3).Adj 0 1 := by decide
  have hadj12 : (cycleGraph 3).Adj 1 2 := by decide
  have hadj02 : (cycleGraph 3).Adj 0 2 := by decide
  have hadj21 : (cycleGraph 3).Adj 2 1 := by decide
  let H₁ : (cycleGraph 3).Subgraph :=
    (cycleGraph 3).subgraphOfAdj hadj01 ⊔ (cycleGraph 3).subgraphOfAdj hadj12
  let H₂ : (cycleGraph 3).Subgraph :=
    (cycleGraph 3).subgraphOfAdj hadj02 ⊔ (cycleGraph 3).subgraphOfAdj hadj21
  have hH₁_conn : H₁.Connected :=
    Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected hadj01).preconnected
      (Subgraph.subgraphOfAdj_connected hadj12).preconnected ⟨1, by simp⟩
  have hH₂_conn : H₂.Connected :=
    Subgraph.connected_sup (Subgraph.subgraphOfAdj_connected hadj02).preconnected
      (Subgraph.subgraphOfAdj_connected hadj21).preconnected ⟨2, by simp⟩
  have hH₁_verts : Set.univ ⊆ H₁.verts := fun v _ ↦ by
    fin_cases v <;> simp [H₁]
  have hH₂_verts : Set.univ ⊆ H₂.verts := fun v _ ↦ by
    fin_cases v <;> simp [H₂]
  have hH₁_card : H₁.edgeFinset'.card = 2 := by
    have h1 : H₁.edgeFinset' = {s(0, 1), s(1, 2)} := by ext e; simp [H₁, or_comm]
    rw [h1, Finset.card_pair (by decide)]
  have hH₂_card : H₂.edgeFinset'.card = 2 := by
    have h2 : H₂.edgeFinset' = {s(0, 2), s(2, 1)} := by ext e; simp [H₂, or_comm]
    rw [h2, Finset.card_pair (by decide)]
  have hdist : PaperLib.SimpleGraph.steinerDist (cycleGraph 3) Set.univ = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := PaperLib.SimpleGraph.steinerDist_le_ncard_edgeSet hH₁_conn
        (Set.toFinite H₁.verts) hH₁_verts
      rwa [← H₁.coe_edgeFinset', Set.ncard_coe_finset, hH₁_card] at hle
    · rw [PaperLib.SimpleGraph.steinerDist_def]
      refine le_csInf ⟨2, H₁, hH₁_conn, Set.toFinite H₁.verts, hH₁_verts, ?_⟩ ?_
      · rw [← H₁.coe_edgeFinset', Set.ncard_coe_finset, hH₁_card]
      · rintro n ⟨H, hHconn, _, huniv, rfl⟩
        have htree : (cycleGraph 3).IsSteinerTree Set.univ H ∨ ¬ H.coe.IsAcyclic :=
          em H.coe.IsAcyclic |>.imp (fun ha ↦ ⟨⟨hHconn.coe, ha⟩, huniv⟩) id
        rcases htree with hst | hcyc
        · have hc := hst.card_edgeFinset'_add_one
          have hv : H.verts = Set.univ := Set.eq_univ_of_univ_subset huniv
          rw [hv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
          rw [← H.coe_edgeFinset', Set.ncard_coe_finset]
          omega
        · rw [isAcyclic_iff_forall_not_isCycle] at hcyc
          push Not at hcyc
          obtain ⟨v, c, hc⟩ := hcyc
          have hlen : 3 ≤ c.length := hc.three_le_length
          have hnodup : c.edges.Nodup := hc.edges_nodup
          have hinj : Function.Injective (Sym2.map (Subtype.val : H.verts → Fin 3)) := by
            intro e₁ e₂ h
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            simpa [Sym2.eq, Subtype.ext_iff] using h
          have hsub : (c.edges.map (Sym2.map Subtype.val)).toFinset ⊆ H.edgeFinset' := by
            intro e he
            rw [Subgraph.mem_edgeFinset']
            obtain ⟨e', he', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
            have hce : e' ∈ H.coe.edgeSet := c.edges_subset_edgeSet he'
            induction e' using Sym2.ind with | _ a b =>
            exact hce
          have hcard_le := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup (hnodup.map hinj), List.length_map,
            c.length_edges] at hcard_le
          rw [← H.coe_edgeFinset', Set.ncard_coe_finset]
          omega
  refine ⟨H₁, H₂, ?_, hH₁_conn, hH₁_verts, hH₁_card.trans hdist.symm, hH₂_conn, hH₂_verts,
    hH₂_card.trans hdist.symm⟩
  intro h
  have hmem : s((0 : Fin 3), 2) ∈ H₂.edgeSet := by simp [H₂]
  rw [← h] at hmem
  simp [H₁] at hmem

end Witnesses

end SimpleGraph
