module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.Digraph.OutStarPacking
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import Mathlib.Data.Set.Card

/-!
# Oriented Forests, Rooted Forests, Rooted Trees, and Structural Deletion Calculus

This module develops oriented forests, oriented trees, rooted forests (arborescence forests), and
rooted trees (arborescences) on arbitrary and finite vertex types `V`, building directly on
`Digraph V` from `PaperLib.Combinatorics.Digraph.Basic`,
`PaperLib.Combinatorics.Digraph.Acyclic`, `PaperLib.Combinatorics.Digraph.Eulerian`,
`PaperLib.Combinatorics.Digraph.OutStarPacking`, and `Mathlib.Combinatorics.SimpleGraph.Acyclic`:

1. **Active vertex sets (`Digraph.activeVertices`)**: the `Finset` of non-isolated vertices of a
   finite digraph `D` (using `Classical.decPred` to avoid decidability diamonds), with empty,
   monotone, and cardinality bounds.
2. **Oriented and rooted forests and trees**: `Digraph.IsOrientedForest`, `Digraph.IsOrientedTree`,
   `Digraph.IsRootedForest`, and `Digraph.IsRootedTree`, with `isRootedForest_iff_inDegree_le_one`,
   directed acyclicity (`IsOrientedForest.isAcyclic`, `IsRootedForest.isAcyclic`), unique-root
   reachability (`IsRootedTree.existsUnique_root`), `D.arcCount + 1 = Fintype.card V`, and finite
   rooted-forest arc/source counting (`IsRootedForest.arcCount_eq_card_nonSources`,
   `IsRootedForest.arcCount_add_card_active_sources`).
3. **Vertex and arc deletion calculus**: extending `Digraph.deleteVertices` with
   `Digraph.deleteVertex` and `Digraph.deleteArc`, preserving `IsOrientedForest` and
   `IsRootedForest`, with explicit degree, source/sink, arc-count, and active-vertex formulas.
4. **Inductive sink-parent structure**: `IsAcyclic.exists_nonSink_forall_outNeighbor_isSink`,
   `IsRootedForest.exists_active_sink`, and exact arc-count and active-vertex formulas when
   deleting a vertex whose out-neighbors are all sinks in a rooted forest.
5. **Canonical families and witnesses**: `Digraph.directedPath`, `Digraph.outStar`, and
   `Digraph.inStar`, with `Fin 3` witnesses separating rooted trees from oriented trees.

## Main declarations

- `Digraph.activeVertices`, `Digraph.mem_activeVertices_iff`, `Digraph.activeVertices_bot`,
  `Digraph.activeVertices_mono`, `Digraph.card_activeVertices_le`
- `Digraph.IsOrientedForest`, `Digraph.IsOrientedTree`, `Digraph.IsRootedForest`,
  `Digraph.IsRootedTree`, `Digraph.isRootedForest_iff_inDegree_le_one`,
  `Digraph.IsOrientedForest.isAcyclic`, `Digraph.IsRootedForest.isAcyclic`
- `Digraph.IsRootedTree.existsUnique_root`, `Digraph.IsRootedTree.arcCount_add_one_eq_card`,
  `Digraph.IsRootedForest.arcCount_eq_card_nonSources`,
  `Digraph.IsRootedForest.arcCount_add_card_active_sources`
- `Digraph.deleteVertex`, `Digraph.deleteArc`,
  `Digraph.IsOrientedForest.deleteVertices`, `Digraph.IsRootedForest.deleteVertices`,
  `Digraph.IsRootedForest.deleteVertex`, `Digraph.IsRootedForest.deleteArc`
- `Digraph.IsAcyclic.exists_nonSink_forall_outNeighbor_isSink`,
  `Digraph.IsRootedForest.exists_active_sink`,
  `Digraph.IsRootedForest.arcCount_deleteVertex_of_forall_outNeighbor_isSink`,
  `Digraph.IsRootedForest.activeVertices_deleteVertex_of_isSource_of_forall_outNeighbor_isSink`,
  `Digraph.IsRootedForest.card_activeVertices_deleteVertex_of_isSource`,
  `Digraph.IsRootedForest.card_activeVertices_deleteVertex_of_not_isSource`
- `Digraph.directedPath`, `Digraph.isRootedTree_orientedPath`, `Digraph.outStar`,
  `Digraph.isRootedTree_outStar`, `Digraph.inStar`, `Digraph.isOrientedTree_inStar`,
  `Digraph.not_isRootedForest_inStar`,
  `Digraph.exists_fin_three_isRootedTree_and_not_isRootedForest`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section ActiveVertices
variable {V : Type*} [Fintype V]

/-- The finite set of active (non-isolated) vertices of `D`, using `Classical.decPred` to avoid
decidability diamonds. -/
noncomputable def activeVertices (D : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ ∃ u, D.Adj v u ∨ D.Adj u v) (Classical.decPred _) Finset.univ

lemma activeVertices_def (D : Digraph V) :
    D.activeVertices =
      @Finset.filter V (fun v ↦ ∃ u, D.Adj v u ∨ D.Adj u v) (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_activeVertices_iff {D : Digraph V} {v : V} :
    v ∈ D.activeVertices ↔ ∃ u, D.Adj v u ∨ D.Adj u v := by simp [activeVertices_def]

theorem mem_activeVertices_iff_isActive {D : Digraph V} {v : V} :
    v ∈ D.activeVertices ↔ D.IsActive v := by simp [mem_activeVertices_iff, isActive_iff]

/-- A vertex is active in `D` iff it is not simultaneously a source and a sink. -/
theorem mem_activeVertices_iff_not_isSource_or_not_isSink {D : Digraph V} {v : V} :
    v ∈ D.activeVertices ↔ ¬ D.IsSource v ∨ ¬ D.IsSink v := by
  rw [mem_activeVertices_iff, isSource_iff, isSink_iff]; push Not
  exact ⟨fun ⟨u, h⟩ ↦ h.elim (fun h' ↦ .inr ⟨u, h'⟩) (fun h' ↦ .inl ⟨u, h'⟩),
    fun h ↦ h.elim (fun ⟨u, h'⟩ ↦ ⟨u, .inr h'⟩) (fun ⟨u, h'⟩ ↦ ⟨u, .inl h'⟩)⟩

@[simp] theorem activeVertices_bot : (⊥ : Digraph V).activeVertices = ∅ := by ext v; simp

/-- `Digraph.activeVertices` is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem activeVertices_mono : Monotone (activeVertices (V := V)) :=
  fun _ _ hle _ hv ↦ (mem_activeVertices_iff.mp hv).elim fun u hu ↦
    mem_activeVertices_iff.mpr ⟨u, hu.imp (@hle _ _) (@hle _ _)⟩

/-- The number of active vertices is at most `Fintype.card V`. -/
theorem card_activeVertices_le (D : Digraph V) : D.activeVertices.card ≤ Fintype.card V :=
  D.activeVertices.card_le_univ

@[simp] theorem activeVertices_reverse (D : Digraph V) :
    D.reverse.activeVertices = D.activeVertices := by ext v; simp [or_comm]

theorem mem_activeVertices_of_adj_left {D : Digraph V} {u v : V} (h : D.Adj u v) :
    u ∈ D.activeVertices := mem_activeVertices_iff.mpr ⟨v, .inl h⟩

theorem mem_activeVertices_of_adj_right {D : Digraph V} {u v : V} (h : D.Adj u v) :
    v ∈ D.activeVertices := mem_activeVertices_iff.mpr ⟨u, .inr h⟩

end ActiveVertices

section RootedForestsAndTrees
variable {V : Type*}

private lemma adj_toSimpleGraphInclusive_of_adj {D : Digraph V} (hloop : D.IsLoopless)
    {u w : V} (h : D.Adj u w) : D.toSimpleGraphInclusive.Adj u w := by
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]; exact ⟨hloop.ne_of_adj h, .inl h⟩

private def arrowWalkToSimpleWalk {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk D.AdjHom x y → D.toSimpleGraphInclusive.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleWalk hloop p).concat (adj_toSimpleGraphInclusive_of_adj hloop e.down)

private lemma arrowWalkToSimpleWalk_support {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).support = TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p := by
  intro y p; induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons : (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).support =
        ((arrowWalkToSimpleWalk hloop p).concat
          (adj_toSimpleGraphInclusive_of_adj hloop e.down)).support := rfl
    rw [hcons, SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma arrowWalkToSimpleWalk_length {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).length = TauCeti.ArrowWalk.length (Q := D.AdjHom) p := by
  intro y p; induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons : (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).length =
        ((arrowWalkToSimpleWalk hloop p).concat
          (adj_toSimpleGraphInclusive_of_adj hloop e.down)).length := rfl
    rw [hcons, SimpleGraph.Walk.length_concat, ih]; rfl

/-- A digraph `D` is an oriented forest if it is oriented (asymmetric) and its inclusive
underlying simple graph is acyclic. -/
def IsOrientedForest (D : Digraph V) : Prop := D.IsOriented ∧ D.toSimpleGraphInclusive.IsAcyclic

lemma isOrientedForest_def (D : Digraph V) :
    D.IsOrientedForest = (D.IsOriented ∧ D.toSimpleGraphInclusive.IsAcyclic) := rfl

@[grind =] theorem isOrientedForest_iff {D : Digraph V} :
    D.IsOrientedForest ↔ D.IsOriented ∧ D.toSimpleGraphInclusive.IsAcyclic := .rfl

theorem IsOrientedForest.isOriented {D : Digraph V} (h : D.IsOrientedForest) : D.IsOriented := h.1

theorem IsOrientedForest.isLoopless {D : Digraph V} (h : D.IsOrientedForest) : D.IsLoopless :=
  h.1.isLoopless

theorem IsOrientedForest.isAcyclic_toSimpleGraphInclusive {D : Digraph V}
    (h : D.IsOrientedForest) : D.toSimpleGraphInclusive.IsAcyclic := h.2

@[simp] theorem isOrientedForest_bot : (⊥ : Digraph V).IsOrientedForest := by
  refine ⟨isOriented_bot, ?_⟩
  have hbot : (⊥ : Digraph V).toSimpleGraphInclusive = ⊥ := by
    ext u v; simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact hbot ▸ SimpleGraph.isAcyclic_bot

/-- Being an oriented forest is downward closed under spanning subdigraph inclusion. -/
theorem IsOrientedForest.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₂.IsOrientedForest) :
    D₁.IsOrientedForest := by
  refine ⟨h.1.anti hle, h.2.anti fun u v huv ↦ ?_⟩
  exact ⟨huv.1, huv.2.imp (@hle _ _) (@hle _ _)⟩

@[simp] theorem isOrientedForest_reverse_iff {D : Digraph V} :
    D.reverse.IsOrientedForest ↔ D.IsOrientedForest := by simp [isOrientedForest_iff]

/-- Every oriented forest is directed-acyclic (`Digraph.IsAcyclic`). -/
theorem IsOrientedForest.isAcyclic {D : Digraph V} (h : D.IsOrientedForest) : D.IsAcyclic := by
  rw [isAcyclic_iff_not_exists_isCycle]
  rintro ⟨v, c, hc⟩
  have hc_pos : 0 < c.length := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
  have hc_nodup : c.vertices.tail.Nodup := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.2
  have hloop : D.IsLoopless := h.isLoopless
  let w : D.toSimpleGraphInclusive.Walk v v := arrowWalkToSimpleWalk hloop c
  have hw_supp : w.support = c.vertices := arrowWalkToSimpleWalk_support hloop c
  have hw_len : w.length = c.length := arrowWalkToSimpleWalk_length hloop c
  have hw_ne_nil : ¬ w.Nil := by rw [← SimpleGraph.Walk.length_eq_zero_iff, hw_len]; omega
  have hw_tail_nodup : w.support.tail.Nodup := hw_supp ▸ hc_nodup
  have hw_three_le : 3 ≤ w.length := by
    rw [hw_len]
    cases c with
    | nil => exact (Nat.lt_irrefl 0 hc_pos).elim
    | @cons u _ p e =>
      cases p with
      | nil => exact (hloop v e.down).elim
      | @cons x _ q f =>
        cases q with
        | nil => exact (h.1 f.down e.down).elim
        | @cons y _ r g =>
          have h3 : TauCeti.ArrowWalk.length (Q := D.AdjHom)
              (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons r g) f) e) =
              TauCeti.ArrowWalk.length (Q := D.AdjHom) r + 1 + 1 + 1 := rfl
          change 3 ≤ TauCeti.ArrowWalk.length (Q := D.AdjHom)
            (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons r g) f) e)
          omega
  have hw_tail_path : w.tail.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (by rwa [w.support_tail_of_not_nil hw_ne_nil])
  exact h.2 w (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨hw_tail_path, hw_three_le⟩)

/-- A digraph `D` is an oriented tree if it is oriented (asymmetric) and its inclusive underlying
simple graph is a tree. -/
def IsOrientedTree (D : Digraph V) : Prop := D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree

lemma isOrientedTree_def (D : Digraph V) :
    D.IsOrientedTree = (D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree) := rfl

@[grind =] theorem isOrientedTree_iff {D : Digraph V} :
    D.IsOrientedTree ↔ D.IsOriented ∧ D.toSimpleGraphInclusive.IsTree := .rfl

/-- Every oriented tree is an oriented forest. -/
theorem IsOrientedTree.isOrientedForest {D : Digraph V} (h : D.IsOrientedTree) :
    D.IsOrientedForest := ⟨h.1, h.2.isAcyclic⟩

/-- Every oriented tree is directed-acyclic. -/
theorem IsOrientedTree.isAcyclic {D : Digraph V} (h : D.IsOrientedTree) : D.IsAcyclic :=
  h.isOrientedForest.isAcyclic

theorem IsOrientedTree.connected_toSimpleGraphInclusive {D : Digraph V} (h : D.IsOrientedTree) :
    D.toSimpleGraphInclusive.Connected := h.2.connected

/-- A finite oriented tree on `V` has `D.arcCount + 1 = Fintype.card V`. -/
theorem IsOrientedTree.arcCount_add_one_eq_card [Fintype V] {D : Digraph V}
    (h : D.IsOrientedTree) : D.arcCount + 1 = Fintype.card V := by
  classical
  have horient : D.IsOrientationOf D.toSimpleGraphInclusive := ⟨h.1, rfl⟩
  rw [horient.arcCount_eq_card_edgeFinset]; exact h.2.card_edgeFinset

/-- A digraph `D` is a rooted forest (arborescence forest) if it is an oriented forest in which
every vertex has at most one in-neighbor. -/
def IsRootedForest (D : Digraph V) : Prop :=
  D.IsOrientedForest ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton

lemma isRootedForest_def (D : Digraph V) :
    D.IsRootedForest = (D.IsOrientedForest ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton) := rfl

@[grind =] theorem isRootedForest_iff {D : Digraph V} :
    D.IsRootedForest ↔ D.IsOrientedForest ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton := .rfl

theorem IsRootedForest.isOrientedForest {D : Digraph V} (h : D.IsRootedForest) :
    D.IsOrientedForest := h.1

theorem IsRootedForest.isOriented {D : Digraph V} (h : D.IsRootedForest) : D.IsOriented := h.1.1

/-- Every rooted forest is directed-acyclic. -/
theorem IsRootedForest.isAcyclic {D : Digraph V} (h : D.IsRootedForest) : D.IsAcyclic :=
  h.1.isAcyclic

/-- Two incoming arcs to the same vertex in a rooted forest must have the same tail. -/
theorem IsRootedForest.eq_of_adj_right {D : Digraph V} (h : D.IsRootedForest) {u₁ u₂ v : V}
    (h₁ : D.Adj u₁ v) (h₂ : D.Adj u₂ v) : u₁ = u₂ := h.2 v h₁ h₂

@[simp] theorem isRootedForest_bot : (⊥ : Digraph V).IsRootedForest :=
  ⟨isOrientedForest_bot, fun _ _ h ↦ h.elim⟩

/-- Being a rooted forest is downward closed under spanning subdigraph inclusion. -/
theorem IsRootedForest.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₂.IsRootedForest) :
    D₁.IsRootedForest :=
  ⟨h.1.anti hle, fun v _ hu₁ _ hu₂ ↦ h.2 v (hle hu₁) (hle hu₂)⟩

/-- On a finite vertex type, `D` is a rooted forest iff it is an oriented forest with
`D.inDegree v ≤ 1` for every vertex `v`. -/
theorem isRootedForest_iff_inDegree_le_one [Fintype V] {D : Digraph V} :
    D.IsRootedForest ↔ D.IsOrientedForest ∧ ∀ v : V, D.inDegree v ≤ 1 := by
  rw [isRootedForest_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun v ↦ ?_
  rw [inDegree_def, Set.ncard_le_one_iff_eq]
  refine ⟨fun hsub ↦ ?_, fun h ↦ h.elim (fun he ↦ he ▸ Set.subsingleton_empty)
      fun ⟨u, hu⟩ ↦ hu ▸ Set.subsingleton_singleton⟩
  rcases (D.inNeighborSet v).eq_empty_or_nonempty with hemp | ⟨u, hu⟩
  · exact .inl hemp
  · exact .inr ⟨u, Set.Subset.antisymm (fun x hx ↦ hsub hx hu) (Set.singleton_subset_iff.mpr hu)⟩

theorem IsRootedForest.inDegree_le_one [Fintype V] {D : Digraph V} (h : D.IsRootedForest)
    (v : V) : D.inDegree v ≤ 1 := (isRootedForest_iff_inDegree_le_one.mp h).2 v

theorem IsRootedForest.inDegree_eq_one_of_not_isSource [Fintype V] {D : Digraph V}
    (h : D.IsRootedForest) {v : V} (hv : ¬ D.IsSource v) : D.inDegree v = 1 := by
  have := h.inDegree_le_one v; have := mt isSource_iff_inDegree_eq_zero.mpr hv; omega

/-- In a finite rooted forest, `D.arcCount` equals the number of non-source vertices. -/
theorem IsRootedForest.arcCount_eq_card_nonSources [Fintype V] {D : Digraph V}
    (h : D.IsRootedForest) :
    D.arcCount =
      (@Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ).card := by
  classical
  rw [← sum_inDegree_eq_arcCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : D.IsSource v
  · rw [ite_eq_right (not_not.mpr hv), isSource_iff_inDegree_eq_zero.mp hv]
  · rw [ite_eq_left hv, h.inDegree_eq_one_of_not_isSource hv]

theorem mem_activeVertices_of_not_isSource [Fintype V] {D : Digraph V} {v : V}
    (hv : ¬ D.IsSource v) : v ∈ D.activeVertices :=
  mem_activeVertices_iff_not_isSource_or_not_isSink.mpr (.inl hv)

/-- In a finite rooted forest, the number of arcs plus the number of active sources equals the
number of active vertices. -/
theorem IsRootedForest.arcCount_add_card_active_sources [Fintype V] {D : Digraph V}
    (h : D.IsRootedForest) :
    D.arcCount +
        (@Finset.filter V (fun v ↦ D.IsSource v) (Classical.decPred _) D.activeVertices).card =
      D.activeVertices.card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := D.activeVertices) (p := fun v ↦ D.IsSource v)
  have hnonsrc : (@Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ) =
      D.activeVertices.filter (fun v ↦ ¬ D.IsSource v) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hv ↦ ⟨mem_activeVertices_of_not_isSource hv, hv⟩, fun hv ↦ hv.2⟩
  have hsrc : (@Finset.filter V (fun v ↦ D.IsSource v) (Classical.decPred _) D.activeVertices) =
      D.activeVertices.filter (fun v ↦ D.IsSource v) := by ext v; simp
  rw [h.arcCount_eq_card_nonSources, hnonsrc, hsrc, add_comm]; exact hsplit

/-- A digraph `D` is a rooted tree (arborescence) if it is an oriented tree in which every vertex
has at most one in-neighbor. -/
def IsRootedTree (D : Digraph V) : Prop :=
  D.IsOrientedTree ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton

lemma isRootedTree_def (D : Digraph V) :
    D.IsRootedTree = (D.IsOrientedTree ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton) := rfl

@[grind =] theorem isRootedTree_iff {D : Digraph V} :
    D.IsRootedTree ↔ D.IsOrientedTree ∧ ∀ v : V, (D.inNeighborSet v).Subsingleton := .rfl

/-- Every rooted tree is a rooted forest. -/
theorem IsRootedTree.isRootedForest {D : Digraph V} (h : D.IsRootedTree) : D.IsRootedForest :=
  ⟨h.1.isOrientedForest, h.2⟩

theorem IsRootedTree.isOrientedTree {D : Digraph V} (h : D.IsRootedTree) : D.IsOrientedTree := h.1

theorem IsRootedTree.isAcyclic {D : Digraph V} (h : D.IsRootedTree) : D.IsAcyclic :=
  h.isRootedForest.isAcyclic

/-- A finite rooted tree on `V` has `D.arcCount + 1 = Fintype.card V`. -/
theorem IsRootedTree.arcCount_add_one_eq_card [Fintype V] {D : Digraph V} (h : D.IsRootedTree) :
    D.arcCount + 1 = Fintype.card V := h.1.arcCount_add_one_eq_card

/-- In a finite nonempty rooted tree, every vertex is reachable from a unique root source along
directed arcs. -/
theorem IsRootedTree.existsUnique_root [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsRootedTree) : ∃! r : V, D.IsSource r ∧ ∀ v : V, ReflTransGen D.Adj r v := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  obtain ⟨r, hr⟩ := h.isAcyclic.exists_isSource
  have huniq_src : ∀ s : V, D.IsSource s → s = r := by
    have hcard_eq : (Finset.univ.filter fun v : V ↦ D.IsSource v).card = 1 := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (p := fun v : V ↦ D.IsSource v)
      have harc := h.isRootedForest.arcCount_eq_card_nonSources
      have htree := h.arcCount_add_one_eq_card
      have hconv : (@Finset.filter V (fun v ↦ ¬ D.IsSource v) (Classical.decPred _) Finset.univ) =
          Finset.univ.filter (fun v : V ↦ ¬ D.IsSource v) := by ext v; simp
      rw [hconv] at harc; rw [Finset.card_univ] at hpart; omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard_eq
    have hru : r = u :=
      Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
    exact fun s hs ↦
      (Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)).trans hru.symm
  have hreach : ∀ v : V, ReflTransGen D.Adj r v := by
    have hwf : WellFounded (TransGen D.Adj) := by
      have : IsTrans V (TransGen D.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
      have : Std.Irrefl (TransGen D.Adj) := ⟨h.isAcyclic⟩
      exact Finite.wellFounded_of_trans_of_irrefl (TransGen D.Adj)
    intro v; induction v using hwf.induction with
    | h x ih =>
      by_cases hx : D.IsSource x
      · rw [huniq_src x hx]
      · rw [isSource_iff] at hx; push Not at hx; obtain ⟨u, hux⟩ := hx
        exact (ih u (.single hux)).tail hux
  exact ⟨r, ⟨hr, hreach⟩, fun s ⟨hs, _⟩ ↦ huniq_src s hs⟩

end RootedForestsAndTrees

section Deletion
variable {V : Type*}

theorem deleteVertices_bot (S : Set V) : (⊥ : Digraph V).deleteVertices S = ⊥ :=
  bot_deleteVertices S

/-- Delete a single vertex `v` from `D` (removing all arcs incident to `v`). -/
def deleteVertex (D : Digraph V) (v : V) : Digraph V := D.deleteVertices {v}

lemma deleteVertex_def (D : Digraph V) (v : V) : D.deleteVertex v = D.deleteVertices {v} := rfl

@[simp, grind =] theorem deleteVertex_adj (D : Digraph V) (v x y : V) :
    (D.deleteVertex v).Adj x y ↔ D.Adj x y ∧ x ≠ v ∧ y ≠ v := by
  simp only [deleteVertex_def, deleteVertices_adj, Set.mem_singleton_iff]; tauto

theorem deleteVertex_le (D : Digraph V) (v : V) : D.deleteVertex v ≤ D := D.deleteVertices_le {v}

@[simp] theorem deleteVertex_bot (v : V) : (⊥ : Digraph V).deleteVertex v = ⊥ :=
  deleteVertices_bot {v}

/-- Delete a single directed arc `(u, v)` from `D`. -/
def deleteArc (D : Digraph V) (u v : V) : Digraph V where
  Adj x y := D.Adj x y ∧ ¬ (x = u ∧ y = v)

lemma deleteArc_def (D : Digraph V) (u v : V) :
    D.deleteArc u v = ⟨fun x y ↦ D.Adj x y ∧ ¬ (x = u ∧ y = v)⟩ := rfl

@[simp, grind =] theorem deleteArc_adj (D : Digraph V) (u v x y : V) :
    (D.deleteArc u v).Adj x y ↔ D.Adj x y ∧ ¬ (x = u ∧ y = v) := .rfl

theorem deleteArc_le (D : Digraph V) (u v : V) : D.deleteArc u v ≤ D := fun _ _ h ↦ h.1

@[simp] theorem deleteArc_bot (u v : V) : (⊥ : Digraph V).deleteArc u v = ⊥ := by ext x y; simp

theorem deleteArc_of_not_adj {D : Digraph V} {u v : V} (huv : ¬ D.Adj u v) :
    D.deleteArc u v = D := by
  ext x y; simp only [deleteArc_adj, and_iff_left_iff_imp]; rintro hxy ⟨rfl, rfl⟩; exact huv hxy

/-- Deleting a vertex set preserves `IsOrientedForest`. -/
theorem IsOrientedForest.deleteVertices {D : Digraph V} (h : D.IsOrientedForest) (S : Set V) :
    (D.deleteVertices S).IsOrientedForest := h.anti (D.deleteVertices_le S)

/-- Deleting a vertex preserves `IsOrientedForest`. -/
theorem IsOrientedForest.deleteVertex {D : Digraph V} (h : D.IsOrientedForest) (v : V) :
    (D.deleteVertex v).IsOrientedForest := h.anti (D.deleteVertex_le v)

/-- Deleting an arc preserves `IsOrientedForest`. -/
theorem IsOrientedForest.deleteArc {D : Digraph V} (h : D.IsOrientedForest) (u v : V) :
    (D.deleteArc u v).IsOrientedForest := h.anti (D.deleteArc_le u v)

/-- Deleting a vertex set preserves `IsRootedForest`. -/
theorem IsRootedForest.deleteVertices {D : Digraph V} (h : D.IsRootedForest) (S : Set V) :
    (D.deleteVertices S).IsRootedForest := h.anti (D.deleteVertices_le S)

/-- Deleting a vertex preserves `IsRootedForest`. -/
theorem IsRootedForest.deleteVertex {D : Digraph V} (h : D.IsRootedForest) (v : V) :
    (D.deleteVertex v).IsRootedForest := h.anti (D.deleteVertex_le v)

/-- Deleting an arc preserves `IsRootedForest`. -/
theorem IsRootedForest.deleteArc {D : Digraph V} (h : D.IsRootedForest) (u v : V) :
    (D.deleteArc u v).IsRootedForest := h.anti (D.deleteArc_le u v)

@[simp] theorem isSource_deleteVertex_self (D : Digraph V) (v : V) :
    (D.deleteVertex v).IsSource v := fun _ hu ↦ hu.2.1 rfl

@[simp] theorem isSink_deleteVertex_self (D : Digraph V) (v : V) :
    (D.deleteVertex v).IsSink v := fun _ hw ↦ hw.1 rfl

theorem isSource_deleteVertex_iff (D : Digraph V) {v x : V} (hx : x ≠ v) :
    (D.deleteVertex v).IsSource x ↔ ∀ u, D.Adj u x → u = v := by
  simp only [isSource_iff, deleteVertex_adj, hx, ne_eq, not_false_eq_true, and_true, not_and,
    not_not]

theorem isSink_deleteVertex_iff (D : Digraph V) {v x : V} (hx : x ≠ v) :
    (D.deleteVertex v).IsSink x ↔ ∀ w, D.Adj x w → w = v := by
  simp only [isSink_iff, deleteVertex_adj, hx, ne_eq, not_false_eq_true, true_and, not_and,
    not_not]

theorem IsSource.deleteVertex {D : Digraph V} {x : V} (h : D.IsSource x) (v : V) :
    (D.deleteVertex v).IsSource x := h.anti (D.deleteVertex_le v)

theorem IsSink.deleteVertex {D : Digraph V} {x : V} (h : D.IsSink x) (v : V) :
    (D.deleteVertex v).IsSink x := h.anti (D.deleteVertex_le v)

section FiniteDeletion
variable [Fintype V]

/-- Deleting a vertex `v` from a loopless finite digraph removes `D.outDegree v + D.inDegree v`
arcs. -/
theorem arcCount_deleteVertex_add_degrees {D : Digraph V} (hloop : D.IsLoopless) (v : V) :
    (D.deleteVertex v).arcCount + D.outDegree v + D.inDegree v = D.arcCount := by
  classical
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter, outDegree_eq_card_filter,
    inDegree_eq_card_filter]
  let A := Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2)
  let A_del := Finset.univ.filter (fun p : V × V ↦ (D.deleteVertex v).Adj p.1 p.2)
  let A_out := Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 = v)
  let A_in := Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.2 = v)
  have hout_card : A_out.card = (Finset.univ.filter fun w : V ↦ D.Adj v w).card :=
    Finset.card_bij (fun p _ ↦ p.2)
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2 ▸ (Finset.mem_filter.mp hp).2.1⟩)
      (fun _ hp₁ _ hp₂ h ↦
        Prod.ext ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm) h)
      (fun w hw ↦ ⟨(v, w),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2, rfl⟩, rfl⟩)
  have hin_card : A_in.card = (Finset.univ.filter fun u : V ↦ D.Adj u v).card :=
    Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2 ▸ (Finset.mem_filter.mp hp).2.1⟩)
      (fun _ hp₁ _ hp₂ h ↦
        Prod.ext h ((Finset.mem_filter.mp hp₁).2.2.trans (Finset.mem_filter.mp hp₂).2.2.symm))
      (fun u hu ↦ ⟨(u, v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2, rfl⟩, rfl⟩)
  have hdisj₁ : Disjoint A_del A_out := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.1 h₂.2
  have hdisj₂ : Disjoint (A_del ∪ A_out) A_in := by
    rw [Finset.disjoint_union_left]
    refine ⟨Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.2.1 h₂.2,
      Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ ?_⟩
    have hp := h₁.1; rw [h₁.2, h₂.2] at hp; exact hloop v hp
  have hunion : A_del ∪ A_out ∪ A_in = A := by
    ext ⟨x, y⟩
    simp only [A_del, A_out, A_in, A, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, deleteVertex_adj]
    tauto
  rw [← hout_card, ← hin_card, ← Finset.card_union_of_disjoint hdisj₁,
    ← Finset.card_union_of_disjoint hdisj₂, hunion]

/-- Deleting an existing arc `(u, v)` reduces `D.arcCount` by `1`. -/
theorem arcCount_deleteArc_add_one {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    (D.deleteArc u v).arcCount + 1 = D.arcCount := by
  classical
  rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  have heq : Finset.univ.filter (fun p : V × V ↦ (D.deleteArc u v).Adj p.1 p.2) =
      (Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2)).erase (u, v) := by
    ext ⟨x, y⟩; simp [deleteArc_adj, and_comm]
  rw [heq, Finset.card_erase_add_one (by simp [huv])]

theorem outDegree_deleteArc_self_add_one {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    (D.deleteArc u v).outDegree u + 1 = D.outDegree u := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
  have heq : Finset.univ.filter (fun w : V ↦ (D.deleteArc u v).Adj u w) =
      (Finset.univ.filter (fun w : V ↦ D.Adj u w)).erase v := by
    ext w; simp [deleteArc_adj, and_comm]
  rw [heq, Finset.card_erase_add_one (by simp [huv])]

theorem outDegree_deleteArc_of_ne {D : Digraph V} {u v x : V} (hx : x ≠ u) :
    (D.deleteArc u v).outDegree x = D.outDegree x := by
  classical rw [outDegree_eq_card_filter, outDegree_eq_card_filter]; congr 1; ext w
  simp [deleteArc_adj, hx]

theorem inDegree_deleteArc_self_add_one {D : Digraph V} {u v : V} (huv : D.Adj u v) :
    (D.deleteArc u v).inDegree v + 1 = D.inDegree v := by
  classical
  rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
  have heq : Finset.univ.filter (fun w : V ↦ (D.deleteArc u v).Adj w v) =
      (Finset.univ.filter (fun w : V ↦ D.Adj w v)).erase u := by
    ext w; simp [deleteArc_adj, and_comm]
  rw [heq, Finset.card_erase_add_one (by simp [huv])]

theorem inDegree_deleteArc_of_ne {D : Digraph V} {u v y : V} (hy : y ≠ v) :
    (D.deleteArc u v).inDegree y = D.inDegree y := by
  classical rw [inDegree_eq_card_filter, inDegree_eq_card_filter]; congr 1; ext w
  simp [deleteArc_adj, hy]

theorem notMem_activeVertices_deleteVertex_self (D : Digraph V) (v : V) :
    v ∉ (D.deleteVertex v).activeVertices := by simp [mem_activeVertices_iff, deleteVertex_adj]

theorem activeVertices_deleteVertex_subset (D : Digraph V) (v : V) :
    ((D.deleteVertex v).activeVertices : Set V) ⊆ (D.activeVertices : Set V) \ {v} := by
  intro x hx
  have hx' : x ∈ (D.deleteVertex v).activeVertices := Finset.mem_coe.mp hx
  exact ⟨Finset.mem_coe.mpr (activeVertices_mono (D.deleteVertex_le v) hx'),
    fun h ↦ notMem_activeVertices_deleteVertex_self D v (h ▸ hx')⟩

@[simp] theorem outDegree_deleteVertex_self (D : Digraph V) (v : V) :
    (D.deleteVertex v).outDegree v = 0 :=
  isSink_iff_outDegree_eq_zero.mp (isSink_deleteVertex_self D v)

@[simp] theorem inDegree_deleteVertex_self (D : Digraph V) (v : V) :
    (D.deleteVertex v).inDegree v = 0 :=
  isSource_iff_inDegree_eq_zero.mp (isSource_deleteVertex_self D v)

theorem inDegree_deleteVertex_of_ne (D : Digraph V) {v x : V} (hx : x ≠ v) :
    (D.deleteVertex v).inDegree x =
      D.inDegree x - @ite ℕ (D.Adj v x) (Classical.dec _) 1 0 := by
  classical
  rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
  have heq : Finset.univ.filter (fun u : V ↦ (D.deleteVertex v).Adj u x) =
      (Finset.univ.filter (fun u : V ↦ D.Adj u x)).erase v := by
    ext u; simp [deleteVertex_adj, hx, and_comm]
  rw [heq]
  by_cases hvx : D.Adj v x
  · rw [ite_eq_left hvx, Finset.card_erase_of_mem (by simp [hvx])]
  · rw [ite_eq_right hvx, Nat.sub_zero, Finset.erase_eq_of_notMem (by simp [hvx])]

theorem outDegree_deleteVertex_of_ne (D : Digraph V) {v x : V} (hx : x ≠ v) :
    (D.deleteVertex v).outDegree x =
      D.outDegree x - @ite ℕ (D.Adj x v) (Classical.dec _) 1 0 := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
  have heq : Finset.univ.filter (fun w : V ↦ (D.deleteVertex v).Adj x w) =
      (Finset.univ.filter (fun w : V ↦ D.Adj x w)).erase v := by
    ext w; simp [deleteVertex_adj, hx, and_comm]
  rw [heq]
  by_cases hxv : D.Adj x v
  · rw [ite_eq_left hxv, Finset.card_erase_of_mem (by simp [hxv])]
  · rw [ite_eq_right hxv, Nat.sub_zero, Finset.erase_eq_of_notMem (by simp [hxv])]

end FiniteDeletion
end Deletion

section InductiveStructure
variable {V : Type*}

/-- **Sink-parent existence lemma**: in any finite acyclic digraph with at least one arc, there
exists a non-sink vertex `y` all of whose out-neighbors are sinks. -/
theorem IsAcyclic.exists_nonSink_forall_outNeighbor_isSink [Finite V] {D : Digraph V}
    (h : D.IsAcyclic) (hne : ∃ u v, D.Adj u v) :
    ∃ y : V, ¬ D.IsSink y ∧ ∀ x : V, D.Adj y x → D.IsSink x := by
  have : IsTrans V (flip (TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen D.Adj)) := ⟨h⟩
  obtain ⟨u, v, huv⟩ := hne
  obtain ⟨y, hyS, hymin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen D.Adj))).has_min
      {w : V | ¬ D.IsSink w} ⟨u, fun hu ↦ hu v huv⟩
  exact ⟨y, hyS, fun x hyx ↦ by_contra fun hx ↦ hymin x hx (.single hyx)⟩

section FintypeInductive
variable [Fintype V]

/-- In any finite rooted forest with at least one arc, there exists an active sink `z` which is
not a source and has a unique parent `y`. -/
theorem IsRootedForest.exists_active_sink {D : Digraph V} (h : D.IsRootedForest)
    (hne : ∃ u v, D.Adj u v) :
    ∃ z ∈ D.activeVertices, D.IsSink z ∧ ¬ D.IsSource z ∧
      ∃ y : V, ∀ u : V, D.Adj u z ↔ u = y := by
  obtain ⟨y, hy_nsink, hy_all⟩ := h.isAcyclic.exists_nonSink_forall_outNeighbor_isSink hne
  rw [isSink_iff] at hy_nsink; push Not at hy_nsink; obtain ⟨z, hyz⟩ := hy_nsink
  exact ⟨z, mem_activeVertices_of_adj_right hyz, hy_all z hyz, fun hz ↦ hz y hyz,
    y, fun u ↦ ⟨fun huz ↦ h.eq_of_adj_right huz hyz, fun hu ↦ hu ▸ hyz⟩⟩

/-- Exact arc-count reduction when deleting a vertex `y` in a finite rooted forest `D`:
`(D.deleteVertex y).arcCount + D.outDegree y + (if D.IsSource y then 0 else 1) = D.arcCount`. -/
theorem IsRootedForest.arcCount_deleteVertex_of_forall_outNeighbor_isSink {D : Digraph V}
    (h : D.IsRootedForest) {y : V} :
    (D.deleteVertex y).arcCount + D.outDegree y +
        @ite ℕ (D.IsSource y) (Classical.dec _) 0 1 = D.arcCount := by
  have hdeg := arcCount_deleteVertex_add_degrees h.isOrientedForest.isLoopless y
  by_cases hy : D.IsSource y
  · rw [ite_eq_left hy, add_zero]; have := isSource_iff_inDegree_eq_zero.mp hy; omega
  · rw [ite_eq_right hy]; have := h.inDegree_eq_one_of_not_isSource hy; omega

/-- Active-vertex membership in `D.deleteVertex y` when all out-neighbors of `y` are sinks. -/
theorem IsRootedForest.mem_activeVertices_deleteVertex_iff_of_forall_outNeighbor_isSink
    {D : Digraph V} (h : D.IsRootedForest) {y : V} (hy : ∀ x, D.Adj y x → D.IsSink x) (v : V) :
    v ∈ (D.deleteVertex y).activeVertices ↔
      v ∈ D.activeVertices ∧ v ≠ y ∧ ¬ D.Adj y v ∧
        (D.Adj v y → ¬ D.IsSource v ∨ ∃ w, w ≠ y ∧ D.Adj v w) := by
  constructor
  · intro hv
    have hvD : v ∈ D.activeVertices := activeVertices_mono (D.deleteVertex_le y) hv
    have hvy : v ≠ y := fun heq ↦ notMem_activeVertices_deleteVertex_self D y (heq ▸ hv)
    have hnot_adj : ¬ D.Adj y v := by
      intro hyv
      obtain ⟨u, hvu | huv⟩ := mem_activeVertices_iff.mp hv
      · exact hy v hyv u hvu.2.2
      · exact huv.1 (h.eq_of_adj_right huv.2.2 hyv)
    refine ⟨hvD, hvy, hnot_adj, fun _ ↦ ?_⟩
    obtain ⟨u, hvu | huv⟩ := mem_activeVertices_iff.mp hv
    · exact .inr ⟨u, hvu.2.1, hvu.2.2⟩
    · exact .inl fun hsrc ↦ hsrc u huv.2.2
  · rintro ⟨hvD, hvy, hnot_adj, hparent⟩
    by_cases hvy_adj : D.Adj v y
    · rcases hparent hvy_adj with hnsrc | ⟨w, hwy, hvw⟩
      · rw [isSource_iff] at hnsrc; push Not at hnsrc; obtain ⟨u, huv⟩ := hnsrc
        exact mem_activeVertices_iff.mpr ⟨u, .inr ⟨fun heq ↦ hnot_adj (heq ▸ huv), hvy, huv⟩⟩
      · exact mem_activeVertices_iff.mpr ⟨w, .inl ⟨hvy, hwy, hvw⟩⟩
    · obtain ⟨u, hvu | huv⟩ := mem_activeVertices_iff.mp hvD
      · exact mem_activeVertices_iff.mpr ⟨u, .inl ⟨hvy, fun heq ↦ hvy_adj (heq ▸ hvu), hvu⟩⟩
      · exact mem_activeVertices_iff.mpr ⟨u, .inr ⟨fun heq ↦ hnot_adj (heq ▸ huv), hvy, huv⟩⟩

/-- When `y` is a source in `D` whose out-neighbors are all sinks,
`(D.deleteVertex y).activeVertices` excludes `y` and its out-neighbors from `D.activeVertices`. -/
theorem IsRootedForest.activeVertices_deleteVertex_of_isSource_of_forall_outNeighbor_isSink
    {D : Digraph V} (h : D.IsRootedForest) {y : V} (hysrc : D.IsSource y)
    (hy : ∀ x, D.Adj y x → D.IsSink x) :
    (D.deleteVertex y).activeVertices =
      @Finset.filter V (fun v ↦ v ≠ y ∧ ¬ D.Adj y v) (Classical.decPred _) D.activeVertices := by
  ext v
  rw [h.mem_activeVertices_deleteVertex_iff_of_forall_outNeighbor_isSink hy,
    @Finset.mem_filter V (fun v ↦ v ≠ y ∧ ¬ D.Adj y v) (Classical.decPred _)]
  exact ⟨fun ⟨hv, hne, hny, _⟩ ↦ ⟨hv, hne, hny⟩,
    fun ⟨hv, hne, hny⟩ ↦ ⟨hv, hne, hny, fun hvy ↦ (hysrc v hvy).elim⟩⟩

/-- Active-vertex cardinality drop when deleting a non-sink source `y` whose out-neighbors are all
sinks in a finite rooted forest `D`. -/
theorem IsRootedForest.card_activeVertices_deleteVertex_of_isSource
    {D : Digraph V} (h : D.IsRootedForest) {y : V} (hysrc : D.IsSource y) (hynsink : ¬ D.IsSink y)
    (hy : ∀ x, D.Adj y x → D.IsSink x) :
    (D.deleteVertex y).activeVertices.card + D.outDegree y + 1 = D.activeVertices.card := by
  classical
  let S : Finset V := insert y (Finset.univ.filter fun x : V ↦ D.Adj y x)
  have hact_eq : (D.deleteVertex y).activeVertices = D.activeVertices \ S := by
    ext v
    rw [h.mem_activeVertices_deleteVertex_iff_of_forall_outNeighbor_isSink hy, Finset.mem_sdiff]
    simp only [S, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
    exact ⟨fun ⟨hv, hne, hny, _⟩ ↦ ⟨hv, hne, hny⟩,
      fun ⟨hv, hne, hny⟩ ↦ ⟨hv, hne, hny, fun hvy ↦ (hysrc v hvy).elim⟩⟩
  have hSsub : S ⊆ D.activeVertices := fun v hv ↦
    (Finset.mem_insert.mp hv).elim
      (fun hv' ↦ hv' ▸ mem_activeVertices_iff_not_isSource_or_not_isSink.mpr (.inr hynsink))
      fun hv' ↦ mem_activeVertices_of_adj_right (Finset.mem_filter.mp hv').2
  have hScard : S.card = D.outDegree y + 1 := by
    rw [Finset.card_insert_of_notMem (by simp [h.isOrientedForest.isLoopless y]),
      outDegree_eq_card_filter]
  rw [hact_eq]; have := Finset.card_sdiff_add_card_eq_card hSsub; omega

/-- Active-vertex cardinality drop when deleting a non-source vertex `y` with parent `p` whose
out-neighbors are all sinks in a finite rooted forest `D`. -/
theorem IsRootedForest.card_activeVertices_deleteVertex_of_not_isSource
    {D : Digraph V} (h : D.IsRootedForest) {y p : V} (hpy : D.Adj p y)
    (hy : ∀ x, D.Adj y x → D.IsSink x) :
    (D.deleteVertex y).activeVertices.card + D.outDegree y +
        @ite ℕ (D.IsSource p ∧ D.outDegree p = 1) (Classical.dec _) 2 1 =
      D.activeVertices.card := by
  classical
  let Nout : Finset V := Finset.univ.filter (fun x : V ↦ D.Adj y x)
  have hNout_card : Nout.card = D.outDegree y := (outDegree_eq_card_filter D y).symm
  have hy_not_Nout : y ∉ Nout := by simp [Nout, h.isOrientedForest.isLoopless y]
  have hp_not_ins : p ∉ insert y Nout := by
    simp [Nout, h.isOrientedForest.isLoopless.ne_of_adj hpy, h.isOriented.not_adj_symm hpy]
  have hcond_iff :
      (¬ D.IsSource p ∨ ∃ w, w ≠ y ∧ D.Adj p w) ↔ ¬ (D.IsSource p ∧ D.outDegree p = 1) := by
    refine ⟨?_, fun hnot ↦ ?_⟩
    · rintro (hnsrc | ⟨w, hwy, hpw⟩) ⟨hsrc, hdeg⟩
      · exact hnsrc hsrc
      · have hpair : ({y, w} : Finset V) ⊆ Finset.univ.filter (fun z : V ↦ D.Adj p z) := by
          intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · simp [hpy]
          · rw [Finset.mem_singleton.mp hz']; simp [hpw]
        have hle : 2 ≤ D.outDegree p := by
          rw [outDegree_eq_card_filter]
          exact (Finset.card_pair hwy.symm).symm ▸ Finset.card_le_card hpair
        omega
    · by_cases hsrc : D.IsSource p
      · right
        have hpos : 0 < D.outDegree p := outDegree_pos_iff.mpr ⟨y, hpy⟩
        have hne1 : D.outDegree p ≠ 1 := fun h1 ↦ hnot ⟨hsrc, h1⟩
        have hlt : 1 < (Finset.univ.filter (fun z : V ↦ D.Adj p z)).card := by
          rw [← outDegree_eq_card_filter]; omega
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hlt
        by_cases hay : a = y
        · exact ⟨b, hay ▸ hab.symm, (Finset.mem_filter.mp hb).2⟩
        · exact ⟨a, hay, (Finset.mem_filter.mp ha).2⟩
      · exact .inl hsrc
  by_cases hdrop : D.IsSource p ∧ D.outDegree p = 1
  · rw [ite_eq_left hdrop]
    let S : Finset V := insert p (insert y Nout)
    have hact_eq : (D.deleteVertex y).activeVertices = D.activeVertices \ S := by
      ext v
      rw [h.mem_activeVertices_deleteVertex_iff_of_forall_outNeighbor_isSink hy, Finset.mem_sdiff]
      simp only [S, Nout, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨fun ⟨hv, hvy, hny, hpar⟩ ↦
          ⟨hv, fun hvp ↦ hcond_iff.mp (hvp ▸ hpar (hvp ▸ hpy)) hdrop, hvy, hny⟩,
        fun ⟨hv, hvp, hvy, hny⟩ ↦
          ⟨hv, hvy, hny, fun hvy' ↦ (hvp (h.eq_of_adj_right hvy' hpy)).elim⟩⟩
    have hSsub : S ⊆ D.activeVertices := by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact mem_activeVertices_of_adj_left hpy
      · rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact mem_activeVertices_of_adj_right hpy
        · exact mem_activeVertices_of_adj_right (Finset.mem_filter.mp hv'').2
    have hScard : S.card = D.outDegree y + 2 := by
      rw [Finset.card_insert_of_notMem hp_not_ins, Finset.card_insert_of_notMem hy_not_Nout,
        hNout_card]
    rw [hact_eq]; have := Finset.card_sdiff_add_card_eq_card hSsub; omega
  · rw [ite_eq_right hdrop]
    let S : Finset V := insert y Nout
    have hact_eq : (D.deleteVertex y).activeVertices = D.activeVertices \ S := by
      ext v
      rw [h.mem_activeVertices_deleteVertex_iff_of_forall_outNeighbor_isSink hy, Finset.mem_sdiff]
      simp only [S, Nout, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      exact ⟨fun ⟨hv, hvy, hny, _⟩ ↦ ⟨hv, hvy, hny⟩,
        fun ⟨hv, hvy, hny⟩ ↦
          ⟨hv, hvy, hny, fun hvy' ↦ h.eq_of_adj_right hvy' hpy ▸ hcond_iff.mpr hdrop⟩⟩
    have hSsub : S ⊆ D.activeVertices := by
      intro v hv; rcases Finset.mem_insert.mp hv with rfl | hv'
      · exact mem_activeVertices_of_adj_right hpy
      · exact mem_activeVertices_of_adj_right (Finset.mem_filter.mp hv').2
    have hScard : S.card = D.outDegree y + 1 := by
      rw [Finset.card_insert_of_notMem hy_not_Nout, hNout_card]
    rw [hact_eq]; have := Finset.card_sdiff_add_card_eq_card hSsub; omega

end FintypeInductive
end InductiveStructure

section CanonicalFamilies

/-- The directed path `0 → 1 → ⋯ → n - 1` on `Fin n`. -/
def directedPath (n : ℕ) : Digraph (Fin n) where Adj i j := i.val + 1 = j.val

lemma directedPath_def (n : ℕ) : directedPath n = ⟨fun i j ↦ i.val + 1 = j.val⟩ := rfl

@[simp, grind =] theorem directedPath_adj (n : ℕ) (i j : Fin n) :
    (directedPath n).Adj i j ↔ i.val + 1 = j.val := .rfl

theorem isOriented_orientedPath (n : ℕ) : (directedPath n).IsOriented := by
  intro i j hij hji; simp only [directedPath_adj] at hij hji; omega

@[simp] theorem toSimpleGraphInclusive_orientedPath (n : ℕ) :
    (directedPath n).toSimpleGraphInclusive = SimpleGraph.pathGraph n := by
  ext i j
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, directedPath_adj,
    SimpleGraph.pathGraph_adj]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ by subst heq; omega, h⟩⟩

/-- Every `directedPath n` is a rooted forest. -/
theorem isRootedForest_orientedPath (n : ℕ) : (directedPath n).IsRootedForest := by
  refine ⟨⟨isOriented_orientedPath n, ?_⟩, fun _ _ hi₁ _ hi₂ ↦ ?_⟩
  · rw [toSimpleGraphInclusive_orientedPath]; exact SimpleGraph.isAcyclic_pathGraph n
  · simp only [mem_inNeighborSet_iff, directedPath_adj] at hi₁ hi₂; exact Fin.ext (by omega)

/-- For `1 ≤ n`, `directedPath n` is a rooted tree. -/
theorem isRootedTree_orientedPath {n : ℕ} (hn : 1 ≤ n) : (directedPath n).IsRootedTree := by
  refine ⟨⟨isOriented_orientedPath n, ?_⟩, (isRootedForest_orientedPath n).2⟩
  rw [toSimpleGraphInclusive_orientedPath, SimpleGraph.isTree_pathGraph]; omega

/-- The arc count of `directedPath n` is `n - 1`. -/
@[simp] theorem arcCount_orientedPath (n : ℕ) : (directedPath n).arcCount = n - 1 := by
  cases n with
  | zero =>
    have : directedPath 0 = ⊥ := by ext i; exact i.elim0
    rw [this, arcCount_bot]
  | succ m =>
    have htree := (isRootedTree_orientedPath (n := m + 1) (Nat.succ_pos m)).arcCount_add_one_eq_card
    simp only [Fintype.card_fin] at htree; omega

theorem isSource_orientedPath_iff (n : ℕ) (i : Fin n) :
    (directedPath n).IsSource i ↔ i.val = 0 :=
  ⟨fun hi ↦ by_contra fun hne ↦ hi ⟨i.val - 1, by omega⟩ (by change i.val - 1 + 1 = i.val; omega),
    fun hi u hu ↦ by simp only [directedPath_adj] at hu; omega⟩

@[simp] theorem isSource_orientedPath_succ_iff (n : ℕ) (i : Fin (n + 1)) :
    (directedPath (n + 1)).IsSource i ↔ i = 0 := by
  rw [isSource_orientedPath_iff, Fin.ext_iff, Fin.val_zero]

theorem isSink_orientedPath_iff (n : ℕ) (i : Fin n) :
    (directedPath n).IsSink i ↔ i.val + 1 = n :=
  ⟨fun hi ↦ by_contra fun hne ↦ hi ⟨i.val + 1, by omega⟩ rfl,
    fun hi w hw ↦ by simp only [directedPath_adj] at hw; have := w.isLt; omega⟩

/-- The out-star on `Fin (n + 1)` with root `0` and arcs `0 → j` for all `j ≠ 0`. -/
def outStar (n : ℕ) : Digraph (Fin (n + 1)) where Adj i j := i = 0 ∧ j ≠ 0

lemma outStar_def (n : ℕ) : outStar n = ⟨fun i j ↦ i = 0 ∧ j ≠ 0⟩ := rfl

@[simp, grind =] theorem outStar_adj (n : ℕ) (i j : Fin (n + 1)) :
    (outStar n).Adj i j ↔ i = 0 ∧ j ≠ 0 := .rfl

theorem isOriented_outStar (n : ℕ) : (outStar n).IsOriented := by
  rintro i j ⟨rfl, hj⟩ ⟨hji, _⟩; exact hj hji

theorem isTree_toSimpleGraphInclusive_outStar (n : ℕ) :
    (outStar n).toSimpleGraphInclusive.IsTree := by
  have hconn : (outStar n).toSimpleGraphInclusive.Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin (n + 1), (outStar n).toSimpleGraphInclusive.Reachable 0 x := by
      intro x; by_cases hx : x = 0
      · subst hx; exact SimpleGraph.Reachable.refl 0
      · exact SimpleGraph.Adj.reachable ⟨Ne.symm hx, .inl ⟨rfl, hx⟩⟩
    exact (h0 u).symm.trans (h0 v)⟩
  have hcard : Nat.card (outStar n).toSimpleGraphInclusive.edgeSet + 1 =
      Nat.card (Fin (n + 1)) := by
    classical
    have hor : (outStar n).IsOrientationOf (outStar n).toSimpleGraphInclusive :=
      ⟨isOriented_outStar n, rfl⟩
    have harc : (outStar n).arcCount = n := by
      rw [arcCount_eq_card_filter]
      have heq : Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ (outStar n).Adj p.1 p.2) =
          (Finset.univ.erase (0 : Fin (n + 1))).map
            ⟨fun j ↦ (0, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, outStar_adj, Finset.mem_map,
          Finset.mem_erase]
        exact ⟨fun ⟨hi, hj⟩ ↦ ⟨j, ⟨hj, trivial⟩, hi ▸ rfl⟩,
          fun ⟨x, ⟨hx, _⟩, heq⟩ ↦ ⟨(Prod.mk.inj heq).1.symm, (Prod.mk.inj heq).2 ▸ hx⟩⟩
      rw [heq, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin]; omega
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      ← hor.arcCount_eq_card_edgeFinset, harc, Fintype.card_fin]
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

/-- Every `outStar n` is a rooted tree. -/
theorem isRootedTree_outStar (n : ℕ) : (outStar n).IsRootedTree :=
  ⟨⟨isOriented_outStar n, isTree_toSimpleGraphInclusive_outStar n⟩,
    fun _ _ hu₁ _ hu₂ ↦ hu₁.1.trans hu₂.1.symm⟩

/-- The arc count of `outStar n` is `n`. -/
@[simp] theorem arcCount_outStar (n : ℕ) : (outStar n).arcCount = n := by
  have htree := (isRootedTree_outStar n).arcCount_add_one_eq_card
  simp only [Fintype.card_fin] at htree; omega

/-- The in-star on `Fin (n + 1)` with sink `0` and arcs `i → 0` for all `i ≠ 0`. -/
def inStar (n : ℕ) : Digraph (Fin (n + 1)) where Adj i j := i ≠ 0 ∧ j = 0

lemma inStar_def (n : ℕ) : inStar n = ⟨fun i j ↦ i ≠ 0 ∧ j = 0⟩ := rfl

@[simp, grind =] theorem inStar_adj (n : ℕ) (i j : Fin (n + 1)) :
    (inStar n).Adj i j ↔ i ≠ 0 ∧ j = 0 := .rfl

@[simp] theorem reverse_outStar (n : ℕ) : (outStar n).reverse = inStar n := by
  ext i j; simp [and_comm]

/-- `inStar n` is always an oriented tree. -/
theorem isOrientedTree_inStar (n : ℕ) : (inStar n).IsOrientedTree := by
  rw [← reverse_outStar, isOrientedTree_iff, isOriented_reverse_iff, toSimpleGraphInclusive_reverse]
  exact ⟨isOriented_outStar n, isTree_toSimpleGraphInclusive_outStar n⟩

/-- For `2 ≤ n`, `inStar n` is NOT a rooted forest (its sink `0` has at least two in-neighbors). -/
theorem not_isRootedForest_inStar {n : ℕ} (hn : 2 ≤ n) : ¬ (inStar n).IsRootedForest := by
  intro hrf
  let v₁ : Fin (n + 1) := ⟨1, by omega⟩
  let v₂ : Fin (n + 1) := ⟨2, by omega⟩
  have h1 : (inStar n).Adj v₁ 0 := ⟨fun h ↦ by have := congrArg Fin.val h; simp [v₁] at this, rfl⟩
  have h2 : (inStar n).Adj v₂ 0 := ⟨fun h ↦ by have := congrArg Fin.val h; simp [v₂] at this, rfl⟩
  have hval := congrArg Fin.val (hrf.eq_of_adj_right h1 h2)
  simp [v₁, v₂] at hval

/-- Nontrivial separation witness on `Fin 3`: `directedPath 3` is a rooted tree, whereas `inStar 2`
is an oriented tree that is not a rooted forest. -/
theorem exists_fin_three_isRootedTree_and_not_isRootedForest :
    (directedPath 3).IsRootedTree ∧ (directedPath 3).IsRootedForest ∧
      (inStar 2).IsOrientedTree ∧ ¬ (inStar 2).IsRootedForest :=
  ⟨isRootedTree_orientedPath (by omega), isRootedForest_orientedPath 3,
    isOrientedTree_inStar 2, not_isRootedForest_inStar le_rfl⟩

end CanonicalFamilies

end Digraph
