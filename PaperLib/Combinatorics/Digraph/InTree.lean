module

public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Directed In-Trees, Trail-Based Depth, Levels, and Parent-Map Realizations

This module develops the theory of directed in-trees (loopless digraphs in which edges are oriented
toward a root vertex `r` and every non-root vertex has a unique directed trail to `r`), strict
rooted in-trees (where `r` is also a sink and every vertex—including `r`—has a unique directed walk
to `r`), child sets, leaves, internal vertices, trail-based depth, depth levels, and general
parent-map realizations on arbitrary universe-polymorphic vertex types `V`, reusing
`PaperLib.Combinatorics.Digraph.RootedForest` and `TauCeti.ArrowWalk`:

1. **Directed trails, rooted in-trees, and strict rooted in-trees**:
   `Digraph.IsTrail` (directed walks with duplicate-free arrow lists `p.arrows.Nodup`),
   `Digraph.IsRootedInTree` (`D.IsLoopless` and unique trail from every `v ≠ r` to `r`),
   `Digraph.IsInTree`, and `Digraph.IsStrictRootedInTree` (`D.IsLoopless`, `D.IsSink r`, and unique
   directed walk from every `v` to `r`), together with out-neighbor uniqueness, acyclicity,
   underlying undirected tree structure (`isTree_toSimpleGraphInclusive`), and converse rooted-tree
   equivalence (`isRootedTree_reverse`).
2. **Children, leaves, internal vertices, depth, and levels**:
   `Digraph.childrenSet` (`D.inNeighborSet`), `Digraph.IsInTreeLeaf` (characterized by
   `Digraph.IsSource`), `Digraph.IsInTreeInternal` (complement of leaf), `Digraph.inTreeDepth`
   (minimum trail length to `r`, defaulting to `0` when unreachable), and `Digraph.inTreeLevel`,
   with root-depth vanishing, unique-trail length formulas, arc-successor depth recurrence, equality
   with `D.toSimpleGraphInclusive.dist r u`, and exact `0`- and `(k + 1)`-level characterizations.
3. **General parent-map theorem**:
   for any `(D, r, parent, rank)` satisfying `D.Adj u v ↔ u ≠ r ∧ parent u = v` and
   `u ≠ r → rank (parent u) < rank u` on an arbitrary vertex type `V`, `D` is loopless, acyclic,
   has sink `r`, is a strict rooted in-tree at `r` (hence a rooted in-tree and an in-tree), has
   `D.reverse.IsRootedTree` and `D.toSimpleGraphInclusive.IsTree`, satisfies the depth recurrence
   and graph-distance identity, and admits the recursive level decomposition.
4. **Concrete `[Nontrivial]` witnesses on `Fin 3`**:
   positive realizations on `Digraph.inStar 2` and `(Digraph.directedPath 3).reverse`, alongside
   negative witnesses on `(⊥ : Digraph (Fin 3))` and chorded/back-arc modifications of
   `(Digraph.directedPath 3).reverse`.

### Boundary regimes (`\label{rem:digraph_in_tree_boundary}`)
Defining `IsRootedInTree D r` via edge-simple trails (`q.arrows.Nodup`) for `v ≠ r` allows a
two-vertex cycle `0 ↔ 1` to satisfy `IsRootedInTree D 0` (the single arc `1 → 0` is the unique
trail `1 → 0`) while failing acyclicity, `IsSink 0`, and the `k = 1` level successor formula.
Strengthening to `IsStrictRootedInTree D r` eliminates cycles at `r`, forces `D.IsAcyclic`, and
identifies trails with arbitrary directed walks. On unreachable pairs `(v, r)` (such as in `⊥`),
`inTreeDepth` defaults to `0`, matching `SimpleGraph.dist`; hence `inTreeLevel r 0 = {r}` assumes
`IsRootedInTree D r`. On empty vertex types, `IsInTree` fails for lack of a root vertex.

## Main declarations

- `Digraph.IsTrail`, `Digraph.isTrail_def`, `Digraph.isTrail_iff`, `Digraph.isTrail_nil`,
  `Digraph.IsPath.isTrail`, `Digraph.IsAcyclic.isTrail_arrowWalk`
- `Digraph.IsRootedInTree`, `Digraph.IsInTree`, `Digraph.IsStrictRootedInTree`,
  `Digraph.IsStrictRootedInTree.isRootedInTree`, `Digraph.IsStrictRootedInTree.isInTree`,
  `Digraph.IsStrictRootedInTree.isAcyclic`,
  `Digraph.IsStrictRootedInTree.isTree_toSimpleGraphInclusive`,
  `Digraph.IsStrictRootedInTree.isRootedTree_reverse`
- `Digraph.childrenSet`, `Digraph.mem_childrenSet_iff`, `Digraph.IsInTreeLeaf`,
  `Digraph.isInTreeLeaf_iff_isSource`, `Digraph.IsInTreeInternal`,
  `Digraph.not_isInTreeLeaf_iff_isInTreeInternal`
- `Digraph.inTreeDepth`, `Digraph.inTreeDepth_root`, `Digraph.inTreeDepth_eq_length_of_unique`,
  `Digraph.IsStrictRootedInTree.inTreeDepth_eq_succ_of_adj`,
  `Digraph.IsStrictRootedInTree.inTreeDepth_eq_dist`, `Digraph.inTreeLevel`,
  `Digraph.inTreeLevel_zero`, `Digraph.IsStrictRootedInTree.inTreeLevel_succ`
- `Digraph.isLoopless_of_parentMap`, `Digraph.isAcyclic_of_parentMap`,
  `Digraph.isSink_of_parentMap`, `Digraph.isStrictRootedInTree_of_parentMap`,
  `Digraph.isRootedInTree_of_parentMap`, `Digraph.isInTree_of_parentMap`,
  `Digraph.isRootedTree_reverse_of_parentMap`,
  `Digraph.isTree_toSimpleGraphInclusive_of_parentMap`, `Digraph.inTreeDepth_of_parentMap_root`,
  `Digraph.inTreeDepth_of_parentMap_ne`, `Digraph.inTreeDepth_eq_dist_of_parentMap`,
  `Digraph.inTreeLevel_zero_of_parentMap`, `Digraph.inTreeLevel_succ_of_parentMap`
- `Digraph.isStrictRootedInTree_inStar_two`,
  `Digraph.isStrictRootedInTree_reverse_orientedPath_three`,
  `Digraph.not_isRootedInTree_bot_fin_three`, `Digraph.chordPathFinThree`,
  `Digraph.not_isRootedInTree_chordPathFinThree`, `Digraph.backArcPathFinThree`,
  `Digraph.not_isRootedInTree_backArcPathFinThree`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section Helpers
variable {V : Type*}

private lemma adj_toSimpleGraphInclusive_of_adj {D : Digraph V} (hloop : D.IsLoopless)
    {u w : V} (h : D.Adj u w) : D.toSimpleGraphInclusive.Adj u w := by
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨hloop.ne_of_adj h, .inl h⟩

private def arrowWalkToSimpleWalk {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk D.AdjHom x y → D.toSimpleGraphInclusive.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleWalk hloop p).concat (adj_toSimpleGraphInclusive_of_adj hloop e.down)

private lemma arrowWalkToSimpleWalk_support {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).support = TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p := by
  intro y p
  induction p with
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
  intro y p
  induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons : (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).length =
        ((arrowWalkToSimpleWalk hloop p).concat
          (adj_toSimpleGraphInclusive_of_adj hloop e.down)).length := rfl
    rw [hcons, SimpleGraph.Walk.length_concat, ih]
    rfl

private lemma exists_cons_comp_of_length_pos {Q : V → V → Type*} {x z : V}
    (q : TauCeti.ArrowWalk Q x z) (hq : 0 < q.length) :
    ∃ (y : V) (e : Q x y) (r : TauCeti.ArrowWalk Q y z),
      q = ((TauCeti.ArrowWalk.nil x).cons e).comp r ∧ r.length + 1 = q.length := by
  have hsplit : ∀ {u w : V} (p : TauCeti.ArrowWalk Q u w),
      0 < p.length → ∃ (y : V) (e : Q u y) (r : TauCeti.ArrowWalk Q y w),
        p = ((TauCeti.ArrowWalk.nil u).cons e).comp r ∧ r.length + 1 = p.length := by
    intro u w p hp
    induction p with
    | nil => exact absurd hp (Nat.lt_irrefl 0)
    | @cons v z' p' a ih =>
      rcases Nat.eq_zero_or_pos (TauCeti.ArrowWalk.length p') with h0 | hpos
      · have huv : u = v := @Quiver.Path.eq_of_length_zero V ⟨Q⟩ u v p' h0
        subst huv
        cases p' with
        | nil => exact ⟨z', a, TauCeti.ArrowWalk.nil z', rfl, rfl⟩
        | cons _ _ => exact absurd h0 (Nat.succ_ne_zero _)
      · obtain ⟨y, e, r, hp', hlen⟩ := ih hpos
        refine ⟨y, e, r.cons a, ?_, ?_⟩
        · conv_lhs => rw [hp']
          exact (@Quiver.Path.comp_cons V ⟨Q⟩ u y v z'
            ((TauCeti.ArrowWalk.nil u).cons e) r a).symm
        · exact congrArg (· + 1) hlen
  exact hsplit q hq

private lemma reflTransGen_rev_of_isTrail_of_adj {D : Digraph V}
    (huniq : ∀ ⦃u v₁ v₂ : V⦄, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂) {prev x y : V}
    (hxp : D.Adj x prev) (p : D.toSimpleGraphInclusive.Walk x y) (htrail : p.IsTrail)
    (hnot : s(prev, x) ∉ p.edges) : ReflTransGen D.Adj y x := by
  induction p generalizing prev with
  | nil => exact .refl
  | @cons u v w huv p' ih =>
    have hnodup := htrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hne : prev ≠ v := by
      intro heq
      apply hnot.1
      rw [heq, Sym2.eq_swap]
    have hback : D.Adj v u := by
      rcases huv.2 with hfwd | hrev
      · exact (hne (huniq hxp hfwd)).elim
      · exact hrev
    exact (ih hback ⟨hnodup.2⟩ hnodup.1).tail hback

private lemma isAcyclic_toSimpleGraphInclusive_of_outNeighbor_subsingleton {D : Digraph V}
    (hacyc : D.IsAcyclic) (huniq : ∀ ⦃u v₁ v₂ : V⦄, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂) :
    D.toSimpleGraphInclusive.IsAcyclic := by
  intro v c hc
  cases c with
  | nil => exact hc.ne_nil rfl
  | @cons _ w _ hvw p' =>
    have hnodup := hc.isTrail.edges_nodup
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnodup
    rcases hvw.2 with hfwd | hrev
    · have hrev_trail : p'.reverse.IsTrail := ⟨by
        rw [SimpleGraph.Walk.edges_reverse]
        exact List.nodup_reverse.mpr hnodup.2⟩
      have hrev_not : s(w, v) ∉ p'.reverse.edges := by
        rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
        exact hnodup.1
      have hwv : ReflTransGen D.Adj w v :=
        reflTransGen_rev_of_isTrail_of_adj huniq hfwd p'.reverse hrev_trail hrev_not
      exact hacyc v (TransGen.head' hfwd hwv)
    · have hvw' : ReflTransGen D.Adj v w :=
        reflTransGen_rev_of_isTrail_of_adj huniq hrev p' ⟨hnodup.2⟩ hnodup.1
      exact hacyc w (TransGen.head' hrev hvw')

end Helpers

section TrailsAndInTrees
variable {V : Type*}

/-- A directed walk `p` in a digraph `D` is a directed trail if it traverses no directed arc more
than once (`p.arrows.Nodup`). -/
def IsTrail {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) : Prop :=
  p.arrows.Nodup

/-- Definitional unfolding of `Digraph.IsTrail`. -/
lemma isTrail_def {D : Digraph V} {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    IsTrail p = p.arrows.Nodup := rfl

/-- Characterization of `Digraph.IsTrail` via duplicate-freeness of traversed arrows. -/
@[grind =] theorem isTrail_iff {D : Digraph V} {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} : IsTrail p ↔ p.arrows.Nodup := .rfl

/-- Every zero-length walk is a directed trail. -/
@[simp] theorem isTrail_nil {D : Digraph V} (u : V) :
    IsTrail (TauCeti.ArrowWalk.nil (Q := D.AdjHom) u) := by
  simp [isTrail_iff]

/-- Every simple directed path is a directed trail. -/
theorem IsPath.isTrail {D : Digraph V} {u v : V} {p : TauCeti.ArrowWalk D.AdjHom u v}
    (hp : p.IsPath) : IsTrail p :=
  hp.nodup_arrows

/-- Every directed walk in an acyclic digraph is a directed trail. -/
theorem IsAcyclic.isTrail_arrowWalk {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : IsTrail p :=
  (h.isPath_arrowWalk p).nodup_arrows

/-- A digraph `D` is a rooted in-tree at `r` if `D` is loopless and every vertex `v ≠ r` has a
unique directed trail (edge-simple directed walk) from `v` to `r`. -/
def IsRootedInTree (D : Digraph V) (r : V) : Prop :=
  D.IsLoopless ∧
    ∀ v : V, v ≠ r → ∃! _ : {q : TauCeti.ArrowWalk D.AdjHom v r // q.arrows.Nodup}, True

/-- Definitional unfolding of `Digraph.IsRootedInTree`. -/
lemma isRootedInTree_def (D : Digraph V) (r : V) :
    D.IsRootedInTree r =
      (D.IsLoopless ∧
        ∀ v : V, v ≠ r → ∃! _ : {q : TauCeti.ArrowWalk D.AdjHom v r // q.arrows.Nodup}, True) :=
  rfl

/-- Characterization of `Digraph.IsRootedInTree`. -/
@[grind =] theorem isRootedInTree_iff {D : Digraph V} {r : V} :
    D.IsRootedInTree r ↔
      D.IsLoopless ∧
        ∀ v : V, v ≠ r → ∃! _ : {q : TauCeti.ArrowWalk D.AdjHom v r // q.arrows.Nodup}, True :=
  .rfl

/-- Every rooted in-tree is loopless. -/
theorem IsRootedInTree.isLoopless {D : Digraph V} {r : V} (h : D.IsRootedInTree r) :
    D.IsLoopless := h.1

/-- A digraph `D` is an in-tree if it is loopless and admits a root `r` at which it is a rooted
in-tree. -/
def IsInTree (D : Digraph V) : Prop := D.IsLoopless ∧ ∃ r : V, D.IsRootedInTree r

/-- Definitional unfolding of `Digraph.IsInTree`. -/
lemma isInTree_def (D : Digraph V) :
    D.IsInTree = (D.IsLoopless ∧ ∃ r : V, D.IsRootedInTree r) := rfl

/-- Characterization of `Digraph.IsInTree`. -/
@[grind =] theorem isInTree_iff {D : Digraph V} :
    D.IsInTree ↔ D.IsLoopless ∧ ∃ r : V, D.IsRootedInTree r := .rfl

/-- Any digraph that is a rooted in-tree at some `r` is an in-tree. -/
theorem IsRootedInTree.isInTree {D : Digraph V} {r : V} (h : D.IsRootedInTree r) :
    D.IsInTree := ⟨h.1, r, h⟩

/-- Every in-tree is loopless. -/
theorem IsInTree.isLoopless {D : Digraph V} (h : D.IsInTree) : D.IsLoopless := h.1

/-- No digraph on an empty vertex type is an in-tree (since no root vertex exists). -/
theorem not_isInTree_of_isEmpty [IsEmpty V] (D : Digraph V) : ¬ D.IsInTree := by
  rintro ⟨_, r, -⟩
  exact isEmptyElim r

/-- On a vertex type with at least two vertices, the empty digraph `⊥` is not an in-tree. -/
theorem not_isInTree_bot_of_nontrivial [Nontrivial V] : ¬ (⊥ : Digraph V).IsInTree := by
  rintro ⟨_, r, hr⟩
  obtain ⟨v, hv⟩ := exists_ne r
  obtain ⟨⟨p, -⟩, -, -⟩ := hr.2 v hv
  have hne : p.arrows ≠ [] := TauCeti.ArrowWalk.arrows_ne_nil p hv
  obtain ⟨a, -⟩ := List.exists_mem_of_ne_nil p.arrows hne
  exact a.2.2.down

/-- A digraph `D` is a strict rooted in-tree at `r` if `D` is loopless, `r` is a sink, and every
vertex `v : V` (including `r`) has a unique directed walk from `v` to `r`. -/
def IsStrictRootedInTree (D : Digraph V) (r : V) : Prop :=
  D.IsLoopless ∧ D.IsSink r ∧ ∀ v : V, ∃! _ : TauCeti.ArrowWalk D.AdjHom v r, True

/-- Definitional unfolding of `Digraph.IsStrictRootedInTree`. -/
lemma isStrictRootedInTree_def (D : Digraph V) (r : V) :
    D.IsStrictRootedInTree r =
      (D.IsLoopless ∧ D.IsSink r ∧ ∀ v : V, ∃! _ : TauCeti.ArrowWalk D.AdjHom v r, True) := rfl

/-- Characterization of `Digraph.IsStrictRootedInTree`. -/
@[grind =] theorem isStrictRootedInTree_iff {D : Digraph V} {r : V} :
    D.IsStrictRootedInTree r ↔
      D.IsLoopless ∧ D.IsSink r ∧ ∀ v : V, ∃! _ : TauCeti.ArrowWalk D.AdjHom v r, True := .rfl

/-- Every strict rooted in-tree is loopless. -/
theorem IsStrictRootedInTree.isLoopless {D : Digraph V} {r : V} (h : D.IsStrictRootedInTree r) :
    D.IsLoopless := h.1

/-- The root of a strict rooted in-tree is a sink. -/
theorem IsStrictRootedInTree.isSink {D : Digraph V} {r : V} (h : D.IsStrictRootedInTree r) :
    D.IsSink r := h.2.1

/-- In a strict rooted in-tree, every vertex has at most one out-neighbor (unique parent). -/
theorem IsStrictRootedInTree.eq_of_adj_left {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) {u v₁ v₂ : V} (h₁ : D.Adj u v₁) (h₂ : D.Adj u v₂) :
    v₁ = v₂ := by
  obtain ⟨p₁, -, -⟩ := h.2.2 v₁
  obtain ⟨p₂, -, -⟩ := h.2.2 v₂
  let q₁ : TauCeti.ArrowWalk D.AdjHom u r := ((TauCeti.ArrowWalk.nil u).cons ⟨h₁⟩).comp p₁
  let q₂ : TauCeti.ArrowWalk D.AdjHom u r := ((TauCeti.ArrowWalk.nil u).cons ⟨h₂⟩).comp p₂
  have hq : q₁ = q₂ := (h.2.2 u).unique trivial trivial
  have hv := congrArg TauCeti.ArrowWalk.vertices hq
  dsimp only [q₁, q₂] at hv
  rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp] at hv
  have hhead := congrArg List.head? (List.cons_injective hv)
  rw [@Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v₁ r p₁,
    @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v₂ r p₂] at hhead
  exact Option.some.inj hhead

/-- Every strict rooted in-tree is directed-acyclic (`Digraph.IsAcyclic`). -/
theorem IsStrictRootedInTree.isAcyclic {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.IsAcyclic := by
  intro v hvv
  obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hvv
  obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  let c : TauCeti.ArrowWalk D.AdjHom v v := q.cons ⟨huv⟩
  obtain ⟨p, -, hp_uniq⟩ := h.2.2 v
  have hcp : c.comp p = p := hp_uniq (c.comp p) trivial
  have hlen : c.length + p.length = p.length := by
    conv_lhs => rw [← @Quiver.Path.length_comp V ⟨D.AdjHom⟩ v v c r p]
    exact congrArg TauCeti.ArrowWalk.length hcp
  have hpos : 0 < c.length := Nat.succ_pos _
  omega

/-- Every strict rooted in-tree is a rooted in-tree at the same root `r`. -/
theorem IsStrictRootedInTree.isRootedInTree {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.IsRootedInTree r := by
  refine ⟨h.1, fun v _ ↦ ?_⟩
  obtain ⟨p, -, hp_uniq⟩ := h.2.2 v
  exact ⟨⟨p, h.isAcyclic.isTrail_arrowWalk p⟩, trivial,
    fun q _ ↦ Subtype.ext (hp_uniq q.1 trivial)⟩

/-- Every strict rooted in-tree is an in-tree. -/
theorem IsStrictRootedInTree.isInTree {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.IsInTree :=
  h.isRootedInTree.isInTree

/-- The inclusive underlying simple graph of any strict rooted in-tree is an undirected tree. -/
theorem IsStrictRootedInTree.isTree_toSimpleGraphInclusive {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.toSimpleGraphInclusive.IsTree := by
  have hconn : D.toSimpleGraphInclusive.Connected :=
    { preconnected := fun u v ↦ by
        obtain ⟨pu, -, -⟩ := h.2.2 u
        obtain ⟨pv, -, -⟩ := h.2.2 v
        have hur : ReflTransGen D.Adj u r := nonempty_arrowWalk_iff_reflTransGen.mp ⟨pu⟩
        have hvr : ReflTransGen D.Adj v r := nonempty_arrowWalk_iff_reflTransGen.mp ⟨pv⟩
        exact (reflTransGen_imp_reachable hur).trans (reflTransGen_imp_reachable hvr).symm
      nonempty := ⟨r⟩ }
  exact ⟨hconn, isAcyclic_toSimpleGraphInclusive_of_outNeighbor_subsingleton h.isAcyclic
    fun _ _ _ h₁ h₂ ↦ h.eq_of_adj_left h₁ h₂⟩

/-- Reversing all arcs of a strict rooted in-tree yields a `Digraph.IsRootedTree` (arborescence).
-/
theorem IsStrictRootedInTree.isRootedTree_reverse {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) : D.reverse.IsRootedTree := by
  refine ⟨⟨isOriented_reverse_iff.mpr h.isAcyclic.isOriented, ?_⟩, fun v _ h₁ _ h₂ ↦ ?_⟩
  · rw [toSimpleGraphInclusive_reverse]
    exact h.isTree_toSimpleGraphInclusive
  · rw [mem_inNeighborSet_iff, reverse_adj] at h₁ h₂
    exact h.eq_of_adj_left h₁ h₂

end TrailsAndInTrees

section ChildrenLeavesDepthLevels
variable {V : Type*}

/-- The set of children of a vertex `v` in an in-tree orientation: vertices `u` with `D.Adj u v`,
i.e. `D.inNeighborSet v`. -/
def childrenSet (D : Digraph V) (v : V) : Set V := D.inNeighborSet v

/-- Definitional unfolding of `Digraph.childrenSet`. -/
lemma childrenSet_def (D : Digraph V) (v : V) : D.childrenSet v = D.inNeighborSet v := rfl

/-- A vertex `u` is a child of `v` if and only if `D.Adj u v`. -/
@[simp, grind =] theorem mem_childrenSet_iff {D : Digraph V} {u v : V} :
    u ∈ D.childrenSet v ↔ D.Adj u v := .rfl

/-- A vertex `v` is an in-tree leaf if it has no children (`D.childrenSet v = ∅`). -/
def IsInTreeLeaf (D : Digraph V) (v : V) : Prop := D.childrenSet v = ∅

/-- Definitional unfolding of `Digraph.IsInTreeLeaf`. -/
lemma isInTreeLeaf_def (D : Digraph V) (v : V) :
    D.IsInTreeLeaf v = (D.childrenSet v = ∅) := rfl

/-- Characterization of `Digraph.IsInTreeLeaf`. -/
@[grind =] theorem isInTreeLeaf_iff {D : Digraph V} {v : V} :
    D.IsInTreeLeaf v ↔ D.childrenSet v = ∅ := .rfl

/-- A vertex is an in-tree leaf if and only if it is a source of `D`. -/
theorem isInTreeLeaf_iff_isSource {D : Digraph V} {v : V} :
    D.IsInTreeLeaf v ↔ D.IsSource v := by
  rw [isInTreeLeaf_iff, childrenSet_def, ← isSource_iff_inNeighborSet_eq_empty]

/-- A vertex `v` is an internal in-tree vertex if it has at least one child. -/
def IsInTreeInternal (D : Digraph V) (v : V) : Prop := (D.childrenSet v).Nonempty

/-- Definitional unfolding of `Digraph.IsInTreeInternal`. -/
lemma isInTreeInternal_def (D : Digraph V) (v : V) :
    D.IsInTreeInternal v = (D.childrenSet v).Nonempty := rfl

/-- Characterization of `Digraph.IsInTreeInternal`. -/
@[grind =] theorem isInTreeInternal_iff {D : Digraph V} {v : V} :
    D.IsInTreeInternal v ↔ (D.childrenSet v).Nonempty := .rfl

/-- A vertex is not an in-tree leaf if and only if it is an internal in-tree vertex. -/
theorem not_isInTreeLeaf_iff_isInTreeInternal {D : Digraph V} {v : V} :
    ¬ D.IsInTreeLeaf v ↔ D.IsInTreeInternal v := by
  rw [isInTreeLeaf_iff, isInTreeInternal_iff, Set.nonempty_iff_ne_empty]

/-- The in-tree depth of `v` relative to root `r`, defined as the minimum length of a directed
trail from `v` to `r` (defaulting to `0` when no such trail exists). -/
noncomputable def inTreeDepth (D : Digraph V) (r v : V) : ℕ := by
  classical
  exact if h : ∃ p : TauCeti.ArrowWalk D.AdjHom v r, p.arrows.Nodup then
    sInf {n : ℕ | ∃ p : TauCeti.ArrowWalk D.AdjHom v r, p.arrows.Nodup ∧ p.length = n}
  else 0

/-- Definitional unfolding of `Digraph.inTreeDepth` as `sInf` of trail lengths in `ℕ`. -/
lemma inTreeDepth_def (D : Digraph V) (r v : V) :
    D.inTreeDepth r v =
      sInf {n : ℕ | ∃ p : TauCeti.ArrowWalk D.AdjHom v r, p.arrows.Nodup ∧ p.length = n} := by
  classical
  unfold inTreeDepth
  split_ifs with h
  · rfl
  · symm
    refine Nat.sInf_eq_zero.mpr (.inr ?_)
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨p, hp, -⟩
    exact h ⟨p, hp⟩

/-- The depth of any vertex `r` relative to itself is `0`. -/
@[simp] theorem inTreeDepth_root (D : Digraph V) (r : V) : D.inTreeDepth r r = 0 := by
  rw [inTreeDepth_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨TauCeti.ArrowWalk.nil r, by simp, rfl⟩)

/-- If `p : TauCeti.ArrowWalk D.AdjHom v r` is the unique directed trail from `v` to `r`, then
`D.inTreeDepth r v = p.length`. -/
theorem inTreeDepth_eq_length_of_unique {D : Digraph V} {r v : V}
    {p : TauCeti.ArrowWalk D.AdjHom v r} (hp : p.arrows.Nodup)
    (huniq : ∀ q : TauCeti.ArrowWalk D.AdjHom v r, q.arrows.Nodup → q = p) :
    D.inTreeDepth r v = p.length := by
  rw [inTreeDepth_def]
  have hset :
      {n : ℕ | ∃ q : TauCeti.ArrowWalk D.AdjHom v r, q.arrows.Nodup ∧ q.length = n} =
        {p.length} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun ⟨q, hq, hqn⟩ ↦ (huniq q hq ▸ hqn).symm, fun hn ↦ ⟨p, hp, hn.symm⟩⟩
  rw [hset, csInf_singleton]

/-- In a rooted in-tree at `r`, the depth of any non-root vertex `v ≠ r` equals the length of any
directed trail from `v` to `r`. -/
theorem IsRootedInTree.inTreeDepth_eq_length_of_ne {D : Digraph V} {r v : V}
    (h : D.IsRootedInTree r) (hne : v ≠ r) {p : TauCeti.ArrowWalk D.AdjHom v r}
    (hp : p.arrows.Nodup) : D.inTreeDepth r v = p.length := by
  obtain ⟨_, -, huniq⟩ := h.2 v hne
  refine inTreeDepth_eq_length_of_unique hp fun q hq ↦ ?_
  have hqp : (⟨q, hq⟩ : {w : TauCeti.ArrowWalk D.AdjHom v r // w.arrows.Nodup}) = ⟨p, hp⟩ :=
    (huniq ⟨q, hq⟩ trivial).trans (huniq ⟨p, hp⟩ trivial).symm
  exact congrArg Subtype.val hqp

/-- In a strict rooted in-tree at `r`, the depth of any vertex `v` equals the length of the unique
directed walk from `v` to `r`. -/
theorem IsStrictRootedInTree.inTreeDepth_eq_length {D : Digraph V} {r v : V}
    (h : D.IsStrictRootedInTree r) (p : TauCeti.ArrowWalk D.AdjHom v r) :
    D.inTreeDepth r v = p.length := by
  obtain ⟨_, -, huniq⟩ := h.2.2 v
  exact inTreeDepth_eq_length_of_unique (h.isAcyclic.isTrail_arrowWalk p) fun q _ ↦
    (huniq q trivial).trans (huniq p trivial).symm

/-- In a strict rooted in-tree at `r`, every arc `(u, v)` satisfies
`D.inTreeDepth r u = D.inTreeDepth r v + 1`. -/
theorem IsStrictRootedInTree.inTreeDepth_eq_succ_of_adj {D : Digraph V} {r u v : V}
    (h : D.IsStrictRootedInTree r) (huv : D.Adj u v) :
    D.inTreeDepth r u = D.inTreeDepth r v + 1 := by
  obtain ⟨p, -, -⟩ := h.2.2 v
  let q : TauCeti.ArrowWalk D.AdjHom u r := ((TauCeti.ArrowWalk.nil u).cons ⟨huv⟩).comp p
  have hqlen : q.length = p.length + 1 := by
    have hcomp : q.length =
        ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) u).cons ⟨huv⟩).length + p.length :=
      @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u v
        ((TauCeti.ArrowWalk.nil (Q := D.AdjHom) u).cons ⟨huv⟩) r p
    rw [hcomp]
    change 1 + p.length = p.length + 1
    omega
  rw [h.inTreeDepth_eq_length q, h.inTreeDepth_eq_length p, hqlen]

/-- In a strict rooted in-tree at `r`, the in-tree depth `D.inTreeDepth r u` equals the
undirected graph distance `D.toSimpleGraphInclusive.dist r u`. -/
theorem IsStrictRootedInTree.inTreeDepth_eq_dist {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) (u : V) :
    D.inTreeDepth r u = D.toSimpleGraphInclusive.dist r u := by
  obtain ⟨w, -, -⟩ := h.2.2 u
  have hw_path : w.IsPath := h.isAcyclic.isPath_arrowWalk w
  let w' : D.toSimpleGraphInclusive.Walk u r := arrowWalkToSimpleWalk h.isLoopless w
  have hw'_path : w'.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, arrowWalkToSimpleWalk_support h.isLoopless w]
    exact (TauCeti.ArrowWalk.isPath_def w).mp hw_path
  have hw'_len : w'.length = w.length := arrowWalkToSimpleWalk_length h.isLoopless w
  have hT := h.isTree_toSimpleGraphInclusive
  obtain ⟨q, hq_path, hq_len⟩ := hT.connected.exists_path_of_dist r u
  have heq : w'.reverse = q := (hT.existsUnique_path r u).unique hw'_path.reverse hq_path
  rw [h.inTreeDepth_eq_length w, ← hw'_len, ← SimpleGraph.Walk.length_reverse, heq, hq_len]

/-- The `k`-th depth level of `D` relative to root `r`, consisting of all vertices of in-tree
depth `k`. -/
def inTreeLevel (D : Digraph V) (r : V) (k : ℕ) : Set V := {v | D.inTreeDepth r v = k}

/-- Definitional unfolding of `Digraph.inTreeLevel`. -/
lemma inTreeLevel_def (D : Digraph V) (r : V) (k : ℕ) :
    D.inTreeLevel r k = {v | D.inTreeDepth r v = k} := rfl

/-- Membership characterization for `Digraph.inTreeLevel`. -/
@[simp, grind =] theorem mem_inTreeLevel_iff {D : Digraph V} {r v : V} {k : ℕ} :
    v ∈ D.inTreeLevel r k ↔ D.inTreeDepth r v = k := .rfl

/-- The root `r` always belongs to level `0`. -/
theorem self_mem_inTreeLevel_zero (D : Digraph V) (r : V) : r ∈ D.inTreeLevel r 0 :=
  inTreeDepth_root D r

/-- In any rooted in-tree at `r`, level `0` is the singleton `{r}`. -/
theorem inTreeLevel_zero {D : Digraph V} {r : V} (h : D.IsRootedInTree r) :
    D.inTreeLevel r 0 = {r} := by
  ext v
  simp only [mem_inTreeLevel_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ by_contra fun hne ↦ ?_, fun hv ↦ hv ▸ inTreeDepth_root D r⟩
  obtain ⟨⟨p, hp⟩, -, -⟩ := h.2 v hne
  have hlen := h.inTreeDepth_eq_length_of_ne hne hp
  have hpos : 0 < p.length := Nat.pos_of_ne_zero fun h0 ↦
    hne (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ v r p h0)
  omega

/-- In a strict rooted in-tree at `r`, level `k + 1` consists precisely of the children of
vertices in level `k`. -/
theorem IsStrictRootedInTree.inTreeLevel_succ {D : Digraph V} {r : V}
    (h : D.IsStrictRootedInTree r) (k : ℕ) :
    D.inTreeLevel r (k + 1) = {u | ∃ v ∈ D.inTreeLevel r k, D.Adj u v} := by
  ext u
  simp only [mem_inTreeLevel_iff, Set.mem_ofPred_eq]
  constructor
  · intro hu
    obtain ⟨p, -, -⟩ := h.2.2 u
    have hplen : p.length = k + 1 := (h.inTreeDepth_eq_length p).symm.trans hu
    obtain ⟨v, e, q, -, hqlen⟩ := exists_cons_comp_of_length_pos p (by omega)
    refine ⟨v, ?_, e.down⟩
    rw [h.inTreeDepth_eq_length q]
    omega
  · rintro ⟨v, hv, huv⟩
    rw [h.inTreeDepth_eq_succ_of_adj huv, hv]

end ChildrenLeavesDepthLevels

section ParentMap
variable {V : Type*}

/-- Any digraph induced by a parent map with strictly decreasing `ℕ`-valued rank is loopless. -/
theorem isLoopless_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.IsLoopless := by
  intro v hv
  obtain ⟨hne, hpar⟩ := (hadj v v).mp hv
  have hlt := hrank v hne
  rw [hpar] at hlt
  exact Nat.lt_irrefl _ hlt

/-- Any digraph induced by a parent map with strictly decreasing `ℕ`-valued rank is acyclic. -/
theorem isAcyclic_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.IsAcyclic := by
  have hdesc : ∀ {u v : V}, TransGen D.Adj u v → rank v < rank u := by
    intro u v huv
    induction huv with
    | single hadj' =>
      obtain ⟨hne, hpar⟩ := (hadj _ _).mp hadj'
      exact hpar ▸ hrank _ hne
    | @tail x y _ hxy ih =>
      obtain ⟨hne, hpar⟩ := (hadj x y).mp hxy
      exact (hpar ▸ hrank x hne).trans ih
  exact fun v hv ↦ Nat.lt_irrefl _ (hdesc hv)

/-- The root `r` of a parent-map digraph is a sink. -/
theorem isSink_of_parentMap (D : Digraph V) (r : V) (parent : V → V)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v) : D.IsSink r := by
  intro w hw
  exact ((hadj r w).mp hw).1 rfl

/-- **Parent-map strict in-tree theorem**: a digraph whose arcs are `u → parent u` for `u ≠ r`,
with `rank (parent u) < rank u`, is a strict rooted in-tree at `r`. -/
theorem isStrictRootedInTree_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.IsStrictRootedInTree r := by
  have hloop := isLoopless_of_parentMap D r parent rank hadj hrank
  have hacyc := isAcyclic_of_parentMap D r parent rank hadj hrank
  have hsink := isSink_of_parentMap D r parent hadj
  have hex : ∀ (n : ℕ) (v : V), rank v = n → Nonempty (TauCeti.ArrowWalk D.AdjHom v r) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hrv
      by_cases hv : v = r
      · rw [hv]
        exact ⟨TauCeti.ArrowWalk.nil r⟩
      · obtain ⟨q⟩ := ih (rank (parent v)) (hrv ▸ hrank v hv) (parent v) rfl
        have hadj_vp : D.Adj v (parent v) := (hadj v (parent v)).mpr ⟨hv, rfl⟩
        exact ⟨((TauCeti.ArrowWalk.nil v).cons ⟨hadj_vp⟩).comp q⟩
  have huniq : ∀ (n : ℕ) {u v : V} (p q : TauCeti.ArrowWalk D.AdjHom u v),
      p.length = n → p = q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro u v p q hp
      rcases eq_or_ne u v with rfl | huv
      · have hp0 : p.length = 0 := isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hacyc u p
        have hq0 : q.length = 0 := isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hacyc u q
        cases p with
        | nil =>
          cases q with
          | nil => rfl
          | cons _ _ => exact absurd hq0 (Nat.succ_ne_zero _)
        | cons _ _ => exact absurd hp0 (Nat.succ_ne_zero _)
      · have hp_pos : 0 < p.length :=
          Nat.pos_of_ne_zero fun h0 ↦ huv (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v p h0)
        have hq_pos : 0 < q.length :=
          Nat.pos_of_ne_zero fun h0 ↦ huv (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v q h0)
        obtain ⟨y₁, e₁, r₁, rfl, hr₁⟩ := exists_cons_comp_of_length_pos p hp_pos
        obtain ⟨y₂, e₂, r₂, rfl, -⟩ := exists_cons_comp_of_length_pos q hq_pos
        obtain ⟨_, hy₁⟩ := (hadj u y₁).mp e₁.down
        obtain ⟨_, hy₂⟩ := (hadj u y₂).mp e₂.down
        subst hy₁
        subst hy₂
        have he : e₁ = e₂ := Subsingleton.elim _ _
        subst he
        have hr : r₁ = r₂ := ih r₁.length (by omega) r₁ r₂ rfl
        subst hr
        rfl
  refine ⟨hloop, hsink, fun v ↦ ?_⟩
  obtain ⟨p⟩ := hex (rank v) v rfl
  exact ⟨p, trivial, fun q _ ↦ huniq q.length q p rfl⟩

/-- A parent-map digraph with strictly decreasing `ℕ`-valued rank is a rooted in-tree at `r`. -/
theorem isRootedInTree_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.IsRootedInTree r :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).isRootedInTree

/-- A parent-map digraph with strictly decreasing `ℕ`-valued rank is an in-tree. -/
theorem isInTree_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.IsInTree :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).isInTree

/-- Reversing the arcs of a parent-map digraph yields a `Digraph.IsRootedTree`. -/
theorem isRootedTree_reverse_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.reverse.IsRootedTree :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).isRootedTree_reverse

/-- The inclusive underlying simple graph of a parent-map digraph is an undirected tree. -/
theorem isTree_toSimpleGraphInclusive_of_parentMap (D : Digraph V) (r : V) (parent : V → V)
    (rank : V → ℕ) (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.toSimpleGraphInclusive.IsTree :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).isTree_toSimpleGraphInclusive

/-- In a parent-map digraph, the root `r` has in-tree depth `0`. -/
theorem inTreeDepth_of_parentMap_root (D : Digraph V) (r : V) : D.inTreeDepth r r = 0 :=
  inTreeDepth_root D r

/-- In a parent-map digraph, every non-root vertex `u ≠ r` satisfies
`D.inTreeDepth r u = D.inTreeDepth r (parent u) + 1`. -/
theorem inTreeDepth_of_parentMap_ne (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) (u : V) (hu : u ≠ r) :
    D.inTreeDepth r u = D.inTreeDepth r (parent u) + 1 :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).inTreeDepth_eq_succ_of_adj
    ((hadj u (parent u)).mpr ⟨hu, rfl⟩)

/-- In a parent-map digraph, the in-tree depth `D.inTreeDepth r u` equals the undirected graph
distance `D.toSimpleGraphInclusive.dist r u`. -/
theorem inTreeDepth_eq_dist_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) (u : V) :
    D.inTreeDepth r u = D.toSimpleGraphInclusive.dist r u :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).inTreeDepth_eq_dist u

/-- In a parent-map digraph, level `0` is `{r}`. -/
theorem inTreeLevel_zero_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) : D.inTreeLevel r 0 = {r} :=
  inTreeLevel_zero (isRootedInTree_of_parentMap D r parent rank hadj hrank)

/-- In a parent-map digraph, level `k + 1` consists of the children of level `k`. -/
theorem inTreeLevel_succ_of_parentMap (D : Digraph V) (r : V) (parent : V → V) (rank : V → ℕ)
    (hadj : ∀ u v, D.Adj u v ↔ u ≠ r ∧ parent u = v)
    (hrank : ∀ u, u ≠ r → rank (parent u) < rank u) (k : ℕ) :
    D.inTreeLevel r (k + 1) = {u | ∃ v ∈ D.inTreeLevel r k, D.Adj u v} :=
  (isStrictRootedInTree_of_parentMap D r parent rank hadj hrank).inTreeLevel_succ k

end ParentMap

section Witnesses

/-- The in-star `inStar 2` on `Fin 3` is a strict rooted in-tree at `0`. -/
theorem isStrictRootedInTree_inStar_two : (inStar 2).IsStrictRootedInTree 0 := by
  refine isStrictRootedInTree_of_parentMap (inStar 2) 0 (fun _ ↦ 0)
    (fun i : Fin 3 ↦ if i = 0 then 0 else 1) ?_ ?_
  · intro u v
    simp only [inStar_adj, eq_comm]
  · intro u hu
    simp [hu]

/-- The in-star `inStar 2` on `Fin 3` is a rooted in-tree at `0`. -/
theorem isRootedInTree_inStar_two : (inStar 2).IsRootedInTree 0 :=
  isStrictRootedInTree_inStar_two.isRootedInTree

/-- In `inStar 2`, vertex `0` has depth `0`. -/
theorem inTreeDepth_inStar_two_zero : (inStar 2).inTreeDepth 0 0 = 0 :=
  inTreeDepth_root (inStar 2) 0

/-- In `inStar 2`, vertex `1` has depth `1`. -/
theorem inTreeDepth_inStar_two_one : (inStar 2).inTreeDepth 0 1 = 1 := by
  have h := isStrictRootedInTree_inStar_two.inTreeDepth_eq_succ_of_adj (u := 1) (v := 0) (by simp)
  simpa using h

/-- In `inStar 2`, vertex `2` has depth `1`. -/
theorem inTreeDepth_inStar_two_two : (inStar 2).inTreeDepth 0 2 = 1 := by
  have h := isStrictRootedInTree_inStar_two.inTreeDepth_eq_succ_of_adj (u := 2) (v := 0) (by simp)
  simpa using h

/-- The reversed directed path `(directedPath 3).reverse` (`2 → 1 → 0`) on `Fin 3` is a strict
rooted in-tree at `0`. -/
theorem isStrictRootedInTree_reverse_orientedPath_three :
    (directedPath 3).reverse.IsStrictRootedInTree 0 := by
  refine isStrictRootedInTree_of_parentMap (directedPath 3).reverse 0
    (fun i : Fin 3 ↦ ⟨i.val - 1, by omega⟩) Fin.val ?_ ?_
  · intro u v
    rw [reverse_adj, directedPath_adj]
    refine ⟨fun huv ↦ ⟨fun hu0 ↦ by subst hu0; simp at huv, ?_⟩, ?_⟩
    · apply Fin.ext
      dsimp only
      omega
    · rintro ⟨hu0, rfl⟩
      have huv : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
      change (u.val - 1) + 1 = u.val
      omega
  · intro u hu0
    have huv : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
    change u.val - 1 < u.val
    omega

/-- The reversed directed path `(directedPath 3).reverse` on `Fin 3` is a rooted in-tree at `0`.
-/
theorem isRootedInTree_reverse_orientedPath_three :
    (directedPath 3).reverse.IsRootedInTree 0 :=
  isStrictRootedInTree_reverse_orientedPath_three.isRootedInTree

/-- In `(directedPath 3).reverse`, vertex `0` has depth `0`. -/
theorem inTreeDepth_reverse_orientedPath_three_zero :
    (directedPath 3).reverse.inTreeDepth 0 0 = 0 :=
  inTreeDepth_root (directedPath 3).reverse 0

/-- In `(directedPath 3).reverse`, vertex `1` has depth `1`. -/
theorem inTreeDepth_reverse_orientedPath_three_one :
    (directedPath 3).reverse.inTreeDepth 0 1 = 1 := by
  have h10 : (directedPath 3).reverse.Adj 1 0 := by simp [directedPath_adj]
  have h := isStrictRootedInTree_reverse_orientedPath_three.inTreeDepth_eq_succ_of_adj h10
  simpa using h

/-- In `(directedPath 3).reverse`, vertex `2` has depth `2`. -/
theorem inTreeDepth_reverse_orientedPath_three_two :
    (directedPath 3).reverse.inTreeDepth 0 2 = 2 := by
  have h21 : (directedPath 3).reverse.Adj 2 1 := by simp [directedPath_adj]
  have h := isStrictRootedInTree_reverse_orientedPath_three.inTreeDepth_eq_succ_of_adj h21
  rw [inTreeDepth_reverse_orientedPath_three_one] at h
  exact h

/-- The empty digraph `⊥` on `Fin 3` is not a rooted in-tree at `0`. -/
theorem not_isRootedInTree_bot_fin_three : ¬ (⊥ : Digraph (Fin 3)).IsRootedInTree 0 :=
  fun h ↦ not_isInTree_bot_of_nontrivial h.isInTree

/-- Adding the shortcut chord `2 → 0` to `(directedPath 3).reverse` (`2 → 1 → 0`) on `Fin 3`. -/
def chordPathFinThree : Digraph (Fin 3) :=
  (directedPath 3).reverse ⊔ ⟨fun u v ↦ u = 2 ∧ v = 0⟩

/-- Definitional unfolding of `Digraph.chordPathFinThree`. -/
lemma chordPathFinThree_def :
    chordPathFinThree = (directedPath 3).reverse ⊔ ⟨fun u v ↦ u = 2 ∧ v = 0⟩ := rfl

/-- Adjacency characterization for `Digraph.chordPathFinThree`. -/
@[simp, grind =] theorem chordPathFinThree_adj (u v : Fin 3) :
    chordPathFinThree.Adj u v ↔ v.val + 1 = u.val ∨ (u = 2 ∧ v = 0) := by
  simp [chordPathFinThree_def, directedPath_adj]

/-- `chordPathFinThree` is acyclic (so acyclicity plus a sink root does not imply `IsRootedInTree`).
-/
theorem isAcyclic_chordPathFinThree : chordPathFinThree.IsAcyclic := by
  have hdesc : ∀ {u v : Fin 3}, TransGen chordPathFinThree.Adj u v → v.val < u.val := by
    intro u v huv
    induction huv with
    | single hadj =>
      rw [chordPathFinThree_adj] at hadj
      rcases hadj with h | ⟨rfl, rfl⟩ <;> omega
    | @tail x y _ hxy ih =>
      rw [chordPathFinThree_adj] at hxy
      rcases hxy with h | ⟨rfl, rfl⟩ <;> omega
  exact fun v hv ↦ Nat.lt_irrefl _ (hdesc hv)

/-- Adding the chord `2 → 0` to `(directedPath 3).reverse` fails `IsRootedInTree 0`, as `2` has
two distinct directed trails `2 → 0` and `2 → 1 → 0` to `0`. -/
theorem not_isRootedInTree_chordPathFinThree : ¬ chordPathFinThree.IsRootedInTree 0 := by
  intro h
  have h20 : chordPathFinThree.Adj 2 0 := by simp
  have h21 : chordPathFinThree.Adj 2 1 := by simp
  have h10 : chordPathFinThree.Adj 1 0 := by simp
  let p₁ : TauCeti.ArrowWalk chordPathFinThree.AdjHom 2 0 :=
    (TauCeti.ArrowWalk.nil 2).cons ⟨h20⟩
  let p₂ : TauCeti.ArrowWalk chordPathFinThree.AdjHom 2 0 :=
    ((TauCeti.ArrowWalk.nil 2).cons ⟨h21⟩).cons ⟨h10⟩
  have hp₁ : p₁.arrows.Nodup := by simp [p₁]
  have hp₂ : p₂.arrows.Nodup := by
    have hmap : p₂.arrows.map (fun a : Σ x y, chordPathFinThree.AdjHom x y ↦ (a.1, a.2.1)) =
        [(2, 1), (1, 0)] := by simp [p₂]
    refine List.Nodup.of_map (fun a : Σ x y, chordPathFinThree.AdjHom x y ↦ (a.1, a.2.1)) ?_
    rw [hmap]
    decide
  obtain ⟨_, -, huniq⟩ := h.2 2 (by decide)
  have heq : p₁ = p₂ :=
    congrArg Subtype.val ((huniq ⟨p₁, hp₁⟩ trivial).trans (huniq ⟨p₂, hp₂⟩ trivial).symm)
  have hlen := congrArg TauCeti.ArrowWalk.length heq
  change 1 = 2 at hlen
  omega

/-- Adding the back-arc `1 → 2` to `(directedPath 3).reverse` (`2 → 1 → 0`) on `Fin 3`. -/
def backArcPathFinThree : Digraph (Fin 3) :=
  (directedPath 3).reverse ⊔ ⟨fun u v ↦ u = 1 ∧ v = 2⟩

/-- Definitional unfolding of `Digraph.backArcPathFinThree`. -/
lemma backArcPathFinThree_def :
    backArcPathFinThree = (directedPath 3).reverse ⊔ ⟨fun u v ↦ u = 1 ∧ v = 2⟩ := rfl

/-- Adjacency characterization for `Digraph.backArcPathFinThree`. -/
@[simp, grind =] theorem backArcPathFinThree_adj (u v : Fin 3) :
    backArcPathFinThree.Adj u v ↔ v.val + 1 = u.val ∨ (u = 1 ∧ v = 2) := by
  simp [backArcPathFinThree_def, directedPath_adj]

/-- Adding the back-arc `1 → 2` to `(directedPath 3).reverse` fails `IsRootedInTree 0`, as `1`
has two distinct directed trails `1 → 0` and `1 → 2 → 1 → 0` to `0`. -/
theorem not_isRootedInTree_backArcPathFinThree : ¬ backArcPathFinThree.IsRootedInTree 0 := by
  intro h
  have h10 : backArcPathFinThree.Adj 1 0 := by simp
  have h12 : backArcPathFinThree.Adj 1 2 := by simp
  have h21 : backArcPathFinThree.Adj 2 1 := by simp
  let p₁ : TauCeti.ArrowWalk backArcPathFinThree.AdjHom 1 0 :=
    (TauCeti.ArrowWalk.nil 1).cons ⟨h10⟩
  let p₂ : TauCeti.ArrowWalk backArcPathFinThree.AdjHom 1 0 :=
    (((TauCeti.ArrowWalk.nil 1).cons ⟨h12⟩).cons ⟨h21⟩).cons ⟨h10⟩
  have hp₁ : p₁.arrows.Nodup := by simp [p₁]
  have hp₂ : p₂.arrows.Nodup := by
    have hmap : p₂.arrows.map (fun a : Σ x y, backArcPathFinThree.AdjHom x y ↦ (a.1, a.2.1)) =
        [(1, 2), (2, 1), (1, 0)] := by simp [p₂]
    refine List.Nodup.of_map (fun a : Σ x y, backArcPathFinThree.AdjHom x y ↦ (a.1, a.2.1)) ?_
    rw [hmap]
    decide
  obtain ⟨_, -, huniq⟩ := h.2 1 (by decide)
  have heq : p₁ = p₂ :=
    congrArg Subtype.val ((huniq ⟨p₁, hp₁⟩ trivial).trans (huniq ⟨p₂, hp₂⟩ trivial).symm)
  have hlen := congrArg TauCeti.ArrowWalk.length heq
  change 1 = 3 at hlen
  omega

end Witnesses

end Digraph
