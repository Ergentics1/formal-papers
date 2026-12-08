module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Out-Branchings, Levels, Back Arcs, Elementary Swaps, and Final Out-Branchings

This module develops the theory of spanning out-branchings (rooted spanning arborescences),
shortest-path BFS construction, tree levels, ancestor uniqueness, back arcs, elementary arc swaps,
and final out-branchings in directed graphs (`Digraph V`, permitting self-loops unless excluded
explicitly), building on `PaperLib.Combinatorics.Digraph.{OutForest, RootedForest, Metric,
DirectedPathCycle}`:

1. **Out-branchings (`Digraph.IsOutBranching`, `Digraph.IsOutBranchingAt`)**:
   spanning rooted trees (`F ≤ D ∧ F.IsRootedTree`) and rooted out-branchings at a designated
   source `r`, equivalence `Digraph.isOutBranchingAt_iff_isAcyclic`, unique parent for `u ≠ r`,
   root reachability, in-degree characterizations, isomorphism invariance, and BFS shortest-path
   construction (`Digraph.exists_isOutBranchingAt_of_forall_reflTransGen`,
   `Digraph.IsQuasiStronglyConnected.exists_isOutBranching`,
   `Digraph.IsStronglyConnected.exists_isOutBranchingAt`,
   `Digraph.IsStronglyConnected.exists_isOutBranching`).
2. **Levels and ancestor uniqueness (`Digraph.outBranchingLevel`)**:
   vertex level `F.dist r v`, exact walk-length equality on out-forests, zero/arc/reachability
   laws, finite upper bound `< Fintype.card V`, ancestor uniqueness at equal levels
   (`Digraph.IsOutBranchingAt.eq_of_reflTransGen_and_outBranchingLevel_eq`), and exact
   directed-path extraction between ancestors and descendants.
3. **Back arcs (`Digraph.IsBackArc`)**:
   proper ancestor arcs (`Relation.TransGen F.Adj v u`), acyclicity irreflexivity, level
   characterization `Digraph.IsOutBranchingAt.isBackArc_iff_reflTransGen_and_level_lt`, root
   back-arc property, and directed cycle extraction
   `Digraph.IsOutBranchingAt.isDirectedCycle_of_isBackArc`.
4. **Elementary swaps and final out-branchings (`Digraph.CanElementarySwap`,
   `Digraph.elementarySwap`, `Digraph.IsFinalOutBranchingAt`, `Digraph.IsFinalOutBranching`)**:
   reattaching non-back arcs `(u, v)` with `level(v) ≤ level(u)` to strictly increase the sum
   of vertex levels while preserving `IsOutBranchingAt`, finite termination to a final
   out-branching (`Digraph.exists_isFinalOutBranchingAt_of_isOutBranchingAt`,
   `Digraph.IsStronglyConnected.exists_isFinalOutBranchingAt`,
   `Digraph.IsStronglyConnected.exists_isFinalOutBranching`), and the dichotomy that every arc in
   a final out-branching either strictly increases level or is a back arc (and never joins two
   vertices of equal level).
5. **Nontrivial witnesses on `Fin 3`**:
   `directedPath 3` as a final out-branching at `0` of `cycleFinThree`, and `outStar 2` as a
   non-final out-branching at `0` of `cycleFinThree ⊔ ⟨fun u v ↦ u = 0 ∧ v = 2⟩` whose elementary
   swap at `(1, 2)` yields `directedPath 3`.

### Boundary regimes (`\label{rem:digraph_out_branching_boundary}`)
Because `IsRootedTree` implies connectivity and hence `Nonempty V`, no out-branching exists on an
empty vertex type. On arbitrary (possibly infinite) vertex types, `IsOutBranchingAt` still
guarantees unique reachability from `r`, `isOutBranchingAt_iff_isAcyclic`, level monotonicity, and
BFS existence from any globally reaching root `r`, whereas converting `IsOutBranching` into
`IsOutBranchingAt` requires `[Finite V]` (an infinite directed line is a rooted tree without a
source). Finally, `D.IsLoopless` is necessary for elementary swaps and final out-branchings: any
self-loop `(r, r)` triggers `CanElementarySwap` at `(r, r)` and prevents finality.

## Main declarations

- `Digraph.IsOutBranching`, `Digraph.IsOutBranchingAt`, `Digraph.isOutBranchingAt_iff_isAcyclic`,
  `Digraph.isOutBranching_iff_exists_isOutBranchingAt`,
  `Digraph.exists_isOutBranchingAt_of_forall_reflTransGen`,
  `Digraph.IsQuasiStronglyConnected.exists_isOutBranching`,
  `Digraph.IsStronglyConnected.exists_isOutBranchingAt`,
  `Digraph.IsStronglyConnected.exists_isOutBranching`
- `Digraph.outBranchingLevel`, `Digraph.IsOutBranchingAt.outBranchingLevel_eq_zero_iff`,
  `Digraph.IsOutBranchingAt.outBranchingLevel_of_adj`,
  `Digraph.IsOutBranchingAt.outBranchingLevel_le_of_reflTransGen`,
  `Digraph.IsOutBranchingAt.outBranchingLevel_lt_of_transGen`,
  `Digraph.IsOutBranchingAt.outBranchingLevel_lt_card`,
  `Digraph.IsOutBranchingAt.eq_of_reflTransGen_and_outBranchingLevel_eq`,
  `Digraph.IsOutBranchingAt.exists_isDirectedPathFromTo_length_eq_sub`
- `Digraph.IsBackArc`, `Digraph.IsBackArc.ne`, `Digraph.not_isBackArc_self`,
  `Digraph.IsOutBranchingAt.isBackArc_iff_reflTransGen_and_level_lt`,
  `Digraph.IsOutBranchingAt.isBackArc_root_of_ne`,
  `Digraph.IsOutBranchingAt.isDirectedCycle_of_isBackArc`
- `Digraph.CanElementarySwap`, `Digraph.elementarySwap`,
  `Digraph.IsOutBranchingAt.isOutBranchingAt_elementarySwap`,
  `Digraph.IsOutBranchingAt.outBranchingLevel_le_elementarySwap`,
  `Digraph.IsOutBranchingAt.outBranchingLevel_elementarySwap_self_eq`,
  `Digraph.IsOutBranchingAt.sum_outBranchingLevel_lt_elementarySwap`
- `Digraph.IsFinalOutBranchingAt`, `Digraph.IsFinalOutBranching`,
  `Digraph.exists_isFinalOutBranchingAt_of_isOutBranchingAt`,
  `Digraph.IsStronglyConnected.exists_isFinalOutBranchingAt`,
  `Digraph.IsStronglyConnected.exists_isFinalOutBranching`,
  `Digraph.IsFinalOutBranchingAt.isBackArc_of_adj_of_level_le`,
  `Digraph.IsFinalOutBranchingAt.level_lt_of_adj_of_level_le`,
  `Digraph.IsFinalOutBranchingAt.not_adj_of_level_eq`,
  `Digraph.IsFinalOutBranchingAt.isBackArc_or_level_lt`
- `Digraph.isFinalOutBranchingAt_cycleFinThree_orientedPath`,
  `Digraph.isOutBranchingAt_cycleFinThree_sup_outStar`,
  `Digraph.not_isFinalOutBranching_cycleFinThree_sup_outStar`,
  `Digraph.elementarySwap_outStar_two_eq_orientedPath`
-/

@[expose] public section

open Function Relation

namespace Digraph

section OutBranchingDefs
variable {V W : Type*}

/-- Every rooted tree is an out-forest. -/
theorem IsRootedTree.isOutForest {F : Digraph V} (h : F.IsRootedTree) : F.IsOutForest :=
  ⟨h.isAcyclic, fun _ _ _ h₁ h₂ ↦ h.isRootedForest.eq_of_adj_right h₁ h₂⟩

/-- A digraph `F` is a rooted tree if and only if it is an out-forest whose inclusive underlying
simple graph is connected. -/
theorem isRootedTree_iff_isOutForest_and_connected {F : Digraph V} :
    F.IsRootedTree ↔ F.IsOutForest ∧ F.toSimpleGraphInclusive.Connected := by
  refine ⟨fun h ↦ ⟨h.isOutForest, h.isOrientedTree.connected_toSimpleGraphInclusive⟩,
    fun ⟨hF, hconn⟩ ↦ ⟨⟨hF.isOriented, ⟨hconn, hF.isAcyclic_toSimpleGraphInclusive⟩⟩,
      hF.inNeighborSet_subsingleton⟩⟩

/-- Transporting a digraph along an isomorphism `φ : D.Iso E` via `D.mapEquiv φ.toEquiv` recovers
`E`. -/
theorem Iso.mapEquiv_eq {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.mapEquiv φ.toEquiv = E := by
  ext x y
  change D.Adj (φ.symm x) (φ.symm y) ↔ E.Adj x y
  exact φ.symm.map_rel_iff

/-- Vertex bijections preserve and reflect `IsRootedTree`. -/
@[simp] theorem isRootedTree_mapEquiv_iff (F : Digraph V) (e : V ≃ W) :
    (F.mapEquiv e).IsRootedTree ↔ F.IsRootedTree := by
  rw [isRootedTree_iff_isOutForest_and_connected, isRootedTree_iff_isOutForest_and_connected,
    ← (F.isoMapEquiv e).isOutForest_iff, SimpleGraph.connected_iff, SimpleGraph.connected_iff,
    preconnected_mapEquiv_iff, e.nonempty_congr]

/-- A spanning subdigraph `F ≤ D` is an out-branching of `D` if `F` is a rooted tree
(arborescence). -/
def IsOutBranching (D F : Digraph V) : Prop := F ≤ D ∧ F.IsRootedTree

/-- Definitional unfolding of `Digraph.IsOutBranching`. -/
lemma isOutBranching_def (D F : Digraph V) :
    D.IsOutBranching F = (F ≤ D ∧ F.IsRootedTree) := rfl

/-- Characterization of `Digraph.IsOutBranching`. -/
@[grind =] theorem isOutBranching_iff {D F : Digraph V} :
    D.IsOutBranching F ↔ F ≤ D ∧ F.IsRootedTree := .rfl

/-- Extract the spanning subdigraph relation `F ≤ D` from `D.IsOutBranching F`. -/
theorem IsOutBranching.le {D F : Digraph V} (h : D.IsOutBranching F) : F ≤ D := h.1

/-- Extract `F.IsRootedTree` from `D.IsOutBranching F`. -/
theorem IsOutBranching.isRootedTree {D F : Digraph V} (h : D.IsOutBranching F) :
    F.IsRootedTree := h.2

/-- Every out-branching is a rooted forest. -/
theorem IsOutBranching.isRootedForest {D F : Digraph V} (h : D.IsOutBranching F) :
    F.IsRootedForest := h.isRootedTree.isRootedForest

/-- Every out-branching is an oriented tree. -/
theorem IsOutBranching.isOrientedTree {D F : Digraph V} (h : D.IsOutBranching F) :
    F.IsOrientedTree := h.isRootedTree.isOrientedTree

/-- Every out-branching is oriented (asymmetric). -/
theorem IsOutBranching.isOriented {D F : Digraph V} (h : D.IsOutBranching F) : F.IsOriented :=
  h.isRootedForest.isOriented

/-- Every out-branching is loopless. -/
theorem IsOutBranching.isLoopless {D F : Digraph V} (h : D.IsOutBranching F) : F.IsLoopless :=
  h.isOriented.isLoopless

/-- Every out-branching is directed-acyclic. -/
theorem IsOutBranching.isAcyclic {D F : Digraph V} (h : D.IsOutBranching F) : F.IsAcyclic :=
  h.isRootedTree.isAcyclic

/-- Every out-branching is an out-forest. -/
theorem IsOutBranching.isOutForest {D F : Digraph V} (h : D.IsOutBranching F) : F.IsOutForest :=
  h.isRootedTree.isOutForest

/-- Any digraph admitting an out-branching has a nonempty vertex type. -/
theorem IsOutBranching.nonempty {D F : Digraph V} (h : D.IsOutBranching F) : Nonempty V :=
  h.isOrientedTree.connected_toSimpleGraphInclusive.nonempty

/-- No digraph on an empty vertex type admits an out-branching. -/
theorem not_isOutBranching_of_isEmpty [IsEmpty V] (D F : Digraph V) : ¬ D.IsOutBranching F :=
  fun h ↦ not_isEmpty_iff.mpr h.nonempty ‹IsEmpty V›

/-- Being an out-branching is upward monotone in the ambient digraph `D`. -/
theorem IsOutBranching.mono {D₁ D₂ F : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsOutBranching F) :
    D₂.IsOutBranching F := ⟨h.le.trans hle, h.isRootedTree⟩

/-- A finite out-branching on `V` has `F.arcCount + 1 = Fintype.card V`. -/
theorem IsOutBranching.arcCount_add_one_eq_card [Fintype V] {D F : Digraph V}
    (h : D.IsOutBranching F) : F.arcCount + 1 = Fintype.card V :=
  h.isRootedTree.arcCount_add_one_eq_card

/-- Vertex bijections preserve and reflect `Digraph.IsOutBranching`. -/
@[simp] theorem isOutBranching_mapEquiv_iff (D F : Digraph V) (e : V ≃ W) :
    (D.mapEquiv e).IsOutBranching (F.mapEquiv e) ↔ D.IsOutBranching F := by
  simp only [isOutBranching_iff, isRootedTree_mapEquiv_iff]
  refine and_congr_left fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ h hxy⟩
  have h' := @h (e x) (e y)
  simp only [mapEquiv_adj, Equiv.symm_apply_apply] at h'
  exact h' hxy

/-- Digraph isomorphisms preserve and reflect `Digraph.IsOutBranching`. -/
theorem Iso.isOutBranching_mapEquiv_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Digraph V) : E.IsOutBranching (F.mapEquiv φ.toEquiv) ↔ D.IsOutBranching F :=
  (congrArg (fun G : Digraph W ↦ G.IsOutBranching (F.mapEquiv φ.toEquiv))
    φ.mapEquiv_eq.symm).to_iff.trans (Digraph.isOutBranching_mapEquiv_iff D F φ.toEquiv)

/-- A digraph `F` is an out-branching of `D` rooted at `r` if `F` is an out-branching of `D` and
`r` is a source of `F`. -/
def IsOutBranchingAt (D F : Digraph V) (r : V) : Prop := D.IsOutBranching F ∧ F.IsSource r

/-- Definitional unfolding of `Digraph.IsOutBranchingAt`. -/
lemma isOutBranchingAt_def (D F : Digraph V) (r : V) :
    D.IsOutBranchingAt F r = (D.IsOutBranching F ∧ F.IsSource r) := rfl

/-- Characterization of `Digraph.IsOutBranchingAt`. -/
@[grind =] theorem isOutBranchingAt_iff {D F : Digraph V} {r : V} :
    D.IsOutBranchingAt F r ↔ D.IsOutBranching F ∧ F.IsSource r := .rfl

/-- Extract `D.IsOutBranching F` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isOutBranching {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    D.IsOutBranching F := h.1

/-- Extract `F ≤ D` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.le {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) : F ≤ D :=
  h.isOutBranching.le

/-- Extract `F.IsRootedTree` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isRootedTree {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsRootedTree := h.isOutBranching.isRootedTree

/-- Extract `F.IsRootedForest` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isRootedForest {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsRootedForest := h.isOutBranching.isRootedForest

/-- Extract `F.IsOutForest` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isOutForest {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsOutForest := h.isOutBranching.isOutForest

/-- Extract `F.IsAcyclic` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isAcyclic {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsAcyclic := h.isOutBranching.isAcyclic

/-- Extract `F.IsOriented` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isOriented {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsOriented := h.isOutBranching.isOriented

/-- Extract `F.IsLoopless` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isLoopless {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsLoopless := h.isOutBranching.isLoopless

/-- Extract `F.IsSource r` from `D.IsOutBranchingAt F r`. -/
theorem IsOutBranchingAt.isSource {D F : Digraph V} {r : V} (h : D.IsOutBranchingAt F r) :
    F.IsSource r := h.2

/-- Upward monotonicity of `IsOutBranchingAt` in the ambient digraph `D`. -/
theorem IsOutBranchingAt.mono {D₁ D₂ F : Digraph V} {r : V} (hle : D₁ ≤ D₂)
    (h : D₁.IsOutBranchingAt F r) : D₂.IsOutBranchingAt F r :=
  ⟨h.isOutBranching.mono hle, h.isSource⟩

/-- Vertex bijections preserve and reflect `Digraph.IsOutBranchingAt`. -/
@[simp] theorem isOutBranchingAt_mapEquiv_iff (D F : Digraph V) (e : V ≃ W) (r : V) :
    (D.mapEquiv e).IsOutBranchingAt (F.mapEquiv e) (e r) ↔ D.IsOutBranchingAt F r := by
  simp only [isOutBranchingAt_iff, isOutBranching_mapEquiv_iff]
  exact and_congr_right fun _ ↦ (F.isoMapEquiv e).isSource_iff

/-- Digraph isomorphisms preserve and reflect `Digraph.IsOutBranchingAt`. -/
theorem Iso.isOutBranchingAt_mapEquiv_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Digraph V) (r : V) :
    E.IsOutBranchingAt (F.mapEquiv φ.toEquiv) (φ r) ↔ D.IsOutBranchingAt F r :=
  (congrArg (fun G : Digraph W ↦ G.IsOutBranchingAt (F.mapEquiv φ.toEquiv) (φ r))
    φ.mapEquiv_eq.symm).to_iff.trans (Digraph.isOutBranchingAt_mapEquiv_iff D F φ.toEquiv r)

/-- In an out-branching `F` rooted at `r`, every vertex `v` is reachable from `r` along
`Relation.ReflTransGen F.Adj`. -/
theorem IsOutBranchingAt.reflTransGen_root {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) (v : V) : ReflTransGen F.Adj r v :=
  h.isOutForest.reflTransGen_of_isSource_of_toWCC_eq h.isSource .refl
    (toWCC_eq_iff_reachable.mpr
      (h.isRootedTree.isOrientedTree.connected_toSimpleGraphInclusive r v))

/-- An out-branching rooted at `r` makes `F` quasi-strongly connected. -/
theorem IsOutBranchingAt.isQuasiStronglyConnected {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) : F.IsQuasiStronglyConnected :=
  ⟨r, h.reflTransGen_root⟩

/-- In an out-branching `F` rooted at `r`, `r` is the unique source of `F`. -/
theorem IsOutBranchingAt.isSource_iff {D F : Digraph V} {r v : V}
    (h : D.IsOutBranchingAt F r) : F.IsSource v ↔ v = r :=
  ⟨fun hv ↦ (hv.eq_of_reflTransGen (h.reflTransGen_root v)).symm, fun hv ↦ hv ▸ h.isSource⟩

/-- In an out-branching `F` rooted at `r`, every vertex `u ≠ r` has a unique parent in `F`. -/
theorem IsOutBranchingAt.existsUnique_parent_of_ne {D F : Digraph V} {r u : V}
    (h : D.IsOutBranchingAt F r) (hne : u ≠ r) : ∃! p : V, F.Adj p u := by
  cases h.reflTransGen_root u with
  | refl => exact (hne rfl).elim
  | @tail p _ _ hpu => exact ⟨p, hpu, fun p' hp' ↦ h.isOutForest.eq_of_adj_right hp' hpu⟩

/-- In a finite out-branching rooted at `r`, the root `r` has in-degree `0`. -/
theorem IsOutBranchingAt.inDegree_root [Fintype V] {D F : Digraph V} {r : V}
    (h : D.IsOutBranchingAt F r) : F.inDegree r = 0 :=
  isSource_iff_inDegree_eq_zero.mp h.isSource

/-- In a finite out-branching rooted at `r`, every vertex `v ≠ r` has in-degree `1`. -/
theorem IsOutBranchingAt.inDegree_eq_one_of_ne [Fintype V] {D F : Digraph V} {r v : V}
    (h : D.IsOutBranchingAt F r) (hne : v ≠ r) : F.inDegree v = 1 :=
  h.isRootedForest.inDegree_eq_one_of_not_isSource (h.isSource_iff.not.mpr hne)

/-- **Acyclic characterization of out-branchings**: `D.IsOutBranchingAt F r` holds if and only if
`F ≤ D`, `F` is acyclic, `r` is a source of `F`, every vertex has at most one in-neighbor in `F`,
and every vertex is reachable from `r` in `F`. -/
theorem isOutBranchingAt_iff_isAcyclic {D F : Digraph V} {r : V} :
    D.IsOutBranchingAt F r ↔
      F ≤ D ∧ F.IsAcyclic ∧ F.IsSource r ∧ (∀ v, (F.inNeighborSet v).Subsingleton) ∧
        ∀ v, ReflTransGen F.Adj r v := by
  refine ⟨fun h ↦ ⟨h.le, h.isAcyclic, h.isSource, h.isRootedTree.2, h.reflTransGen_root⟩,
    fun ⟨hle, hacyc, hsrc, hsub, hreach⟩ ↦ ?_⟩
  have hof : F.IsOutForest := ⟨hacyc, fun _ _ v h₁ h₂ ↦ hsub v h₁ h₂⟩
  have hconn : F.toSimpleGraphInclusive.Connected := by
    have : Nonempty V := ⟨r⟩
    exact ⟨IsQuasiStronglyConnected.preconnected ⟨r, hreach⟩⟩
  exact ⟨⟨hle, isRootedTree_iff_isOutForest_and_connected.mpr ⟨hof, hconn⟩⟩, hsrc⟩

/-- On a finite vertex type, a subdigraph `F` is an out-branching of `D` if and only if it is an
out-branching rooted at some vertex `r`. -/
theorem isOutBranching_iff_exists_isOutBranchingAt [Finite V] {D F : Digraph V} :
    D.IsOutBranching F ↔ ∃ r : V, D.IsOutBranchingAt F r := by
  refine ⟨fun h ↦ ?_, fun ⟨_, h⟩ ↦ h.isOutBranching⟩
  have : Nonempty V := h.nonempty
  obtain ⟨r, ⟨hr, _⟩, -⟩ := h.isRootedTree.existsUnique_root
  exact ⟨r, h, hr⟩

/-- Every finite out-branching is quasi-strongly connected. -/
theorem IsOutBranching.isQuasiStronglyConnected [Finite V] {D F : Digraph V}
    (h : D.IsOutBranching F) : F.IsQuasiStronglyConnected := by
  obtain ⟨r, hr⟩ := isOutBranching_iff_exists_isOutBranchingAt.mp h
  exact hr.isQuasiStronglyConnected

/-- **Shortest-path (BFS) out-branching construction**: if every vertex of `D` is reachable from `r`
along `Relation.ReflTransGen D.Adj`, then `D` admits a spanning out-branching rooted at `r`. -/
theorem exists_isOutBranchingAt_of_forall_reflTransGen {D : Digraph V} (r : V)
    (hreach : ∀ v : V, ReflTransGen D.Adj r v) : ∃ F : Digraph V, D.IsOutBranchingAt F r := by
  classical
  have hed_ne_top : ∀ v : V, D.edist r v ≠ ⊤ :=
    fun v ↦ edist_ne_top_iff_reflTransGen.mpr (hreach v)
  have hcast : ∀ v : V, (D.dist r v : ℕ∞) = D.edist r v :=
    fun v ↦ ENat.natCast_toNat (hed_ne_top v)
  have hpred : ∀ {v : V}, v ≠ r → ∃ u : V, D.Adj u v ∧ D.dist r u + 1 = D.dist r v := by
    intro v hv
    have hed_ne0 : D.edist r v ≠ 0 := edist_eq_zero_iff.not.mpr hv.symm
    have hpos : 0 < D.dist r v := Nat.pos_of_ne_zero fun h0 ↦
      hed_ne0 (by rw [← hcast v, h0, Nat.cast_zero])
    obtain ⟨p, -, hplen⟩ := exists_isPath_length_eq_of_edist_eq_coe (hcast v).symm
    cases p with
    | nil =>
      rw [dist_self] at hpos
      exact (Nat.lt_irrefl 0 hpos).elim
    | @cons u _ q e =>
      have hq_len : TauCeti.ArrowWalk.length q + 1 = D.dist r v := hplen
      have hdu_le : D.dist r u ≤ TauCeti.ArrowWalk.length q := by
        rw [← Nat.cast_le (α := ℕ∞), hcast u]
        exact edist_le_length q
      have hdv_le : D.dist r v ≤ D.dist r u + 1 := by
        rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, Nat.cast_one, hcast v, hcast u]
        exact (D.edist_triangle r u v).trans (add_le_add_right (edist_le_of_adj e.down) _)
      exact ⟨u, e.down, by omega⟩
  let parent : V → V := fun v ↦ if hv : v = r then r else Classical.choose (hpred hv)
  have hparent_adj : ∀ {v : V}, v ≠ r → D.Adj (parent v) v := fun {v} hv ↦ by
    simp only [parent, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hpred hv)).1
  have hparent_dist : ∀ {v : V}, v ≠ r → D.dist r (parent v) + 1 = D.dist r v := fun {v} hv ↦ by
    simp only [parent, hv, ↓reduceDIte]
    exact (Classical.choose_spec (hpred hv)).2
  let F : Digraph V := ⟨fun x y ↦ y ≠ r ∧ x = parent y⟩
  have hle : F ≤ D := fun x y ⟨hy, hx⟩ ↦ hx ▸ hparent_adj hy
  have hdist_lt : ∀ {x y : V}, TransGen F.Adj x y → D.dist r x < D.dist r y := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      have hstep := hparent_dist hadj.1
      rw [← hadj.2] at hstep
      omega
    | tail _ hadj _ =>
      have hstep := hparent_dist hadj.1
      rw [← hadj.2] at hstep
      omega
  have hacyc : F.IsAcyclic := fun v hv ↦ Nat.lt_irrefl (D.dist r v) (hdist_lt hv)
  have hsrc : F.IsSource r := fun _ hx ↦ hx.1 rfl
  have hsub : ∀ v : V, (F.inNeighborSet v).Subsingleton :=
    fun _ _ h₁ _ h₂ ↦ h₁.2.trans h₂.2.symm
  have hreach_F : ∀ v : V, ReflTransGen F.Adj r v := by
    suffices h : ∀ n : ℕ, ∀ v : V, D.dist r v = n → ReflTransGen F.Adj r v from
      fun v ↦ h (D.dist r v) v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro v hn
      rcases eq_or_ne v r with rfl | hvr
      · exact .refl
      · have hpd := hparent_dist hvr
        have hlt : D.dist r (parent v) < n := by omega
        exact (ih (D.dist r (parent v)) hlt (parent v) rfl).tail ⟨hvr, rfl⟩
  exact ⟨F, isOutBranchingAt_iff_isAcyclic.mpr ⟨hle, hacyc, hsrc, hsub, hreach_F⟩⟩

/-- Every quasi-strongly connected digraph admits a spanning out-branching. -/
theorem IsQuasiStronglyConnected.exists_isOutBranching {D : Digraph V}
    (h : D.IsQuasiStronglyConnected) : ∃ F : Digraph V, D.IsOutBranching F := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨F, hF⟩ := exists_isOutBranchingAt_of_forall_reflTransGen r hr
  exact ⟨F, hF.isOutBranching⟩

/-- Every strongly connected digraph admits a spanning out-branching rooted at any chosen vertex
`r : V`. -/
theorem IsStronglyConnected.exists_isOutBranchingAt {D : Digraph V}
    (h : D.IsStronglyConnected) (r : V) : ∃ F : Digraph V, D.IsOutBranchingAt F r :=
  exists_isOutBranchingAt_of_forall_reflTransGen r (h r)

/-- Every nonempty strongly connected digraph admits a spanning out-branching. -/
theorem IsStronglyConnected.exists_isOutBranching [Nonempty V] {D : Digraph V}
    (h : D.IsStronglyConnected) : ∃ F : Digraph V, D.IsOutBranching F :=
  h.isQuasiStronglyConnected.exists_isOutBranching

end OutBranchingDefs

section Levels
variable {V W : Type*}

/-- The level (depth) of vertex `v` from root `r` in a digraph `F`, defined as `F.dist r v`. -/
noncomputable def outBranchingLevel (F : Digraph V) (r v : V) : ℕ := F.dist r v

/-- Definitional unfolding of `Digraph.outBranchingLevel`. -/
lemma outBranchingLevel_def (F : Digraph V) (r v : V) :
    F.outBranchingLevel r v = F.dist r v := rfl

/-- The root vertex `r` has level `0`. -/
@[simp] theorem outBranchingLevel_self (F : Digraph V) (r : V) :
    F.outBranchingLevel r r = 0 := F.dist_self r

/-- Digraph isomorphisms preserve `Digraph.outBranchingLevel`. -/
theorem Iso.outBranchingLevel_eq {F : Digraph V} {E : Digraph W} (φ : F.Iso E) (r v : V) :
    E.outBranchingLevel (φ r) (φ v) = F.outBranchingLevel r v :=
  φ.dist_eq r v

/-- Vertex bijections preserve `Digraph.outBranchingLevel`. -/
@[simp] theorem outBranchingLevel_mapEquiv (F : Digraph V) (e : V ≃ W) (r v : V) :
    (F.mapEquiv e).outBranchingLevel (e r) (e v) = F.outBranchingLevel r v :=
  (F.isoMapEquiv e).outBranchingLevel_eq r v

/-- In an out-forest `F`, the level `F.outBranchingLevel r v` equals the length of any directed
walk from `r` to `v`. -/
theorem IsOutForest.outBranchingLevel_eq_length {F : Digraph V} (h : F.IsOutForest) {r v : V}
    (p : TauCeti.ArrowWalk F.AdjHom r v) : F.outBranchingLevel r v = p.length := by
  have hed : F.edist r v = (p.length : ℕ∞) := by
    refine le_antisymm (edist_le_length p) ?_
    rw [edist_def]
    exact le_iInf fun q ↦ by rw [h.eq_of_arrowWalk q p]
  rw [outBranchingLevel_def, dist_def, hed, ENat.toNat_natCast]

/-- In an out-forest `F`, if `v` is reachable from `r`, then `F.outBranchingLevel r v = 0` if and
only if `v = r`. -/
theorem IsOutForest.outBranchingLevel_eq_zero_iff {F : Digraph V} (h : F.IsOutForest) {r v : V}
    (hrv : ReflTransGen F.Adj r v) : F.outBranchingLevel r v = 0 ↔ v = r := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrv
  rw [h.outBranchingLevel_eq_length p]
  refine ⟨fun h0 ↦ (@Quiver.Path.eq_of_length_zero V ⟨F.AdjHom⟩ r v p h0).symm, ?_⟩
  rintro rfl
  exact isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp h.isAcyclic _ p

/-- In an out-forest `F`, any arc `F.Adj u v` from a vertex `u` reachable from `r` increases the
level by exactly `1`. -/
theorem IsOutForest.outBranchingLevel_of_adj {F : Digraph V} (h : F.IsOutForest) {r u v : V}
    (hru : ReflTransGen F.Adj r u) (huv : F.Adj u v) :
    F.outBranchingLevel r v = F.outBranchingLevel r u + 1 := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hru
  rw [h.outBranchingLevel_eq_length p, h.outBranchingLevel_eq_length (p.cons ⟨huv⟩)]
  rfl

/-- In an out-forest `F`, levels are additive along any directed walk starting from a vertex
reachable from `r`. -/
theorem IsOutForest.outBranchingLevel_add_length {F : Digraph V} (h : F.IsOutForest) {r u v : V}
    (hru : ReflTransGen F.Adj r u) (p : TauCeti.ArrowWalk F.AdjHom u v) :
    F.outBranchingLevel r v = F.outBranchingLevel r u + p.length := by
  obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hru
  rw [h.outBranchingLevel_eq_length q, h.outBranchingLevel_eq_length (q.comp p)]
  exact @Quiver.Path.length_comp V ⟨F.AdjHom⟩ r u q v p

/-- In an out-forest `F`, directed reachability from a vertex reachable from `r` does not decrease
the level. -/
theorem IsOutForest.outBranchingLevel_le_of_reflTransGen {F : Digraph V} (h : F.IsOutForest)
    {r u v : V} (hru : ReflTransGen F.Adj r u) (huv : ReflTransGen F.Adj u v) :
    F.outBranchingLevel r u ≤ F.outBranchingLevel r v := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr huv
  rw [h.outBranchingLevel_add_length hru p]
  exact Nat.le_add_right _ _

/-- In an out-forest `F`, positive-length directed reachability from a vertex reachable from `r`
strictly increases the level. -/
theorem IsOutForest.outBranchingLevel_lt_of_transGen {F : Digraph V} (h : F.IsOutForest)
    {r u v : V} (hru : ReflTransGen F.Adj r u) (huv : TransGen F.Adj u v) :
    F.outBranchingLevel r u < F.outBranchingLevel r v := by
  obtain ⟨w, huw, hwv⟩ := TransGen.head'_iff.mp huv
  have h1 := h.outBranchingLevel_of_adj hru huw
  have h2 := h.outBranchingLevel_le_of_reflTransGen (hru.tail huw) hwv
  omega

/-- In a finite out-forest `F`, every vertex reachable from `r` has level strictly less than
`Fintype.card V`. -/
theorem IsOutForest.outBranchingLevel_lt_card [Fintype V] {F : Digraph V} (h : F.IsOutForest)
    {r v : V} (hrv : ReflTransGen F.Adj r v) : F.outBranchingLevel r v < Fintype.card V := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hrv
  have hnd : p.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p).mp (h.isAcyclic.isPath_arrowWalk p)
  have hle : p.vertices.length ≤ Fintype.card V := hnd.length_le_card
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨F.AdjHom⟩ r v p
  rw [h.outBranchingLevel_eq_length p]
  omega

/-- **Ancestor uniqueness at equal levels** (out-forest form): if `v₁` and `v₂` are both
reachable from `r`, both reach a common vertex `u`, and lie at the same level from `r`, then
`v₁ = v₂`. -/
theorem IsOutForest.eq_of_reflTransGen_and_outBranchingLevel_eq {F : Digraph V}
    (h : F.IsOutForest) {r v₁ v₂ u : V} (hr₁ : ReflTransGen F.Adj r v₁)
    (hr₂ : ReflTransGen F.Adj r v₂) (h₁ : ReflTransGen F.Adj v₁ u) (h₂ : ReflTransGen F.Adj v₂ u)
    (hlvl : F.outBranchingLevel r v₁ = F.outBranchingLevel r v₂) : v₁ = v₂ := by
  rcases h.comparable_of_reflTransGen_right h₁ h₂ with h12 | h21
  · rcases reflTransGen_iff_eq_or_transGen.mp h12 with rfl | ht
    · rfl
    · exact absurd hlvl (h.outBranchingLevel_lt_of_transGen hr₁ ht).ne
  · rcases reflTransGen_iff_eq_or_transGen.mp h21 with rfl | ht
    · rfl
    · exact absurd hlvl.symm (h.outBranchingLevel_lt_of_transGen hr₂ ht).ne

/-- In an out-forest `F`, any ancestor `v` of `u` reachable from `r` is joined to `u` by a simple
directed path of length `F.outBranchingLevel r u - F.outBranchingLevel r v + 1`. -/
theorem IsOutForest.exists_isDirectedPathFromTo_length_eq_sub {F : Digraph V} (h : F.IsOutForest)
    {r v u : V} (hrv : ReflTransGen F.Adj r v) (hvu : ReflTransGen F.Adj v u) :
    ∃ P : List V, F.IsDirectedPathFromTo P v u ∧
      P.length = F.outBranchingLevel r u - F.outBranchingLevel r v + 1 := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  have hnd : p.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p).mp (h.isAcyclic.isPath_arrowWalk p)
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨F.AdjHom⟩ v u p
  have hhead : p.vertices.head? = some v := @Quiver.Path.vertices_head? V ⟨F.AdjHom⟩ v u p
  have hlast : p.vertices.getLast? = some u := p.vertices_getLast?
  have hlen : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨F.AdjHom⟩ v u p
  have hadd := h.outBranchingLevel_add_length hrv p
  refine ⟨p.vertices, ⟨⟨hne, hnd, isChain_vertices p⟩, hhead, hlast⟩, ?_⟩
  omega

/-- In an out-branching rooted at `r`, `F.outBranchingLevel r v` equals the length of any
directed walk from `r` to `v`. -/
theorem IsOutBranchingAt.outBranchingLevel_eq_length {D F : Digraph V} {r v : V}
    (h : D.IsOutBranchingAt F r) (p : TauCeti.ArrowWalk F.AdjHom r v) :
    F.outBranchingLevel r v = p.length :=
  h.isOutForest.outBranchingLevel_eq_length p

/-- In an out-branching rooted at `r`, a vertex has level `0` if and only if it is `r`. -/
theorem IsOutBranchingAt.outBranchingLevel_eq_zero_iff {D F : Digraph V} {r v : V}
    (h : D.IsOutBranchingAt F r) : F.outBranchingLevel r v = 0 ↔ v = r :=
  h.isOutForest.outBranchingLevel_eq_zero_iff (h.reflTransGen_root v)

/-- In an out-branching rooted at `r`, every arc `F.Adj u v` satisfies
`F.outBranchingLevel r v = F.outBranchingLevel r u + 1`. -/
theorem IsOutBranchingAt.outBranchingLevel_of_adj {D F : Digraph V} {r u v : V}
    (h : D.IsOutBranchingAt F r) (huv : F.Adj u v) :
    F.outBranchingLevel r v = F.outBranchingLevel r u + 1 :=
  h.isOutForest.outBranchingLevel_of_adj (h.reflTransGen_root u) huv

/-- In an out-branching rooted at `r`, directed reachability in `F` is monotone with respect to
`outBranchingLevel`. -/
theorem IsOutBranchingAt.outBranchingLevel_le_of_reflTransGen {D F : Digraph V} {r u v : V}
    (h : D.IsOutBranchingAt F r) (huv : ReflTransGen F.Adj u v) :
    F.outBranchingLevel r u ≤ F.outBranchingLevel r v :=
  h.isOutForest.outBranchingLevel_le_of_reflTransGen (h.reflTransGen_root u) huv

/-- In an out-branching rooted at `r`, positive-length directed reachability in `F` strictly
increases `outBranchingLevel`. -/
theorem IsOutBranchingAt.outBranchingLevel_lt_of_transGen {D F : Digraph V} {r u v : V}
    (h : D.IsOutBranchingAt F r) (huv : TransGen F.Adj u v) :
    F.outBranchingLevel r u < F.outBranchingLevel r v :=
  h.isOutForest.outBranchingLevel_lt_of_transGen (h.reflTransGen_root u) huv

/-- In a finite out-branching rooted at `r`, every vertex has level strictly less than
`Fintype.card V`. -/
theorem IsOutBranchingAt.outBranchingLevel_lt_card [Fintype V] {D F : Digraph V} {r v : V}
    (h : D.IsOutBranchingAt F r) : F.outBranchingLevel r v < Fintype.card V :=
  h.isOutForest.outBranchingLevel_lt_card (h.reflTransGen_root v)

/-- **Ancestor uniqueness at equal levels**: in an out-branching rooted at `r`, any two ancestors
`v₁, v₂` of a common vertex `u` at the same level must be equal. -/
theorem IsOutBranchingAt.eq_of_reflTransGen_and_outBranchingLevel_eq {D F : Digraph V}
    {r v₁ v₂ u : V} (h : D.IsOutBranchingAt F r) (h₁ : ReflTransGen F.Adj v₁ u)
    (h₂ : ReflTransGen F.Adj v₂ u)
    (hlvl : F.outBranchingLevel r v₁ = F.outBranchingLevel r v₂) : v₁ = v₂ :=
  h.isOutForest.eq_of_reflTransGen_and_outBranchingLevel_eq
    (h.reflTransGen_root v₁) (h.reflTransGen_root v₂) h₁ h₂ hlvl

/-- In an out-branching rooted at `r`, any ancestor `v` of `u` is joined to `u` by a simple
directed path in `F` of length `F.outBranchingLevel r u - F.outBranchingLevel r v + 1`. -/
theorem IsOutBranchingAt.exists_isDirectedPathFromTo_length_eq_sub {D F : Digraph V} {r v u : V}
    (h : D.IsOutBranchingAt F r) (hvu : ReflTransGen F.Adj v u) :
    ∃ P : List V, F.IsDirectedPathFromTo P v u ∧
      P.length = F.outBranchingLevel r u - F.outBranchingLevel r v + 1 :=
  h.isOutForest.exists_isDirectedPathFromTo_length_eq_sub (h.reflTransGen_root v) hvu

end Levels

section BackArcs
variable {V W : Type*}

/-- An ordered pair `(u, v)` is a back arc with respect to `F` if `v` is a proper ancestor of `u`
in `F`, i.e., there is a positive-length directed walk in `F` from `v` to `u`. -/
def IsBackArc (F : Digraph V) (u v : V) : Prop := TransGen F.Adj v u

/-- Definitional unfolding of `Digraph.IsBackArc`. -/
lemma isBackArc_def (F : Digraph V) (u v : V) : F.IsBackArc u v = TransGen F.Adj v u := rfl

/-- Characterization of `Digraph.IsBackArc`. -/
@[grind =] theorem isBackArc_iff {F : Digraph V} {u v : V} :
    F.IsBackArc u v ↔ TransGen F.Adj v u := .rfl

/-- Extract `Relation.TransGen F.Adj v u` from `F.IsBackArc u v`. -/
theorem IsBackArc.transGen {F : Digraph V} {u v : V} (h : F.IsBackArc u v) :
    TransGen F.Adj v u := h

/-- Extract `Relation.ReflTransGen F.Adj v u` from `F.IsBackArc u v`. -/
theorem IsBackArc.reflTransGen {F : Digraph V} {u v : V} (h : F.IsBackArc u v) :
    ReflTransGen F.Adj v u := h.to_reflTransGen

/-- Being a back arc is monotone with respect to spanning subdigraph inclusion. -/
theorem IsBackArc.mono {F₁ F₂ : Digraph V} (hle : F₁ ≤ F₂) {u v : V} (h : F₁.IsBackArc u v) :
    F₂.IsBackArc u v := TransGen.mono hle v u h

/-- Transitivity of `IsBackArc`. -/
theorem IsBackArc.trans {F : Digraph V} {u v w : V} (huv : F.IsBackArc u v)
    (hvw : F.IsBackArc v w) : F.IsBackArc u w :=
  TransGen.trans hvw.transGen huv.transGen

/-- In an acyclic digraph `F`, endpoints of a back arc are distinct. -/
theorem IsBackArc.ne {F : Digraph V} (hacyc : F.IsAcyclic) {u v : V} (h : F.IsBackArc u v) :
    u ≠ v := (hacyc.ne_of_transGen h).symm

/-- In an acyclic digraph `F`, no vertex has a back arc to itself. -/
@[simp] theorem not_isBackArc_self {F : Digraph V} (hacyc : F.IsAcyclic) (v : V) :
    ¬ F.IsBackArc v v := hacyc v

/-- The empty digraph has no back arcs. -/
@[simp] theorem not_isBackArc_bot (u v : V) : ¬ (⊥ : Digraph V).IsBackArc u v := by
  intro h
  obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp h
  exact hadj

/-- Digraph isomorphisms preserve and reflect `Digraph.IsBackArc`. -/
theorem Iso.isBackArc_iff {F : Digraph V} {E : Digraph W} (φ : F.Iso E) {u v : V} :
    E.IsBackArc (φ u) (φ v) ↔ F.IsBackArc u v := by
  rw [Digraph.isBackArc_iff, Digraph.isBackArc_iff]
  constructor
  · intro h
    have hmap : ∀ {x y : W}, TransGen E.Adj x y → TransGen F.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | single hadj => exact .single (φ.symm.map_rel_iff.mpr hadj)
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa only [RelIso.symm_apply_apply] using hmap h
  · intro h
    induction h with
    | single hadj => exact .single (φ.map_rel_iff.mpr hadj)
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Vertex bijections preserve and reflect `Digraph.IsBackArc`. -/
@[simp] theorem isBackArc_mapEquiv_iff (F : Digraph V) (e : V ≃ W) (u v : V) :
    (F.mapEquiv e).IsBackArc (e u) (e v) ↔ F.IsBackArc u v :=
  (F.isoMapEquiv e).isBackArc_iff

/-- In an out-branching rooted at `r`, `(u, v)` is a back arc if and only if `v` reaches `u`
and `v` lies strictly closer to `r` than `u`. -/
theorem IsOutBranchingAt.isBackArc_iff_reflTransGen_and_level_lt {D F : Digraph V} {r u v : V}
    (h : D.IsOutBranchingAt F r) :
    F.IsBackArc u v ↔
      ReflTransGen F.Adj v u ∧ F.outBranchingLevel r v < F.outBranchingLevel r u := by
  refine ⟨fun hback ↦ ⟨hback.to_reflTransGen, h.outBranchingLevel_lt_of_transGen hback⟩, ?_⟩
  rintro ⟨hvu, hlt⟩
  rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | ht
  · exact (Nat.lt_irrefl _ hlt).elim
  · exact ht

/-- In an out-branching rooted at `r`, if `F.outBranchingLevel r u ≤ F.outBranchingLevel r v`,
then `(u, v)` is not a back arc. -/
theorem IsOutBranchingAt.not_isBackArc_of_level_le {D F : Digraph V} {r u v : V}
    (h : D.IsOutBranchingAt F r) (hle : F.outBranchingLevel r u ≤ F.outBranchingLevel r v) :
    ¬ F.IsBackArc u v := fun hback ↦
  Nat.not_lt_of_ge hle (h.isBackArc_iff_reflTransGen_and_level_lt.mp hback).2

/-- In an out-branching rooted at `r`, every vertex `u ≠ r` has a back-arc relation to the root
`r`. -/
theorem IsOutBranchingAt.isBackArc_root_of_ne {D F : Digraph V} {r u : V}
    (h : D.IsOutBranchingAt F r) (hne : u ≠ r) : F.IsBackArc u r := by
  rcases reflTransGen_iff_eq_or_transGen.mp (h.reflTransGen_root u) with hr | ht
  · exact (hne hr).elim
  · exact ht

/-- Any arc `D.Adj u v` that is a back arc with respect to an out-branching `F` rooted at `r`
closes a directed cycle `C` in `D` from `v` to `u` of length
`F.outBranchingLevel r u - F.outBranchingLevel r v + 1 ≥ 2`. -/
theorem IsOutBranchingAt.isDirectedCycle_of_isBackArc {D F : Digraph V} {r u v : V}
    (h : D.IsOutBranchingAt F r) (huv : D.Adj u v) (hback : F.IsBackArc u v) :
    ∃ C : List V,
      D.IsDirectedCycle C ∧ C.head? = some v ∧ C.getLast? = some u ∧
        C.length = F.outBranchingLevel r u - F.outBranchingLevel r v + 1 ∧ 2 ≤ C.length := by
  obtain ⟨C, hCpath, hClen⟩ := h.exists_isDirectedPathFromTo_length_eq_sub hback.to_reflTransGen
  have hC_D : D.IsDirectedPathFromTo C v u := hCpath.mono h.le
  have hCne : C ≠ [] := hC_D.isDirectedPath.ne_nil
  have hhead : C.head hCne = v :=
    Option.some.inj ((List.head?_eq_some_head hCne).symm.trans hC_D.head?_eq)
  have hlast : C.getLast hCne = u :=
    Option.some.inj ((List.getLast?_eq_some_getLast hCne).symm.trans hC_D.getLast?_eq)
  have hclose : D.Adj (C.getLast hCne) (C.head hCne) := by rw [hlast, hhead]; exact huv
  have hlt : F.outBranchingLevel r v < F.outBranchingLevel r u :=
    (h.isBackArc_iff_reflTransGen_and_level_lt.mp hback).2
  exact ⟨C, ⟨hCne, hC_D.isDirectedPath.nodup, hC_D.isDirectedPath.isChain, hclose⟩,
    hC_D.head?_eq, hC_D.getLast?_eq, hClen, by omega⟩

end BackArcs

section ElementarySwaps
variable {V W : Type*}

/-- An arc `(u, v)` of `D` is eligible for an elementary swap with respect to an out-branching `F`
rooted at `r` if `(u, v)` is not a back arc of `F` and `F.outBranchingLevel r v ≤
F.outBranchingLevel r u`. -/
def CanElementarySwap (D F : Digraph V) (r u v : V) : Prop :=
  D.Adj u v ∧ ¬ F.IsBackArc u v ∧ F.outBranchingLevel r v ≤ F.outBranchingLevel r u

/-- Definitional unfolding of `Digraph.CanElementarySwap`. -/
lemma canElementarySwap_def (D F : Digraph V) (r u v : V) :
    D.CanElementarySwap F r u v =
      (D.Adj u v ∧ ¬ F.IsBackArc u v ∧ F.outBranchingLevel r v ≤ F.outBranchingLevel r u) := rfl

/-- Characterization of `Digraph.CanElementarySwap`. -/
@[grind =] theorem canElementarySwap_iff {D F : Digraph V} {r u v : V} :
    D.CanElementarySwap F r u v ↔
      D.Adj u v ∧ ¬ F.IsBackArc u v ∧ F.outBranchingLevel r v ≤ F.outBranchingLevel r u := .rfl

/-- Extract `D.Adj u v` from `D.CanElementarySwap F r u v`. -/
theorem CanElementarySwap.adj {D F : Digraph V} {r u v : V} (h : D.CanElementarySwap F r u v) :
    D.Adj u v := h.1

/-- Extract `¬ F.IsBackArc u v` from `D.CanElementarySwap F r u v`. -/
theorem CanElementarySwap.not_isBackArc {D F : Digraph V} {r u v : V}
    (h : D.CanElementarySwap F r u v) : ¬ F.IsBackArc u v := h.2.1

/-- Extract `F.outBranchingLevel r v ≤ F.outBranchingLevel r u` from
`D.CanElementarySwap F r u v`. -/
theorem CanElementarySwap.level_le {D F : Digraph V} {r u v : V}
    (h : D.CanElementarySwap F r u v) : F.outBranchingLevel r v ≤ F.outBranchingLevel r u := h.2.2

/-- Vertex bijections preserve and reflect `Digraph.CanElementarySwap`. -/
@[simp] theorem canElementarySwap_mapEquiv_iff (D F : Digraph V) (e : V ≃ W) (r u v : V) :
    (D.mapEquiv e).CanElementarySwap (F.mapEquiv e) (e r) (e u) (e v) ↔
      D.CanElementarySwap F r u v := by
  simp [canElementarySwap_iff]

/-- Digraph isomorphisms preserve and reflect `Digraph.CanElementarySwap`. -/
theorem Iso.canElementarySwap_mapEquiv_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Digraph V) (r u v : V) :
    E.CanElementarySwap (F.mapEquiv φ.toEquiv) (φ r) (φ u) (φ v) ↔
      D.CanElementarySwap F r u v :=
  (congrArg (fun G : Digraph W ↦ G.CanElementarySwap (F.mapEquiv φ.toEquiv) (φ r) (φ u) (φ v))
    φ.mapEquiv_eq.symm).to_iff.trans (Digraph.canElementarySwap_mapEquiv_iff D F φ.toEquiv r u v)

/-- The elementary swap `F.elementarySwap u v` replaces any incoming arc into `v` in `F` with the
single arc `(u, v)`. -/
def elementarySwap (F : Digraph V) (u v : V) : Digraph V where
  Adj x y := (F.Adj x y ∧ y ≠ v) ∨ (x = u ∧ y = v)

/-- Definitional unfolding of `Digraph.elementarySwap`. -/
lemma elementarySwap_def (F : Digraph V) (u v : V) :
    F.elementarySwap u v = ⟨fun x y ↦ (F.Adj x y ∧ y ≠ v) ∨ (x = u ∧ y = v)⟩ := rfl

/-- Adjacency characterization for `Digraph.elementarySwap`. -/
@[simp, grind =] theorem elementarySwap_adj (F : Digraph V) (u v x y : V) :
    (F.elementarySwap u v).Adj x y ↔ (F.Adj x y ∧ y ≠ v) ∨ (x = u ∧ y = v) := .rfl

/-- Elementary swaps commute with vertex bijections `mapEquiv`. -/
@[simp] theorem elementarySwap_mapEquiv (F : Digraph V) (e : V ≃ W) (u v : V) :
    (F.elementarySwap u v).mapEquiv e = (F.mapEquiv e).elementarySwap (e u) (e v) := by
  ext x y
  simp only [mapEquiv_adj, elementarySwap_adj, ne_eq, e.symm_apply_eq]

private lemma not_reflTransGen_swap_target {D F : Digraph V} {r u v : V}
    (hloop : D.IsLoopless) (hswap : D.CanElementarySwap F r u v) :
    ¬ ReflTransGen F.Adj v u := fun hvu ↦ by
  rcases reflTransGen_iff_eq_or_transGen.mp hvu with heq | ht
  · exact hloop.ne_of_adj hswap.adj heq
  · exact hswap.not_isBackArc ht

private lemma IsOutBranchingAt.swap_target_ne_root {D F : Digraph V} {r u v : V}
    (hloop : D.IsLoopless) (hF : D.IsOutBranchingAt F r)
    (hswap : D.CanElementarySwap F r u v) : v ≠ r := by
  rintro rfl
  exact hswap.not_isBackArc (hF.isBackArc_root_of_ne (hloop.ne_of_adj hswap.adj))

private lemma exists_walk_elementarySwap_of_not_reflTransGen {F : Digraph V} {u v r w : V}
    (p : TauCeti.ArrowWalk F.AdjHom r w) (hnot : ¬ ReflTransGen F.Adj v w) :
    ∃ p' : TauCeti.ArrowWalk (F.elementarySwap u v).AdjHom r w, p'.length = p.length := by
  induction p with
  | nil => exact ⟨.nil r, rfl⟩
  | @cons x y q e ih =>
    have hnot_x : ¬ ReflTransGen F.Adj v x := fun hvx ↦ hnot (hvx.tail e.down)
    have hy_ne : y ≠ v := fun hy ↦ hnot (hy ▸ .refl)
    obtain ⟨q', hq'⟩ := ih hnot_x
    exact ⟨q'.cons ⟨(elementarySwap_adj F u v x y).mpr (.inl ⟨e.down, hy_ne⟩)⟩,
      congrArg Nat.succ hq'⟩

private lemma exists_walk_elementarySwap_of_isAcyclic {F : Digraph V} (hacyc : F.IsAcyclic)
    {u v w : V} (q : TauCeti.ArrowWalk F.AdjHom v w) :
    ∃ q' : TauCeti.ArrowWalk (F.elementarySwap u v).AdjHom v w, q'.length = q.length := by
  induction q with
  | nil => exact ⟨.nil v, rfl⟩
  | @cons x y q₀ e ih =>
    have hy_ne : y ≠ v := by
      intro hy
      subst hy
      exact hacyc y (TransGen.tail' (nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₀⟩) e.down)
    obtain ⟨q₀', hq₀'⟩ := ih
    exact ⟨q₀'.cons ⟨(elementarySwap_adj F u v x y).mpr (.inl ⟨e.down, hy_ne⟩)⟩,
      congrArg Nat.succ hq₀'⟩

/-- **Elementary swap preserves out-branchings**: in a loopless digraph `D`, performing an eligible
elementary swap `(u, v)` on an out-branching `F` rooted at `r` yields a new out-branching
`F.elementarySwap u v` rooted at `r`. -/
theorem IsOutBranchingAt.isOutBranchingAt_elementarySwap {D F : Digraph V} {r u v : V}
    (hloop : D.IsLoopless) (hF : D.IsOutBranchingAt F r) (hswap : D.CanElementarySwap F r u v) :
    D.IsOutBranchingAt (F.elementarySwap u v) r := by
  let F' := F.elementarySwap u v
  have hnot_vu : ¬ ReflTransGen F.Adj v u := not_reflTransGen_swap_target hloop hswap
  have hvr : v ≠ r := hF.swap_target_ne_root hloop hswap
  have hle : F' ≤ D := by
    intro x y hxy
    rcases (elementarySwap_adj F u v x y).mp hxy with ⟨hFxy, -⟩ | ⟨rfl, rfl⟩
    · exact hF.le hFxy
    · exact hswap.adj
  have hsplit : ∀ {x y : V}, TransGen F'.Adj x y →
      TransGen F.Adj x y ∨ (ReflTransGen F.Adj x u ∧ ReflTransGen F.Adj v y) := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      rcases (elementarySwap_adj F u v _ _).mp hadj with ⟨hFxy, -⟩ | ⟨rfl, rfl⟩
      · exact .inl (.single hFxy)
      · exact .inr ⟨.refl, .refl⟩
    | tail _ hadj ih =>
      rcases ih with hxz | ⟨hxu, hvz⟩
      · rcases (elementarySwap_adj F u v _ _).mp hadj with ⟨hFyz, -⟩ | ⟨rfl, rfl⟩
        · exact .inl (hxz.tail hFyz)
        · exact .inr ⟨hxz.to_reflTransGen, .refl⟩
      · rcases (elementarySwap_adj F u v _ _).mp hadj with ⟨hFyz, -⟩ | ⟨rfl, rfl⟩
        · exact .inr ⟨hxu, hvz.tail hFyz⟩
        · exact .inr ⟨hxu, .refl⟩
  have hacyc : F'.IsAcyclic := fun w hww ↦ by
    rcases hsplit hww with hFww | ⟨hwu, hvw⟩
    · exact hF.isAcyclic w hFww
    · exact hnot_vu (hvw.trans hwu)
  have hsrc : F'.IsSource r := fun x hxr ↦ by
    rcases (elementarySwap_adj F u v x r).mp hxr with ⟨hFxr, -⟩ | ⟨-, hrv⟩
    · exact hF.isSource x hFxr
    · exact hvr hrv.symm
  have hsub : ∀ y : V, (F'.inNeighborSet y).Subsingleton := fun y x₁ h₁ x₂ h₂ ↦ by
    rcases (elementarySwap_adj F u v x₁ y).mp h₁ with ⟨hx₁, hne⟩ | ⟨hx₁u, hx₁v⟩ <;>
      rcases (elementarySwap_adj F u v x₂ y).mp h₂ with ⟨hx₂, hne'⟩ | ⟨hx₂u, hx₂v⟩
    · exact hF.isOutForest.eq_of_adj_right hx₁ hx₂
    · exact (hne hx₂v).elim
    · exact (hne' hx₁v).elim
    · exact hx₁u.trans hx₂u.symm
  have hreach_u : ReflTransGen F'.Adj r u := by
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hF.reflTransGen_root u)
    obtain ⟨p', -⟩ := exists_walk_elementarySwap_of_not_reflTransGen (u := u) p hnot_vu
    exact nonempty_arrowWalk_iff_reflTransGen.mp ⟨p'⟩
  have hreach_v : ReflTransGen F'.Adj r v :=
    hreach_u.tail ((elementarySwap_adj F u v u v).mpr (.inr ⟨rfl, rfl⟩))
  have hreach : ∀ w : V, ReflTransGen F'.Adj r w := fun w ↦ by
    by_cases hvw : ReflTransGen F.Adj v w
    · obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvw
      obtain ⟨q', -⟩ := exists_walk_elementarySwap_of_isAcyclic (u := u) hF.isAcyclic q
      exact hreach_v.trans (nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩)
    · obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hF.reflTransGen_root w)
      obtain ⟨p', -⟩ := exists_walk_elementarySwap_of_not_reflTransGen (u := u) p hvw
      exact nonempty_arrowWalk_iff_reflTransGen.mp ⟨p'⟩
  exact isOutBranchingAt_iff_isAcyclic.mpr ⟨hle, hacyc, hsrc, hsub, hreach⟩

/-- On vertices not lying in the subtree rooted at `v`, an elementary swap `(u, v)` leaves the
level unchanged. -/
theorem IsOutBranchingAt.outBranchingLevel_elementarySwap_of_not_reflTransGen {D F : Digraph V}
    {r u v w : V} (hloop : D.IsLoopless) (hF : D.IsOutBranchingAt F r)
    (hswap : D.CanElementarySwap F r u v) (hnot : ¬ ReflTransGen F.Adj v w) :
    (F.elementarySwap u v).outBranchingLevel r w = F.outBranchingLevel r w := by
  have hF' := hF.isOutBranchingAt_elementarySwap hloop hswap
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hF.reflTransGen_root w)
  obtain ⟨p', hp'⟩ := exists_walk_elementarySwap_of_not_reflTransGen (u := u) p hnot
  rw [hF'.outBranchingLevel_eq_length p', hF.outBranchingLevel_eq_length p, hp']

/-- After an elementary swap `(u, v)`, the level of `v` becomes `F.outBranchingLevel r u + 1`. -/
theorem IsOutBranchingAt.outBranchingLevel_elementarySwap_self_eq {D F : Digraph V} {r u v : V}
    (hloop : D.IsLoopless) (hF : D.IsOutBranchingAt F r) (hswap : D.CanElementarySwap F r u v) :
    (F.elementarySwap u v).outBranchingLevel r v = F.outBranchingLevel r u + 1 := by
  have hF' := hF.isOutBranchingAt_elementarySwap hloop hswap
  have huv' : (F.elementarySwap u v).Adj u v :=
    (elementarySwap_adj F u v u v).mpr (.inr ⟨rfl, rfl⟩)
  rw [hF'.outBranchingLevel_of_adj huv',
    hF.outBranchingLevel_elementarySwap_of_not_reflTransGen hloop hswap
      (not_reflTransGen_swap_target hloop hswap)]

/-- Performing an elementary swap `(u, v)` does not decrease the level of any vertex. -/
theorem IsOutBranchingAt.outBranchingLevel_le_elementarySwap {D F : Digraph V} {r u v : V}
    (hloop : D.IsLoopless) (hF : D.IsOutBranchingAt F r) (hswap : D.CanElementarySwap F r u v)
    (w : V) : F.outBranchingLevel r w ≤ (F.elementarySwap u v).outBranchingLevel r w := by
  by_cases hvw : ReflTransGen F.Adj v w
  · have hF' := hF.isOutBranchingAt_elementarySwap hloop hswap
    obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hvw
    obtain ⟨q', hq'⟩ := exists_walk_elementarySwap_of_isAcyclic (u := u) hF.isAcyclic q
    rw [hF.isOutForest.outBranchingLevel_add_length (hF.reflTransGen_root v) q,
      hF'.isOutForest.outBranchingLevel_add_length (hF'.reflTransGen_root v) q', hq',
      hF.outBranchingLevel_elementarySwap_self_eq hloop hswap]
    have hle := hswap.level_le
    omega
  · rw [hF.outBranchingLevel_elementarySwap_of_not_reflTransGen hloop hswap hvw]

/-- Performing an elementary swap `(u, v)` strictly increases the sum of vertex levels over a
finite vertex type. -/
theorem IsOutBranchingAt.sum_outBranchingLevel_lt_elementarySwap [Fintype V] {D F : Digraph V}
    {r u v : V} (hloop : D.IsLoopless) (hF : D.IsOutBranchingAt F r)
    (hswap : D.CanElementarySwap F r u v) :
    ∑ w : V, F.outBranchingLevel r w < ∑ w : V, (F.elementarySwap u v).outBranchingLevel r w := by
  refine Finset.sum_lt_sum (fun w _ ↦ hF.outBranchingLevel_le_elementarySwap hloop hswap w)
    ⟨v, Finset.mem_univ v, ?_⟩
  rw [hF.outBranchingLevel_elementarySwap_self_eq hloop hswap]
  have hle := hswap.level_le
  omega

/-- An out-branching `F` rooted at `r` in `D` is *final* at `r` if no pair `(u, v)` admits an
elementary swap. -/
def IsFinalOutBranchingAt (D F : Digraph V) (r : V) : Prop :=
  D.IsOutBranchingAt F r ∧ ∀ u v : V, ¬ D.CanElementarySwap F r u v

/-- Definitional unfolding of `Digraph.IsFinalOutBranchingAt`. -/
lemma isFinalOutBranchingAt_def (D F : Digraph V) (r : V) :
    D.IsFinalOutBranchingAt F r =
      (D.IsOutBranchingAt F r ∧ ∀ u v : V, ¬ D.CanElementarySwap F r u v) := rfl

/-- Characterization of `Digraph.IsFinalOutBranchingAt`. -/
@[grind =] theorem isFinalOutBranchingAt_iff {D F : Digraph V} {r : V} :
    D.IsFinalOutBranchingAt F r ↔
      D.IsOutBranchingAt F r ∧ ∀ u v : V, ¬ D.CanElementarySwap F r u v := .rfl

/-- Extract `D.IsOutBranchingAt F r` from `D.IsFinalOutBranchingAt F r`. -/
theorem IsFinalOutBranchingAt.isOutBranchingAt {D F : Digraph V} {r : V}
    (h : D.IsFinalOutBranchingAt F r) : D.IsOutBranchingAt F r := h.1

/-- Extract `¬ D.CanElementarySwap F r u v` from `D.IsFinalOutBranchingAt F r`. -/
theorem IsFinalOutBranchingAt.not_canElementarySwap {D F : Digraph V} {r : V}
    (h : D.IsFinalOutBranchingAt F r) (u v : V) : ¬ D.CanElementarySwap F r u v := h.2 u v

/-- Any digraph admitting a final out-branching at `r` must be loopless. -/
theorem IsFinalOutBranchingAt.isLoopless {D F : Digraph V} {r : V}
    (h : D.IsFinalOutBranchingAt F r) : D.IsLoopless := fun v hvv ↦
  h.not_canElementarySwap v v ⟨hvv, not_isBackArc_self h.isOutBranchingAt.isAcyclic v, le_rfl⟩

/-- Vertex bijections preserve and reflect `Digraph.IsFinalOutBranchingAt`. -/
@[simp] theorem isFinalOutBranchingAt_mapEquiv_iff (D F : Digraph V) (e : V ≃ W) (r : V) :
    (D.mapEquiv e).IsFinalOutBranchingAt (F.mapEquiv e) (e r) ↔ D.IsFinalOutBranchingAt F r := by
  simp only [isFinalOutBranchingAt_iff, isOutBranchingAt_mapEquiv_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u v hswap ↦ ?_, fun h x y hswap ↦ ?_⟩
  · exact h (e u) (e v) ((canElementarySwap_mapEquiv_iff D F e r u v).mpr hswap)
  · obtain ⟨u, rfl⟩ := e.surjective x
    obtain ⟨v, rfl⟩ := e.surjective y
    exact h u v ((canElementarySwap_mapEquiv_iff D F e r u v).mp hswap)

/-- Digraph isomorphisms preserve and reflect `Digraph.IsFinalOutBranchingAt`. -/
theorem Iso.isFinalOutBranchingAt_mapEquiv_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Digraph V) (r : V) :
    E.IsFinalOutBranchingAt (F.mapEquiv φ.toEquiv) (φ r) ↔ D.IsFinalOutBranchingAt F r :=
  (congrArg (fun G : Digraph W ↦ G.IsFinalOutBranchingAt (F.mapEquiv φ.toEquiv) (φ r))
    φ.mapEquiv_eq.symm).to_iff.trans (Digraph.isFinalOutBranchingAt_mapEquiv_iff D F φ.toEquiv r)

/-- In a final out-branching `F` rooted at `r`, every arc `(u, v)` of `D` with
`F.outBranchingLevel r v ≤ F.outBranchingLevel r u` must be a back arc of `F`. -/
theorem IsFinalOutBranchingAt.isBackArc_of_adj_of_level_le {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (huv : D.Adj u v)
    (hle : F.outBranchingLevel r v ≤ F.outBranchingLevel r u) : F.IsBackArc u v := by
  by_contra hnot
  exact h.not_canElementarySwap u v ⟨huv, hnot, hle⟩

/-- In a final out-branching `F` rooted at `r`, every arc `(u, v)` of `D` with
`F.outBranchingLevel r v ≤ F.outBranchingLevel r u` strictly drops the level. -/
theorem IsFinalOutBranchingAt.level_lt_of_adj_of_level_le {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (huv : D.Adj u v)
    (hle : F.outBranchingLevel r v ≤ F.outBranchingLevel r u) :
    F.outBranchingLevel r v < F.outBranchingLevel r u :=
  (h.isOutBranchingAt.isBackArc_iff_reflTransGen_and_level_lt.mp
    (h.isBackArc_of_adj_of_level_le huv hle)).2

/-- In a final out-branching `F` rooted at `r`, no arc of `D` joins two vertices at the same
level. -/
theorem IsFinalOutBranchingAt.not_adj_of_level_eq {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (heq : F.outBranchingLevel r u = F.outBranchingLevel r v) :
    ¬ D.Adj u v := fun huv ↦
  Nat.lt_irrefl _ (heq ▸ h.level_lt_of_adj_of_level_le huv heq.ge)

/-- In a final out-branching `F` rooted at `r`, for every arc `(u, v)` of `D`, either `(u, v)` is
a back arc of `F` or `F.outBranchingLevel r u < F.outBranchingLevel r v`. -/
theorem IsFinalOutBranchingAt.isBackArc_or_level_lt {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (huv : D.Adj u v) :
    F.IsBackArc u v ∨ F.outBranchingLevel r u < F.outBranchingLevel r v := by
  rcases le_or_gt (F.outBranchingLevel r v) (F.outBranchingLevel r u) with hle | hlt
  · exact .inl (h.isBackArc_of_adj_of_level_le huv hle)
  · exact .inr hlt

/-- In a final out-branching `F` rooted at `r`, an arc `(u, v)` of `D` is a back arc if and only
if `F.outBranchingLevel r v < F.outBranchingLevel r u`. -/
theorem IsFinalOutBranchingAt.isBackArc_iff_level_lt_of_adj {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (huv : D.Adj u v) :
    F.IsBackArc u v ↔ F.outBranchingLevel r v < F.outBranchingLevel r u :=
  ⟨fun hback ↦ (h.isOutBranchingAt.isBackArc_iff_reflTransGen_and_level_lt.mp hback).2,
    fun hlt ↦ h.isBackArc_of_adj_of_level_le huv hlt.le⟩

/-- In a final out-branching `F` rooted at `r`, every arc `(u, v)` of `D` satisfies the mutually
exclusive dichotomy between being a back arc and strictly increasing level. -/
theorem IsFinalOutBranchingAt.isBackArc_xor_level_lt {D F : Digraph V} {r u v : V}
    (h : D.IsFinalOutBranchingAt F r) (huv : D.Adj u v) :
    (F.IsBackArc u v ∧ ¬ F.outBranchingLevel r u < F.outBranchingLevel r v) ∨
      (F.outBranchingLevel r u < F.outBranchingLevel r v ∧ ¬ F.IsBackArc u v) := by
  rcases h.isBackArc_or_level_lt huv with hback | hlt
  · have hlt' := (h.isBackArc_iff_level_lt_of_adj huv).mp hback
    exact .inl ⟨hback, by omega⟩
  · exact .inr ⟨hlt, h.isOutBranchingAt.not_isBackArc_of_level_le hlt.le⟩

/-- A subdigraph `F` is a *final out-branching* of `D` if it is a final out-branching rooted at
some vertex `r : V`. -/
def IsFinalOutBranching (D F : Digraph V) : Prop := ∃ r : V, D.IsFinalOutBranchingAt F r

/-- Definitional unfolding of `Digraph.IsFinalOutBranching`. -/
lemma isFinalOutBranching_def (D F : Digraph V) :
    D.IsFinalOutBranching F = ∃ r : V, D.IsFinalOutBranchingAt F r := rfl

/-- Characterization of `Digraph.IsFinalOutBranching`. -/
@[grind =] theorem isFinalOutBranching_iff {D F : Digraph V} :
    D.IsFinalOutBranching F ↔ ∃ r : V, D.IsFinalOutBranchingAt F r := .rfl

/-- Promote `D.IsFinalOutBranchingAt F r` to `D.IsFinalOutBranching F`. -/
theorem IsFinalOutBranchingAt.isFinalOutBranching {D F : Digraph V} {r : V}
    (h : D.IsFinalOutBranchingAt F r) : D.IsFinalOutBranching F := ⟨r, h⟩

/-- Every final out-branching is an out-branching. -/
theorem IsFinalOutBranching.isOutBranching {D F : Digraph V} (h : D.IsFinalOutBranching F) :
    D.IsOutBranching F := let ⟨_, hr⟩ := h; hr.isOutBranchingAt.isOutBranching

/-- Any digraph admitting a final out-branching is loopless. -/
theorem IsFinalOutBranching.isLoopless {D F : Digraph V} (h : D.IsFinalOutBranching F) :
    D.IsLoopless := let ⟨_, hr⟩ := h; hr.isLoopless

/-- Vertex bijections preserve and reflect `Digraph.IsFinalOutBranching`. -/
@[simp] theorem isFinalOutBranching_mapEquiv_iff (D F : Digraph V) (e : V ≃ W) :
    (D.mapEquiv e).IsFinalOutBranching (F.mapEquiv e) ↔ D.IsFinalOutBranching F := by
  simp only [isFinalOutBranching_iff]
  constructor
  · rintro ⟨r', hr'⟩
    obtain ⟨r, rfl⟩ := e.surjective r'
    exact ⟨r, (isFinalOutBranchingAt_mapEquiv_iff D F e r).mp hr'⟩
  · rintro ⟨r, hr⟩
    exact ⟨e r, (isFinalOutBranchingAt_mapEquiv_iff D F e r).mpr hr⟩

/-- Digraph isomorphisms preserve and reflect `Digraph.IsFinalOutBranching`. -/
theorem Iso.isFinalOutBranching_mapEquiv_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (F : Digraph V) : E.IsFinalOutBranching (F.mapEquiv φ.toEquiv) ↔ D.IsFinalOutBranching F :=
  (congrArg (fun G : Digraph W ↦ G.IsFinalOutBranching (F.mapEquiv φ.toEquiv))
    φ.mapEquiv_eq.symm).to_iff.trans (Digraph.isFinalOutBranching_mapEquiv_iff D F φ.toEquiv)

/-- **Existence of a final out-branching from an initial out-branching**: on a finite vertex type,
iterating elementary swaps from any out-branching `F₀` rooted at `r` in a loopless digraph `D`
terminates in a final out-branching rooted at `r`. -/
theorem exists_isFinalOutBranchingAt_of_isOutBranchingAt [Finite V] {D F₀ : Digraph V} {r : V}
    (hloop : D.IsLoopless) (hF₀ : D.IsOutBranchingAt F₀ r) :
    ∃ F : Digraph V, D.IsFinalOutBranchingAt F r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let bound : ℕ := Fintype.card V * Fintype.card V
  have hsum_le : ∀ F : Digraph V, D.IsOutBranchingAt F r →
      ∑ w : V, F.outBranchingLevel r w ≤ bound := fun F hF ↦ by
    calc
      ∑ w : V, F.outBranchingLevel r w ≤ ∑ _w : V, Fintype.card V :=
        Finset.sum_le_sum fun w _ ↦ hF.outBranchingLevel_lt_card.le
      _ = bound := by simp [bound]
  suffices h : ∀ m : ℕ, ∀ F : Digraph V, D.IsOutBranchingAt F r →
      bound - ∑ w : V, F.outBranchingLevel r w = m →
      ∃ F' : Digraph V, D.IsFinalOutBranchingAt F' r from
    h (bound - ∑ w : V, F₀.outBranchingLevel r w) F₀ hF₀ rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro F hF hm
    by_cases hfin : ∀ u v : V, ¬ D.CanElementarySwap F r u v
    · exact ⟨F, hF, hfin⟩
    · push Not at hfin
      obtain ⟨u, v, hswap⟩ := hfin
      have hF' := hF.isOutBranchingAt_elementarySwap hloop hswap
      have hlt := hF.sum_outBranchingLevel_lt_elementarySwap hloop hswap
      have hle' := hsum_le (F.elementarySwap u v) hF'
      have hdrop : bound - ∑ w : V, (F.elementarySwap u v).outBranchingLevel r w < m := by omega
      exact ih _ hdrop (F.elementarySwap u v) hF' rfl

/-- Every finite loopless quasi-strongly connected digraph admits a final out-branching. -/
theorem IsQuasiStronglyConnected.exists_isFinalOutBranching [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (h : D.IsQuasiStronglyConnected) :
    ∃ F : Digraph V, D.IsFinalOutBranching F := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨F₀, hF₀⟩ := exists_isOutBranchingAt_of_forall_reflTransGen r hr
  obtain ⟨F, hF⟩ := exists_isFinalOutBranchingAt_of_isOutBranchingAt hloop hF₀
  exact ⟨F, hF.isFinalOutBranching⟩

/-- Every finite loopless strongly connected digraph admits a final out-branching rooted at any
prescribed vertex `r : V`. -/
theorem IsStronglyConnected.exists_isFinalOutBranchingAt [Finite V] {D : Digraph V}
    (hloop : D.IsLoopless) (h : D.IsStronglyConnected) (r : V) :
    ∃ F : Digraph V, D.IsFinalOutBranchingAt F r := by
  obtain ⟨F₀, hF₀⟩ := h.exists_isOutBranchingAt r
  exact exists_isFinalOutBranchingAt_of_isOutBranchingAt hloop hF₀

/-- Every finite nonempty loopless strongly connected digraph admits a final out-branching. -/
theorem IsStronglyConnected.exists_isFinalOutBranching [Finite V] [Nonempty V] {D : Digraph V}
    (hloop : D.IsLoopless) (h : D.IsStronglyConnected) :
    ∃ F : Digraph V, D.IsFinalOutBranching F :=
  h.isQuasiStronglyConnected.exists_isFinalOutBranching hloop

end ElementarySwaps

section Witnesses

/-- Positive witness on `Fin 3`: `directedPath 3` (`0 → 1 → 2`) is a final out-branching of
`cycleFinThree` rooted at `0`. -/
theorem isFinalOutBranchingAt_cycleFinThree_orientedPath :
    cycleFinThree.IsFinalOutBranchingAt (directedPath 3) 0 := by
  have hle : directedPath 3 ≤ cycleFinThree := by
    intro i j hij
    rw [directedPath_adj] at hij
    rw [cycleFinThree_adj]
    fin_cases i <;> fin_cases j <;> simp_all
  have hsrc : (directedPath 3).IsSource 0 := (isSource_orientedPath_succ_iff 2 0).mpr rfl
  have hOB : cycleFinThree.IsOutBranchingAt (directedPath 3) 0 :=
    ⟨⟨hle, isRootedTree_orientedPath (by omega)⟩, hsrc⟩
  have h01 : (directedPath 3).Adj 0 1 := by rw [directedPath_adj]; decide
  have h12 : (directedPath 3).Adj 1 2 := by rw [directedPath_adj]; decide
  have hlvl0 : (directedPath 3).outBranchingLevel 0 0 = 0 := outBranchingLevel_self _ _
  have hlvl1 : (directedPath 3).outBranchingLevel 0 1 = 1 := by
    rw [hOB.outBranchingLevel_of_adj h01, hlvl0]
  have hlvl2 : (directedPath 3).outBranchingLevel 0 2 = 2 := by
    rw [hOB.outBranchingLevel_of_adj h12, hlvl1]
  refine ⟨hOB, fun u v ⟨huv, hnot_back, hlevel⟩ ↦ ?_⟩
  rw [cycleFinThree_adj] at huv
  rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hlvl0, hlvl1] at hlevel; omega
  · rw [hlvl1, hlvl2] at hlevel; omega
  · exact hnot_back (TransGen.tail (.single h01) h12)

/-- Negative/sharpness witness on `Fin 3`: on `cycleFinThree ⊔ ⟨fun u v ↦ u = 0 ∧ v = 2⟩`, the
out-star `outStar 2` is an out-branching rooted at `0`. -/
theorem isOutBranchingAt_cycleFinThree_sup_outStar :
    (cycleFinThree ⊔ ⟨fun u v : Fin 3 ↦ u = 0 ∧ v = 2⟩).IsOutBranchingAt (outStar 2) 0 := by
  refine ⟨⟨fun i j hij ↦ ?_, isRootedTree_outStar 2⟩, fun _ hu ↦ hu.2 rfl⟩
  rw [outStar_adj] at hij
  rw [sup_adj, cycleFinThree_adj]
  fin_cases j
  · exact (hij.2 rfl).elim
  · exact .inl (.inl ⟨hij.1, rfl⟩)
  · exact .inr ⟨hij.1, rfl⟩

/-- On `cycleFinThree ⊔ ⟨fun u v ↦ u = 0 ∧ v = 2⟩`, the arc `(1, 2)` admits an elementary swap
from `outStar 2`, so `outStar 2` is NOT a final out-branching (at `0`, or at any root). -/
theorem not_isFinalOutBranching_cycleFinThree_sup_outStar :
    (cycleFinThree ⊔ ⟨fun u v : Fin 3 ↦ u = 0 ∧ v = 2⟩).CanElementarySwap (outStar 2) 0 1 2 ∧
      ¬ (cycleFinThree ⊔ ⟨fun u v : Fin 3 ↦ u = 0 ∧ v = 2⟩).IsFinalOutBranching (outStar 2) := by
  have hOB := isOutBranchingAt_cycleFinThree_sup_outStar
  have h01 : (outStar 2).Adj 0 1 := by rw [outStar_adj]; exact ⟨rfl, by decide⟩
  have h02 : (outStar 2).Adj 0 2 := by rw [outStar_adj]; exact ⟨rfl, by decide⟩
  have hlvl1 : (outStar 2).outBranchingLevel 0 1 = 1 := by
    rw [hOB.outBranchingLevel_of_adj h01, outBranchingLevel_self]
  have hlvl2 : (outStar 2).outBranchingLevel 0 2 = 1 := by
    rw [hOB.outBranchingLevel_of_adj h02, outBranchingLevel_self]
  have hnot_back : ¬ (outStar 2).IsBackArc 1 2 := by
    intro hback
    obtain ⟨_, hadj, -⟩ := TransGen.head'_iff.mp hback
    rw [outStar_adj] at hadj
    exact absurd hadj.1 (by decide)
  have hswap : (cycleFinThree ⊔ ⟨fun u v : Fin 3 ↦ u = 0 ∧ v = 2⟩).CanElementarySwap
      (outStar 2) 0 1 2 :=
    ⟨Or.inl (by simp [cycleFinThree_adj]), hnot_back, by rw [hlvl1, hlvl2]⟩
  refine ⟨hswap, fun ⟨r, hr⟩ ↦ ?_⟩
  have hr0 : r = 0 := hOB.isSource_iff.mp hr.isOutBranchingAt.isSource
  exact hr.not_canElementarySwap 1 2 (hr0 ▸ hswap)

/-- Performing the elementary swap `(1, 2)` on `outStar 2` produces `directedPath 3`, which IS a
final out-branching of `cycleFinThree ⊔ ⟨fun u v ↦ u = 0 ∧ v = 2⟩` rooted at `0`. -/
theorem elementarySwap_outStar_two_eq_orientedPath :
    (outStar 2).elementarySwap 1 2 = directedPath 3 ∧
      (cycleFinThree ⊔ ⟨fun u v : Fin 3 ↦ u = 0 ∧ v = 2⟩).IsFinalOutBranchingAt
        (directedPath 3) 0 := by
  have heq : (outStar 2).elementarySwap 1 2 = directedPath 3 := by
    ext i j
    rw [elementarySwap_adj, outStar_adj, directedPath_adj]
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨heq, ?_⟩
  have hOB : (cycleFinThree ⊔ ⟨fun u v : Fin 3 ↦ u = 0 ∧ v = 2⟩).IsOutBranchingAt
      (directedPath 3) 0 :=
    isFinalOutBranchingAt_cycleFinThree_orientedPath.isOutBranchingAt.mono le_sup_left
  have h01 : (directedPath 3).Adj 0 1 := by rw [directedPath_adj]; decide
  have h12 : (directedPath 3).Adj 1 2 := by rw [directedPath_adj]; decide
  have hlvl0 : (directedPath 3).outBranchingLevel 0 0 = 0 := outBranchingLevel_self _ _
  have hlvl1 : (directedPath 3).outBranchingLevel 0 1 = 1 := by
    rw [hOB.outBranchingLevel_of_adj h01, hlvl0]
  have hlvl2 : (directedPath 3).outBranchingLevel 0 2 = 2 := by
    rw [hOB.outBranchingLevel_of_adj h12, hlvl1]
  refine ⟨hOB, fun u v ⟨huv, hnot_back, hlevel⟩ ↦ ?_⟩
  rw [sup_adj, cycleFinThree_adj] at huv
  rcases huv with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · rw [hlvl0, hlvl1] at hlevel; omega
  · rw [hlvl1, hlvl2] at hlevel; omega
  · exact hnot_back (TransGen.tail (.single h01) h12)
  · rw [hlvl0, hlvl2] at hlevel; omega

/-- Sharpness witness for looplessness: the looped complete digraph `(⊤ : Digraph (Fin 2))`
is strongly connected yet admits no final out-branching. -/
theorem not_exists_isFinalOutBranching_top_fin_two :
    ¬ ∃ F : Digraph (Fin 2), (⊤ : Digraph (Fin 2)).IsFinalOutBranching F := fun ⟨_, hF⟩ ↦
  hF.isLoopless 0 trivial

end Witnesses

end Digraph
