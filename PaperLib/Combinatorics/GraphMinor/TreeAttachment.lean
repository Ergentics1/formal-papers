module

public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.VertexSpan.BridgeMetric

/-!
# Bridge Splitting, Tree Cuts, and Tree Attachment

Arbitrary-vertex bridge splitting in trees, unique-crossing tree cuts (`SimpleGraph.IsTreeCut`),
and disjoint-sum tree attachment (`SimpleGraph.attachTree`) on canonical `SimpleGraph` carriers,
reusing `SimpleGraph.IsTree.isBridge_of_adj` and `SimpleGraph.IsTree.isTree_induce_bridgeReachSet`
from `PaperLib.Combinatorics.SimpleGraph.TreeSplitting`, and `SimpleGraph.bridgeReachSet` and
`SimpleGraph.IsBridgeCut` from `PaperLib.Combinatorics.VertexSpan.BridgeMetric`:

1. **Bridge splitting & oriented endpoints (`SimpleGraph.IsTree`)**: edge-deletion acyclicity,
   reachability dichotomies, unique root-oriented bridge endpoints (`negEndpoint`/`posEndpoint`,
   distance step `+1`), component sum partition (`compSumEquiv`), and finite cardinality
   (`card_negComp_add_card_posComp`, `card_bridgeReachSet_lt`).
2. **Tree cuts (`SimpleGraph.IsTreeCut`)**: equivalent to `SimpleGraph.IsBridgeCut`, with
   complement symmetry, crossing-edge uniqueness, isomorphism transport, `bridgeReachSet`
   identifications (`induceNegIso`/`inducePosIso`), subtree inheritance (`isTree_left`/`right`),
   trail avoidance, and exact preconnectedness characterization (`preconnected_induce_iff`).
3. **Tree attachment (`SimpleGraph.attachTree`), cut gluing & leaves**: disjoint-sum attachment
   along a single edge, canonical homomorphisms/isomorphisms, symmetry and congruence
   isomorphisms, preconnectedness and treehood iff characterizations, cut reconstruction as
   `attachTree`, isomorphism/automorphism gluing (`glueIso`/`glueEquiv`), and non-root leaves.
4. **Concrete nontrivial witnesses**: positive and negative witnesses on `pathGraph 2`,
   `pathGraph 3`, `cycleGraph 3`, and `attachTree`.

## Main declarations

* Bridge splitting: `isAcyclic_deleteEdges`, `bridgeReachSet_eq_singleton_of_forall_adj`,
  `Preconnected.reachable_deleteEdges_pair`, `IsTree.reachable_deleteEdges_pair`,
  `reachable_root_iff_mem_bridgeReachSet`, `IsTree.reachable_pos_iff_not_reachable_root`,
  `IsTree.existsUnique_oriented_endpoints`, `IsTree.oriented_endpoints_eq`, `IsTree.negEndpoint`,
  `IsTree.posEndpoint`, `IsTree.dist_negEndpoint_add_one_eq_posEndpoint`, `IsTree.compSumEquiv`,
  `IsTree.card_negComp_add_card_posComp`, `IsTree.card_bridgeReachSet_lt`
* Tree cuts: `IsTreeCut`, `isTreeCut_def`, `isTreeCut_iff`, `isTreeCut_iff_isBridgeCut`,
  `IsTreeCut.symm`, `IsTreeCut.sym2_eq`, `IsTreeCut.induceNegIso`, `IsTreeCut.inducePosIso`,
  `IsTreeCut.isTree_left`, `IsTreeCut.isTree_right`, `IsTreeCut.map_iso`,
  `IsTreeCut.preconnected_induce_iff`
* Tree attachment & gluing: `attachTree`, `attachTree_def`, `attachTree_adj`, `attachTreeInlHom`,
  `attachTreeInrHom`, `attachTreeInduceInlIso`, `attachTreeInduceInrIso`, `attachTreeSymmIso`,
  `attachTreeCongr`, `isTreeCut_attachTree`, `preconnected_induce_attachTree_iff`,
  `isTree_attachTree`, `isTree_attachTree_iff`, `IsTreeCut.attachTreeIso`,
  `IsTreeCut.isTree_of_induce`, `IsTreeCut.isTree_iff_induce`, `IsTree.attachTreeCompIso`,
  `IsTreeCut.glueIso`, `IsTree.glueEquiv`, `IsTree.exists_ne_root_and_degree_eq_one`,
  `IsTree.exists_oriented_bridge_posComp_singleton`
* Witnesses: `pathGraph_two_isTreeCut_zero_one`, `pathGraph_three_oriented_endpoints_witness`,
  `isTree_attachTree_pathGraph_two`, `cycleGraph_three_not_exists_isTreeCut_zero_one`,
  `not_isTree_attachTree_bot_fin_two`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Bridge Splitting and Oriented Endpoints in Trees -/

section TreeBridgeSplitting

variable {V : Type*} {G T : SimpleGraph V}

/-- Deleting any edge set from an acyclic simple graph preserves acyclicity. -/
theorem isAcyclic_deleteEdges (hG : G.IsAcyclic) (s : Set (Sym2 V)) :
    (G.deleteEdges s).IsAcyclic := hG.anti (G.deleteEdges_le s)

/-- If every neighbor of `u` in `G` equals `v`, then `G.bridgeReachSet u v = {u}`. -/
theorem bridgeReachSet_eq_singleton_of_forall_adj {u v : V} (h : ∀ w, G.Adj u w → w = v) :
    G.bridgeReachSet u v = {u} := by
  ext x; simp only [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ G.self_mem_bridgeReachSet u v⟩
  obtain ⟨p⟩ := mem_bridgeReachSet.mp hx
  cases p with
  | nil => rfl
  | cons hadj _ =>
    obtain ⟨hadj, hne⟩ := deleteEdges_adj.mp hadj
    exact (hne (by rw [h _ hadj]; exact Set.mem_singleton _)).elim

/-- In a preconnected graph, after deleting `s(u, v)` every vertex is reachable from `u` or `v`. -/
theorem Preconnected.reachable_deleteEdges_pair (hG : G.Preconnected) (u v w : V) :
    (G.deleteEdges {s(u, v)}).Reachable u w ∨ (G.deleteEdges {s(u, v)}).Reachable v w := by
  rcases hG.mem_bridgeReachSet_or_swap u v w with hw | hw
  · exact Or.inl (mem_bridgeReachSet.mp hw)
  · rw [mem_bridgeReachSet, Sym2.eq_swap] at hw; exact Or.inr hw

/-- In a tree, after deleting `s(u, v)` every vertex `w` remains reachable from `u` or `v`. -/
theorem IsTree.reachable_deleteEdges_pair (hT : T.IsTree) (u v w : V) :
    (T.deleteEdges {s(u, v)}).Reachable u w ∨ (T.deleteEdges {s(u, v)}).Reachable v w :=
  hT.connected.preconnected.reachable_deleteEdges_pair u v w

/-- If `r ∈ G.bridgeReachSet u v`, reachability from `r` without `s(u, v)` characterizes
`G.bridgeReachSet u v`. -/
theorem reachable_root_iff_mem_bridgeReachSet {r u v : V} (hr : r ∈ G.bridgeReachSet u v) (w : V) :
    (G.deleteEdges {s(u, v)}).Reachable r w ↔ w ∈ G.bridgeReachSet u v :=
  ⟨fun h ↦ mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hr).trans h),
    fun h ↦ (mem_bridgeReachSet.mp hr).symm.trans (mem_bridgeReachSet.mp h)⟩

/-- In a tree `T` with `u ~ v` oriented so `r ∈ T.bridgeReachSet u v`, `w` is reachable from `v`
without `s(u, v)` iff `w` is not reachable from `r`. -/
theorem IsTree.reachable_pos_iff_not_reachable_root (hT : T.IsTree) {r u v : V} (hadj : T.Adj u v)
    (hr : r ∈ T.bridgeReachSet u v) (w : V) :
    (T.deleteEdges {s(u, v)}).Reachable v w ↔ ¬(T.deleteEdges {s(u, v)}).Reachable r w := by
  have hswap : (T.deleteEdges {s(u, v)}).Reachable v w ↔ w ∈ T.bridgeReachSet v u := by
    rw [mem_bridgeReachSet, Sym2.eq_swap]
  rw [hswap, hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hT.isBridge_of_adj hadj) w, reachable_root_iff_mem_bridgeReachSet hr w]

/-- Uniqueness of oriented endpoints for a tree edge relative to a root `r`. -/
theorem IsTree.oriented_endpoints_eq (hT : T.IsTree) {r u₁ v₁ u₂ v₂ : V} (hadj : T.Adj u₁ v₁)
    (heq : s(u₁, v₁) = s(u₂, v₂)) (h₁ : r ∈ T.bridgeReachSet u₁ v₁)
    (h₂ : r ∈ T.bridgeReachSet u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  rcases Sym2.eq_iff.mp heq with hsame | ⟨rfl, rfl⟩
  · exact hsame
  · exact (Set.disjoint_left.mp (hT.isBridge_of_adj hadj).disjoint_bridgeReachSet h₁ h₂).elim

/-- Every edge `e ∈ T.edgeSet` of a tree `T` has a unique orientation `(u, v)` relative to any
root `r` such that `s(u, v) = e` and `r ∈ T.bridgeReachSet u v`. -/
theorem IsTree.existsUnique_oriented_endpoints (hT : T.IsTree) (r : V) {e : Sym2 V}
    (he : e ∈ T.edgeSet) : ∃! p : V × V, s(p.1, p.2) = e ∧ r ∈ T.bridgeReachSet p.1 p.2 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hadj : T.Adj x y := T.mem_edgeSet.mp he
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y r with hxr | hyr
    · refine ⟨(x, y), ⟨rfl, hxr⟩, fun ⟨u, v⟩ ⟨huv, hr⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := hT.oriented_endpoints_eq hadj huv.symm hxr hr; rfl
    · refine ⟨(y, x), ⟨Sym2.eq_swap, hyr⟩, fun ⟨u, v⟩ ⟨huv, hr⟩ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := hT.oriented_endpoints_eq hadj.symm (Sym2.eq_swap.trans huv.symm) hyr hr
      rfl

section OrientedEndpoints
variable (hT : T.IsTree) (r : V) {e : Sym2 V} (he : e ∈ T.edgeSet)

/-- The negative (root-side) endpoint of a tree edge `e ∈ T.edgeSet` relative to root `r`. -/
noncomputable def IsTree.negEndpoint : V :=
  (Classical.choose (hT.existsUnique_oriented_endpoints r he)).1

/-- The positive (far-side) endpoint of a tree edge `e ∈ T.edgeSet` relative to root `r`. -/
noncomputable def IsTree.posEndpoint : V :=
  (Classical.choose (hT.existsUnique_oriented_endpoints r he)).2

theorem IsTree.negEndpoint_def :
    hT.negEndpoint r he = (Classical.choose (hT.existsUnique_oriented_endpoints r he)).1 := rfl

theorem IsTree.posEndpoint_def :
    hT.posEndpoint r he = (Classical.choose (hT.existsUnique_oriented_endpoints r he)).2 := rfl

@[simp, grind =] theorem IsTree.sym2_negEndpoint_posEndpoint :
    s(hT.negEndpoint r he, hT.posEndpoint r he) = e :=
  (Classical.choose_spec (hT.existsUnique_oriented_endpoints r he)).1.1

/-- The root `r` lies in the negative-side reachability set of `e`. -/
theorem IsTree.root_mem_bridgeReachSet_negEndpoint_posEndpoint :
    r ∈ T.bridgeReachSet (hT.negEndpoint r he) (hT.posEndpoint r he) :=
  (Classical.choose_spec (hT.existsUnique_oriented_endpoints r he)).1.2

/-- The oriented endpoints of `e ∈ T.edgeSet` are adjacent in `T`. -/
theorem IsTree.adj_negEndpoint_posEndpoint : T.Adj (hT.negEndpoint r he) (hT.posEndpoint r he) := by
  rw [← T.mem_edgeSet, hT.sym2_negEndpoint_posEndpoint r he]; exact he

/-- The oriented endpoints of `e ∈ T.edgeSet` are distinct. -/
theorem IsTree.negEndpoint_ne_posEndpoint : hT.negEndpoint r he ≠ hT.posEndpoint r he :=
  (hT.adj_negEndpoint_posEndpoint r he).ne

/-- The root `r` never lies in the positive-side reachability set of `e`. -/
theorem IsTree.root_notMem_bridgeReachSet_posEndpoint_negEndpoint :
    r ∉ T.bridgeReachSet (hT.posEndpoint r he) (hT.negEndpoint r he) :=
  Set.disjoint_left.mp
    (hT.isBridge_of_adj (hT.adj_negEndpoint_posEndpoint r he)).disjoint_bridgeReachSet
    (hT.root_mem_bridgeReachSet_negEndpoint_posEndpoint r he)

/-- The positive endpoint of `e` relative to `r` is never equal to `r`. -/
theorem IsTree.posEndpoint_ne_root : hT.posEndpoint r he ≠ r := fun h ↦
  hT.root_notMem_bridgeReachSet_posEndpoint_negEndpoint r he
    (Set.mem_of_eq_of_mem h.symm (T.self_mem_bridgeReachSet _ _))

/-- Characterizes `(hT.negEndpoint r he, hT.posEndpoint r he)` by the defining pair condition. -/
theorem IsTree.negEndpoint_posEndpoint_eq_iff {u v : V} :
    (hT.negEndpoint r he = u ∧ hT.posEndpoint r he = v) ↔
      s(u, v) = e ∧ r ∈ T.bridgeReachSet u v := by
  refine ⟨fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ ⟨hT.sym2_negEndpoint_posEndpoint r he,
    hT.root_mem_bridgeReachSet_negEndpoint_posEndpoint r he⟩, fun ⟨huv, hr⟩ ↦ ?_⟩
  have huniq := (Classical.choose_spec (hT.existsUnique_oriented_endpoints r he)).2 (u, v) ⟨huv, hr⟩
  exact ⟨congrArg Prod.fst huniq.symm, congrArg Prod.snd huniq.symm⟩

/-- Recovery of `negEndpoint` when `(u, v)` matches `e` with `r ∈ T.bridgeReachSet u v`. -/
theorem IsTree.negEndpoint_eq_of_mem_bridgeReachSet {u v : V} (huv : s(u, v) = e)
    (hr : r ∈ T.bridgeReachSet u v) : hT.negEndpoint r he = u :=
  ((hT.negEndpoint_posEndpoint_eq_iff r he).mpr ⟨huv, hr⟩).1

/-- Recovery of `posEndpoint` when `(u, v)` matches `e` with `r ∈ T.bridgeReachSet u v`. -/
theorem IsTree.posEndpoint_eq_of_mem_bridgeReachSet {u v : V} (huv : s(u, v) = e)
    (hr : r ∈ T.bridgeReachSet u v) : hT.posEndpoint r he = v :=
  ((hT.negEndpoint_posEndpoint_eq_iff r he).mpr ⟨huv, hr⟩).2

/-- The positive endpoint of `e` is one step farther from `r` than the negative endpoint. -/
theorem IsTree.dist_negEndpoint_add_one_eq_posEndpoint :
    T.dist r (hT.negEndpoint r he) + 1 = T.dist r (hT.posEndpoint r he) := by
  have hbr := hT.isBridge_of_adj (hT.adj_negEndpoint_posEndpoint r he)
  have h := hT.connected.dist_eq_add_one_add_of_isBridge hbr
    (hT.root_mem_bridgeReachSet_negEndpoint_posEndpoint r he) (T.self_mem_bridgeReachSet _ _)
  simpa [dist_self] using h.symm
end OrientedEndpoints

@[simp] theorem IsTree.negEndpoint_self_left (hT : T.IsTree) {u v : V} (he : s(u, v) ∈ T.edgeSet) :
    hT.negEndpoint u he = u :=
  hT.negEndpoint_eq_of_mem_bridgeReachSet u he rfl (T.self_mem_bridgeReachSet u v)

@[simp] theorem IsTree.posEndpoint_self_left (hT : T.IsTree) {u v : V} (he : s(u, v) ∈ T.edgeSet) :
    hT.posEndpoint u he = v :=
  hT.posEndpoint_eq_of_mem_bridgeReachSet u he rfl (T.self_mem_bridgeReachSet u v)

@[simp] theorem IsTree.negEndpoint_self_right (hT : T.IsTree) {u v : V}
    (he : s(u, v) ∈ T.edgeSet) : hT.negEndpoint v he = v :=
  hT.negEndpoint_eq_of_mem_bridgeReachSet v he Sym2.eq_swap (T.self_mem_bridgeReachSet v u)

@[simp] theorem IsTree.posEndpoint_self_right (hT : T.IsTree) {u v : V}
    (he : s(u, v) ∈ T.edgeSet) : hT.posEndpoint v he = u :=
  hT.posEndpoint_eq_of_mem_bridgeReachSet v he Sym2.eq_swap (T.self_mem_bridgeReachSet v u)

/-- Canonical disjoint-sum equivalence partitioning a tree `T` into `T.bridgeReachSet u v` and
`T.bridgeReachSet v u` across an edge `u ~ v`. -/
noncomputable def IsTree.compSumEquiv (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    (T.bridgeReachSet u v) ⊕ (T.bridgeReachSet v u) ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun x := by
    classical
    exact if hx : x ∈ T.bridgeReachSet u v then Sum.inl ⟨x, hx⟩ else
      Sum.inr ⟨x, (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hadj) x).mpr hx⟩
  left_inv := by
    rintro (⟨x, hx⟩ | ⟨y, hy⟩)
    · simp [hx]
    · simp [(hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
        (hT.isBridge_of_adj hadj) y).mp hy]
  right_inv x := by dsimp only; split_ifs <;> rfl

@[simp, grind =] theorem IsTree.compSumEquiv_inl (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (x : T.bridgeReachSet u v) : hT.compSumEquiv hadj (.inl x) = x.1 := rfl

@[simp, grind =] theorem IsTree.compSumEquiv_inr (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    (y : T.bridgeReachSet v u) : hT.compSumEquiv hadj (.inr y) = y.1 := rfl

@[simp] theorem IsTree.compSumEquiv_symm_of_mem_neg (hT : T.IsTree) {u v x : V} (hadj : T.Adj u v)
    (hx : x ∈ T.bridgeReachSet u v) : (hT.compSumEquiv hadj).symm x = .inl ⟨x, hx⟩ := by
  apply (hT.compSumEquiv hadj).injective; simp

@[simp] theorem IsTree.compSumEquiv_symm_of_mem_pos (hT : T.IsTree) {u v x : V} (hadj : T.Adj u v)
    (hx : x ∈ T.bridgeReachSet v u) : (hT.compSumEquiv hadj).symm x = .inr ⟨x, hx⟩ := by
  apply (hT.compSumEquiv hadj).injective; simp

/-- In a finite tree `T`, the cardinalities of the two bridge sides sum to `Nat.card V`. -/
theorem IsTree.card_negComp_add_card_posComp [Finite V] (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) :
    Nat.card (T.bridgeReachSet u v) + Nat.card (T.bridgeReachSet v u) = Nat.card V := by
  rw [← Nat.card_sum]; exact Nat.card_congr (hT.compSumEquiv hadj)

/-- In a finite tree `T`, each side of an edge `u ~ v` has strictly fewer vertices than `T`. -/
theorem IsTree.card_bridgeReachSet_lt [Finite V] (hT : T.IsTree) {u v : V} (hadj : T.Adj u v) :
    Nat.card (T.bridgeReachSet u v) < Nat.card V := by
  have hsum := hT.card_negComp_add_card_posComp hadj
  have hpos : 0 < Nat.card (T.bridgeReachSet v u) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨v, T.self_mem_bridgeReachSet v u⟩⟩, inferInstance⟩
  omega

end TreeBridgeSplitting

/-! ### Tree Cuts (`SimpleGraph.IsTreeCut`) -/

section TreeCut

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {S : Set V} {u v : V}

/-- A set `S : Set V` is a *tree cut* of `G` with oriented crossing edge `(u, v)` if `u ∈ S`,
`v ∉ S`, `G.Adj u v`, and `(u, v)` is the unique edge of `G` crossing from `S` to `Sᶜ`. -/
def IsTreeCut (G : SimpleGraph V) (S : Set V) (u v : V) : Prop :=
  u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧ ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → x = u ∧ y = v

lemma isTreeCut_def (G : SimpleGraph V) (S : Set V) (u v : V) :
    G.IsTreeCut S u v = (u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧
      ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → x = u ∧ y = v) := rfl

@[simp, grind =] lemma isTreeCut_iff : G.IsTreeCut S u v ↔ u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧
    ∀ ⦃x y : V⦄, G.Adj x y → x ∈ S → y ∉ S → x = u ∧ y = v := Iff.rfl

/-- Exact equivalence between `SimpleGraph.IsTreeCut` and `SimpleGraph.IsBridgeCut`. -/
theorem isTreeCut_iff_isBridgeCut : G.IsTreeCut S u v ↔ G.IsBridgeCut S u v := by
  rw [isTreeCut_iff, isBridgeCut_def]
  exact ⟨fun ⟨hu, hv, hadj, huniq⟩ ↦ ⟨hadj, hu, hv, huniq⟩,
    fun ⟨hadj, hu, hv, huniq⟩ ↦ ⟨hu, hv, hadj, huniq⟩⟩

theorem IsTreeCut.u_mem (h : G.IsTreeCut S u v) : u ∈ S := h.1

theorem IsTreeCut.v_notMem (h : G.IsTreeCut S u v) : v ∉ S := h.2.1

theorem IsTreeCut.adj (h : G.IsTreeCut S u v) : G.Adj u v := h.2.2.1

theorem IsTreeCut.unique_crossing (h : G.IsTreeCut S u v) {x y : V}
    (hxy : G.Adj x y) (hx : x ∈ S) (hy : y ∉ S) : x = u ∧ y = v := h.2.2.2 hxy hx hy

theorem IsTreeCut.isBridgeCut (h : G.IsTreeCut S u v) : G.IsBridgeCut S u v :=
  isTreeCut_iff_isBridgeCut.mp h

theorem IsBridgeCut.isTreeCut (h : G.IsBridgeCut S u v) : G.IsTreeCut S u v :=
  isTreeCut_iff_isBridgeCut.mpr h

theorem IsTreeCut.isBridge (h : G.IsTreeCut S u v) : G.IsBridge s(u, v) := h.isBridgeCut.isBridge

/-- Complementing the cut set swaps the oriented crossing edge `(u, v)` to `(v, u)`. -/
theorem IsTreeCut.symm (h : G.IsTreeCut S u v) : G.IsTreeCut Sᶜ v u := h.isBridgeCut.compl.isTreeCut

theorem isTreeCut_compl_iff : G.IsTreeCut Sᶜ v u ↔ G.IsTreeCut S u v := by
  rw [isTreeCut_iff_isBridgeCut, isTreeCut_iff_isBridgeCut, isBridgeCut_compl_iff]

/-- Any edge crossing a tree cut in either direction coincides with `s(u, v)`. -/
theorem IsTreeCut.sym2_eq (h : G.IsTreeCut S u v) {x y : V} (hxy : G.Adj x y)
    (hcross : (x ∈ S ∧ y ∉ S) ∨ (y ∈ S ∧ x ∉ S)) : s(x, y) = s(u, v) := by
  rcases hcross with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · obtain ⟨rfl, rfl⟩ := h.unique_crossing hxy hx hy; rfl
  · obtain ⟨rfl, rfl⟩ := h.unique_crossing hxy.symm hy hx; exact Sym2.eq_swap

/-- The oriented crossing edge of a given cut set `S` is unique. -/
theorem IsTreeCut.eq_endpoints {u₁ v₁ u₂ v₂ : V} (h₁ : G.IsTreeCut S u₁ v₁)
    (h₂ : G.IsTreeCut S u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ :=
  h₂.unique_crossing h₁.adj h₁.u_mem h₁.v_notMem

/-- In a preconnected graph, any tree cut `S` for `(u, v)` equals `G.bridgeReachSet u v`. -/
theorem IsTreeCut.bridgeReachSet_eq_of_preconnected (h : G.IsTreeCut S u v) (hG : G.Preconnected) :
    G.bridgeReachSet u v = S := h.isBridgeCut.bridgeReachSet_eq_of_preconnected hG

/-- In a preconnected graph, the complement `Sᶜ` of a tree cut equals `G.bridgeReachSet v u`. -/
theorem IsTreeCut.bridgeReachSet_swap_eq_of_preconnected (h : G.IsTreeCut S u v)
    (hG : G.Preconnected) : G.bridgeReachSet v u = Sᶜ :=
  h.symm.bridgeReachSet_eq_of_preconnected hG

/-- For any edge `u ~ v` of a tree `T`, `T.bridgeReachSet u v` is a tree cut for `(u, v)`. -/
theorem IsTree.isTreeCut_bridgeReachSet {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (hadj : T.Adj u v) : T.IsTreeCut (T.bridgeReachSet u v) u v :=
  ((hT.isBridge_of_adj hadj).isBridgeCut_bridgeReachSet hadj).isTreeCut

/-- Graph isomorphism invariance of `SimpleGraph.IsTreeCut`. -/
theorem Iso.isTreeCut_image_iff (e : G ≃g H) :
    H.IsTreeCut (e '' S) (e u) (e v) ↔ G.IsTreeCut S u v := by
  rw [isTreeCut_iff_isBridgeCut, isTreeCut_iff_isBridgeCut, e.isBridgeCut_image_iff]

/-- Transport of a tree cut along a graph isomorphism `e : G ≃g H`. -/
theorem IsTreeCut.map_iso (h : G.IsTreeCut S u v) (e : G ≃g H) :
    H.IsTreeCut (e '' S) (e u) (e v) := e.isTreeCut_image_iff.mpr h

/-- Canonical isomorphism identifying `G.induce S` with `G.induce (G.bridgeReachSet u v)`. -/
def IsTreeCut.induceNegIso (h : G.IsTreeCut S u v) (hG : G.Preconnected) :
    G.induce S ≃g G.induce (G.bridgeReachSet u v) :=
  ⟨⟨fun x ↦ ⟨x.1, (h.bridgeReachSet_eq_of_preconnected hG).symm ▸ x.2⟩,
    fun y ↦ ⟨y.1, (h.bridgeReachSet_eq_of_preconnected hG) ▸ y.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, Iff.rfl⟩

@[simp] theorem IsTreeCut.induceNegIso_apply_val (h : G.IsTreeCut S u v) (hG : G.Preconnected)
    (x : S) : (h.induceNegIso hG x).1 = x.1 := rfl

@[simp] theorem IsTreeCut.induceNegIso_symm_apply_val (h : G.IsTreeCut S u v) (hG : G.Preconnected)
    (y : G.bridgeReachSet u v) : ((h.induceNegIso hG).symm y).1 = y.1 := rfl

/-- Canonical isomorphism identifying `G.induce Sᶜ` with `G.induce (G.bridgeReachSet v u)`. -/
def IsTreeCut.inducePosIso (h : G.IsTreeCut S u v) (hG : G.Preconnected) :
    G.induce Sᶜ ≃g G.induce (G.bridgeReachSet v u) :=
  ⟨⟨fun x ↦ ⟨x.1, (h.bridgeReachSet_swap_eq_of_preconnected hG).symm ▸ x.2⟩,
    fun y ↦ ⟨y.1, (h.bridgeReachSet_swap_eq_of_preconnected hG) ▸ y.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩, Iff.rfl⟩

@[simp] theorem IsTreeCut.inducePosIso_apply_val (h : G.IsTreeCut S u v) (hG : G.Preconnected)
    (x : (Sᶜ : Set V)) : (h.inducePosIso hG x).1 = x.1 := rfl

@[simp] theorem IsTreeCut.inducePosIso_symm_apply_val (h : G.IsTreeCut S u v) (hG : G.Preconnected)
    (y : G.bridgeReachSet v u) : ((h.inducePosIso hG).symm y).1 = y.1 := rfl

/-- The left side `S` of a tree cut in a tree `G` induces a tree. -/
theorem IsTreeCut.isTree_left (h : G.IsTreeCut S u v) (hG : G.IsTree) : (G.induce S).IsTree :=
  (h.induceNegIso hG.connected.preconnected).isTree_iff.mpr (hG.isTree_induce_bridgeReachSet u v)

/-- The right side `Sᶜ` of a tree cut in a tree `G` induces a tree. -/
theorem IsTreeCut.isTree_right (h : G.IsTreeCut S u v) (hG : G.IsTree) : (G.induce Sᶜ).IsTree :=
  h.symm.isTree_left hG

/-- Any edge other than `s(u, v)` cannot cross a tree cut `(S, u, v)`. -/
theorem IsTreeCut.mem_iff_of_adj_ne (h : G.IsTreeCut S u v) {x y : V} (hxy : G.Adj x y)
    (hne : s(x, y) ≠ s(u, v)) : x ∈ S ↔ y ∈ S :=
  ⟨fun hx ↦ by by_contra hy; exact hne (h.sym2_eq hxy (Or.inl ⟨hx, hy⟩)),
    fun hy ↦ by by_contra hx; exact hne (h.sym2_eq hxy (Or.inr ⟨hy, hx⟩))⟩

/-- Any walk avoiding `s(u, v)` stays on the same side of the tree cut `S`. -/
theorem IsTreeCut.mem_iff_of_walk_notMem_edges (h : G.IsTreeCut S u v) {a b : V} {p : G.Walk a b}
    (he : s(u, v) ∉ p.edges) : a ∈ S ↔ b ∈ S := by
  induction p with
  | nil => exact Iff.rfl
  | cons hadj _ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    exact (h.mem_iff_of_adj_ne hadj (Ne.symm he.1)).trans (ih he.2)

/-- No trail starting and ending in `S` traverses the unique crossing edge `s(u, v)`. -/
theorem IsTreeCut.notMem_edges_of_isTrail (h : G.IsTreeCut S u v) {a b : V} {p : G.Walk a b}
    (hp : p.IsTrail) (ha : a ∈ S) (hb : b ∈ S) : s(u, v) ∉ p.edges := by
  induction p with
  | nil => simp
  | @cons x y _ hadj _ ih =>
    rw [Walk.isTrail_cons] at hp; rw [Walk.edges_cons, List.mem_cons, not_or]
    have hne : s(u, v) ≠ s(x, y) := fun heq ↦ by
      have hye : y ∉ S := by
        rcases Sym2.eq_iff.mp heq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [h.v_notMem, (h.v_notMem ha).elim]
      exact hye ((h.mem_iff_of_walk_notMem_edges (heq ▸ hp.2)).mpr hb)
    exact ⟨hne, ih hp.1 ((h.mem_iff_of_adj_ne hadj (Ne.symm hne)).mp ha) hb⟩

/-- Every vertex on a trail starting and ending in `S` remains inside `S`. -/
theorem IsTreeCut.mem_of_mem_support_of_isTrail (h : G.IsTreeCut S u v) {a b z : V}
    {p : G.Walk a b} (hp : p.IsTrail) (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ p.support) : z ∈ S := by
  have he : s(u, v) ∉ p.edges := h.notMem_edges_of_isTrail hp ha hb
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
  | cons hadj _ ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at he
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih hp.of_cons ((h.mem_iff_of_adj_ne hadj (Ne.symm he.1)).mp ha) hb hz he.2

private theorem IsTreeCut.crossing_mem_support (h : G.IsTreeCut S u v) {a b : V} (p : G.Walk a b)
    (ha : a ∈ S) (hb : b ∉ S) : u ∈ p.support ∧ v ∈ p.support := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons _ y _ hadj q ih =>
    by_cases hy : y ∈ S
    · obtain ⟨hu, hv⟩ := ih hy hb; exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
    · obtain ⟨rfl, rfl⟩ := h.unique_crossing hadj ha hy
      exact ⟨Walk.start_mem_support _, List.mem_cons_of_mem _ q.start_mem_support⟩

/-- Exact characterization of preconnectedness for `G.induce F` relative to `G.IsTreeCut S u v`. -/
theorem IsTreeCut.preconnected_induce_iff {F : Set V} (h : G.IsTreeCut S u v) :
    (G.induce F).Preconnected ↔
      (G.induce (F ∩ S)).Preconnected ∧ (G.induce (F ∩ Sᶜ)).Preconnected ∧
        ((F ∩ S).Nonempty → (F ∩ Sᶜ).Nonempty → u ∈ F ∧ v ∈ F) := by
  classical
  have memF : ∀ {x y : F} (r : (G.induce F).Walk x y) (z : V),
      z ∈ (r.map (Embedding.induce F).toHom).support → z ∈ F := fun r z hz ↦ by
    rw [Walk.support_map] at hz; rcases List.mem_map.mp hz with ⟨w, _, rfl⟩; exact w.2
  have restrictSide : ∀ {S' : Set V} {u' v' : V}, G.IsTreeCut S' u' v' →
      (G.induce F).Preconnected → (G.induce (F ∩ S')).Preconnected := by
    intro S' u' v' h' hF ⟨a, haF, haS⟩ ⟨b, hbF, hbS⟩
    obtain ⟨p⟩ := hF ⟨a, haF⟩ ⟨b, hbF⟩
    let q := p.toPath.val.map (Embedding.induce F).toHom
    have hq_trail : q.IsTrail := (p.toPath.property.map Subtype.coe_injective).isTrail
    exact ⟨q.induce (F ∩ S') fun z hz ↦
      ⟨memF p.toPath.val z hz, h'.mem_of_mem_support_of_isTrail hq_trail haS hbS hz⟩⟩
  constructor
  · intro hF
    refine ⟨restrictSide h hF, restrictSide h.symm hF, fun ⟨a, haF, haS⟩ ⟨b, hbF, hbS⟩ ↦ ?_⟩
    obtain ⟨p⟩ := hF ⟨a, haF⟩ ⟨b, hbF⟩
    obtain ⟨hu, hv⟩ := h.crossing_mem_support (p.map (Embedding.induce F).toHom) haS hbS
    exact ⟨memF p u hu, memF p v hv⟩
  · rintro ⟨hL, hR, hcross⟩ ⟨a, haF⟩ ⟨b, hbF⟩
    let liftL := (G.induceHomOfLE (Set.inter_subset_left : F ∩ S ⊆ F)).toHom
    let liftR := (G.induceHomOfLE (Set.inter_subset_left : F ∩ Sᶜ ⊆ F)).toHom
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · exact (hL ⟨a, haF, ha⟩ ⟨b, hbF, hb⟩).map liftL
    · obtain ⟨huF, hvF⟩ := hcross ⟨a, haF, ha⟩ ⟨b, hbF, hb⟩
      have huv : (G.induce F).Adj ⟨u, huF⟩ ⟨v, hvF⟩ := h.adj
      exact ((hL ⟨a, haF, ha⟩ ⟨u, huF, h.u_mem⟩).map liftL).trans
        (huv.reachable.trans ((hR ⟨v, hvF, h.v_notMem⟩ ⟨b, hbF, hb⟩).map liftR))
    · obtain ⟨huF, hvF⟩ := hcross ⟨b, hbF, hb⟩ ⟨a, haF, ha⟩
      have hvu : (G.induce F).Adj ⟨v, hvF⟩ ⟨u, huF⟩ := h.adj.symm
      exact ((hR ⟨a, haF, ha⟩ ⟨v, hvF, h.v_notMem⟩).map liftR).trans
        (hvu.reachable.trans ((hL ⟨u, huF, h.u_mem⟩ ⟨b, hbF, hb⟩).map liftL))
    · exact (hR ⟨a, haF, ha⟩ ⟨b, hbF, hb⟩).map liftR

end TreeCut

/-! ### Tree Attachment (`SimpleGraph.attachTree`), Cut Gluing, and Leaves -/

section TreeAttachment
variable {I₁ I₂ J₁ J₂ : Type*}

/-- Disjoint-sum attachment `attachTree T₁ T₂ a b : SimpleGraph (I₁ ⊕ I₂)` joining two simple
graphs `T₁` and `T₂` by a single crossing edge between `Sum.inl a` and `Sum.inr b`. -/
def attachTree (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂) :
    SimpleGraph (I₁ ⊕ I₂) where
  Adj
    | .inl x, .inl y => T₁.Adj x y | .inr x, .inr y => T₂.Adj x y
    | .inl x, .inr y => x = a ∧ y = b | .inr x, .inl y => x = b ∧ y = a
  symm := ⟨fun x y h ↦ by cases x <;> cases y; exacts [h.symm, ⟨h.2, h.1⟩, ⟨h.2, h.1⟩, h.symm]⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

section AttachTreeAPI
variable (T₁ : SimpleGraph I₁) (T₂ : SimpleGraph I₂) (a : I₁) (b : I₂)

lemma attachTree_def (x y : I₁ ⊕ I₂) : (attachTree T₁ T₂ a b).Adj x y = match x, y with
    | .inl x₁, .inl y₁ => T₁.Adj x₁ y₁ | .inr x₂, .inr y₂ => T₂.Adj x₂ y₂
    | .inl x₁, .inr y₂ => x₁ = a ∧ y₂ = b | .inr x₂, .inl y₁ => x₂ = b ∧ y₁ = a := rfl

@[simp, grind =] lemma attachTree_adj (x y : I₁ ⊕ I₂) : (attachTree T₁ T₂ a b).Adj x y ↔
    match x, y with
    | .inl x₁, .inl y₁ => T₁.Adj x₁ y₁ | .inr x₂, .inr y₂ => T₂.Adj x₂ y₂
    | .inl x₁, .inr y₂ => x₁ = a ∧ y₂ = b | .inr x₂, .inl y₁ => x₂ = b ∧ y₁ = a := Iff.rfl

lemma attachTree_adj_inl_inl (x y : I₁) :
    (attachTree T₁ T₂ a b).Adj (.inl x) (.inl y) ↔ T₁.Adj x y := Iff.rfl

lemma attachTree_adj_inr_inr (x y : I₂) :
    (attachTree T₁ T₂ a b).Adj (.inr x) (.inr y) ↔ T₂.Adj x y := Iff.rfl

lemma attachTree_adj_inl_inr (x : I₁) (y : I₂) :
    (attachTree T₁ T₂ a b).Adj (.inl x) (.inr y) ↔ x = a ∧ y = b := Iff.rfl

lemma attachTree_adj_inr_inl (x : I₂) (y : I₁) :
    (attachTree T₁ T₂ a b).Adj (.inr x) (.inl y) ↔ x = b ∧ y = a := Iff.rfl

/-- Canonical homomorphism embedding `T₁` into the left summand of `attachTree T₁ T₂ a b`. -/
def attachTreeInlHom : T₁ →g attachTree T₁ T₂ a b := ⟨Sum.inl, fun h ↦ h⟩

@[simp, grind =] theorem attachTreeInlHom_apply (x : I₁) :
    attachTreeInlHom T₁ T₂ a b x = Sum.inl x := rfl

/-- Canonical homomorphism embedding `T₂` into the right summand of `attachTree T₁ T₂ a b`. -/
def attachTreeInrHom : T₂ →g attachTree T₁ T₂ a b := ⟨Sum.inr, fun h ↦ h⟩

@[simp, grind =] theorem attachTreeInrHom_apply (y : I₂) :
    attachTreeInrHom T₁ T₂ a b y = Sum.inr y := rfl

/-- Graph isomorphism identifying `(attachTree T₁ T₂ a b).induce (Set.range Sum.inl)` with `T₁`. -/
def attachTreeInduceInlIso : (attachTree T₁ T₂ a b).induce (Set.range Sum.inl) ≃g T₁ where
  toFun | ⟨.inl x, _⟩ => x | ⟨.inr _, h⟩ => absurd h (by simp)
  invFun x := ⟨.inl x, ⟨x, rfl⟩⟩
  left_inv | ⟨.inl _, _⟩ => rfl | ⟨.inr _, h⟩ => absurd h (by simp)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | _, hx⟩ ⟨_ | _, hy⟩
    exacts [Iff.rfl, absurd hy (by simp), absurd hx (by simp), absurd hx (by simp)]

@[simp] theorem attachTreeInduceInlIso_apply (x : I₁)
    (hx : Sum.inl x ∈ Set.range (Sum.inl : I₁ → I₁ ⊕ I₂)) :
    attachTreeInduceInlIso T₁ T₂ a b ⟨.inl x, hx⟩ = x := rfl

@[simp] theorem attachTreeInduceInlIso_symm_apply (x : I₁) :
    (attachTreeInduceInlIso T₁ T₂ a b).symm x = ⟨.inl x, ⟨x, rfl⟩⟩ := rfl

/-- Graph isomorphism identifying `(attachTree T₁ T₂ a b).induce (Set.range Sum.inr)` with `T₂`. -/
def attachTreeInduceInrIso : (attachTree T₁ T₂ a b).induce (Set.range Sum.inr) ≃g T₂ where
  toFun | ⟨.inr y, _⟩ => y | ⟨.inl _, h⟩ => absurd h (by simp)
  invFun y := ⟨.inr y, ⟨y, rfl⟩⟩
  left_inv | ⟨.inr _, _⟩ => rfl | ⟨.inl _, h⟩ => absurd h (by simp)
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨_ | _, hx⟩ ⟨_ | _, hy⟩
    exacts [absurd hx (by simp), absurd hx (by simp), absurd hy (by simp), Iff.rfl]

@[simp] theorem attachTreeInduceInrIso_apply (y : I₂)
    (hy : Sum.inr y ∈ Set.range (Sum.inr : I₂ → I₁ ⊕ I₂)) :
    attachTreeInduceInrIso T₁ T₂ a b ⟨.inr y, hy⟩ = y := rfl

@[simp] theorem attachTreeInduceInrIso_symm_apply (y : I₂) :
    (attachTreeInduceInrIso T₁ T₂ a b).symm y = ⟨.inr y, ⟨y, rfl⟩⟩ := rfl

/-- Symmetry isomorphism swapping the two summands of `attachTree`. -/
def attachTreeSymmIso : attachTree T₁ T₂ a b ≃g attachTree T₂ T₁ b a where
  toEquiv := Equiv.sumComm I₁ I₂
  map_rel_iff' := by rintro (x | x) (y | y) <;> simp [and_comm]

@[simp] theorem attachTreeSymmIso_inl (x : I₁) :
    attachTreeSymmIso T₁ T₂ a b (.inl x) = .inr x := rfl

@[simp] theorem attachTreeSymmIso_inr (y : I₂) :
    attachTreeSymmIso T₁ T₂ a b (.inr y) = .inl y := rfl

@[simp] theorem attachTreeSymmIso_symm_inl (y : I₂) :
    (attachTreeSymmIso T₁ T₂ a b).symm (.inl y) = .inr y := rfl

@[simp] theorem attachTreeSymmIso_symm_inr (x : I₁) :
    (attachTreeSymmIso T₁ T₂ a b).symm (.inr x) = .inl x := rfl

private lemma compl_range_inl : (Set.range (Sum.inl : I₁ → I₁ ⊕ I₂))ᶜ = Set.range Sum.inr := by
  ext (x | y) <;> simp

/-- The left summand `Set.range Sum.inl` is a tree cut of `attachTree T₁ T₂ a b`. -/
theorem isTreeCut_attachTree :
    (attachTree T₁ T₂ a b).IsTreeCut (Set.range Sum.inl) (.inl a) (.inr b) := by
  refine ⟨⟨a, rfl⟩, by simp, ⟨rfl, rfl⟩, fun x y hxy ⟨x₁, hx⟩ hy ↦ ?_⟩
  subst hx
  cases y with
  | inl y₁ => exact (hy ⟨y₁, rfl⟩).elim
  | inr y₂ => obtain ⟨rfl, rfl⟩ := (attachTree_adj_inl_inr T₁ T₂ a b x₁ y₂).mp hxy; exact ⟨rfl, rfl⟩

/-- The right summand `Set.range Sum.inr` is a tree cut of `attachTree T₁ T₂ a b`. -/
theorem isTreeCut_attachTree_inr :
    (attachTree T₁ T₂ a b).IsTreeCut (Set.range Sum.inr) (.inr b) (.inl a) := by
  simpa only [compl_range_inl] using (isTreeCut_attachTree T₁ T₂ a b).symm

/-- Exact preconnectedness characterization for induced subgraphs of `attachTree T₁ T₂ a b`. -/
theorem preconnected_induce_attachTree_iff (F : Set (I₁ ⊕ I₂)) :
    ((attachTree T₁ T₂ a b).induce F).Preconnected ↔
      (T₁.induce (Sum.inl ⁻¹' F)).Preconnected ∧ (T₂.induce (Sum.inr ⁻¹' F)).Preconnected ∧
      ((Sum.inl ⁻¹' F).Nonempty → (Sum.inr ⁻¹' F).Nonempty → Sum.inl a ∈ F ∧ Sum.inr b ∈ F) := by
  rw [(isTreeCut_attachTree T₁ T₂ a b).preconnected_induce_iff, compl_range_inl]
  have eL : T₁.induce (Sum.inl ⁻¹' F) ≃g (attachTree T₁ T₂ a b).induce (F ∩ Set.range Sum.inl) :=
    ⟨⟨fun x ↦ ⟨.inl x.1, x.2, x.1, rfl⟩,
      fun | ⟨.inl x, hxF, _⟩ => ⟨x, hxF⟩ | ⟨.inr _, _, h⟩ => absurd h (by simp),
      fun _ ↦ rfl, fun | ⟨.inl _, _, _⟩ => rfl | ⟨.inr _, _, h⟩ => absurd h (by simp)⟩, Iff.rfl⟩
  have eR : T₂.induce (Sum.inr ⁻¹' F) ≃g (attachTree T₁ T₂ a b).induce (F ∩ Set.range Sum.inr) :=
    ⟨⟨fun y ↦ ⟨.inr y.1, y.2, y.1, rfl⟩,
      fun | ⟨.inr y, hyF, _⟩ => ⟨y, hyF⟩ | ⟨.inl _, _, h⟩ => absurd h (by simp),
      fun _ ↦ rfl, fun | ⟨.inr _, _, _⟩ => rfl | ⟨.inl _, _, h⟩ => absurd h (by simp)⟩, Iff.rfl⟩
  have hneL : (F ∩ Set.range (Sum.inl : I₁ → I₁ ⊕ I₂)).Nonempty ↔ (Sum.inl ⁻¹' F).Nonempty :=
    ⟨fun ⟨_, hxF, x, hx⟩ ↦ by cases hx; exact ⟨x, hxF⟩, fun ⟨x, hxF⟩ ↦ ⟨.inl x, hxF, x, rfl⟩⟩
  have hneR : (F ∩ Set.range (Sum.inr : I₂ → I₁ ⊕ I₂)).Nonempty ↔ (Sum.inr ⁻¹' F).Nonempty :=
    ⟨fun ⟨_, hyF, y, hy⟩ ↦ by cases hy; exact ⟨y, hyF⟩, fun ⟨y, hyF⟩ ↦ ⟨.inr y, hyF, y, rfl⟩⟩
  rw [hneL, hneR, ← eL.preconnected_iff, ← eR.preconnected_iff]
end AttachTreeAPI

section AttachTreeCongr
variable {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} {T₁' : SimpleGraph J₁} {T₂' : SimpleGraph J₂}
  {a : I₁} {b : I₂} {a' : J₁} {b' : J₂}
  (e₁ : T₁ ≃g T₁') (e₂ : T₂ ≃g T₂') (ha : e₁ a = a') (hb : e₂ b = b')

/-- Functorial congruence isomorphism for `attachTree` preserving attachment vertices. -/
def attachTreeCongr : attachTree T₁ T₂ a b ≃g attachTree T₁' T₂' a' b' where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    subst ha hb; rintro (x | x) (y | y)
    · exact e₁.map_rel_iff
    · simp [e₁.injective.eq_iff, e₂.injective.eq_iff]
    · simp [e₁.injective.eq_iff, e₂.injective.eq_iff]
    · exact e₂.map_rel_iff

@[simp] theorem attachTreeCongr_inl (x : I₁) :
    attachTreeCongr e₁ e₂ ha hb (.inl x) = .inl (e₁ x) := rfl

@[simp] theorem attachTreeCongr_inr (y : I₂) :
    attachTreeCongr e₁ e₂ ha hb (.inr y) = .inr (e₂ y) := rfl

@[simp] theorem attachTreeCongr_symm_inl (x : J₁) :
    (attachTreeCongr e₁ e₂ ha hb).symm (.inl x) = .inl (e₁.symm x) := rfl

@[simp] theorem attachTreeCongr_symm_inr (y : J₂) :
    (attachTreeCongr e₁ e₂ ha hb).symm (.inr y) = .inr (e₂.symm y) := rfl
end AttachTreeCongr

/-- Attaching two trees `T₁` and `T₂` along an edge `(Sum.inl a, Sum.inr b)` yields a tree. -/
theorem isTree_attachTree {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂}
    (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (a : I₁) (b : I₂) : (attachTree T₁ T₂ a b).IsTree := by
  let G := attachTree T₁ T₂ a b
  have hconn : G.Connected := by
    refine (connected_iff _).mpr ⟨?_, ⟨.inl a⟩⟩
    have to_a : ∀ z : I₁ ⊕ I₂, G.Reachable (.inl a) z := by
      rintro (x | y)
      · exact (h₁.connected a x).map (attachTreeInlHom T₁ T₂ a b)
      · exact (Adj.reachable (by exact ⟨rfl, rfl⟩ : G.Adj (.inl a) (.inr b))).trans
          ((h₂.connected b y).map (attachTreeInrHom T₁ T₂ a b))
    exact fun z₁ z₂ ↦ (to_a z₁).symm.trans (to_a z₂)
  refine ⟨hconn, fun v c hc ↦ ?_⟩
  cases v with
  | inl x =>
    have hsupp : ∀ z ∈ c.support, z ∈ Set.range (Sum.inl : I₁ → I₁ ⊕ I₂) := fun z hz ↦
      (isTreeCut_attachTree T₁ T₂ a b).mem_of_mem_support_of_isTrail hc.isTrail ⟨x, rfl⟩ ⟨x, rfl⟩ hz
    exact h₁.isAcyclic ((c.induce _ hsupp).map (attachTreeInduceInlIso T₁ T₂ a b).toHom)
      ((Walk.IsCycle.of_map ((Walk.map_induce c hsupp).symm ▸ hc)).map
        (attachTreeInduceInlIso T₁ T₂ a b).injective)
  | inr y =>
    have hsupp : ∀ z ∈ c.support, z ∈ Set.range (Sum.inr : I₂ → I₁ ⊕ I₂) := fun z hz ↦
      (isTreeCut_attachTree_inr T₁ T₂ a b).mem_of_mem_support_of_isTrail
        hc.isTrail ⟨y, rfl⟩ ⟨y, rfl⟩ hz
    exact h₂.isAcyclic ((c.induce _ hsupp).map (attachTreeInduceInrIso T₁ T₂ a b).toHom)
      ((Walk.IsCycle.of_map ((Walk.map_induce c hsupp).symm ▸ hc)).map
        (attachTreeInduceInrIso T₁ T₂ a b).injective)

/-- `attachTree T₁ T₂ a b` is a tree if and only if both `T₁` and `T₂` are trees. -/
theorem isTree_attachTree_iff {T₁ : SimpleGraph I₁} {T₂ : SimpleGraph I₂} (a : I₁) (b : I₂) :
    (attachTree T₁ T₂ a b).IsTree ↔ T₁.IsTree ∧ T₂.IsTree :=
  ⟨fun h ↦ ⟨(attachTreeInduceInlIso T₁ T₂ a b).isTree_iff.mp
      ((isTreeCut_attachTree T₁ T₂ a b).isTree_left h),
    (attachTreeInduceInrIso T₁ T₂ a b).isTree_iff.mp
      ((isTreeCut_attachTree_inr T₁ T₂ a b).isTree_left h)⟩,
    fun ⟨h₁, h₂⟩ ↦ isTree_attachTree h₁ h₂ a b⟩
end TreeAttachment

section CutGluing
variable {V₁ V₂ : Type*}

section TreeCutIso
variable {G : SimpleGraph V₁} {S : Set V₁} {u v : V₁}

/-- Every tree cut `G.IsTreeCut S u v` canonically realizes `G` as the tree attachment of
`G.induce S` and `G.induce Sᶜ` along `(u, v)`. -/
noncomputable def IsTreeCut.attachTreeIso (h : G.IsTreeCut S u v) :
    attachTree (G.induce S) (G.induce Sᶜ) ⟨u, h.u_mem⟩ ⟨v, h.v_notMem⟩ ≃g G where
  toEquiv :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ by
        classical exact if hx : x ∈ S then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      left_inv := by
        rintro (⟨x, hx⟩ | ⟨y, hy⟩)
        · simp [hx]
        · simp [show y ∉ S from hy]
      right_inv := fun x ↦ by dsimp only; split_ifs <;> rfl }
  map_rel_iff' := by
    rintro (x | x) (y | y)
    · rfl
    · refine ⟨fun hxy ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.adj⟩
      obtain ⟨h1, h2⟩ := h.unique_crossing hxy x.2 y.2; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · refine ⟨fun hxy ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact h.adj.symm⟩
      obtain ⟨h1, h2⟩ := h.unique_crossing hxy.symm y.2 x.2; exact ⟨Subtype.ext h2, Subtype.ext h1⟩
    · rfl

@[simp, grind =] theorem IsTreeCut.attachTreeIso_inl (h : G.IsTreeCut S u v) (x : S) :
    h.attachTreeIso (.inl x) = x.1 := rfl

@[simp, grind =] theorem IsTreeCut.attachTreeIso_inr (h : G.IsTreeCut S u v) (y : (Sᶜ : Set V₁)) :
    h.attachTreeIso (.inr y) = y.1 := rfl

@[simp] theorem IsTreeCut.attachTreeIso_symm_of_mem (h : G.IsTreeCut S u v) {x : V₁} (hx : x ∈ S) :
    h.attachTreeIso.symm x = .inl ⟨x, hx⟩ := by apply h.attachTreeIso.injective; simp

@[simp] theorem IsTreeCut.attachTreeIso_symm_of_notMem (h : G.IsTreeCut S u v) {x : V₁}
    (hx : x ∉ S) : h.attachTreeIso.symm x = .inr ⟨x, hx⟩ := by
  apply h.attachTreeIso.injective; simp

/-- On a finite vertex type, the two sides of a tree cut sum to `Nat.card V₁`. -/
theorem IsTreeCut.card_add_card_compl [Finite V₁] (h : G.IsTreeCut S u v) :
    Nat.card S + Nat.card (Sᶜ : Set V₁) = Nat.card V₁ := by
  rw [← Nat.card_sum]; exact Nat.card_congr h.attachTreeIso.toEquiv

/-- On a finite vertex type, the left side of a tree cut has strictly fewer vertices than `V₁`. -/
theorem IsTreeCut.card_lt [Finite V₁] (h : G.IsTreeCut S u v) : Nat.card S < Nat.card V₁ := by
  have hsum := h.card_add_card_compl
  have hpos : 0 < Nat.card (Sᶜ : Set V₁) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨v, h.v_notMem⟩⟩, inferInstance⟩
  omega

/-- Gluing two trees across a unique crossing edge yields a tree. -/
theorem IsTreeCut.isTree_of_induce (h : G.IsTreeCut S u v) (hL : (G.induce S).IsTree)
    (hR : (G.induce Sᶜ).IsTree) : G.IsTree :=
  h.attachTreeIso.isTree_iff.mp (isTree_attachTree hL hR ⟨u, h.u_mem⟩ ⟨v, h.v_notMem⟩)

/-- For a tree cut `G.IsTreeCut S u v`, `G` is a tree iff `G.induce S` and `G.induce Sᶜ` are. -/
theorem IsTreeCut.isTree_iff_induce (h : G.IsTreeCut S u v) :
    G.IsTree ↔ (G.induce S).IsTree ∧ (G.induce Sᶜ).IsTree :=
  ⟨fun hG ↦ ⟨h.isTree_left hG, h.isTree_right hG⟩, fun ⟨hL, hR⟩ ↦ h.isTree_of_induce hL hR⟩
end TreeCutIso

/-- Canonical graph isomorphism reconstructing a tree `T` from the attachment of its two bridge
components `T.bridgeReachSet u v` and `T.bridgeReachSet v u` across an edge `u ~ v`. -/
noncomputable def IsTree.attachTreeCompIso {T : SimpleGraph V₁} (hT : T.IsTree) {u v : V₁}
    (hadj : T.Adj u v) :
    attachTree (T.induce (T.bridgeReachSet u v)) (T.induce (T.bridgeReachSet v u))
      ⟨u, T.self_mem_bridgeReachSet u v⟩ ⟨v, T.self_mem_bridgeReachSet v u⟩ ≃g T :=
  (attachTreeCongr Iso.refl
    ((hT.isTreeCut_bridgeReachSet hadj).inducePosIso hT.connected.preconnected).symm
    rfl (Subtype.ext rfl)).trans (hT.isTreeCut_bridgeReachSet hadj).attachTreeIso

@[simp, grind =] theorem IsTree.attachTreeCompIso_inl {T : SimpleGraph V₁} (hT : T.IsTree)
    {u v : V₁} (hadj : T.Adj u v) (x : T.bridgeReachSet u v) :
    hT.attachTreeCompIso hadj (.inl x) = x.1 := rfl

@[simp, grind =] theorem IsTree.attachTreeCompIso_inr {T : SimpleGraph V₁} (hT : T.IsTree)
    {u v : V₁} (hadj : T.Adj u v) (y : T.bridgeReachSet v u) :
    hT.attachTreeCompIso hadj (.inr y) = y.1 := rfl

@[simp] theorem IsTree.attachTreeCompIso_symm_of_mem_neg {T : SimpleGraph V₁} (hT : T.IsTree)
    {u v x : V₁} (hadj : T.Adj u v) (hx : x ∈ T.bridgeReachSet u v) :
    (hT.attachTreeCompIso hadj).symm x = .inl ⟨x, hx⟩ := by
  apply (hT.attachTreeCompIso hadj).injective; simp

@[simp] theorem IsTree.attachTreeCompIso_symm_of_mem_pos {T : SimpleGraph V₁} (hT : T.IsTree)
    {u v x : V₁} (hadj : T.Adj u v) (hx : x ∈ T.bridgeReachSet v u) :
    (hT.attachTreeCompIso hadj).symm x = .inr ⟨x, hx⟩ := by
  apply (hT.attachTreeCompIso hadj).injective; simp

section CutGlueIso
variable {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S₁ : Set V₁} {S₂ : Set V₂}
  {u₁ v₁ : V₁} {u₂ v₂ : V₂} (h₁ : G₁.IsTreeCut S₁ u₁ v₁) (h₂ : G₂.IsTreeCut S₂ u₂ v₂)
  (eL : G₁.induce S₁ ≃g G₂.induce S₂) (eR : G₁.induce S₁ᶜ ≃g G₂.induce S₂ᶜ)
  (hu : (eL ⟨u₁, h₁.u_mem⟩).1 = u₂) (hv : (eR ⟨v₁, h₁.v_notMem⟩).1 = v₂)

/-- Gluing graph isomorphisms across two tree cuts whose side isomorphisms match `u₁ ↦ u₂` and
`v₁ ↦ v₂`. -/
noncomputable def IsTreeCut.glueIso : G₁ ≃g G₂ :=
  (h₁.attachTreeIso.symm.trans
    (attachTreeCongr eL eR (Subtype.ext hu) (Subtype.ext hv))).trans h₂.attachTreeIso

@[simp] theorem IsTreeCut.glueIso_apply_of_mem {x : V₁} (hx : x ∈ S₁) :
    h₁.glueIso h₂ eL eR hu hv x = (eL ⟨x, hx⟩).1 := by simp [IsTreeCut.glueIso, hx]

@[simp] theorem IsTreeCut.glueIso_apply_of_notMem {x : V₁} (hx : x ∉ S₁) :
    h₁.glueIso h₂ eL eR hu hv x = (eR ⟨x, hx⟩).1 := by simp [IsTreeCut.glueIso, hx]

@[simp] theorem IsTreeCut.glueIso_symm_apply_of_mem {y : V₂} (hy : y ∈ S₂) :
    (h₁.glueIso h₂ eL eR hu hv).symm y = (eL.symm ⟨y, hy⟩).1 := by simp [IsTreeCut.glueIso, hy]

@[simp] theorem IsTreeCut.glueIso_symm_apply_of_notMem {y : V₂} (hy : y ∉ S₂) :
    (h₁.glueIso h₂ eL eR hu hv).symm y = (eR.symm ⟨y, hy⟩).1 := by simp [IsTreeCut.glueIso, hy]
end CutGlueIso

section TreeGlueEquiv
variable {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂} {u₁ v₁ : V₁} {u₂ v₂ : V₂}
  (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (hadj₁ : T₁.Adj u₁ v₁) (hadj₂ : T₂.Adj u₂ v₂)
  (eNeg : T₁.induce (T₁.bridgeReachSet u₁ v₁) ≃g T₂.induce (T₂.bridgeReachSet u₂ v₂))
  (ePos : T₁.induce (T₁.bridgeReachSet v₁ u₁) ≃g T₂.induce (T₂.bridgeReachSet v₂ u₂))
  (hu : (eNeg ⟨u₁, T₁.self_mem_bridgeReachSet u₁ v₁⟩).1 = u₂)
  (hv : (ePos ⟨v₁, T₁.self_mem_bridgeReachSet v₁ u₁⟩).1 = v₂)

/-- Gluing graph isomorphisms (or automorphisms when `T₁ = T₂`) across a bridge edge in two trees
given isomorphisms on the negative and positive bridge sides matching the bridge endpoints. -/
noncomputable def IsTree.glueEquiv : T₁ ≃g T₂ :=
  ((h₁.attachTreeCompIso hadj₁).symm.trans
    (attachTreeCongr eNeg ePos (Subtype.ext hu) (Subtype.ext hv))).trans
    (h₂.attachTreeCompIso hadj₂)

@[simp] theorem IsTree.glueEquiv_apply_neg {x : V₁} (hx : x ∈ T₁.bridgeReachSet u₁ v₁) :
    h₁.glueEquiv h₂ hadj₁ hadj₂ eNeg ePos hu hv x = (eNeg ⟨x, hx⟩).1 := by
  simp [IsTree.glueEquiv, hx]

@[simp] theorem IsTree.glueEquiv_apply_pos {x : V₁} (hx : x ∈ T₁.bridgeReachSet v₁ u₁) :
    h₁.glueEquiv h₂ hadj₁ hadj₂ eNeg ePos hu hv x = (ePos ⟨x, hx⟩).1 := by
  simp [IsTree.glueEquiv, hx]

@[simp] theorem IsTree.glueEquiv_symm_apply_neg {y : V₂} (hy : y ∈ T₂.bridgeReachSet u₂ v₂) :
    (h₁.glueEquiv h₂ hadj₁ hadj₂ eNeg ePos hu hv).symm y = (eNeg.symm ⟨y, hy⟩).1 := by
  simp [IsTree.glueEquiv, hy]

@[simp] theorem IsTree.glueEquiv_symm_apply_pos {y : V₂} (hy : y ∈ T₂.bridgeReachSet v₂ u₂) :
    (h₁.glueEquiv h₂ hadj₁ hadj₂ eNeg ePos hu hv).symm y = (ePos.symm ⟨y, hy⟩).1 := by
  simp [IsTree.glueEquiv, hy]
end TreeGlueEquiv

/-- Every finite nontrivial tree has a leaf (degree-`1` vertex) distinct from any root `r`. -/
theorem IsTree.exists_ne_root_and_degree_eq_one {V : Type*} [Finite V] [Nontrivial V]
    {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree) (r : V) :
    ∃ v : V, v ≠ r ∧ T.degree v = 1 := by
  obtain ⟨u, v, huv, hu, hv⟩ := hT.exists_ne_and_degree_eq_one
  by_cases hur : u = r
  · exact ⟨v, fun hvr ↦ huv (hur.trans hvr.symm), hv⟩
  · exact ⟨u, hur, hu⟩

/-- Every finite nontrivial tree rooted at `r` admits an oriented bridge edge `(u, v)` with
`r ∈ T.bridgeReachSet u v` whose far-side component `T.bridgeReachSet v u` is `{v}`. -/
theorem IsTree.exists_oriented_bridge_posComp_singleton {V : Type*} [Finite V] [Nontrivial V]
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ u v : V, T.Adj u v ∧ r ∈ T.bridgeReachSet u v ∧ T.bridgeReachSet v u = {v} := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hvr, hdeg⟩ := hT.exists_ne_root_and_degree_eq_one r
  obtain ⟨u, hvu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hsing : T.bridgeReachSet v u = {v} := bridgeReachSet_eq_singleton_of_forall_adj huniq
  have hr_notMem : r ∉ T.bridgeReachSet v u := by
    rw [hsing, Set.mem_singleton_iff]; exact Ne.symm hvr
  have hr_mem : r ∈ T.bridgeReachSet u v :=
    (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
      (hT.isBridge_of_adj hvu) r).mpr hr_notMem
  exact ⟨u, v, hvu.symm, hr_mem, hsing⟩
end CutGluing

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses
/-- Positive witness: in the nontrivial tree `pathGraph 2`, `{0}` is a tree cut for `(0, 1)`. -/
theorem pathGraph_two_isTreeCut_zero_one :
    (pathGraph 2).IsTreeCut ({0} : Set (Fin 2)) 0 1 := by
  refine ⟨rfl, by decide, by decide, fun x y _ hx hy ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hx hy; subst hx
  fin_cases y
  · exact (hy rfl).elim
  · exact ⟨rfl, rfl⟩

/-- Positive witness: in `pathGraph 3`, relative to root `0`, the edge `s(1, 2)` has negative
endpoint `1` and positive endpoint `2`. -/
theorem pathGraph_three_oriented_endpoints_witness :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph_add_one 2
    let he : s((1 : Fin 3), 2) ∈ (pathGraph 3).edgeSet := (pathGraph 3).mem_edgeSet.mpr (by decide)
    hT.negEndpoint 0 he = 1 ∧ hT.posEndpoint 0 he = 2 := by
  intro hT he
  have h01 : ((pathGraph 3).deleteEdges {s((1 : Fin 3), 2)}).Adj 0 1 :=
    deleteEdges_adj.mpr ⟨by decide, by decide⟩
  exact (hT.negEndpoint_posEndpoint_eq_iff 0 he).mpr
    ⟨rfl, mem_bridgeReachSet.mpr h01.symm.reachable⟩

/-- Positive witness: attaching two copies of `pathGraph 2` yields a tree on `Fin 2 ⊕ Fin 2`. -/
theorem isTree_attachTree_pathGraph_two :
    (attachTree (pathGraph 2) (pathGraph 2) (1 : Fin 2) (0 : Fin 2)).IsTree :=
  isTree_attachTree (isTree_pathGraph_add_one 1) (isTree_pathGraph_add_one 1) 1 0

/-- Negative witness: `cycleGraph 3` admits no tree cut separating `(0, 1)`. -/
theorem cycleGraph_three_not_exists_isTreeCut_zero_one :
    ¬∃ S : Set (Fin 3), (cycleGraph 3).IsTreeCut S 0 1 := by
  rintro ⟨S, hcut⟩; exact cycleGraph_three_not_exists_isBridgeCut_zero_one ⟨S, hcut.isBridgeCut⟩

/-- Negative witness: attaching `⊥ : SimpleGraph (Fin 2)` to `pathGraph 2` is not a tree. -/
theorem not_isTree_attachTree_bot_fin_two :
    ¬(attachTree (⊥ : SimpleGraph (Fin 2)) (pathGraph 2) (0 : Fin 2) (0 : Fin 2)).IsTree := by
  rw [isTree_attachTree_iff]; rintro ⟨hbot, -⟩
  obtain ⟨p⟩ := hbot.connected 0 1; cases p with | cons hadj _ => exact hadj
end Witnesses

end SimpleGraph
