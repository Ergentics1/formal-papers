module

public import PaperLib.Optimization.Combinatorial.Greedy
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide
public import TauCeti.Data.Sym.Crosses

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Graphic Matroids, Cut–Cycle Optimality, and Kruskal's Theorem

This module develops graphic matroids on arbitrary simple graphs, finite-graph rank and basis
cardinality formulas, fundamental cut–cycle duality and minimum spanning tree optimality, and
Kruskal's greedy algorithm on `SimpleGraph V`:

* **Graphic matroids**: `SimpleGraph.graphicMatroid` builds the finitary cycle matroid `M(G)` on
  `Sym2 V` with ground set `G.edgeSet` and acyclic edge subsets as independent sets, identifying
  bases with `SimpleGraph.IsSpanningForest` and `PaperLib.SimpleGraph.IsSpanningTree`.
* **Finite rank**: on finite vertex sets, acyclic `A` obeys `A.card + c(V, A) = |V|`, and every `F
  : Finset (Sym2 V)` obeys `G.graphicMatroid.finsetRk F + c(V, F ∩ E(G)) = |V|`.
* **Cut–cycle duality and MST optimality**: in any finite tree `H`, `s(x, y)` lies on the unique
  `u`–`v` path iff `s(u, v)` crosses `H.edgeSide x y`, yielding
  `SimpleGraph.spanning_tree_cut_cycle_optimality_tfae`.
* **Kruskal's greedy algorithm and witnesses**: `SimpleGraph.kruskalChain` and
  `SimpleGraph.kruskalFinset` adjoin edges joining distinct components, agree with
  `Matroid.greedyFinsetOn`, and optimize weights and costs, with witnesses on `Fin 3`.

## Main declarations

* `SimpleGraph.graphicMatroid`, `SimpleGraph.instFinitaryGraphicMatroid`,
  `SimpleGraph.IsSpanningForest`, `PaperLib.SimpleGraph.IsSpanningTree`,
  `SimpleGraph.graphicMatroid_isBase_iff`, `SimpleGraph.Connected.graphicMatroid_isBase_iff`.
* `SimpleGraph.card_add_card_connectedComponent_fromEdgeSet`,
  `SimpleGraph.finsetRk_graphicMatroid_add_card_connectedComponent`,
  `SimpleGraph.card_add_card_connectedComponent_of_graphicMatroid_isBase`,
  `SimpleGraph.Connected.finsetRk_graphicMatroid_edgeFinset`,
  `PaperLib.SimpleGraph.IsSpanningTree.card_eq`.
* `SimpleGraph.IsTree.mem_edges_iff_crosses_edgeSide`,
  `SimpleGraph.IsTree.fromEdgeSet_insert_sdiff_singleton`,
  `SimpleGraph.spanning_tree_cut_cycle_optimality_tfae`,
  `SimpleGraph.spanning_tree_min_cost_iff_cycle_optimality`,
  `SimpleGraph.spanning_tree_min_cost_iff_cut_optimality`,
  `SimpleGraph.spanning_tree_cycle_iff_cut_optimality`.
* `SimpleGraph.kruskalChain`, `SimpleGraph.kruskalFinset`,
  `SimpleGraph.kruskalFinset_eq_greedyFinsetOn`,
  `SimpleGraph.sum_le_sum_kruskalFinset_of_isSpanningForest`,
  `SimpleGraph.sum_le_sum_kruskalFinset_of_isAcyclic`,
  `SimpleGraph.sum_kruskalFinset_le_sum_of_isSpanningForest`,
  `SimpleGraph.Connected.kruskal_minimum_spanning_tree`.
-/

@[expose] public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

/-- `T` is a *spanning tree* of `G` if `T ⊆ G.edgeSet` and `(fromEdgeSet T).IsTree`. -/
def IsSpanningTree {V : Type*} (G : _root_.SimpleGraph V) (T : Set (Sym2 V)) : Prop :=
  T ⊆ G.edgeSet ∧ (_root_.SimpleGraph.fromEdgeSet T).IsTree

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### Finite forest identity and finite character of acyclicity -/

section ForestIdentity
variable {V : Type*}

private lemma fromEdgeSet_le_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : fromEdgeSet s ≤ G := G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hs)

/-- On `[Finite V]`, any finite loopless acyclic `A` satisfies `A.card + c(V, A) = Nat.card V`. -/
theorem card_add_card_connectedComponent_fromEdgeSet [Finite V] {A : Finset (Sym2 V)}
    (hdj : Disjoint (A : Set (Sym2 V)) Sym2.diagSet)
    (hA : (fromEdgeSet (A : Set (Sym2 V))).IsAcyclic) :
    A.card + Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent = Nat.card V := by
  have hnc : (fromEdgeSet (A : Set (Sym2 V))).edgeSet.ncard = A.card := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj, Set.ncard_coe_finset]
  rw [← hnc]; exact hA.ncard_edgeSet_add_card_connectedComponent

/-- `Fintype.card` version of `card_add_card_connectedComponent_fromEdgeSet`. -/
theorem card_add_card_connectedComponent_fromEdgeSet_fintype [Fintype V] {A : Finset (Sym2 V)}
    (hdj : Disjoint (A : Set (Sym2 V)) Sym2.diagSet)
    (hA : (fromEdgeSet (A : Set (Sym2 V))).IsAcyclic) :
    A.card + Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent = Fintype.card V := by
  rw [card_add_card_connectedComponent_fromEdgeSet hdj hA, Nat.card_eq_fintype_card]

/-- On `[Finite V]`, any finite acyclic `A ⊆ G.edgeSet` obeys `A.card + c(V, A) = Nat.card V`. -/
theorem card_add_card_connectedComponent_of_subset_edgeSet [Finite V] {G : SimpleGraph V}
    {A : Finset (Sym2 V)} (hAG : (A : Set (Sym2 V)) ⊆ G.edgeSet)
    (hA : (fromEdgeSet (A : Set (Sym2 V))).IsAcyclic) :
    A.card + Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent = Nat.card V :=
  card_add_card_connectedComponent_fromEdgeSet
    (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hAG he)) hA

/-- `Fintype.card` version of `card_add_card_connectedComponent_of_subset_edgeSet`. -/
theorem card_add_card_connectedComponent_of_subset_edgeSet_fintype [Fintype V] {G : SimpleGraph V}
    {A : Finset (Sym2 V)} (hAG : (A : Set (Sym2 V)) ⊆ G.edgeSet)
    (hA : (fromEdgeSet (A : Set (Sym2 V))).IsAcyclic) :
    A.card + Nat.card (fromEdgeSet (A : Set (Sym2 V))).ConnectedComponent = Fintype.card V := by
  rw [card_add_card_connectedComponent_of_subset_edgeSet hAG hA, Nat.card_eq_fintype_card]

/-- `fromEdgeSet F` is acyclic iff `fromEdgeSet J` is acyclic for every finite `J ⊆ F`. -/
theorem isAcyclic_fromEdgeSet_iff_forall_finite {F : Set (Sym2 V)} :
    (fromEdgeSet F).IsAcyclic ↔ ∀ J ⊆ F, J.Finite → (fromEdgeSet J).IsAcyclic := by
  refine ⟨fun h J hJF _ ↦ h.anti (fromEdgeSet_mono hJF), fun h v c hc ↦ ?_⟩
  have hsub : ∀ e ∈ c.edges, e ∈ F \ Sym2.diagSet := fun e he ↦ by
    simpa only [edgeSet_fromEdgeSet] using c.edges_subset_edgeSet he
  have hJ : ∀ e ∈ c.edges, e ∈ (fromEdgeSet {e | e ∈ c.edges}).edgeSet := fun e he ↦ by
    rw [edgeSet_fromEdgeSet]; exact ⟨he, (hsub e he).2⟩
  exact h {e | e ∈ c.edges} (fun e he ↦ (hsub e he).1) c.edges.finite_toSet
    (c.transfer _ hJ) (hc.transfer hJ)
end ForestIdentity

/-! ### The graphic matroid on an arbitrary simple graph and its bases -/

section GraphicMatroid
variable {V : Type*}

private lemma maximal_subset_edgeSet_isAcyclic_iff_reachable_eq {G : SimpleGraph V}
    {T : Set (Sym2 V)} : Maximal (fun F ↦ F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic) T ↔
      T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ (fromEdgeSet T).Reachable = G.Reachable := by
  refine ⟨fun h ↦ ⟨h.prop.1, h.prop.2, ?_⟩, fun ⟨hTG, hT, hr⟩ ↦ ⟨⟨hTG, hT⟩, fun F hF hTF ↦ ?_⟩⟩
  · refine (maximal_isAcyclic_iff_reachable_eq (fromEdgeSet_le_of_subset h.prop.1) h.prop.2).mp
      ⟨⟨fromEdgeSet_le_of_subset h.prop.1, h.prop.2⟩, fun H hH hTH ↦ ?_⟩
    have hHT := h.le_of_ge ⟨edgeSet_mono hH.1, by simpa only [fromEdgeSet_edgeSet] using hH.2⟩
      (edgeSet_fromEdgeSet_of_subset h.prop.1 ▸ edgeSet_mono hTH)
    rw [← fromEdgeSet_edgeSet (G := H)]; exact fromEdgeSet_mono hHT
  · have hmax := (maximal_isAcyclic_iff_reachable_eq (fromEdgeSet_le_of_subset hTG) hT).mpr hr
    have hle := hmax.le_of_ge ⟨fromEdgeSet_le_of_subset hF.1, hF.2⟩ (fromEdgeSet_mono hTF)
    rw [← edgeSet_fromEdgeSet_of_subset hF.1, ← edgeSet_fromEdgeSet_of_subset hTG]
    exact edgeSet_mono hle

/-- Any non-maximal acyclic `I ⊆ G.edgeSet` can be augmented from any maximal acyclic `B`. -/
theorem exists_mem_sdiff_insert_isAcyclic_of_not_maximal (G : SimpleGraph V)
    ⦃I B : Set (Sym2 V)⦄ (hI : I ⊆ G.edgeSet ∧ (fromEdgeSet I).IsAcyclic)
    (hInot : ¬ Maximal (fun F ↦ F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic) I)
    (hB : Maximal (fun F ↦ F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic) B) :
    ∃ e ∈ B \ I, insert e I ⊆ G.edgeSet ∧ (fromEdgeSet (insert e I)).IsAcyclic := by
  have hBr := (maximal_subset_edgeSet_isAcyclic_iff_reachable_eq.mp hB).2.2
  have hIr : (fromEdgeSet I).Reachable ≠ G.Reachable := fun h ↦
    hInot (maximal_subset_edgeSet_isAcyclic_iff_reachable_eq.mpr ⟨hI.1, hI.2, h⟩)
  have hex : ∃ u v : V, (fromEdgeSet B).Reachable u v ∧ ¬ (fromEdgeSet I).Reachable u v := by
    by_contra! hall; apply hIr; ext u v
    exact ⟨fun h ↦ h.mono (fromEdgeSet_le_of_subset hI.1), fun h ↦ hall u v (hBr.symm ▸ h)⟩
  obtain ⟨u, v, ⟨p⟩, hnotR⟩ := hex
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | (fromEdgeSet I).Reachable u x} .rfl hnotR
  have heB : d.edge ∈ B := by
    have hm := d.edge_mem; rwa [edgeSet_fromEdgeSet_of_subset hB.prop.1] at hm
  have hnotR_d : ¬ (fromEdgeSet I).Reachable d.fst d.snd := fun hr ↦ hd2 (hd1.trans hr)
  have heI : d.edge ∉ I := fun hmem ↦ hnotR_d (Adj.reachable (by
    rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hI.1]; exact hmem))
  refine ⟨d.edge, ⟨heB, heI⟩, Set.insert_subset (hB.prop.1 heB) hI.1, ?_⟩
  change (fromEdgeSet (insert s(d.fst, d.snd) I)).IsAcyclic
  rw [Set.insert_eq, fromEdgeSet_union, sup_comm]
  exact hI.2.sup_edge_of_not_reachable hnotR_d

/-- The *graphic* (*cycle*) *matroid* `M(G)` of an arbitrary `G : SimpleGraph V` on `Sym2 V`. -/
def graphicMatroid (G : SimpleGraph V) : Matroid (Sym2 V) :=
  (IndepMatroid.ofFinitary G.edgeSet (fun F ↦ F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic)
    ⟨Set.empty_subset _, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.anti (fromEdgeSet_mono hIJ)⟩)
    G.exists_mem_sdiff_insert_isAcyclic_of_not_maximal
    (fun I h ↦ ⟨fun e he ↦ (h {e} (Set.singleton_subset_iff.mpr he) (Set.finite_singleton e)).1 rfl,
      isAcyclic_fromEdgeSet_iff_forall_finite.mpr fun J hJI hJfin ↦ (h J hJI hJfin).2⟩)
    (fun _ h ↦ h.1)).matroid

/-- Definitional formula for `SimpleGraph.graphicMatroid`. -/
theorem graphicMatroid_def (G : SimpleGraph V) : G.graphicMatroid =
    (IndepMatroid.ofFinitary G.edgeSet (fun F ↦ F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic)
      ⟨Set.empty_subset _, by simp⟩
    (fun _ _ hJ hIJ ↦ ⟨hIJ.trans hJ.1, hJ.2.anti (fromEdgeSet_mono hIJ)⟩)
      G.exists_mem_sdiff_insert_isAcyclic_of_not_maximal
      (fun I h ↦ ⟨fun e he ↦
        (h {e} (Set.singleton_subset_iff.mpr he) (Set.finite_singleton e)).1 rfl,
        isAcyclic_fromEdgeSet_iff_forall_finite.mpr fun J hJI hJfin ↦ (h J hJI hJfin).2⟩)
      (fun _ h ↦ h.1)).matroid := rfl

/-- The ground set of `G.graphicMatroid` is `G.edgeSet`. -/
@[simp, grind =] theorem graphicMatroid_ground (G : SimpleGraph V) :
    G.graphicMatroid.E = G.edgeSet := rfl

/-- An edge set `F` is independent in `G.graphicMatroid` iff `F ⊆ G.edgeSet` and `fromEdgeSet F` is
acyclic. -/
@[simp, grind =] theorem graphicMatroid_indep_iff (G : SimpleGraph V) {F : Set (Sym2 V)} :
    G.graphicMatroid.Indep F ↔ F ⊆ G.edgeSet ∧ (fromEdgeSet F).IsAcyclic := Iff.rfl

/-- The graphic matroid of any simple graph is finitary. -/
instance instFinitaryGraphicMatroid (G : SimpleGraph V) : Matroid.Finitary G.graphicMatroid := by
  rw [graphicMatroid_def]; infer_instance

/-- Finite-subset characterization of independence in `G.graphicMatroid` via `Set.Finite`. -/
theorem graphicMatroid_indep_iff_forall_finite (G : SimpleGraph V) {F : Set (Sym2 V)} :
    G.graphicMatroid.Indep F ↔ ∀ J ⊆ F, J.Finite → G.graphicMatroid.Indep J :=
  Matroid.indep_iff_forall_finite_subset_indep

/-- `Finset` characterization of independence in `G.graphicMatroid`. -/
theorem graphicMatroid_indep_iff_forall_finset (G : SimpleGraph V) {F : Set (Sym2 V)} :
    G.graphicMatroid.Indep F ↔
      ∀ A : Finset (Sym2 V), (A : Set _) ⊆ F → G.graphicMatroid.Indep A := by
  rw [graphicMatroid_indep_iff_forall_finite]
  exact ⟨fun h A hAF ↦ h A hAF A.finite_toSet, fun h J hJF hJfin ↦ by
    simpa only [hJfin.coe_toFinset] using h hJfin.toFinset (by simpa using hJF)⟩

/-- `T` is a *maximal spanning forest* of `G` if `T ⊆ G.edgeSet`, `fromEdgeSet T` is acyclic, and
`(fromEdgeSet T).Reachable = G.Reachable`. -/
def IsSpanningForest (G : SimpleGraph V) (T : Set (Sym2 V)) : Prop :=
  T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ (fromEdgeSet T).Reachable = G.Reachable

/-- Definitional equality for `SimpleGraph.IsSpanningForest`. -/
theorem isSpanningForest_def (G : SimpleGraph V) (T : Set (Sym2 V)) : G.IsSpanningForest T =
    (T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ (fromEdgeSet T).Reachable = G.Reachable) := rfl

/-- Characterization of `G.IsSpanningForest T` via edge inclusion, acyclicity, and reachability. -/
@[simp, grind =] theorem isSpanningForest_iff {G : SimpleGraph V} {T : Set (Sym2 V)} :
    G.IsSpanningForest T ↔
      T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ (fromEdgeSet T).Reachable = G.Reachable := Iff.rfl

/-- Definitional equality for `PaperLib.SimpleGraph.IsSpanningTree`. -/
theorem isSpanningTree_def (G : SimpleGraph V) (T : Set (Sym2 V)) :
    IsSpanningTree G T = (T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree) := rfl

/-- Characterization of `PaperLib.SimpleGraph.IsSpanningTree G T` as edge inclusion together with
`IsTree`. -/
@[simp, grind =] theorem isSpanningTree_iff {G : SimpleGraph V} {T : Set (Sym2 V)} :
    IsSpanningTree G T ↔ T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree := Iff.rfl

end GraphicMatroid
end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Any graph admitting a spanning tree is connected. -/
theorem IsSpanningTree.connected_graph {V : Type*} {G : _root_.SimpleGraph V} {T : Set (Sym2 V)}
    (hT : IsSpanningTree G T) : G.Connected :=
  hT.2.connected.mono (fromEdgeSet_le_of_subset hT.1)

/-- Every spanning tree of `G` is a maximal spanning forest of `G`. -/
theorem IsSpanningTree.isSpanningForest {V : Type*} {G : _root_.SimpleGraph V} {T : Set (Sym2 V)}
    (hT : IsSpanningTree G T) : G.IsSpanningForest T := by
  refine ⟨hT.1, hT.2.isAcyclic, ?_⟩
  rw [(preconnected_iff_reachable_eq_top _).mp hT.2.connected.preconnected,
    (preconnected_iff_reachable_eq_top G).mp hT.connected_graph.preconnected]

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph

section GraphicMatroid
variable {V : Type*}

/-- Bases of `G.graphicMatroid` are the acyclic `T ⊆ G.edgeSet` preserving `Reachable`. -/
@[simp, grind =] theorem graphicMatroid_isBase_iff (G : SimpleGraph V) {T : Set (Sym2 V)} :
    G.graphicMatroid.IsBase T ↔
      T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧ (fromEdgeSet T).Reachable = G.Reachable :=
  maximal_subset_edgeSet_isAcyclic_iff_reachable_eq

/-- `T` is a basis of `G.graphicMatroid` iff `G.IsSpanningForest T`. -/
theorem graphicMatroid_isBase_iff_isSpanningForest (G : SimpleGraph V) {T : Set (Sym2 V)} :
    G.graphicMatroid.IsBase T ↔ G.IsSpanningForest T :=
  (graphicMatroid_isBase_iff G).trans isSpanningForest_iff.symm

/-- Endpoint-reachability characterization of bases of `G.graphicMatroid`. -/
theorem graphicMatroid_isBase_iff_forall_adj_reachable (G : SimpleGraph V) {T : Set (Sym2 V)} :
    G.graphicMatroid.IsBase T ↔ T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsAcyclic ∧
      ∀ ⦃u v : V⦄, G.Adj u v → (fromEdgeSet T).Reachable u v := by
  rw [graphicMatroid_isBase_iff]
  refine ⟨fun ⟨hTG, hA, hr⟩ ↦ ⟨hTG, hA, fun _ _ hadj ↦ hr.symm ▸ hadj.reachable⟩,
    fun ⟨hTG, hA, hall⟩ ↦ ⟨hTG, hA, ?_⟩⟩
  have hwalk : ∀ u v : V, G.Walk u v → (fromEdgeSet T).Reachable u v := fun u v w ↦ by
    induction w with | nil => rfl | cons hadj _ ih => exact (hall hadj).trans ih
  ext u v; exact ⟨fun hr ↦ hr.mono (fromEdgeSet_le_of_subset hTG), fun ⟨w⟩ ↦ hwalk u v w⟩

/-- Unique-path characterization of bases of `G.graphicMatroid`. -/
theorem graphicMatroid_isBase_iff_forall_adj_existsUnique_path (G : SimpleGraph V)
    {T : Set (Sym2 V)} : G.graphicMatroid.IsBase T ↔
      T ⊆ G.edgeSet ∧ ∀ ⦃u v : V⦄, G.Adj u v → ∃! p : (fromEdgeSet T).Walk u v, p.IsPath := by
  classical
  rw [graphicMatroid_isBase_iff_forall_adj_reachable]
  refine ⟨fun ⟨hTG, hT, hall⟩ ↦ ⟨hTG, fun u v hadj ↦ ?_⟩, fun ⟨hTG, huniq⟩ ↦
    ⟨hTG, ?_, fun _ _ hadj ↦ let ⟨p, _, _⟩ := huniq hadj; p.reachable⟩⟩
  · obtain ⟨w⟩ := hall hadj
    exact ⟨w.toPath.val, w.toPath.property, fun p hp ↦
      Subtype.ext_iff.mp ((hT.subsingleton_path u v).elim ⟨p, hp⟩ w.toPath)⟩
  · intro w c hc; have hadjT : (fromEdgeSet T).Adj w c.snd := c.adj_snd hc.not_nil
    obtain ⟨p, -, hpuniq⟩ := huniq (fromEdgeSet_le_of_subset hTG hadjT.symm)
    have hlen := congrArg Walk.length ((hpuniq c.tail hc.isPath_tail).trans
      (hpuniq (Walk.cons hadjT.symm Walk.nil) (Walk.IsPath.of_adj hadjT.symm)).symm)
    have h3 := hc.three_le_length; have htl := c.length_tail_add_one hc.not_nil
    simp only [Walk.length_cons, Walk.length_nil] at hlen; omega

/-- When `G` is connected, maximal spanning forests of `G` coincide with spanning trees of `G`. -/
theorem Connected.isSpanningForest_iff_isSpanningTree {G : SimpleGraph V} (hG : G.Connected)
    {T : Set (Sym2 V)} : G.IsSpanningForest T ↔ IsSpanningTree G T := by
  have := hG.nonempty
  refine ⟨fun ⟨hTG, hA, hr⟩ ↦ ⟨hTG, ⟨Connected.mk ?_, hA⟩⟩, IsSpanningTree.isSpanningForest⟩
  rw [preconnected_iff_reachable_eq_top, hr, ← preconnected_iff_reachable_eq_top]
  exact hG.preconnected

/-- When `G` is connected, bases of `G.graphicMatroid` are precisely spanning trees of `G`. -/
theorem Connected.graphicMatroid_isBase_iff_isSpanningTree {G : SimpleGraph V} (hG : G.Connected)
    {T : Set (Sym2 V)} : G.graphicMatroid.IsBase T ↔ IsSpanningTree G T :=
  G.graphicMatroid_isBase_iff_isSpanningForest.trans hG.isSpanningForest_iff_isSpanningTree

/-- When `G` is connected, `G.graphicMatroid.IsBase T` holds iff `T ⊆ G.edgeSet` and `IsTree`. -/
theorem Connected.graphicMatroid_isBase_iff {G : SimpleGraph V} (hG : G.Connected)
    {T : Set (Sym2 V)} : G.graphicMatroid.IsBase T ↔ T ⊆ G.edgeSet ∧ (fromEdgeSet T).IsTree :=
  hG.graphicMatroid_isBase_iff_isSpanningTree.trans isSpanningTree_iff
end GraphicMatroid

/-! ### Finite-graph rank formula and basis cardinalities -/

section GraphicMatroidRank
variable {V : Type*}

/-- **Finite-Graph Rank Formula**: on `[Finite V]` (including empty `V`), for every
`F : Finset (Sym2 V)`, `G.graphicMatroid.finsetRk F + c(V, F ∩ E(G)) = Nat.card V`. -/
theorem finsetRk_graphicMatroid_add_card_connectedComponent [Finite V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) :
    G.graphicMatroid.finsetRk F +
      Nat.card (fromEdgeSet ((F : Set (Sym2 V)) ∩ G.edgeSet)).ConnectedComponent = Nat.card V := by
  classical
  let H : SimpleGraph V := fromEdgeSet ((F : Set (Sym2 V)) ∩ G.edgeSet)
  have hHedge : H.edgeSet = (F : Set _) ∩ G.edgeSet :=
    edgeSet_fromEdgeSet_of_subset Set.inter_subset_right
  obtain ⟨B, hB⟩ := G.graphicMatroid.exists_isBasis' (F : Set (Sym2 V))
  have hBfin : B.Finite := F.finite_toSet.subset hB.subset
  let B₀ : Finset (Sym2 V) := hBfin.toFinset
  have hB₀ : (B₀ : Set (Sym2 V)) = B := hBfin.coe_toFinset
  have hB₀_basis : G.graphicMatroid.IsBasis' (B₀ : Set _) (F : Set _) := hB₀.symm ▸ hB
  have hBi := G.graphicMatroid_indep_iff.mp hB.indep
  have hBH : H.graphicMatroid.IsBase B := H.graphicMatroid.isBase_iff_maximal_indep.mpr
    ⟨H.graphicMatroid_indep_iff.mpr ⟨hHedge ▸ Set.subset_inter hB.subset hBi.1, hBi.2⟩,
      fun J hJ hBJ ↦ by
        rw [H.graphicMatroid_indep_iff, hHedge, Set.subset_inter_iff] at hJ
        exact (hB.eq_of_subset_indep ⟨hJ.1.2, hJ.2⟩ hBJ hJ.1.1).symm.subset⟩
  rw [hB₀_basis.finsetRk_eq_card,
    ← Nat.card_congr ((fromEdgeSet B).connectedComponentEquivOfReachableEq
      (H.graphicMatroid_isBase_iff.mp hBH).2.2), ← hB₀]
  exact card_add_card_connectedComponent_of_subset_edgeSet (hB₀.symm ▸ hBi.1) (hB₀.symm ▸ hBi.2)

/-- Subtraction form of `finsetRk_graphicMatroid_add_card_connectedComponent`. -/
theorem finsetRk_graphicMatroid_eq_sub_card_connectedComponent [Finite V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) : G.graphicMatroid.finsetRk F =
      Nat.card V - Nat.card (fromEdgeSet ((F : Set (Sym2 V)) ∩ G.edgeSet)).ConnectedComponent :=
  Nat.eq_sub_of_add_eq (G.finsetRk_graphicMatroid_add_card_connectedComponent F)

/-- `Fintype.card` version of `finsetRk_graphicMatroid_add_card_connectedComponent`. -/
theorem finsetRk_graphicMatroid_add_card_connectedComponent_fintype [Fintype V] (G : SimpleGraph V)
    (F : Finset (Sym2 V)) : G.graphicMatroid.finsetRk F +
      Nat.card (fromEdgeSet ((F : Set (Sym2 V)) ∩ G.edgeSet)).ConnectedComponent =
        Fintype.card V := by
  rw [G.finsetRk_graphicMatroid_add_card_connectedComponent F, Nat.card_eq_fintype_card]

/-- Rank identity for `F ⊆ G.edgeSet` on `[Finite V]`. -/
theorem finsetRk_graphicMatroid_add_card_connectedComponent_of_subset [Finite V]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.graphicMatroid.finsetRk F + Nat.card (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent =
      Nat.card V := by
  simpa only [Set.inter_eq_self_of_subset_left hF] using
    G.finsetRk_graphicMatroid_add_card_connectedComponent F

/-- `Fintype.card` version of `finsetRk_graphicMatroid_add_card_connectedComponent_of_subset`. -/
theorem finsetRk_graphicMatroid_add_card_connectedComponent_of_subset_fintype [Fintype V]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : (F : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.graphicMatroid.finsetRk F + Nat.card (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent =
      Fintype.card V := by
  rw [finsetRk_graphicMatroid_add_card_connectedComponent_of_subset hF, Nat.card_eq_fintype_card]

/-- Every finite basis `T` of `G.graphicMatroid` satisfies `T.card + c(V, G) = Nat.card V`. -/
theorem card_add_card_connectedComponent_of_graphicMatroid_isBase [Finite V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : G.graphicMatroid.IsBase T) :
    T.card + Nat.card G.ConnectedComponent = Nat.card V := by
  obtain ⟨hTG, hA, hreach⟩ := G.graphicMatroid_isBase_iff.mp hT
  rw [← Nat.card_congr ((fromEdgeSet (T : Set _)).connectedComponentEquivOfReachableEq hreach)]
  exact card_add_card_connectedComponent_of_subset_edgeSet hTG hA

/-- Every finite basis `T` of `G.graphicMatroid` has size `Nat.card V - c(V, G)`. -/
theorem card_of_graphicMatroid_isBase [Finite V] {G : SimpleGraph V} {T : Finset (Sym2 V)}
    (hT : G.graphicMatroid.IsBase T) : T.card = Nat.card V - Nat.card G.ConnectedComponent :=
  Nat.eq_sub_of_add_eq (card_add_card_connectedComponent_of_graphicMatroid_isBase hT)

/-- For connected `G` on `[Fintype V]`, `G.graphicMatroid.finsetRk G.edgeFinset + 1 = |V|`. -/
theorem Connected.finsetRk_graphicMatroid_edgeFinset_add_one [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) :
    G.graphicMatroid.finsetRk G.edgeFinset + 1 = Fintype.card V := by
  have hsub : (G.edgeFinset : Set (Sym2 V)) ⊆ G.edgeSet := by simp
  simpa only [coe_edgeFinset, fromEdgeSet_edgeSet, card_connectedComponent_eq_one_iff.mpr hG]
    using finsetRk_graphicMatroid_add_card_connectedComponent_of_subset_fintype hsub

/-- For connected `G` on `[Fintype V]`, `G.graphicMatroid.finsetRk G.edgeFinset = |V| - 1`. -/
theorem Connected.finsetRk_graphicMatroid_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) :
    G.graphicMatroid.finsetRk G.edgeFinset = Fintype.card V - 1 :=
  Nat.eq_sub_of_add_eq hG.finsetRk_graphicMatroid_edgeFinset_add_one

/-- For connected `G` on `[Fintype V]`, every basis `T` satisfies `T.card + 1 = Fintype.card V`. -/
theorem Connected.card_add_one_of_graphicMatroid_isBase [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {T : Finset (Sym2 V)} (hT : G.graphicMatroid.IsBase T) :
    T.card + 1 = Fintype.card V := by
  have hc := card_add_card_connectedComponent_of_graphicMatroid_isBase hT
  rwa [card_connectedComponent_eq_one_iff.mpr hG, Nat.card_eq_fintype_card] at hc

/-- For connected `G` on `[Fintype V]`, every basis `T` has size `Fintype.card V - 1`. -/
theorem Connected.card_of_graphicMatroid_isBase [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {T : Finset (Sym2 V)} (hT : G.graphicMatroid.IsBase T) :
    T.card = Fintype.card V - 1 :=
  Nat.eq_sub_of_add_eq (hG.card_add_one_of_graphicMatroid_isBase hT)

end GraphicMatroidRank
end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Every finite spanning tree `T` of `G` on `[Fintype V]` satisfies `T.card + 1 = |V|`. -/
theorem IsSpanningTree.card_add_one {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) : T.card + 1 = Fintype.card V :=
  hT.connected_graph.card_add_one_of_graphicMatroid_isBase
    (hT.connected_graph.graphicMatroid_isBase_iff_isSpanningTree.mpr hT)

/-- Every finite spanning tree `T` of `G` on `[Fintype V]` has size `Fintype.card V - 1`. -/
theorem IsSpanningTree.card_eq {V : Type*} [Fintype V] {G : _root_.SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) : T.card = Fintype.card V - 1 :=
  Nat.eq_sub_of_add_eq hT.card_add_one

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### Cut–cycle duality, tree exchange, and MST optimality characterizations -/

section CutCycleExchange
variable {V K : Type*}

/-- **Fundamental Cut–Cycle Duality**: in a tree `H` on `[Fintype V]`, for `H.Adj x y` and any
path `p : H.Walk u v`, `s(x, y) ∈ p.edges ↔ s(u, v).Crosses (H.edgeSide x y : Set V)`. -/
theorem IsTree.mem_edges_iff_crosses_edgeSide [Fintype V] {H : SimpleGraph V} (hH : H.IsTree)
    {x y u v : V} (hxy : H.Adj x y) {p : H.Walk u v} (hp : p.IsPath) :
    s(x, y) ∈ p.edges ↔ s(u, v).Crosses (H.edgeSide x y) := by
  classical
  have hbr : H.IsBridge s(x, y) := isAcyclic_iff_forall_adj_isBridge.mp hH.isAcyclic hxy
  have hcompl : (H.edgeSide x y)ᶜ = H.edgeSide y x := hbr.compl_edgeSide hH.connected.preconnected
  by_cases hu : u ∈ H.edgeSide x y
  · rw [hp.mem_edges_iff_notMem_edgeSide hH.isAcyclic hu, Sym2.crosses_mk_iff]; simp [hu]
  · have hu' : u ∈ H.edgeSide y x := hcompl ▸ Finset.mem_compl.mpr hu
    have hv_iff : v ∉ H.edgeSide y x ↔ v ∈ H.edgeSide x y := by
      rw [← hcompl, Finset.mem_compl, not_not]
    rw [Sym2.eq_swap (a := x), hp.mem_edges_iff_notMem_edgeSide hH.isAcyclic hu', hv_iff,
      Sym2.crosses_mk_iff]; simp [hu]

/-- Among edges of a tree `H` on `[Fintype V]`, only `s(x, y)` crosses `H.edgeSide x y`. -/
theorem IsTree.mem_and_crosses_edgeSide_iff_eq [Fintype V] {H : SimpleGraph V} (hH : H.IsTree)
    {x y : V} (hxy : H.Adj x y) {e : Sym2 V} (he : e ∈ H.edgeSet) :
    e.Crosses (H.edgeSide x y) ↔ e = s(x, y) := by
  induction e using Sym2.inductionOn with | _ u v =>
    rw [← hH.mem_edges_iff_crosses_edgeSide hxy (Walk.IsPath.of_adj (H.mem_edgeSet.mp he))]
    simp [Eq.comm]

/-- **Fundamental Cycle/Path Tree Exchange**: replacing `f ∈ p.edges` on a tree path between `u`
and `v` by `s(u, v) ∉ T` (`u ≠ v`) preserves `IsTree` on `[Finite V]`. -/
theorem IsTree.fromEdgeSet_insert_sdiff_singleton [Finite V] {T : Set (Sym2 V)}
    (hdj : Disjoint T Sym2.diagSet) (hT : (fromEdgeSet T).IsTree) {u v : V} (huv : u ≠ v)
    (heT : s(u, v) ∉ T) {p : (fromEdgeSet T).Walk u v} (hp : p.IsPath) {f : Sym2 V}
    (hf : f ∈ p.edges) : (fromEdgeSet (insert s(u, v) (T \ {f}))).IsTree := by
  have hedgeT : (fromEdgeSet T).edgeSet = T := by rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj]
  have hnreach : ¬ (fromEdgeSet (T \ {f})).Reachable u v := by
    rw [← deleteEdges_fromEdgeSet]
    exact (hp.mem_edges_iff_not_reachable_deleteEdges hT.isAcyclic).mp hf
  have hacyc : (fromEdgeSet (insert s(u, v) (T \ {f}))).IsAcyclic := by
    rw [Set.insert_eq, fromEdgeSet_union, sup_comm]
    exact (hT.isAcyclic.anti (fromEdgeSet_mono Set.sdiff_subset)).sup_edge_of_not_reachable hnreach
  rw [isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card]; refine ⟨hacyc, ?_⟩
  have hdj' : Disjoint (insert s(u, v) (T \ {f})) Sym2.diagSet :=
    Set.disjoint_insert_left.mpr ⟨by simp [huv], hdj.mono_left Set.sdiff_subset⟩
  have hTfin : T.Finite := by have := Fintype.ofFinite V; exact Set.toFinite T
  rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj',
    Set.ncard_insert_of_notMem (mt Set.mem_of_mem_sdiff heT) (hTfin.subset Set.sdiff_subset),
    Set.ncard_sdiff_singleton_add_one (hedgeT ▸ p.edges_subset_edgeSet hf) hTfin, ← hedgeT]
  exact hT.ncard_edgeSet_add_one

end CutCycleExchange
end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section CutCycleExchange
variable {V K : Type*}

/-- `Finset`-level spanning tree exchange `(T \ {f}) ∪ {s(u, v)}` along `f ∈ p.edges`. -/
theorem IsSpanningTree.sdiff_singleton_union_singleton_of_mem_edges [Finite V] [DecidableEq V]
    {G : _root_.SimpleGraph V} {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) {u v : V}
    (huv : G.Adj u v) (heT : s(u, v) ∉ T) {p : (fromEdgeSet (T : Set _)).Walk u v}
    (hp : p.IsPath) {f : Sym2 V} (hf : f ∈ p.edges) :
    IsSpanningTree G (((T \ {f}) ∪ {s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have hcoe : (((T \ {f}) ∪ {s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) =
      insert s(u, v) ((T : Set (Sym2 V)) \ {f}) := by ext g; simp [Or.comm]
  rw [hcoe]; exact ⟨Set.insert_subset (G.mem_edgeSet.mpr huv) (Set.sdiff_subset.trans hT.1),
    hT.2.fromEdgeSet_insert_sdiff_singleton
      (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hT.1 he)) huv.ne heT hp hf⟩

/-- `Finset`-level spanning tree exchange `(T \ {s(x, y)}) ∪ {e}` across `edgeSide x y`. -/
theorem IsSpanningTree.sdiff_singleton_union_singleton_of_crosses_edgeSide [Fintype V]
    [DecidableEq V] {G : _root_.SimpleGraph V} {T : Finset (Sym2 V)} (hT : IsSpanningTree G T)
    {x y : V} (hf : s(x, y) ∈ T) {e : Sym2 V} (heG : e ∈ G.edgeSet) (heT : e ∉ T)
    (hcr : e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y)) :
    IsSpanningTree G (((T \ {s(x, y)}) ∪ {e} : Finset (Sym2 V)) : Set (Sym2 V)) := by
  have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj x y := by
    rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hT.1]; exact hf
  induction e using Sym2.inductionOn with | _ u v =>
    obtain ⟨p, hp, -⟩ := hT.2.existsUnique_path u v
    exact hT.sdiff_singleton_union_singleton_of_mem_edges (G.mem_edgeSet.mp heG) heT hp
      ((hT.2.mem_edges_iff_crosses_edgeSide hadjT hp).mpr hcr)

/-- Cycle optimality over `G.edgeSet \ T` is equivalent to quantifying over all `G.Adj u v`. -/
theorem IsSpanningTree.forall_sdiff_mem_edges_le_iff {G : _root_.SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) [Preorder K] (c : Sym2 V → K) :
    (∀ ⦃u v : V⦄, s(u, v) ∈ G.edgeSet \ (T : Set _) →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v)) ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v) := by
  refine ⟨fun h u v hadj p hp f hf ↦ ?_, fun h u v huv ↦ h (G.mem_edgeSet.mp huv.1)⟩
  by_cases heT : s(u, v) ∈ (T : Set (Sym2 V))
  · have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj u v := by
      rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hT.1]; exact heT
    have hp_eq : p = Walk.cons hadjT Walk.nil := Subtype.ext_iff.mp
      ((hT.2.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, Walk.IsPath.of_adj hadjT⟩)
    rw [hp_eq] at hf; obtain rfl : f = s(u, v) := by simpa using hf
    exact le_rfl
  · exact h ⟨G.mem_edgeSet.mpr hadj, heT⟩ p hp f hf

end CutCycleExchange
end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph

section CutCycleExchange
variable {V K : Type*}

/-- Equivalence between cycle (path-max) optimality and fundamental cut optimality. -/
theorem spanning_tree_cycle_iff_cut_optimality [Fintype V] {G : SimpleGraph V} [Preorder K]
    (c : Sym2 V → K) {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (hT : (fromEdgeSet (T : Set (Sym2 V))).IsTree) :
    (∀ ⦃u v : V⦄, s(u, v) ∈ G.edgeSet \ (T : Set _) →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v)) ↔
      ∀ ⦃x y : V⦄, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y) → c s(x, y) ≤ c e := by
  have hedgeT := edgeSet_fromEdgeSet_of_subset hTG
  refine ⟨fun hcyc x y hxyT e heG hcr ↦ ?_, fun hcut u v huv p hp f hf ↦ ?_⟩
  · have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj x y := by
      rw [← mem_edgeSet, hedgeT]; exact hxyT
    by_cases heT : e ∈ T
    · rw [(hT.mem_and_crosses_edgeSide_iff_eq hadjT
        (hedgeT.symm ▸ Finset.mem_coe.mpr heT)).mp hcr]
    · induction e using Sym2.inductionOn with | _ u v =>
        obtain ⟨p, hp, -⟩ := hT.existsUnique_path u v
        exact hcyc ⟨heG, heT⟩ p hp s(x, y) ((hT.mem_edges_iff_crosses_edgeSide hadjT hp).mpr hcr)
  · have hfT : f ∈ (fromEdgeSet (T : Set (Sym2 V))).edgeSet := p.edges_subset_edgeSet hf
    induction f using Sym2.inductionOn with | _ x y =>
      exact hcut (Finset.mem_coe.mp (hedgeT ▸ hfT)) s(u, v) huv.1
        ((hT.mem_edges_iff_crosses_edgeSide ((fromEdgeSet _).mem_edgeSet.mp hfT) hp).mp hf)
end CutCycleExchange

section CutCycleTFAE
variable {V K : Type*} {G : SimpleGraph V} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]

/-- Equivalence between global minimum-cost optimality and fundamental cut optimality. -/
theorem spanning_tree_min_cost_iff_cut_optimality [Fintype V] (c : Sym2 V → K)
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (hT : (fromEdgeSet (T : Set (Sym2 V))).IsTree) :
    (∀ T' : Finset (Sym2 V), IsSpanningTree G T' → ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e) ↔
      ∀ ⦃x y : V⦄, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y) → c s(x, y) ≤ c e := by
  classical
  have hST : IsSpanningTree G T := ⟨hTG, hT⟩; have hedgeT := edgeSet_fromEdgeSet_of_subset hTG
  refine ⟨fun hopt ↦ (spanning_tree_cycle_iff_cut_optimality c hTG hT).mp
      fun u v huv p hp f hf ↦ ?_, fun hcut T' hT' ↦ ?_⟩
  · have hfT : f ∈ T := Finset.mem_coe.mp (hedgeT ▸ p.edges_subset_edgeSet hf)
    have hle := hopt ((T \ {f}) ∪ {s(u, v)})
      (hST.sdiff_singleton_union_singleton_of_mem_edges (G.mem_edgeSet.mp huv.1) huv.2 hp hf)
    have hTeq : (T \ {f}) ∪ {s(u, v)} = insert s(u, v) (T.erase f) := by
      rw [Finset.sdiff_singleton_eq_erase, Finset.union_singleton]
    rw [← Finset.add_sum_erase T c hfT, hTeq,
      Finset.sum_insert (fun h ↦ huv.2 (Finset.mem_of_mem_erase h))] at hle
    exact le_of_add_le_add_right hle
  · suffices ∀ n : ℕ, ∀ U : Finset (Sym2 V), IsSpanningTree G U → (T \ U).card = n →
        ∑ g ∈ T, c g ≤ ∑ g ∈ U, c g from this (T \ T').card T' hT' rfl
    intro n; induction n with
    | zero =>
      intro U hU hcard0
      have hTU : T ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0)
      have hcardT := hST.card_add_one; have hcardU := hU.card_add_one
      rw [Finset.eq_of_subset_of_card_le hTU (by omega)]
    | succ m ih =>
      intro U hU hcard
      obtain ⟨f, hfTU⟩ := Finset.card_pos.mp (by omega : 0 < (T \ U).card)
      obtain ⟨hfT, hfU⟩ := Finset.mem_sdiff.mp hfTU
      induction f using Sym2.inductionOn with | _ x y =>
        have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj x y := by
          rw [← mem_edgeSet, hedgeT]; exact hfT
        have hbr := isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadjT
        obtain ⟨q, hq, -⟩ := hU.2.existsUnique_path x y
        obtain ⟨d, hdq, hd1, hd2⟩ := q.exists_boundary_dart ((fromEdgeSet (T : Set _)).edgeSide x y)
          (Finset.mem_coe.mpr (self_mem_edgeSide _ x y))
          (fun hy ↦ hbr.notMem_edgeSide (Finset.mem_coe.mp hy))
        let e : Sym2 V := d.edge; have he_edges : e ∈ q.edges := List.mem_map_of_mem hdq
        have heU : e ∈ U := Finset.mem_coe.mp
          (edgeSet_fromEdgeSet_of_subset hU.1 ▸ q.edges_subset_edgeSet he_edges)
        have hcr : e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y) :=
          Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)
        have heT : e ∉ T := fun hm ↦ hfU (((hT.mem_and_crosses_edgeSide_iff_eq hadjT
          (hedgeT.symm ▸ Finset.mem_coe.mpr hm)).mp hcr) ▸ heU)
        let U' : Finset (Sym2 V) := (U \ {e}) ∪ {s(x, y)}
        have hU'tree := hU.sdiff_singleton_union_singleton_of_mem_edges
          (fromEdgeSet_le_of_subset hTG hadjT) hfU hq he_edges
        have hU'eq : U' = insert s(x, y) (U.erase e) := by
          dsimp only [U']; rw [Finset.sdiff_singleton_eq_erase, Finset.union_singleton]
        have hsdiff : T \ U' = (T \ U).erase s(x, y) := by
          ext g; simp only [hU'eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          exact ⟨fun ⟨hgT, hgnot⟩ ↦ ⟨by rintro rfl; exact hgnot (Or.inl rfl), hgT,
              fun hgU ↦ hgnot (Or.inr ⟨fun hge ↦ heT (hge ▸ hgT), hgU⟩)⟩,
            fun ⟨hne, hgT, hgU⟩ ↦ ⟨hgT, fun h ↦ h.elim hne fun h2 ↦ hgU h2.2⟩⟩
        have hcard' : (T \ U').card = m := by rw [hsdiff, Finset.card_erase_of_mem hfTU, hcard]; rfl
        refine (ih U' hU'tree hcard').trans ?_
        rw [hU'eq, Finset.sum_insert (fun h ↦ hfU (Finset.mem_of_mem_erase h)),
          ← Finset.add_sum_erase U c heU]
        exact add_le_add (hcut hfT e (hU.1 heU) hcr) le_rfl

/-- Equivalence between global minimum-cost optimality and cycle (path-max) optimality. -/
theorem spanning_tree_min_cost_iff_cycle_optimality [Finite V] (c : Sym2 V → K)
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (hT : (fromEdgeSet (T : Set (Sym2 V))).IsTree) :
    (∀ T' : Finset (Sym2 V), IsSpanningTree G T' → ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e) ↔
      ∀ ⦃u v : V⦄, s(u, v) ∈ G.edgeSet \ (T : Set _) →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v) := by
  let _ := Fintype.ofFinite V
  exact (spanning_tree_min_cost_iff_cut_optimality c hTG hT).trans
    (spanning_tree_cycle_iff_cut_optimality c hTG hT).symm

/-- **Cut–Cycle Optimality Characterizations for Minimum Spanning Trees** (`TFAE`). -/
theorem spanning_tree_cut_cycle_optimality_tfae [Fintype V] (c : Sym2 V → K)
    {T : Finset (Sym2 V)} (hTG : (T : Set (Sym2 V)) ⊆ G.edgeSet)
    (hT : (fromEdgeSet (T : Set (Sym2 V))).IsTree) :
    [∀ T' : Finset (Sym2 V), IsSpanningTree G T' → ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e,
      ∀ ⦃u v : V⦄, s(u, v) ∈ G.edgeSet \ (T : Set _) →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v),
      ∀ ⦃x y : V⦄, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y) → c s(x, y) ≤ c e].TFAE := by
  tfae_have 1 ↔ 2 := spanning_tree_min_cost_iff_cycle_optimality c hTG hT
  tfae_have 2 ↔ 3 := spanning_tree_cycle_iff_cut_optimality c hTG hT; tfae_finish
end CutCycleTFAE

/-! ### Kruskal's greedy chain and Kruskal's spanning forest / spanning tree theorem -/

section KruskalChain
variable {V : Type*} {m : ℕ}

/-- Kruskal's greedy edge-selection chain `(F_k^σ)_{0 ≤ k ≤ m}` along `σ`. -/
noncomputable def kruskalChain (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) : Fin (m + 1) → Finset (Sym2 V) := by
  classical exact Fin.induction ∅ fun i F ↦
    if (fromEdgeSet (insert (σ i).val (F : Set _))).IsAcyclic then insert (σ i).val F else F

/-- Definitional recursion formula for `SimpleGraph.kruskalChain` under decidable equality and
acyclicity. -/
theorem kruskalChain_def [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidablePred fun s : Set (Sym2 V) ↦ (fromEdgeSet s).IsAcyclic]
    (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    G.kruskalChain σ k = Fin.induction ∅ (fun i F ↦
      if (fromEdgeSet (insert (σ i).val (F : Set _))).IsAcyclic then
        insert (σ i).val F else F) k := by
  dsimp only [kruskalChain]; congr 1; funext i F
  exact ite_congr rfl (fun _ ↦ by ext x; simp) fun _ ↦ rfl

/-- At step `0`, Kruskal's chain starts at the empty edge set. -/
@[simp, grind =] theorem kruskalChain_zero (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) : G.kruskalChain σ 0 = ∅ := by
  classical
  rw [kruskalChain_def]
  exact Fin.induction_zero _ _

/-- Stepwise `ite` recursion for `SimpleGraph.kruskalChain`. -/
theorem kruskalChain_succ [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    [DecidablePred fun s : Set (Sym2 V) ↦ (fromEdgeSet s).IsAcyclic]
    (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) :
    G.kruskalChain σ i.succ =
      if (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic then
        insert (σ i).val (G.kruskalChain σ i.castSucc) else G.kruskalChain σ i.castSucc := by
  rw [kruskalChain_def, Fin.induction_succ, ← kruskalChain_def]

private lemma kruskalChain_succ_of_isAcyclic [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m}
    (h : (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic) :
    G.kruskalChain σ i.succ = insert (σ i).val (G.kruskalChain σ i.castSucc) := by
  classical rw [kruskalChain_succ, ite_eq_left h]

private lemma kruskalChain_succ_of_not_isAcyclic {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m}
    (h : ¬ (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic) :
    G.kruskalChain σ i.succ = G.kruskalChain σ i.castSucc := by
  classical rw [kruskalChain_succ, ite_eq_right h]

/-- Kruskal's greedy output `F^σ = F_m^σ` on `G` along `σ : Fin m ≃ ↥G.edgeFinset`. -/
noncomputable def kruskalFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) : Finset (Sym2 V) := G.kruskalChain σ (Fin.last m)

/-- Definitional formula for `SimpleGraph.kruskalFinset`. -/
theorem kruskalFinset_def (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Fin m ≃ ↥G.edgeFinset) :
    G.kruskalFinset σ = G.kruskalChain σ (Fin.last m) := rfl

private lemma kruskalChain_eq_map_greedyChain (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) : G.kruskalChain σ k =
      (greedyChain {S : Finset ↥G.edgeFinset |
        (G.graphicMatroid.restrictSubtype (G.edgeFinset : Set (Sym2 V))).Indep
          (S : Set ↥G.edgeFinset)} σ k).map (.subtype _) := by
  classical
  let ℐ : Set (Finset ↥G.edgeFinset) := {S |
    (G.graphicMatroid.restrictSubtype (G.edgeFinset : Set (Sym2 V))).Indep S}
  change G.kruskalChain σ k = (greedyChain ℐ σ k).map (.subtype _)
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    set S := greedyChain ℐ σ i.castSucc
    have hmap_ins : (insert (σ i) S).map (.subtype _) =
        insert (σ i).val (G.kruskalChain σ i.castSucc) := by rw [Finset.map_insert, ih]; rfl
    have himg : Subtype.val '' ((insert (σ i) S : Finset _) : Set ↥(G.edgeFinset : Set _)) =
        insert (σ i).val (G.kruskalChain σ i.castSucc : Set _) := by
      rw [← Finset.coe_insert, ← hmap_ins]; ext e; simp
    have hmem_iff : insert (σ i) S ∈ ℐ ↔
        (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic := by
      rw [Set.mem_ofPred_eq, Matroid.restrictSubtype_indep_iff, himg, graphicMatroid_indep_iff]
      exact and_iff_right (by rw [← himg]; rintro e ⟨x, -, rfl⟩; exact mem_edgeFinset.mp x.prop)
    by_cases hA : (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic
    · rw [kruskalChain_succ_of_isAcyclic hA, greedyChain_succ_of_mem (hmem_iff.mpr hA), hmap_ins]
    · rw [kruskalChain_succ_of_not_isAcyclic hA,
        greedyChain_succ_of_notMem (mt hmem_iff.mp hA), ih]

/-- Every stage `G.kruskalChain σ k` generates an acyclic forest on `V`. -/
theorem isAcyclic_fromEdgeSet_kruskalChain (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    (fromEdgeSet (G.kruskalChain σ k : Set (Sym2 V))).IsAcyclic := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    by_cases hA : (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic
    · rw [kruskalChain_succ_of_isAcyclic hA, Finset.coe_insert]; exact hA
    · rwa [kruskalChain_succ_of_not_isAcyclic hA]

private lemma notMem_kruskalChain_castSucc (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) : (σ i).val ∉ G.kruskalChain σ i.castSucc := by
  rw [kruskalChain_eq_map_greedyChain]; intro hmem; rw [Finset.mem_map] at hmem
  obtain ⟨x, hx, hval⟩ := hmem; obtain rfl : x = σ i := Subtype.ext hval
  exact notMem_chainPrefix_castSucc σ i (greedyChain_subset_chainPrefix _ σ i.castSucc hx)

/-- **Kruskal Reachability Criterion**: adjoining `(σ i).val = s(u, v)` preserves acyclicity iff
`u` and `v` are not reachable in the current forest. -/
theorem isAcyclic_insert_kruskalChain_iff_not_reachable (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) {u v : V} (huv : (σ i).val = s(u, v)) :
    (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic ↔
      ¬ (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable u v := by
  have hadjG : G.Adj u v := G.mem_edgeSet.mp (huv ▸ mem_edgeFinset.mp (σ i).prop)
  rw [huv, Set.insert_eq, fromEdgeSet_union, sup_comm]
  change (_ ⊔ edge u v).IsAcyclic ↔ _
  rw [isAcyclic_sup_fromEdgeSet_iff]
  simp [G.isAcyclic_fromEdgeSet_kruskalChain σ i.castSucc, hadjG.ne, ← huv,
    G.notMem_kruskalChain_castSucc σ i]

/-- **Kruskal Connected-Component Criterion**: adjoining `(σ i).val = s(u, v)` preserves acyclicity
iff `u` and `v` lie in distinct connected components of the current forest. -/
theorem isAcyclic_insert_kruskalChain_iff_connectedComponentMk_ne (G : SimpleGraph V)
    [Fintype G.edgeSet] (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) {u v : V}
    (huv : (σ i).val = s(u, v)) :
    (fromEdgeSet (insert (σ i).val (G.kruskalChain σ i.castSucc : Set _))).IsAcyclic ↔
      (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).connectedComponentMk u ≠
        (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).connectedComponentMk v := by
  rw [G.isAcyclic_insert_kruskalChain_iff_not_reachable σ i huv, ne_eq, ConnectedComponent.eq]

/-- When `u` and `v` are not reachable in the current forest, Kruskal inserts `(σ i).val`. -/
theorem kruskalChain_succ_of_not_reachable [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m} {u v : V} (huv : (σ i).val = s(u, v))
    (hnr : ¬ (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable u v) :
    G.kruskalChain σ i.succ = insert (σ i).val (G.kruskalChain σ i.castSucc) :=
  kruskalChain_succ_of_isAcyclic
    ((G.isAcyclic_insert_kruskalChain_iff_not_reachable σ i huv).mpr hnr)

/-- When `u` and `v` are already reachable in the current forest, Kruskal skips `(σ i).val`. -/
theorem kruskalChain_succ_of_reachable {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m} {u v : V} (huv : (σ i).val = s(u, v))
    (hr : (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable u v) :
    G.kruskalChain σ i.succ = G.kruskalChain σ i.castSucc :=
  kruskalChain_succ_of_not_isAcyclic fun hA ↦
    ((G.isAcyclic_insert_kruskalChain_iff_not_reachable σ i huv).mp hA) hr

/-- `(σ i).val` belongs to `G.kruskalChain σ i.succ` iff `u` and `v` are not reachable. -/
theorem mem_kruskalChain_succ_iff_not_reachable (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) {u v : V} (huv : (σ i).val = s(u, v)) :
    (σ i).val ∈ G.kruskalChain σ i.succ ↔
      ¬ (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable u v := by
  classical
  by_cases hnr : (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable u v
  · rw [kruskalChain_succ_of_reachable huv hnr]
    exact ⟨fun hm ↦ (G.notMem_kruskalChain_castSucc σ i hm).elim, fun h ↦ (h hnr).elim⟩
  · rw [kruskalChain_succ_of_not_reachable huv hnr]
    exact ⟨fun _ ↦ hnr, fun _ ↦ Finset.mem_insert_self _ _⟩

/-- `(σ i).val = s(u, v)` belongs to `G.kruskalChain σ i.succ` iff `u` and `v` lie in distinct
connected components of the current forest. -/
theorem mem_kruskalChain_succ_iff_connectedComponentMk_ne (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) {u v : V} (huv : (σ i).val = s(u, v)) :
    (σ i).val ∈ G.kruskalChain σ i.succ ↔
      (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).connectedComponentMk u ≠
        (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).connectedComponentMk v := by
  rw [G.mem_kruskalChain_succ_iff_not_reachable σ i huv, ne_eq, ConnectedComponent.eq]

/-- **Kruskal–Matroid Greedy Bridge**: `G.kruskalFinset σ` equals
`G.graphicMatroid.greedyFinsetOn G.edgeFinset σ`. -/
theorem kruskalFinset_eq_greedyFinsetOn (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) :
    G.kruskalFinset σ = G.graphicMatroid.greedyFinsetOn G.edgeFinset σ := by
  rw [kruskalFinset_def, Matroid.greedyFinsetOn_def, greedyFinset_def]
  exact G.kruskalChain_eq_map_greedyChain σ (Fin.last m)

/-- Kruskal's output `G.kruskalFinset σ` is a basis of `G.graphicMatroid`. -/
theorem isBase_graphicMatroid_kruskalFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) : G.graphicMatroid.IsBase (G.kruskalFinset σ) := by
  rw [kruskalFinset_eq_greedyFinsetOn]; exact Matroid.isBase_greedyFinsetOn (by simp) σ

/-- Kruskal's output `G.kruskalFinset σ` is a maximal spanning forest of `G`. -/
theorem isSpanningForest_kruskalFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) : G.IsSpanningForest (G.kruskalFinset σ) :=
  G.graphicMatroid_isBase_iff_isSpanningForest.mp (G.isBase_graphicMatroid_kruskalFinset σ)

/-- When `G` is connected, `G.kruskalFinset τ` is a spanning tree of `G`. -/
theorem Connected.isSpanningTree_kruskalFinset {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (τ : Fin m ≃ ↥G.edgeFinset) : IsSpanningTree G (G.kruskalFinset τ) :=
  hG.isSpanningForest_iff_isSpanningTree.mp (G.isSpanningForest_kruskalFinset τ)

/-- When `G` is connected on `[Fintype V]`, `(G.kruskalFinset τ).card + 1 = Fintype.card V`. -/
theorem Connected.card_kruskalFinset_add_one [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (τ : Fin m ≃ ↥G.edgeFinset) :
    (G.kruskalFinset τ).card + 1 = Fintype.card V :=
  (hG.isSpanningTree_kruskalFinset τ).card_add_one

/-- When `G` is connected on `[Fintype V]`, `(G.kruskalFinset τ).card = Fintype.card V - 1`. -/
theorem Connected.card_kruskalFinset [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (τ : Fin m ≃ ↥G.edgeFinset) :
    (G.kruskalFinset τ).card = Fintype.card V - 1 := (hG.isSpanningTree_kruskalFinset τ).card_eq
end KruskalChain

section KruskalOptimality
variable {V K : Type*} [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K] {m : ℕ}

/-- **Kruskal's Maximum-Weight Spanning Forest Theorem (Basis Form)**. -/
theorem sum_le_sum_kruskalFinset_of_graphicMatroid_isBase (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → K} {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i)))
    {F' : Finset (Sym2 V)} (hF' : G.graphicMatroid.IsBase F') :
    ∑ e ∈ F', w e ≤ ∑ e ∈ G.kruskalFinset σ, w e := by
  rw [kruskalFinset_eq_greedyFinsetOn]
  exact Matroid.sum_le_sum_greedyFinsetOn_of_isBase (by simp) hwσ hF'

/-- **Kruskal's Maximum-Weight Spanning Forest Theorem** over maximal spanning forests of `G`. -/
theorem sum_le_sum_kruskalFinset_of_isSpanningForest (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → K} {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i)))
    {F' : Finset (Sym2 V)} (hF' : G.IsSpanningForest F') :
    ∑ e ∈ F', w e ≤ ∑ e ∈ G.kruskalFinset σ, w e :=
  G.sum_le_sum_kruskalFinset_of_graphicMatroid_isBase hwσ
    (G.graphicMatroid_isBase_iff_isSpanningForest.mpr hF')

/-- **Kruskal's Nonnegative-Weight Forest Optimality** over all forests `A` in `G`. -/
theorem sum_le_sum_kruskalFinset_of_isAcyclic (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : Sym2 V → K} (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Antitone (fun i ↦ w (σ i))) {A : Finset (Sym2 V)}
    (hAG : (A : Set (Sym2 V)) ⊆ G.edgeSet) (hA : (fromEdgeSet (A : Set (Sym2 V))).IsAcyclic) :
    ∑ e ∈ A, w e ≤ ∑ e ∈ G.kruskalFinset σ, w e := by
  rw [kruskalFinset_eq_greedyFinsetOn]; exact G.graphicMatroid.sum_le_sum_greedyFinsetOn_of_indep
    (fun e he ↦ hw e (mem_edgeFinset.mp he)) hwσ ⟨hAG, hA⟩ (fun _ he ↦ mem_edgeFinset.mpr (hAG he))

/-- **Kruskal's Minimum-Cost Spanning Forest Theorem (Basis Form)**. -/
theorem sum_kruskalFinset_le_sum_of_graphicMatroid_isBase (G : SimpleGraph V) [Fintype G.edgeSet]
    {c : Sym2 V → K} {τ : Fin m ≃ ↥G.edgeFinset} (hcτ : Monotone (fun i ↦ c (τ i)))
    {F' : Finset (Sym2 V)} (hF' : G.graphicMatroid.IsBase F') :
    ∑ e ∈ G.kruskalFinset τ, c e ≤ ∑ e ∈ F', c e := by
  rw [kruskalFinset_eq_greedyFinsetOn]
  exact Matroid.sum_greedyFinsetOn_le_sum_of_isBase (by simp) hcτ hF'

/-- **Kruskal's Minimum-Cost Spanning Forest Theorem** over maximal spanning forests of `G`. -/
theorem sum_kruskalFinset_le_sum_of_isSpanningForest (G : SimpleGraph V) [Fintype G.edgeSet]
    {c : Sym2 V → K} {τ : Fin m ≃ ↥G.edgeFinset} (hcτ : Monotone (fun i ↦ c (τ i)))
    {F' : Finset (Sym2 V)} (hF' : G.IsSpanningForest F') :
    ∑ e ∈ G.kruskalFinset τ, c e ≤ ∑ e ∈ F', c e :=
  G.sum_kruskalFinset_le_sum_of_graphicMatroid_isBase hcτ
    (G.graphicMatroid_isBase_iff_isSpanningForest.mpr hF')

/-- When `G` is connected and `τ` orders `c` nondecreasingly, `G.kruskalFinset τ` minimizes
`∑ e ∈ T', c e` over all spanning trees `T'` of `G`. -/
theorem Connected.sum_kruskalFinset_le_sum_of_isSpanningTree {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) {c : Sym2 V → K} {τ : Fin m ≃ ↥G.edgeFinset}
    (hcτ : Monotone (fun i ↦ c (τ i))) {T' : Finset (Sym2 V)} (hT' : IsSpanningTree G T') :
    ∑ e ∈ G.kruskalFinset τ, c e ≤ ∑ e ∈ T', c e :=
  G.sum_kruskalFinset_le_sum_of_isSpanningForest hcτ
    (hG.isSpanningForest_iff_isSpanningTree.mpr hT')

/-- **Kruskal's Minimum Spanning Tree Theorem** on a finite connected graph `G`. -/
theorem Connected.kruskal_minimum_spanning_tree [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {c : Sym2 V → K} {τ : Fin m ≃ ↥G.edgeFinset}
    (hcτ : Monotone (fun i ↦ c (τ i))) :
    IsSpanningTree G (G.kruskalFinset τ) ∧ (G.kruskalFinset τ).card + 1 = Fintype.card V ∧
      (G.kruskalFinset τ).card = Fintype.card V - 1 ∧
      ∀ T' : Finset (Sym2 V), IsSpanningTree G T' →
        ∑ e ∈ G.kruskalFinset τ, c e ≤ ∑ e ∈ T', c e :=
  ⟨hG.isSpanningTree_kruskalFinset τ, hG.card_kruskalFinset_add_one τ, hG.card_kruskalFinset τ,
    fun _ hT' ↦ hG.sum_kruskalFinset_le_sum_of_isSpanningTree hcτ hT'⟩
end KruskalOptimality

/-! ### Non-vacuity and separation witnesses on `Fin 3` ($K_3$) -/

section Witnesses

/-- Edge costs `(1, 2, 4)` on `s(0, 1)`, `s(1, 2)`, `s(0, 2)` of `⊤ : SimpleGraph (Fin 3)`. -/
def triangleEdgeCost (e : Sym2 (Fin 3)) : ℤ :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(0, 2) then 4 else 0

/-- Definitional formula for `SimpleGraph.triangleEdgeCost`. -/
theorem triangleEdgeCost_def : triangleEdgeCost = fun e : Sym2 (Fin 3) ↦
    if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(0, 2) then 4 else 0 := rfl

/-- Pointwise evaluation of `SimpleGraph.triangleEdgeCost`. -/
@[grind =] theorem triangleEdgeCost_apply (e : Sym2 (Fin 3)) : triangleEdgeCost e =
    if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else if e = s(0, 2) then 4 else 0 := rfl

/-- The minimum-cost `2`-edge spanning tree `{s(0, 1), s(1, 2)}` of $K_3$ (cost `3`). -/
def optSpanningTreeFinThree : Finset (Sym2 (Fin 3)) := {s(0, 1), s(1, 2)}

/-- Definitional equality for `SimpleGraph.optSpanningTreeFinThree`. -/
theorem optSpanningTreeFinThree_def :
    optSpanningTreeFinThree = ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))) := rfl

/-- Membership characterization for `SimpleGraph.optSpanningTreeFinThree`. -/
@[simp, grind =] theorem mem_optSpanningTreeFinThree_iff {e : Sym2 (Fin 3)} :
    e ∈ optSpanningTreeFinThree ↔ e = s(0, 1) ∨ e = s(1, 2) := by simp [optSpanningTreeFinThree_def]

/-- The suboptimal `2`-edge spanning tree `{s(0, 1), s(0, 2)}` of $K_3$ (cost `5`). -/
def suboptSpanningTreeFinThree : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2)}

/-- Definitional equality for `SimpleGraph.suboptSpanningTreeFinThree`. -/
theorem suboptSpanningTreeFinThree_def :
    suboptSpanningTreeFinThree = ({s(0, 1), s(0, 2)} : Finset (Sym2 (Fin 3))) := rfl

/-- Membership characterization for `SimpleGraph.suboptSpanningTreeFinThree`. -/
@[simp, grind =] theorem mem_suboptSpanningTreeFinThree_iff {e : Sym2 (Fin 3)} :
    e ∈ suboptSpanningTreeFinThree ↔ e = s(0, 1) ∨ e = s(0, 2) := by
  simp [suboptSpanningTreeFinThree_def]

/-- The complete graph `⊤ : SimpleGraph (Fin 3)` ($K_3$) is not acyclic. -/
theorem not_isAcyclic_top_fin_three : ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic := by
  intro h; have hle := h.ncard_edgeSet_add_one_le_card; have hV : Nat.card (Fin 3) = 3 := by simp
  have he : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [← coe_edgeFinset (G := (⊤ : SimpleGraph (Fin 3))), Set.ncard_coe_finset]; decide
  omega

/-- The `3`-edge set of $K_3$ is not independent in `(⊤ : SimpleGraph (Fin 3)).graphicMatroid`. -/
theorem not_graphicMatroid_indep_edgeFinset_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).graphicMatroid.Indep (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
  rw [graphicMatroid_indep_iff, coe_edgeFinset, fromEdgeSet_edgeSet]
  exact fun h ↦ not_isAcyclic_top_fin_three h.2

/-- The full `3`-edge set of $K_3$ is not a maximal spanning forest of $K_3$. -/
theorem not_isSpanningForest_edgeFinset_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSpanningForest (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
  fun h ↦ not_graphicMatroid_indep_edgeFinset_top_fin_three ⟨h.1, h.2.1⟩

/-- The `1`-edge forest `{s(0, 1)}` on `Fin 3` is not a spanning tree of $K_3$. -/
theorem not_isSpanningTree_singleton_top_fin_three :
    ¬ IsSpanningTree (⊤ : SimpleGraph (Fin 3)) ({s(0, 1)} : Finset (Sym2 (Fin 3))) := by
  intro h; have hc := h.card_add_one; simp at hc

private lemma isSpanningTree_pair_top_fin_three {e₁ e₂ : Sym2 (Fin 3)} (h₁ : ¬ e₁.IsDiag)
    (h₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂)
    (hc : ∀ v : Fin 3, v ≠ 0 → ∃ u < v, (fromEdgeSet ({e₁, e₂} : Set _)).Adj u v) :
    IsSpanningTree (⊤ : SimpleGraph (Fin 3)) ({e₁, e₂} : Finset (Sym2 (Fin 3))) := by
  have hsub : (({e₁, e₂} : Finset (Sym2 (Fin 3))) : Set _) ⊆ (⊤ : SimpleGraph (Fin 3)).edgeSet := by
    rintro e he; rcases Finset.mem_coe.mp he |> Finset.mem_insert.mp with rfl | he'
    · simpa [mem_edgeSet] using h₁
    · obtain rfl := Finset.mem_singleton.mp he'; simpa [mem_edgeSet] using h₂
  refine ⟨hsub, isTree_iff_connected_and_card.mpr
    ⟨connected_of_exists_adj_lt (0 : Fin 3) (by simpa using hc), ?_⟩⟩
  rw [edgeSet_fromEdgeSet_of_subset hsub, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Finset.card_pair hne, Nat.card_eq_fintype_card]; decide

/-- `optSpanningTreeFinThree` is a `2`-edge spanning tree of `⊤ : SimpleGraph (Fin 3)` ($K_3$). -/
theorem isSpanningTree_optSpanningTreeFinThree :
    IsSpanningTree (⊤ : SimpleGraph (Fin 3)) optSpanningTreeFinThree := by
  rw [optSpanningTreeFinThree_def]
  refine isSpanningTree_pair_top_fin_three (by decide) (by decide) (by decide) fun v hv ↦ ?_
  fin_cases v <;> [exact absurd rfl hv; exact ⟨0, by decide, by simp [fromEdgeSet_adj]⟩;
    exact ⟨1, by decide, by simp [fromEdgeSet_adj]⟩]

/-- Positive non-vacuity witness: `optSpanningTreeFinThree` is a maximal spanning forest of
`⊤ : SimpleGraph (Fin 3)` ($K_3$). -/
theorem isSpanningForest_optSpanningTreeFinThree :
    (⊤ : SimpleGraph (Fin 3)).IsSpanningForest optSpanningTreeFinThree :=
  isSpanningTree_optSpanningTreeFinThree.isSpanningForest

/-- `suboptSpanningTreeFinThree` is a `2`-edge spanning tree of `⊤ : SimpleGraph (Fin 3)`. -/
theorem isSpanningTree_suboptSpanningTreeFinThree :
    IsSpanningTree (⊤ : SimpleGraph (Fin 3)) suboptSpanningTreeFinThree := by
  rw [suboptSpanningTreeFinThree_def]
  refine isSpanningTree_pair_top_fin_three (by decide) (by decide) (by decide) fun v hv ↦ ?_
  fin_cases v <;> [exact absurd rfl hv; exact ⟨0, by decide, by simp [fromEdgeSet_adj]⟩;
    exact ⟨0, by decide, by simp [fromEdgeSet_adj]⟩]

private lemma cycle_optimal_optSpanningTreeFinThree :
    ∀ ⦃u v : Fin 3⦄,
      s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet \ (optSpanningTreeFinThree : Set _) →
      ∀ p : (fromEdgeSet (optSpanningTreeFinThree : Set _)).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, triangleEdgeCost f ≤ triangleEdgeCost s(u, v) := by
  intro u v huv p _ f hf
  have hedge := edgeSet_fromEdgeSet_of_subset isSpanningTree_optSpanningTreeFinThree.1
  have hf_mem : f ∈ optSpanningTreeFinThree := Finset.mem_coe.mp (hedge ▸ p.edges_subset_edgeSet hf)
  have hfle : triangleEdgeCost f ≤ 2 := by
    rcases mem_optSpanningTreeFinThree_iff.mp hf_mem with rfl | rfl <;> decide
  have huv_ge : 4 ≤ triangleEdgeCost s(u, v) := by
    obtain ⟨h1, h2⟩ := huv; rw [mem_edgeSet, top_adj] at h1
    fin_cases u <;> fin_cases v <;> simp_all [triangleEdgeCost_apply]
  omega

/-- **Positive Witness on `Fin 3` ($K_3$)**: $K_3$ is connected and not acyclic, and admits a
`2`-edge minimum-cost spanning tree satisfying cut and cycle optimality (`3 < 5`). -/
theorem exists_minimum_spanning_tree_cut_cycle_optimal_fin_three :
    (⊤ : SimpleGraph (Fin 3)).Connected ∧ ¬ (⊤ : SimpleGraph (Fin 3)).IsAcyclic ∧
    ∃ (c : Sym2 (Fin 3) → ℤ) (T T_sub : Finset (Sym2 (Fin 3))),
      T.card = 2 ∧ IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T ∧
      IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T_sub ∧ ∑ e ∈ T, c e < ∑ e ∈ T_sub, c e ∧
      (∀ T' : Finset (Sym2 (Fin 3)), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T' →
        ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e) ∧
      (∀ ⦃u v : Fin 3⦄, s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet \ (T : Set _) →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v)) ∧
      (∀ ⦃x y : Fin 3⦄, s(x, y) ∈ T → ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
        e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y) → c s(x, y) ≤ c e) := by
  have hT := isSpanningTree_optSpanningTreeFinThree
  have hcyc := cycle_optimal_optSpanningTreeFinThree
  exact ⟨connected_top, not_isAcyclic_top_fin_three, triangleEdgeCost, optSpanningTreeFinThree,
    suboptSpanningTreeFinThree, by decide, hT, isSpanningTree_suboptSpanningTreeFinThree,
    by decide, (spanning_tree_min_cost_iff_cycle_optimality triangleEdgeCost hT.1 hT.2).mpr hcyc,
    hcyc, (spanning_tree_cycle_iff_cut_optimality triangleEdgeCost hT.1 hT.2).mp hcyc⟩

/-- **Negative Witness on `Fin 3` ($K_3$)**: a `2`-edge spanning tree of $K_3$ violating cycle and
cut optimality and failing minimum-cost optimality, plus non-acyclicity of $E(K_3)$. -/
theorem exists_spanning_tree_not_cut_cycle_optimal_fin_three :
    (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 ∧
    ¬ (fromEdgeSet ((⊤ : SimpleGraph (Fin 3)).edgeFinset : Set (Sym2 (Fin 3)))).IsAcyclic ∧
    ∃ (c : Sym2 (Fin 3) → ℤ) (T : Finset (Sym2 (Fin 3))),
      T.card = 2 ∧ IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T ∧
      ¬ (∀ T' : Finset (Sym2 (Fin 3)), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T' →
        ∑ e ∈ T, c e ≤ ∑ e ∈ T', c e) ∧
      ¬ (∀ ⦃u v : Fin 3⦄, s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet \ (T : Set _) →
        ∀ p : (fromEdgeSet (T : Set _)).Walk u v, p.IsPath → ∀ f ∈ p.edges, c f ≤ c s(u, v)) ∧
      ¬ (∀ ⦃x y : Fin 3⦄, s(x, y) ∈ T → ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
        e.Crosses ((fromEdgeSet (T : Set _)).edgeSide x y) → c s(x, y) ≤ c e) := by
  have hT := isSpanningTree_suboptSpanningTreeFinThree
  have hnot_min : ¬ ∀ T' : Finset (Sym2 (Fin 3)), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T' →
      ∑ e ∈ suboptSpanningTreeFinThree, triangleEdgeCost e ≤ ∑ e ∈ T', triangleEdgeCost e :=
    fun h ↦ absurd (h optSpanningTreeFinThree isSpanningTree_optSpanningTreeFinThree) (by decide)
  refine ⟨by decide, by simpa only [coe_edgeFinset, fromEdgeSet_edgeSet] using
      not_isAcyclic_top_fin_three,
    triangleEdgeCost, suboptSpanningTreeFinThree, by decide, hT, hnot_min,
    mt (spanning_tree_min_cost_iff_cycle_optimality triangleEdgeCost hT.1 hT.2).mpr hnot_min,
    mt (spanning_tree_min_cost_iff_cut_optimality triangleEdgeCost hT.1 hT.2).mpr hnot_min⟩
end Witnesses

end SimpleGraph

end
