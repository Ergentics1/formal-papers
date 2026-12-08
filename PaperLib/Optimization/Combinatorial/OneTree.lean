module

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Held–Karp 1-Tree Lagrangian Relaxation and Subgradient Bounds

Combinatorial and Lagrangian duality theory of `1`-trees on finite simple graphs for the
symmetric Traveling Salesman Problem (Held–Karp 1970, Volgenant–Jonker 1982):

* **1-Trees (`SimpleGraph.IsOneTree`)**: edge sets `T ⊆ E(G)` restricting away from `v₀` to
  a spanning tree of `G.induce {v | v ≠ v₀}` with `2` edges incident to `v₀`.
* **Connected `2`-regular subgraphs (`SimpleGraph.IsTwoRegularSubgraph`)**: connected
  `2`-regular spanning subgraphs and cyclic Hamiltonian lists `C`
  (`SimpleGraph.cycleListEdgeFinset`) are `1`-trees at every root `v₀`.
* **Lagrangian lower bound**: `SimpleGraph.heldKarpEdgeCost` shifts `c s(u, v)` by `π u + π v`,
  giving `SimpleGraph.heldKarp_oneTree_lower_bound`.
* **Minimum `1`-trees and subgradient steps**: Kruskal-based `SimpleGraph.minOneTreeFinset`,
  `SimpleGraph.exists_min_oneTree`, `SimpleGraph.heldKarpSubgradientStep`, dual subgradient and
  Fejér distance bounds, and sharpness witnesses on `Fin 3` and `Fin 4`.

## Main declarations

* `SimpleGraph.IsOneTree`, `SimpleGraph.isOneTree_iff_induce_isTree`,
  `SimpleGraph.IsOneTree.ncard_eq`, `SimpleGraph.IsOneTree.card_eq`,
  `SimpleGraph.IsOneTree.connected_fromEdgeSet`.
* `SimpleGraph.IsTwoRegularSubgraph`, `SimpleGraph.IsOneTree.of_isTwoRegularSubgraph`,
  `SimpleGraph.cycleListEdges`, `SimpleGraph.cycleListEdgeFinset`,
  `SimpleGraph.isTwoRegularSubgraph_cycleListEdgeFinset`, `SimpleGraph.isOneTree_of_cycleList`.
* `SimpleGraph.heldKarpEdgeCost`, `SimpleGraph.sum_heldKarpEdgeCost_eq_of_isTwoRegularSubgraph`,
  `SimpleGraph.heldKarp_oneTree_lower_bound`.
* `SimpleGraph.minOneTreeFinset`, `SimpleGraph.exists_min_oneTree`,
  `SimpleGraph.heldKarp_minOneTree_lower_bound`.
* `SimpleGraph.heldKarpSubgradientStep`, `SimpleGraph.sum_heldKarpSubgradientStep`,
  `SimpleGraph.sum_heldKarpEdgeCost_subgradientStep`, `SimpleGraph.heldKarp_subgradient_dual_le`,
  `SimpleGraph.heldKarpSubgradientStep_sq_dist_le`.
* `SimpleGraph.isOneTree_cycleList_top_fin_three`,
  `SimpleGraph.exists_heldKarp_strict_gap_fin_four`,
  `SimpleGraph.exists_heldKarp_improvement_fin_four`.
-/

public section

open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1-Trees and induced spanning tree characterizations -/

section OneTree
variable {V : Type*}

/-- A `1`-tree of `G` rooted at `v₀` is a subset `T ⊆ G.edgeSet` whose non-`v₀` edges lift
from a spanning tree of `G.induce {v | v ≠ v₀}` and which has `2` edges incident to `v₀`. -/
def IsOneTree (G : SimpleGraph V) (v₀ : V) (T : Set (Sym2 V)) : Prop :=
  T ⊆ G.edgeSet ∧
    (∃ T₀ : Set (Sym2 {v : V // v ≠ v₀}),
      IsSpanningTree (G.induce {v : V | v ≠ v₀}) T₀ ∧
      {e ∈ T | v₀ ∉ e} = Sym2.map Subtype.val '' T₀) ∧
    {e ∈ T | v₀ ∈ e}.ncard = 2

/-- Definitional equality for `SimpleGraph.IsOneTree`. -/
theorem isOneTree_def (G : SimpleGraph V) (v₀ : V) (T : Set (Sym2 V)) :
    G.IsOneTree v₀ T = (T ⊆ G.edgeSet ∧
      (∃ T₀ : Set (Sym2 {v : V // v ≠ v₀}),
        IsSpanningTree (G.induce {v : V | v ≠ v₀}) T₀ ∧
        {e ∈ T | v₀ ∉ e} = Sym2.map Subtype.val '' T₀) ∧
      {e ∈ T | v₀ ∈ e}.ncard = 2) := by rfl

/-- Characterization of `SimpleGraph.IsOneTree`. -/
@[grind =] theorem isOneTree_iff {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)} :
    G.IsOneTree v₀ T ↔ T ⊆ G.edgeSet ∧
      (∃ T₀ : Set (Sym2 {v : V // v ≠ v₀}),
        IsSpanningTree (G.induce {v : V | v ≠ v₀}) T₀ ∧
        {e ∈ T | v₀ ∉ e} = Sym2.map Subtype.val '' T₀) ∧
      {e ∈ T | v₀ ∈ e}.ncard = 2 := by rfl

/-- Every `1`-tree of `G` is a subset of `G.edgeSet`. -/
theorem IsOneTree.subset_edgeSet {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hT : G.IsOneTree v₀ T) : T ⊆ G.edgeSet := hT.1

/-- A `1`-tree at `v₀` restricts away from `v₀` to a spanning tree of `G.induce {v | v ≠ v₀}`. -/
theorem IsOneTree.exists_isSpanningTree_induce {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hT : G.IsOneTree v₀ T) :
    ∃ T₀ : Set (Sym2 {v : V // v ≠ v₀}),
      IsSpanningTree (G.induce {v : V | v ≠ v₀}) T₀ ∧
      {e ∈ T | v₀ ∉ e} = Sym2.map Subtype.val '' T₀ := hT.2.1

/-- Every `1`-tree of `G` at `v₀` has `2` edges incident to `v₀`. -/
theorem IsOneTree.ncard_incident_eq_two {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hT : G.IsOneTree v₀ T) : {e ∈ T | v₀ ∈ e}.ncard = 2 := hT.2.2

private lemma image_sym2Map_preimage_compl (v₀ : V) (T : Set (Sym2 V)) :
    Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ''
      (Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' T) = {e ∈ T | v₀ ∉ e} := by
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_sep_iff, Sym2.mem_iff, not_or]
    refine ⟨?_, fun ⟨hT, hxv, hyv⟩ ↦ ⟨s(⟨x, Ne.symm hxv⟩, ⟨y, Ne.symm hyv⟩), hT, rfl⟩⟩
    rintro ⟨e₀, he₀, he⟩; induction e₀ using Sym2.ind with
    | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at he he₀ ⊢
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨he₀, a.2.symm, b.2.symm⟩
      · exact ⟨Sym2.eq_swap ▸ he₀, b.2.symm, a.2.symm⟩

private lemma fromEdgeSet_preimage_sym2Map (v₀ : V) (T : Set (Sym2 V)) :
    fromEdgeSet (Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' T) =
      (fromEdgeSet T).induce {v : V | v ≠ v₀} := by
  ext a b; simp [fromEdgeSet_adj, Subtype.ext_iff]

private lemma preimage_sym2Map_subset_induce {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hTG : T ⊆ G.edgeSet) :
    Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' T ⊆
      (G.induce {v : V | v ≠ v₀}).edgeSet := fun e he ↦ by
  induction e using Sym2.ind with | _ a b => simpa [mem_edgeSet, induce_adj] using hTG he

/-- A `1`-tree at `v₀` is equivalently `T ⊆ G.edgeSet` such that `(fromEdgeSet T).induce {v | v ≠
v₀}` is a tree and `v₀` is incident to `2` edges of `T`. -/
theorem isOneTree_iff_induce_isTree {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)} :
    G.IsOneTree v₀ T ↔ T ⊆ G.edgeSet ∧
      ((fromEdgeSet T).induce {v : V | v ≠ v₀}).IsTree ∧ {e ∈ T | v₀ ∈ e}.ncard = 2 := by
  refine ⟨fun hT ↦ ?_, fun ⟨hTG, htree, h2⟩ ↦ ?_⟩
  · obtain ⟨T₀, hT₀, himg⟩ := hT.exists_isSpanningTree_induce
    have hinj := Sym2.map.injective (Subtype.val_injective : Function.Injective
      (Subtype.val : {v : V // v ≠ v₀} → V))
    have hpre : Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' T = T₀ := by
      have h1 := congrArg (Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' ·)
        (image_sym2Map_preimage_compl v₀ T)
      rwa [hinj.preimage_image, himg, hinj.preimage_image] at h1
    refine ⟨hT.subset_edgeSet, ?_, hT.ncard_incident_eq_two⟩
    rw [← fromEdgeSet_preimage_sym2Map, hpre]; exact hT₀.2
  · refine ⟨hTG, ⟨Sym2.map Subtype.val ⁻¹' T, ⟨preimage_sym2Map_subset_induce hTG, ?_⟩,
      (image_sym2Map_preimage_compl v₀ T).symm⟩, h2⟩
    rwa [fromEdgeSet_preimage_sym2Map]

/-- Any finite graph admitting a `1`-tree has at least `3` vertices. -/
theorem IsOneTree.three_le_card [Fintype V] {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hT : G.IsOneTree v₀ T) : 3 ≤ Fintype.card V := by
  classical
  have hle : 2 ≤ (G.incidenceSet v₀).ncard := by
    rw [← hT.ncard_incident_eq_two]
    exact Set.ncard_le_ncard (fun e he ↦ ⟨hT.1 he.1, he.2⟩) (Set.toFinite _)
  rw [G.ncard_incidenceSet] at hle
  exact Nat.succ_le_of_lt (lt_of_le_of_lt hle (G.degree_lt_card_verts v₀))

/-- On `[Fintype V]`, every `1`-tree of `G` has cardinality `Fintype.card V`. -/
theorem IsOneTree.ncard_eq [Fintype V] {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hT : G.IsOneTree v₀ T) : T.ncard = Fintype.card V := by
  classical
  obtain ⟨T₀, hT₀, himg⟩ := hT.exists_isSpanningTree_induce
  have hdisj : Disjoint {e ∈ T | v₀ ∉ e} {e ∈ T | v₀ ∈ e} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
  have hunion : {e ∈ T | v₀ ∉ e} ∪ {e ∈ T | v₀ ∈ e} = T := by
    ext e; simp only [Set.mem_union, Set.mem_sep_iff]; tauto
  have hsum : T.ncard = {e ∈ T | v₀ ∉ e}.ncard + {e ∈ T | v₀ ∈ e}.ncard := by
    conv_lhs => rw [← hunion]
    exact Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
  have hT₀_ncard : T₀.ncard + 1 = Nat.card {v : V // v ≠ v₀} := by
    have hdisj_diag : Disjoint T₀ Sym2.diagSet := Set.disjoint_left.mpr fun e he ↦
      (G.induce {v : V | v ≠ v₀}).not_isDiag_of_mem_edgeSet (hT₀.1 he)
    have htree : (fromEdgeSet T₀).edgeSet.ncard + 1 = Nat.card {v : V // v ≠ v₀} :=
      hT₀.2.ncard_edgeSet_add_one
    rwa [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdisj_diag] at htree
  have hV_card : Nat.card {v : V // v ≠ v₀} + 1 = Fintype.card V := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_option]
    exact Fintype.card_congr (Equiv.optionSubtypeNe v₀)
  have himg_ncard : {e ∈ T | v₀ ∉ e}.ncard = T₀.ncard := by
    rw [himg]; exact Set.ncard_image_of_injective T₀ (Sym2.map.injective Subtype.val_injective)
  rw [hsum, himg_ncard, hT.ncard_incident_eq_two]; omega

/-- On `[Fintype V]`, every `Finset` `1`-tree `T` satisfies `T.card = Fintype.card V`. -/
theorem IsOneTree.card_eq [Fintype V] {G : SimpleGraph V} {v₀ : V} {T : Finset (Sym2 V)}
    (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) : T.card = Fintype.card V := by
  rw [← Set.ncard_coe_finset, hT.ncard_eq]

/-- A `Finset` `1`-tree at `v₀` has `2` edges incident to `v₀`. -/
theorem IsOneTree.card_filter_mem_eq_two [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    {T : Finset (Sym2 V)} (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) :
    (T.filter (v₀ ∈ ·)).card = 2 := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]; exact hT.ncard_incident_eq_two

/-- Every `1`-tree `T` of `G` generates a connected spanning subgraph `fromEdgeSet T`. -/
theorem IsOneTree.connected_fromEdgeSet {G : SimpleGraph V} {v₀ : V} {T : Set (Sym2 V)}
    (hT : G.IsOneTree v₀ T) : (fromEdgeSet T).Connected := by
  obtain ⟨e, heT, hv₀e⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [hT.ncard_incident_eq_two]; decide)
  have hndiag : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hT.1 heT)
  obtain ⟨w, hw_ne, hadj⟩ : ∃ w : V, w ≠ v₀ ∧ (fromEdgeSet T).Adj v₀ w := by
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : x ≠ y := by simpa [Sym2.mk_isDiag_iff] using hndiag
      rcases Sym2.mem_iff.mp hv₀e with rfl | rfl
      · exact ⟨y, hxy.symm, (fromEdgeSet_adj T).mpr ⟨heT, hxy⟩⟩
      · exact ⟨x, hxy, (fromEdgeSet_adj T).mpr ⟨Sym2.eq_swap ▸ heT, hxy.symm⟩⟩
  have htree := (isOneTree_iff_induce_isTree.mp hT).2.1
  have hreach_w : ∀ u : V, (fromEdgeSet T).Reachable u w := fun u ↦ by
    by_cases hu : u = v₀
    · subst hu; exact hadj.reachable
    · exact (htree.connected ⟨u, hu⟩ ⟨w, hw_ne⟩).map (Embedding.induce {v : V | v ≠ v₀}).toHom
  exact { preconnected := fun u v ↦ (hreach_w u).trans (hreach_w v).symm, nonempty := ⟨v₀⟩ }
end OneTree

/-! ### Connected 2-regular subgraphs and Hamiltonian cycle lists -/

section TwoRegular
variable {V : Type*}

/-- A connected `2`-regular spanning subgraph `H ⊆ E(G)` with finite edge set `H`. -/
def IsTwoRegularSubgraph (G : SimpleGraph V) (H : Finset (Sym2 V)) : Prop :=
  (H : Set (Sym2 V)) ⊆ G.edgeSet ∧
    (fromEdgeSet (H : Set (Sym2 V))).Connected ∧
    ∀ v : V, {e ∈ (H : Set (Sym2 V)) | v ∈ e}.ncard = 2

/-- Definitional equality for `SimpleGraph.IsTwoRegularSubgraph`. -/
theorem isTwoRegularSubgraph_def (G : SimpleGraph V) (H : Finset (Sym2 V)) :
    G.IsTwoRegularSubgraph H = ((H : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (fromEdgeSet (H : Set (Sym2 V))).Connected ∧
      ∀ v : V, {e ∈ (H : Set (Sym2 V)) | v ∈ e}.ncard = 2) := by rfl

/-- Characterization of `SimpleGraph.IsTwoRegularSubgraph`. -/
@[grind =] theorem isTwoRegularSubgraph_iff {G : SimpleGraph V}
    {H : Finset (Sym2 V)} : G.IsTwoRegularSubgraph H ↔
      (H : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (H : Set (Sym2 V))).Connected ∧
      ∀ v : V, {e ∈ (H : Set (Sym2 V)) | v ∈ e}.ncard = 2 := by rfl

/-- Every vertex has degree `2` in `fromEdgeSet (H : Set (Sym2 V))`. -/
theorem IsTwoRegularSubgraph.degree_fromEdgeSet {G : SimpleGraph V}
    {H : Finset (Sym2 V)} (hH : G.IsTwoRegularSubgraph H) (v : V)
    [Fintype ((fromEdgeSet (H : Set (Sym2 V))).neighborSet v)] :
    (fromEdgeSet (H : Set (Sym2 V))).degree v = 2 := by
  rw [← (fromEdgeSet (H : Set (Sym2 V))).ncard_incidenceSet]
  have hinc : (fromEdgeSet (H : Set (Sym2 V))).incidenceSet v =
      {e ∈ (H : Set (Sym2 V)) | v ∈ e} := by
    simp only [incidenceSet, edgeSet_fromEdgeSet_of_subset hH.1]
  rw [hinc]; exact hH.2.2 v

/-- `Finset.filter` characterization of `SimpleGraph.IsTwoRegularSubgraph`. -/
theorem isTwoRegularSubgraph_iff_filter [DecidableEq V] {G : SimpleGraph V}
    {H : Finset (Sym2 V)} : G.IsTwoRegularSubgraph H ↔
      (H : Set (Sym2 V)) ⊆ G.edgeSet ∧ (fromEdgeSet (H : Set (Sym2 V))).Connected ∧
      ∀ v : V, (H.filter (v ∈ ·)).card = 2 := by
  simp only [isTwoRegularSubgraph_iff, ← Set.ncard_coe_finset, Finset.coe_filter, Finset.mem_coe]

/-- Regular-degree characterization of `SimpleGraph.IsTwoRegularSubgraph`. -/
theorem isTwoRegularSubgraph_iff_isRegularOfDegree {G : SimpleGraph V}
    {H : Finset (Sym2 V)} [(fromEdgeSet (H : Set (Sym2 V))).LocallyFinite] :
    G.IsTwoRegularSubgraph H ↔ (H : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (fromEdgeSet (H : Set (Sym2 V))).Connected ∧
      (fromEdgeSet (H : Set (Sym2 V))).IsRegularOfDegree 2 := by
  refine ⟨fun hH ↦ ⟨hH.1, hH.2.1, fun v ↦ hH.degree_fromEdgeSet v⟩,
    fun ⟨hHG, hconn, hreg⟩ ↦ ⟨hHG, hconn, fun v ↦ ?_⟩⟩
  have hinc : {e ∈ (H : Set (Sym2 V)) | v ∈ e} =
      (fromEdgeSet (H : Set (Sym2 V))).incidenceSet v := by
    simp only [incidenceSet, edgeSet_fromEdgeSet_of_subset hHG]
  rw [hinc, (fromEdgeSet (H : Set (Sym2 V))).ncard_incidenceSet]; exact hreg v

/-- Every connected `2`-regular spanning subgraph of `G` has `Fintype.card V` edges. -/
theorem IsTwoRegularSubgraph.card_eq [Fintype V] {G : SimpleGraph V} {H : Finset (Sym2 V)}
    (hH : G.IsTwoRegularSubgraph H) : H.card = Fintype.card V := by
  classical
  let K := fromEdgeSet (H : Set (Sym2 V))
  have hsum := K.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : V, K.degree v = 2 * Fintype.card V := by
    simp [K, hH.degree_fromEdgeSet, mul_comm]
  rw [← Set.ncard_coe_finset, coe_edgeFinset, edgeSet_fromEdgeSet_of_subset hH.1,
    Set.ncard_coe_finset, hdeg] at hsum
  omega

/-- Every connected `2`-regular spanning subgraph `H` of `G` is a `1`-tree at every `v₀ : V`. -/
theorem IsOneTree.of_isTwoRegularSubgraph [Finite V] {G : SimpleGraph V} {H : Finset (Sym2 V)}
    (hH : G.IsTwoRegularSubgraph H) (v₀ : V) : G.IsOneTree v₀ (H : Set (Sym2 V)) := by
  let _ := Fintype.ofFinite V
  classical
  let K := fromEdgeSet (H : Set (Sym2 V))
  let K' := K.induce {v : V | v ≠ v₀}
  have hKdeg (v : V) : K.degree v = 2 := hH.degree_fromEdgeSet v
  obtain ⟨a, b, -, hnab⟩ := Finset.card_eq_two.mp
    (by rw [K.card_neighborFinset_eq_degree, hKdeg v₀])
  have ha_adj : K.Adj v₀ a := (mem_neighborFinset K v₀ a).mp (hnab ▸ Finset.mem_insert_self _ _)
  have hb_adj : K.Adj v₀ b :=
    (mem_neighborFinset K v₀ b).mp (hnab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  let a' : {v : V // v ≠ v₀} := ⟨a, ha_adj.ne.symm⟩
  let b' : {v : V // v ≠ v₀} := ⟨b, hb_adj.ne.symm⟩
  have hK'_deg (z : {v : V // v ≠ v₀}) [Fintype (K'.neighborSet z)] :
      K'.degree z = if z = a' ∨ z = b' then 1 else 2 := by
    have hbij : ((K.neighborFinset z.1).erase v₀).card = (K'.neighborFinset z).card :=
      Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp hw).1⟩)
        (fun w hw ↦ by simpa [mem_neighborFinset, K', induce_adj] using
          (mem_neighborFinset K z.1 w).mp (Finset.mem_erase.mp hw).2)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun w hw ↦
          let hwK : K.Adj z.1 w.1 := by simpa [mem_neighborFinset, K', induce_adj] using hw
          ⟨w.1, Finset.mem_erase.mpr ⟨w.2, (mem_neighborFinset K z.1 w.1).mpr hwK⟩, rfl⟩)
    have hadj : K.Adj z.1 v₀ ↔ z = a' ∨ z = b' := by
      rw [adj_comm, ← mem_neighborFinset K v₀ z.1, hnab, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]
    rw [← K'.card_neighborFinset_eq_degree, ← hbij]
    split_ifs with h
    · rw [Finset.card_erase_of_mem ((mem_neighborFinset K z.1 v₀).mpr (hadj.mpr h)),
        K.card_neighborFinset_eq_degree, hKdeg z.1]
    · rw [Finset.erase_eq_of_notMem (by rw [mem_neighborFinset]; exact mt hadj.mp h),
        K.card_neighborFinset_eq_degree, hKdeg z.1]
  have hab_reach : K'.Reachable a' b' := by
    by_contra hnr
    let R := K'.induce {z : {v : V // v ≠ v₀} | K'.Reachable a' z}
    have hR_deg (z) [Fintype (R.neighborSet z)] : R.degree z = K'.degree z.1 := by
      have hcard : (R.neighborFinset z).card = (K'.neighborFinset z.1).card :=
        Finset.card_bij (fun w _ ↦ w.1)
          (fun w hw ↦ (mem_neighborFinset K' z.1 w.1).mpr
            (by simpa [mem_neighborFinset, R, induce_adj] using hw))
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ let hw' := (mem_neighborFinset K' z.1 w).mp hw
            ⟨⟨w, z.2.trans hw'.reachable⟩,
              by simpa [mem_neighborFinset, R, induce_adj] using hw', rfl⟩)
      rw [← R.card_neighborFinset_eq_degree, ← K'.card_neighborFinset_eq_degree, hcard]
    let aR : ↑{z : {v : V // v ≠ v₀} | K'.Reachable a' z} := ⟨a', .refl _⟩
    have heven := R.even_card_odd_degree_vertices
    rw [Finset.card_eq_one.mpr ⟨aR, by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hzb : z.1 ≠ b' := fun h ↦ hnr (h ▸ z.2)
      rw [hR_deg, hK'_deg z.1]
      by_cases hza : z.1 = a'
      · have h1 : z.1 = a' ∨ z.1 = b' := Or.inl hza
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Subtype.ext_iff]
        exact iff_of_true (by decide) hza
      · have h2 : ¬ (z.1 = a' ∨ z.1 = b') := not_or.mpr ⟨hza, hzb⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, Subtype.ext_iff]
        exact iff_of_false (by decide) hza⟩] at heven
    exact absurd heven (by decide)
  have hK'_conn : K'.Connected := by
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨a'⟩ }
    suffices h : ∀ u : {v : V // v ≠ v₀}, K'.Reachable a' u from (h x).symm.trans (h y)
    intro u; obtain ⟨p, hp⟩ := hH.2.1.exists_isPath v₀ u.1
    obtain ⟨y, hadj, q, rfl⟩ := Walk.exists_eq_cons_of_ne u.2.symm p
    have hq_reach : K'.Reachable ⟨y, hadj.ne.symm⟩ u :=
      (q.induce {v : V | v ≠ v₀} fun z hz hzv ↦
        ((Walk.cons_isPath_iff hadj q).mp hp).2 (hzv ▸ hz)).reachable
    have hy_mem : y ∈ K.neighborFinset v₀ := (mem_neighborFinset K v₀ y).mpr hadj
    rw [hnab, Finset.mem_insert, Finset.mem_singleton] at hy_mem
    rcases hy_mem with rfl | rfl
    · exact hq_reach
    · exact hab_reach.trans hq_reach
  have hK'_tree : K'.IsTree := by
    rw [isTree_iff_connected_and_card]; refine ⟨hK'_conn, ?_⟩
    have h3 : 3 ≤ Fintype.card V := by
      have hlt := K.degree_lt_card_verts v₀; rw [hKdeg v₀] at hlt; omega
    have hsum_f : (H.filter (v₀ ∉ ·)).card + (H.filter (v₀ ∈ ·)).card = H.card := by
      simpa using Finset.card_filter_add_card_filter_not (s := H) (p := (v₀ ∉ ·))
    have hnon_nc : {e ∈ (H : Set (Sym2 V)) | v₀ ∉ e}.ncard = Fintype.card V - 2 := by
      have hf : {e ∈ (H : Set (Sym2 V)) | v₀ ∉ e} = ((H.filter (v₀ ∉ ·) : Finset _) : Set _) := by
        ext e; simp
      rw [hf, Set.ncard_coe_finset]
      rw [hH.card_eq, (isTwoRegularSubgraph_iff_filter.mp hH).2.2 v₀] at hsum_f; omega
    have hK'_edge : K'.edgeSet =
        Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' (H : Set (Sym2 V)) := by
      dsimp only [K', K]; rw [← fromEdgeSet_preimage_sym2Map]
      exact edgeSet_fromEdgeSet_of_subset (preimage_sym2Map_subset_induce hH.1)
    have hcard_e : K'.edgeSet.ncard = Fintype.card V - 2 := by
      rw [hK'_edge, ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        image_sym2Map_preimage_compl, hnon_nc]
    have hcard_v : Nat.card ↑{v : V | v ≠ v₀} = Fintype.card V - 1 := by
      have h1 : Nat.card ↑{v : V | v ≠ v₀} = Nat.card {v : V // v ≠ v₀} := rfl
      rw [h1, Nat.card_eq_fintype_card]
      have hopt := Fintype.card_congr (Equiv.optionSubtypeNe v₀)
      rw [Fintype.card_option] at hopt; omega
    rw [Nat.card_coe_set_eq, hcard_e, hcard_v]; omega
  exact isOneTree_iff_induce_isTree.mpr ⟨hH.1, hK'_tree, hH.2.2 v₀⟩

/-- The cyclic list of undirected edges along a vertex list `C`. -/
def cycleListEdges (C : List V) : List (Sym2 V) :=
  List.zipWith Sym2.mk C (C.rotate 1)

/-- Definitional formula for `SimpleGraph.cycleListEdges`. -/
theorem cycleListEdges_def (C : List V) :
    cycleListEdges C = List.zipWith Sym2.mk C (C.rotate 1) := by rfl

/-- The length of `SimpleGraph.cycleListEdges C` equals `C.length`. -/
@[simp] theorem cycleListEdges_length (C : List V) : (cycleListEdges C).length = C.length := by
  simp [cycleListEdges_def]

/-- The `i`-th edge of `SimpleGraph.cycleListEdges C` joins `C[i]` to `C[(i + 1) % C.length]`. -/
theorem getElem_cycleListEdges {C : List V} {i : ℕ} (hi : i < (cycleListEdges C).length) :
    (cycleListEdges C)[i] = s(C[i]'(by simpa using hi),
      C[(i + 1) % C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i)
        (by simpa using hi)))) := by
  have hiC : i < C.length := by simpa using hi
  simp only [cycleListEdges_def, List.getElem_zipWith]
  congr 1; simp

/-- The `Finset` of cyclic edges along a vertex list `C`. -/
def cycleListEdgeFinset [DecidableEq V] (C : List V) : Finset (Sym2 V) :=
  (cycleListEdges C).toFinset

/-- Definitional equality for `SimpleGraph.cycleListEdgeFinset`. -/
theorem cycleListEdgeFinset_def [DecidableEq V] (C : List V) :
    cycleListEdgeFinset C = (cycleListEdges C).toFinset := by rfl

/-- Membership characterization for `SimpleGraph.cycleListEdgeFinset`. -/
@[simp, grind =] theorem mem_cycleListEdgeFinset_iff [DecidableEq V] {C : List V} {e : Sym2 V} :
    e ∈ cycleListEdgeFinset C ↔ e ∈ cycleListEdges C := by
  simp [cycleListEdgeFinset_def]

/-- For a `Nodup` list `C` of length at least `3`, `SimpleGraph.cycleListEdges C` is `Nodup`. -/
theorem nodup_cycleListEdges {C : List V} (hC : C.Nodup) (h3 : 3 ≤ C.length) :
    (cycleListEdges C).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < C.length := by simpa using hi
  have hj' : j < C.length := by simpa using hj
  dsimp only at hij
  rw [getElem_cycleListEdges hi, getElem_cycleListEdges hj, Sym2.eq_iff] at hij
  have hinj := List.nodup_iff_injective_getElem.mp hC
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (congrArg (Fin.val : Fin C.length → ℕ)
      (hinj (show (fun m : Fin C.length ↦ C[m.val]) ⟨i, hi'⟩ =
        (fun m : Fin C.length ↦ C[m.val]) ⟨j, hj'⟩ from h1)))
  · have h1' := congrArg (Fin.val : Fin C.length → ℕ)
      (hinj (show (fun m : Fin C.length ↦ C[m.val]) ⟨i, hi'⟩ =
        (fun m : Fin C.length ↦ C[m.val]) ⟨(j + 1) % C.length, Nat.mod_lt _ (by omega)⟩ from h1))
    have h2' := congrArg (Fin.val : Fin C.length → ℕ)
      (hinj (show (fun m : Fin C.length ↦ C[m.val])
        ⟨(i + 1) % C.length, Nat.mod_lt _ (by omega)⟩ =
        (fun m : Fin C.length ↦ C[m.val]) ⟨j, hj'⟩ from h2))
    dsimp only at h1' h2'
    by_cases hi1 : i + 1 < C.length <;> by_cases hj1 : j + 1 < C.length
    · rw [Nat.mod_eq_of_lt hi1] at h2'; rw [Nat.mod_eq_of_lt hj1] at h1'; omega
    · have hjC : j + 1 = C.length := by omega
      rw [Nat.mod_eq_of_lt hi1] at h2'; rw [hjC, Nat.mod_self] at h1'; omega
    · have hiC : i + 1 = C.length := by omega
      rw [hiC, Nat.mod_self] at h2'; rw [Nat.mod_eq_of_lt hj1] at h1'; omega
    · have hiC : i + 1 = C.length := by omega
      have hjC : j + 1 = C.length := by omega
      rw [hiC, Nat.mod_self] at h2'; rw [hjC, Nat.mod_self] at h1'; omega

/-- For a `Nodup` list `C` of length at least `3`, `(cycleListEdgeFinset C).card = C.length`. -/
theorem card_cycleListEdgeFinset [DecidableEq V] {C : List V} (hC : C.Nodup) (h3 : 3 ≤ C.length) :
    (cycleListEdgeFinset C).card = C.length := by
  rw [cycleListEdgeFinset_def, List.toFinset_card_of_nodup (nodup_cycleListEdges hC h3),
    cycleListEdges_length]

private lemma fin_sub_val_eq_one_iff_mod {n : ℕ} (hn : 2 ≤ n) (i j : Fin n) :
    (j - i).val = 1 ↔ j.val = (i.val + 1) % n := by
  rcases le_or_gt i j with hij | hij
  · rw [Fin.sub_val_of_le hij]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have : i.val + 1 = j.val := by omega
      rw [this, Nat.mod_eq_of_lt j.isLt]
    · by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at h; omega
  · rw [Fin.coe_sub_iff_lt.mpr hij]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hi : i.val + 1 = n := by omega
      have hj : j.val = 0 := by omega
      rw [hi, hj, Nat.mod_self]
    · by_cases hlt : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have hi : i.val + 1 = n := by omega
        rw [hi, Nat.mod_self] at h; omega

private lemma degree_cycleGraph {n : ℕ} (hn : 3 ≤ n) (u : Fin n) :
    (cycleGraph n).degree u = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact cycleGraph_degree_three_le

/-- A `Nodup` list `C` covering all `Fintype.card V ≥ 3` vertices whose cyclic edges lie in `G`
induces a connected `2`-regular spanning subgraph `cycleListEdgeFinset C` of `G`. -/
theorem isTwoRegularSubgraph_cycleListEdgeFinset [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {C : List V} (hC : C.Nodup) (hlen : C.length = Fintype.card V) (h3 : 3 ≤ Fintype.card V)
    (hCG : (cycleListEdgeFinset C : Set (Sym2 V)) ⊆ G.edgeSet) :
    G.IsTwoRegularSubgraph (cycleListEdgeFinset C) := by
  have hC3 : 3 ≤ C.length := hlen ▸ h3
  let n := C.length
  let f : Fin n → V := fun i ↦ C[i.val]
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hC hij))
  let eqv : Fin n ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n, hlen]⟩)
  let K := fromEdgeSet (cycleListEdgeFinset C : Set (Sym2 V))
  let iso : cycleGraph n ≃g K :=
    { toEquiv := eqv
      map_rel_iff' := fun {i j} ↦ by
        have hK : K.Adj (eqv i) (eqv j) ↔ s(f i, f j) ∈ cycleListEdges C ∧ i ≠ j := by
          simp [K, fromEdgeSet_adj, eqv, hf_inj.ne_iff]
        rw [hK, cycleGraph_adj', List.mem_iff_getElem]
        have hmem : (∃ k, ∃ (hk : k < (cycleListEdges C).length),
            (cycleListEdges C)[k] = s(f i, f j)) ↔
            j.val = (i.val + 1) % n ∨ i.val = (j.val + 1) % n := by
          have hinv := List.nodup_iff_injective_getElem.mp hC
          constructor
          · rintro ⟨k, hk, hkeq⟩
            have hkC : k < C.length := (cycleListEdges_length C) ▸ hk
            rw [getElem_cycleListEdges hk, Sym2.eq_iff] at hkeq
            rcases hkeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              have hk' := congrArg (Fin.val : Fin C.length → ℕ)
                (hinv (show (fun m : Fin C.length ↦ C[m.val]) ⟨k, hkC⟩ =
                  (fun m : Fin C.length ↦ C[m.val]) ⟨i.val, i.isLt⟩ from h1))
              have hj' := congrArg (Fin.val : Fin C.length → ℕ)
                (hinv (show (fun m : Fin C.length ↦ C[m.val])
                  ⟨(k + 1) % C.length, Nat.mod_lt _ (by omega)⟩ =
                  (fun m : Fin C.length ↦ C[m.val]) ⟨j.val, j.isLt⟩ from h2))
              dsimp only at hk' hj'
              change (k + 1) % n = j.val at hj'
              rw [hk'] at hj'; exact hj'.symm
            · right
              have hk' := congrArg (Fin.val : Fin C.length → ℕ)
                (hinv (show (fun m : Fin C.length ↦ C[m.val]) ⟨k, hkC⟩ =
                  (fun m : Fin C.length ↦ C[m.val]) ⟨j.val, j.isLt⟩ from h1))
              have hi' := congrArg (Fin.val : Fin C.length → ℕ)
                (hinv (show (fun m : Fin C.length ↦ C[m.val])
                  ⟨(k + 1) % C.length, Nat.mod_lt _ (by omega)⟩ =
                  (fun m : Fin C.length ↦ C[m.val]) ⟨i.val, i.isLt⟩ from h2))
              dsimp only at hk' hi'
              change (k + 1) % n = i.val at hi'
              rw [hk'] at hi'; exact hi'.symm
          · rintro (h | h)
            · refine ⟨i.val, (cycleListEdges_length C).symm ▸ i.isLt, ?_⟩
              rw [getElem_cycleListEdges ((cycleListEdges_length C).symm ▸ i.isLt), Sym2.eq_iff]
              left; exact ⟨rfl, by simp [f, n, h]⟩
            · refine ⟨j.val, (cycleListEdges_length C).symm ▸ j.isLt, ?_⟩
              rw [getElem_cycleListEdges ((cycleListEdges_length C).symm ▸ j.isLt), Sym2.eq_iff]
              right; exact ⟨rfl, by simp [f, n, h]⟩
        rw [hmem, ← fin_sub_val_eq_one_iff_mod (by omega) i j,
          ← fin_sub_val_eq_one_iff_mod (by omega) j i, or_comm]
        refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, fun hij ↦ ?_⟩⟩
        subst hij
        have hzero : (i - i).val = 0 := by rw [Fin.sub_val_of_le (le_refl i), Nat.sub_self]
        omega }
  have hconn : K.Connected := by
    have hcyc : (cycleGraph n).Connected := by
      have hc := connected_cycleGraph_add_one (n := n - 1)
      rwa [show n - 1 + 1 = n by omega] at hc
    exact { preconnected := fun u v ↦ by
              obtain ⟨p⟩ := hcyc (iso.symm u) (iso.symm v)
              exact ⟨(p.map iso.toHom).copy (iso.apply_symm_apply u) (iso.apply_symm_apply v)⟩
            nonempty := ⟨eqv ⟨0, by omega⟩⟩ }
  refine isTwoRegularSubgraph_iff_isRegularOfDegree.mpr ⟨hCG, hconn, fun v ↦ ?_⟩
  have hdeg := iso.degree_eq (iso.symm v)
  rw [iso.apply_symm_apply] at hdeg
  change K.degree v = 2; rw [hdeg]
  exact degree_cycleGraph hC3 (iso.symm v)

/-- Any `Nodup` cyclic Hamiltonian vertex list `C` of length `Fintype.card V ≥ 3` whose cyclic
edges lie in `G` yields a `1`-tree of `G` at every vertex `v₀ : V`. -/
theorem isOneTree_of_cycleList [Fintype V] [DecidableEq V] {G : SimpleGraph V} {C : List V}
    (hC : C.Nodup) (hlen : C.length = Fintype.card V) (h3 : 3 ≤ Fintype.card V)
    (hCG : (cycleListEdgeFinset C : Set (Sym2 V)) ⊆ G.edgeSet) (v₀ : V) :
    G.IsOneTree v₀ (cycleListEdgeFinset C : Set (Sym2 V)) :=
  IsOneTree.of_isTwoRegularSubgraph (isTwoRegularSubgraph_cycleListEdgeFinset hC hlen h3 hCG) v₀
end TwoRegular

/-! ### Held–Karp edge costs and Lagrangian lower bounds -/

section HeldKarpLagrangian
variable {V K : Type*}

/-- The Held–Karp Lagrangian modified edge cost `c s(u, v) + π u + π v`. -/
def heldKarpEdgeCost [AddCommGroup K] (c : Sym2 V → K) (π : V → K) (e : Sym2 V) : K :=
  Sym2.lift ⟨fun u v ↦ c s(u, v) + π u + π v, fun u v ↦ by
    dsimp only; rw [Sym2.eq_swap, add_assoc, add_comm (π u) (π v), ← add_assoc]⟩ e

/-- Definitional formula for `SimpleGraph.heldKarpEdgeCost`. -/
theorem heldKarpEdgeCost_def [AddCommGroup K] (c : Sym2 V → K) (π : V → K) :
    heldKarpEdgeCost c π = Sym2.lift ⟨fun u v ↦ c s(u, v) + π u + π v, fun u v ↦ by
      dsimp only; rw [Sym2.eq_swap, add_assoc, add_comm (π u) (π v), ← add_assoc]⟩ := by rfl

/-- Evaluation of `SimpleGraph.heldKarpEdgeCost` on `s(u, v)`. -/
@[simp, grind =] theorem heldKarpEdgeCost_mk [AddCommGroup K] (c : Sym2 V → K) (π : V → K)
    (u v : V) : heldKarpEdgeCost c π s(u, v) = c s(u, v) + π u + π v := by rfl

/-- Edge-sum formula for `heldKarpEdgeCost` over any loopless edge finset `H`. -/
theorem sum_heldKarpEdgeCost_eq [Fintype V] [DecidableEq V] [AddCommGroup K]
    (c : Sym2 V → K) (π : V → K) {H : Finset (Sym2 V)} (hH : ∀ e ∈ H, ¬ e.IsDiag) :
    ∑ e ∈ H, heldKarpEdgeCost c π e =
      ∑ e ∈ H, c e + ∑ v : V, (H.filter (v ∈ ·)).card • π v := by
  have he : ∀ e ∈ H, heldKarpEdgeCost c π e = c e + ∑ v ∈ e.toFinset, π v := fun e he ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hH _ he
      rw [heldKarpEdgeCost_mk, Sym2.toFinset_mk_eq, Finset.sum_pair huv, add_assoc]
  rw [Finset.sum_congr rfl he, Finset.sum_add_distrib]
  congr 1
  calc
    ∑ e ∈ H, ∑ v ∈ e.toFinset, π v
        = ∑ e ∈ H, ∑ v : V, if v ∈ e then π v else 0 :=
          Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.sum_filter]; congr 1; ext v; simp
    _ = ∑ v : V, ∑ e ∈ H, if v ∈ e then π v else 0 := Finset.sum_comm
    _ = ∑ v : V, (H.filter (v ∈ ·)).card • π v :=
          Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_filter, Finset.sum_const]

/-- On any connected `2`-regular subgraph `H`, `∑ e ∈ H, heldKarpEdgeCost c π e` shifts
`∑ e ∈ H, c e` by `(2 : ℕ) • ∑ v : V, π v`. -/
theorem sum_heldKarpEdgeCost_eq_of_isTwoRegularSubgraph [Fintype V] [AddCommGroup K]
    {G : SimpleGraph V} {H : Finset (Sym2 V)} (hH : G.IsTwoRegularSubgraph H)
    (c : Sym2 V → K) (π : V → K) :
    ∑ e ∈ H, heldKarpEdgeCost c π e = ∑ e ∈ H, c e + (2 : ℕ) • ∑ v : V, π v := by
  classical
  rw [sum_heldKarpEdgeCost_eq c π fun e he ↦ G.not_isDiag_of_mem_edgeSet (hH.1 he)]
  congr 1
  simp_rw [(isTwoRegularSubgraph_iff_filter.mp hH).2.2, ← Finset.smul_sum]

/-- **Held–Karp `1`-Tree Lower Bound**: if `L ≤ ∑ e ∈ T, heldKarpEdgeCost c π e` for all
`1`-trees `T` of `G` at `v₀`, then `L - (2 : ℕ) • ∑ v, π v ≤ ∑ e ∈ H, c e` for every
connected `2`-regular spanning subgraph `H`. -/
theorem heldKarp_oneTree_lower_bound [Fintype V] [AddCommGroup K] [PartialOrder K]
    [IsOrderedAddMonoid K] {G : SimpleGraph V} {v₀ : V} {c : Sym2 V → K} {π : V → K} {L : K}
    (hL : ∀ T : Finset (Sym2 V), G.IsOneTree v₀ (T : Set (Sym2 V)) →
      L ≤ ∑ e ∈ T, heldKarpEdgeCost c π e)
    {H : Finset (Sym2 V)} (hH : G.IsTwoRegularSubgraph H) :
    L - (2 : ℕ) • ∑ v : V, π v ≤ ∑ e ∈ H, c e := by
  have h1 := hL H (IsOneTree.of_isTwoRegularSubgraph hH v₀)
  rw [sum_heldKarpEdgeCost_eq_of_isTwoRegularSubgraph hH c π] at h1
  exact sub_le_iff_le_add.mpr h1

/-- Cyclic Hamiltonian list form of `SimpleGraph.heldKarp_oneTree_lower_bound`. -/
theorem heldKarp_oneTree_lower_bound_of_cycleList [Fintype V] [DecidableEq V] [AddCommGroup K]
    [PartialOrder K] [IsOrderedAddMonoid K] {G : SimpleGraph V} {v₀ : V} {c : Sym2 V → K}
    {π : V → K} {L : K}
    (hL : ∀ T : Finset (Sym2 V), G.IsOneTree v₀ (T : Set (Sym2 V)) →
      L ≤ ∑ e ∈ T, heldKarpEdgeCost c π e)
    {C : List V} (hC : C.Nodup) (hlen : C.length = Fintype.card V) (h3 : 3 ≤ Fintype.card V)
    (hCG : (cycleListEdgeFinset C : Set (Sym2 V)) ⊆ G.edgeSet) :
    L - (2 : ℕ) • ∑ v : V, π v ≤ ∑ e ∈ cycleListEdgeFinset C, c e :=
  heldKarp_oneTree_lower_bound hL (isTwoRegularSubgraph_cycleListEdgeFinset hC hlen h3 hCG)
end HeldKarpLagrangian

/-! ### Minimum-cost 1-tree construction via Kruskal's MST -/

section MinOneTree
variable {V K : Type*}

/-- Constructive minimum-cost `1`-tree of `G` rooted at `v₀` under cost `c`: Kruskal's MST on
`G.induce {v | v ≠ v₀}` union the two cheapest edges incident to `v₀`. -/
noncomputable def minOneTreeFinset [Fintype V] [DecidableEq V] [LinearOrder K]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v₀ : V) (c : Sym2 V → K) : Finset (Sym2 V) :=
  let _ := Fintype.ofFinite (G.induce {v : V | v ≠ v₀}).edgeSet
  let τ := Classical.choose (_root_.exists_equiv_monotone
    (fun e : ↥(G.induce {v : V | v ≠ v₀}).edgeFinset ↦ c (Sym2.map Subtype.val e.val)))
  let σ := Classical.choose (_root_.exists_equiv_monotone
    (fun e : ↥(G.edgeFinset.filter (v₀ ∈ ·)) ↦ c e.val))
  let T_rest := ((G.induce {v : V | v ≠ v₀}).kruskalFinset τ).image (Sym2.map Subtype.val)
  if h : 2 ≤ Fintype.card ↥(G.edgeFinset.filter (v₀ ∈ ·)) then
    T_rest ∪ {(σ ⟨0, by omega⟩).val, (σ ⟨1, by omega⟩).val}
  else
    ∅

/-- Definitional formula for `SimpleGraph.minOneTreeFinset`. -/
theorem minOneTreeFinset_def [Fintype V] [DecidableEq V] [LinearOrder K]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v₀ : V) (c : Sym2 V → K) :
    G.minOneTreeFinset v₀ c =
      let _ := Fintype.ofFinite (G.induce {v : V | v ≠ v₀}).edgeSet
      let τ := Classical.choose (_root_.exists_equiv_monotone
        (fun e : ↥(G.induce {v : V | v ≠ v₀}).edgeFinset ↦ c (Sym2.map Subtype.val e.val)))
      let σ := Classical.choose (_root_.exists_equiv_monotone
        (fun e : ↥(G.edgeFinset.filter (v₀ ∈ ·)) ↦ c e.val))
      let T_rest := ((G.induce {v : V | v ≠ v₀}).kruskalFinset τ).image (Sym2.map Subtype.val)
      if h : 2 ≤ Fintype.card ↥(G.edgeFinset.filter (v₀ ∈ ·)) then
        T_rest ∪ {(σ ⟨0, by omega⟩).val, (σ ⟨1, by omega⟩).val}
      else
        ∅ := by rfl

private lemma mem_image_sym2Map_notMem [DecidableEq V] {v₀ : V}
    {S : Finset (Sym2 {v : V // v ≠ v₀})} {e : Sym2 V}
    (he : e ∈ S.image (Sym2.map Subtype.val)) : v₀ ∉ e := by
  obtain ⟨e₀, _, rfl⟩ := Finset.mem_image.mp he
  induction e₀ using Sym2.ind with | _ a b => simp [Sym2.mem_iff, a.2.symm, b.2.symm]

/-- `G.minOneTreeFinset v₀ c` is a `1`-tree of `G` rooted at `v₀` whenever `G.induce {v | v ≠ v₀}`
is connected and `v₀` has at least `2` incident edges in `G`. -/
theorem isOneTree_minOneTreeFinset [Fintype V] [DecidableEq V] [LinearOrder K]
    {G : SimpleGraph V} [Fintype G.edgeSet] {v₀ : V} (c : Sym2 V → K)
    (hconn : (G.induce {v : V | v ≠ v₀}).Connected)
    (hdeg : 2 ≤ (G.edgeFinset.filter (v₀ ∈ ·)).card) :
    G.IsOneTree v₀ (G.minOneTreeFinset v₀ c : Set (Sym2 V)) := by
  let _ := Fintype.ofFinite (G.induce {v : V | v ≠ v₀}).edgeSet
  set τ := Classical.choose (_root_.exists_equiv_monotone
    (fun e : ↥(G.induce {v : V | v ≠ v₀}).edgeFinset ↦ c (Sym2.map Subtype.val e.val)))
  set σ := Classical.choose (_root_.exists_equiv_monotone
    (fun e : ↥(G.edgeFinset.filter (v₀ ∈ ·)) ↦ c e.val))
  have hcard : 2 ≤ Fintype.card ↥(G.edgeFinset.filter (v₀ ∈ ·)) := by simpa using hdeg
  let T₀ := (G.induce {v : V | v ≠ v₀}).kruskalFinset τ
  let E₀ : Finset (Sym2 V) := {(σ ⟨0, by omega⟩).val, (σ ⟨1, by omega⟩).val}
  have heq : G.minOneTreeFinset v₀ c = T₀.image (Sym2.map Subtype.val) ∪ E₀ := by
    rw [minOneTreeFinset_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcard)]
  have hT₀ : IsSpanningTree (G.induce {v : V | v ≠ v₀}) (T₀ : Set _) :=
    hconn.isSpanningTree_kruskalFinset τ
  have he₁₂ : (σ ⟨0, by omega⟩).val ≠ (σ ⟨1, by omega⟩).val := fun h ↦ by
    have h01 := congrArg Fin.val (σ.injective (Subtype.ext h)); simp at h01
  have he₁_mem := Finset.mem_filter.mp (σ ⟨0, by omega⟩).2
  have he₂_mem := Finset.mem_filter.mp (σ ⟨1, by omega⟩).2
  have hE₀_inc : ∀ e ∈ E₀, v₀ ∈ e := fun e he ↦ by
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact he₁_mem.2
    · obtain rfl := Finset.mem_singleton.mp he'; exact he₂_mem.2
  have hT₀_sub : ((T₀.image (Sym2.map Subtype.val) : Finset (Sym2 V)) : Set (Sym2 V)) ⊆
      G.edgeSet := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    induction e₀ using Sym2.ind with
    | _ a b => simpa [mem_edgeSet, induce_adj] using hT₀.1 (Finset.mem_coe.mpr he₀)
  have hE₀_sub : (E₀ : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | he'
    · exact mem_edgeFinset.mp he₁_mem.1
    · obtain rfl := Finset.mem_singleton.mp he'; exact mem_edgeFinset.mp he₂_mem.1
  have hrest : {e ∈ (G.minOneTreeFinset v₀ c : Set (Sym2 V)) | v₀ ∉ e} =
      Sym2.map Subtype.val '' (T₀ : Set (Sym2 {v : V // v ≠ v₀})) := by
    ext e; simp only [heq, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.mem_image]
    refine ⟨fun ⟨h, h2⟩ ↦ h.elim (by simpa using ·) (fun h1 ↦ absurd (hE₀_inc e h1) h2), ?_⟩
    rintro ⟨e₀, he₀, rfl⟩
    exact ⟨Or.inl (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩),
      mem_image_sym2Map_notMem (Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩)⟩
  have hinc : {e ∈ (G.minOneTreeFinset v₀ c : Set (Sym2 V)) | v₀ ∈ e} = (E₀ : Set _) := by
    ext e; simp only [heq, Finset.coe_union, Set.mem_union, Finset.mem_coe]
    exact ⟨fun ⟨h, h2⟩ ↦ h.elim (fun h1 ↦ absurd h2 (mem_image_sym2Map_notMem h1)) id,
      fun h1 ↦ ⟨Or.inr h1, hE₀_inc e h1⟩⟩
  refine ⟨by rw [heq, Finset.coe_union]; exact Set.union_subset hT₀_sub hE₀_sub,
    ⟨(T₀ : Set _), hT₀, hrest⟩, ?_⟩
  rw [hinc, Set.ncard_coe_finset, Finset.card_pair he₁₂]

/-- `G.minOneTreeFinset v₀ c` minimizes total edge cost `∑ e ∈ T, c e` over all `1`-trees `T`. -/
theorem sum_minOneTreeFinset_le_sum_of_isOneTree [Fintype V] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {G : SimpleGraph V} [Fintype G.edgeSet] {v₀ : V} (c : Sym2 V → K)
    (hconn : (G.induce {v : V | v ≠ v₀}).Connected)
    (hdeg : 2 ≤ (G.edgeFinset.filter (v₀ ∈ ·)).card)
    {T : Finset (Sym2 V)} (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) :
    ∑ e ∈ G.minOneTreeFinset v₀ c, c e ≤ ∑ e ∈ T, c e := by
  let _ := Fintype.ofFinite (G.induce {v : V | v ≠ v₀}).edgeSet
  set τ := Classical.choose (_root_.exists_equiv_monotone
    (fun e : ↥(G.induce {v : V | v ≠ v₀}).edgeFinset ↦ c (Sym2.map Subtype.val e.val)))
  have hτ := Classical.choose_spec (_root_.exists_equiv_monotone
    (fun e : ↥(G.induce {v : V | v ≠ v₀}).edgeFinset ↦ c (Sym2.map Subtype.val e.val)))
  set σ := Classical.choose (_root_.exists_equiv_monotone
    (fun e : ↥(G.edgeFinset.filter (v₀ ∈ ·)) ↦ c e.val))
  have hσ := Classical.choose_spec (_root_.exists_equiv_monotone
    (fun e : ↥(G.edgeFinset.filter (v₀ ∈ ·)) ↦ c e.val))
  have hcard : 2 ≤ Fintype.card ↥(G.edgeFinset.filter (v₀ ∈ ·)) := by simpa using hdeg
  let T₀ := (G.induce {v : V | v ≠ v₀}).kruskalFinset τ
  let E₀ : Finset (Sym2 V) := {(σ ⟨0, by omega⟩).val, (σ ⟨1, by omega⟩).val}
  have heq : G.minOneTreeFinset v₀ c = T₀.image (Sym2.map Subtype.val) ∪ E₀ := by
    rw [minOneTreeFinset_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcard)]
  have hdisj : Disjoint (T₀.image (Sym2.map Subtype.val)) E₀ :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦ mem_image_sym2Map_notMem he1 <| by
      rcases Finset.mem_insert.mp he2 with rfl | he2'
      · exact (Finset.mem_filter.mp (σ ⟨0, by omega⟩).2).2
      · obtain rfl := Finset.mem_singleton.mp he2'
        exact (Finset.mem_filter.mp (σ ⟨1, by omega⟩).2).2
  have hinj : Function.Injective (Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hT_split : ∑ e ∈ T, c e = ∑ e ∈ T.filter (v₀ ∉ ·), c e + ∑ e ∈ T.filter (v₀ ∈ ·), c e := by
    simpa [not_not] using (Finset.sum_filter_add_sum_filter_not T (v₀ ∉ ·) c).symm
  have hmin_split : ∑ e ∈ G.minOneTreeFinset v₀ c, c e =
      ∑ e ∈ T₀.image (Sym2.map Subtype.val), c e + ∑ e ∈ E₀, c e := by
    rw [heq, Finset.sum_union hdisj]
  have h1 : ∑ e ∈ T₀.image (Sym2.map Subtype.val), c e ≤ ∑ e ∈ T.filter (v₀ ∉ ·), c e := by
    obtain ⟨S₀, hS₀, himg⟩ := hT.exists_isSpanningTree_induce
    let T₀' : Finset (Sym2 {v : V // v ≠ v₀}) :=
      (T.filter (v₀ ∉ ·)).preimage (Sym2.map Subtype.val) hinj.injOn
    have hT₀'_coe : (T₀' : Set (Sym2 {v : V // v ≠ v₀})) = S₀ := by
      have himg' : ((T.filter (v₀ ∉ ·) : Finset (Sym2 V)) : Set _) =
          Sym2.map Subtype.val '' S₀ := by
        simpa [Finset.coe_filter] using himg
      have hpre := congrArg (Sym2.map (Subtype.val : {v : V // v ≠ v₀} → V) ⁻¹' ·) himg'
      rw [hinj.preimage_image] at hpre; simpa [T₀'] using hpre
    have hT₀'_img : T₀'.image (Sym2.map Subtype.val) = T.filter (v₀ ∉ ·) :=
      Finset.coe_injective <| by rw [Finset.coe_image, hT₀'_coe, ← himg]; simp
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h),
      ← hT₀'_img, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    exact hconn.sum_kruskalFinset_le_sum_of_isSpanningTree
      (c := fun e ↦ c (Sym2.map Subtype.val e)) hτ (hT₀'_coe.symm ▸ hS₀)
  have h2 : ∑ e ∈ E₀, c e ≤ ∑ e ∈ T.filter (v₀ ∈ ·), c e := by
    obtain ⟨a, b, hab, hTab⟩ := Finset.card_eq_two.mp hT.card_filter_mem_eq_two
    have ha_inc : a ∈ T.filter (v₀ ∈ ·) := by rw [hTab]; exact Finset.mem_insert_self _ _
    have hb_inc : b ∈ T.filter (v₀ ∈ ·) := by
      rw [hTab]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have ha_mem : a ∈ G.edgeFinset.filter (v₀ ∈ ·) := Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr (hT.1 (Finset.mem_filter.mp ha_inc).1), (Finset.mem_filter.mp ha_inc).2⟩
    have hb_mem : b ∈ G.edgeFinset.filter (v₀ ∈ ·) := Finset.mem_filter.mpr
      ⟨mem_edgeFinset.mpr (hT.1 (Finset.mem_filter.mp hb_inc).1), (Finset.mem_filter.mp hb_inc).2⟩
    let i := σ.symm ⟨a, ha_mem⟩; let j := σ.symm ⟨b, hb_mem⟩
    have hij_ne : i ≠ j := fun h ↦ hab (congrArg Subtype.val (σ.symm.injective h))
    have hE₀_ne : (σ ⟨0, by omega⟩).val ≠ (σ ⟨1, by omega⟩).val := fun h ↦ by
      have h01 := congrArg Fin.val (σ.injective (Subtype.ext h)); simp at h01
    rw [Finset.sum_pair hE₀_ne, hTab, Finset.sum_pair hab]
    have ha_eq : c (σ i).val = c a := by simp [i]
    have hb_eq : c (σ j).val = c b := by simp [j]
    rcases lt_trichotomy i j with hij | hij | hij
    · exact add_le_add ((hσ (Fin.le_def.mpr (Nat.zero_le _))).trans_eq ha_eq)
        ((hσ (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)))).trans_eq hb_eq)
    · exact absurd hij hij_ne
    · rw [add_comm (c a) (c b)]
      exact add_le_add ((hσ (Fin.le_def.mpr (Nat.zero_le _))).trans_eq hb_eq)
        ((hσ (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt
          (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)))).trans_eq ha_eq)
  rw [hmin_split, hT_split]; exact add_le_add h1 h2

/-- **Existence of a Minimum-Cost `1`-Tree**: under connectivity of `G.induce {v | v ≠ v₀}` and
`2 ≤ (G.edgeFinset.filter (v₀ ∈ ·)).card`, there exists a `1`-tree `Tmin` of size `Fintype.card V`
minimizing `∑ e ∈ T, c e` over all `1`-trees `T` of `G` at `v₀`. -/
theorem exists_min_oneTree [Fintype V] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v₀ : V) (c : Sym2 V → K)
    (hconn : (G.induce {v : V | v ≠ v₀}).Connected)
    (hdeg : 2 ≤ (G.edgeFinset.filter (v₀ ∈ ·)).card) :
    ∃ Tmin : Finset (Sym2 V), G.IsOneTree v₀ (Tmin : Set (Sym2 V)) ∧
      Tmin.card = Fintype.card V ∧
      ∀ T : Finset (Sym2 V), G.IsOneTree v₀ (T : Set (Sym2 V)) →
        ∑ e ∈ Tmin, c e ≤ ∑ e ∈ T, c e :=
  ⟨G.minOneTreeFinset v₀ c, isOneTree_minOneTreeFinset c hconn hdeg,
    (isOneTree_minOneTreeFinset c hconn hdeg).card_eq,
    fun _ hT ↦ sum_minOneTreeFinset_le_sum_of_isOneTree c hconn hdeg hT⟩

/-- Constructive Held–Karp lower bound evaluated at `G.minOneTreeFinset v₀ (heldKarpEdgeCost c π)`
for any connected `2`-regular spanning subgraph `H`. -/
theorem heldKarp_minOneTree_lower_bound [Fintype V] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (G : SimpleGraph V) [Fintype G.edgeSet] (v₀ : V) (c : Sym2 V → K) (π : V → K)
    (hconn : (G.induce {v : V | v ≠ v₀}).Connected)
    (hdeg : 2 ≤ (G.edgeFinset.filter (v₀ ∈ ·)).card)
    {H : Finset (Sym2 V)} (hH : G.IsTwoRegularSubgraph H) :
    ∑ e ∈ G.minOneTreeFinset v₀ (heldKarpEdgeCost c π), heldKarpEdgeCost c π e -
        (2 : ℕ) • ∑ v : V, π v ≤
      ∑ e ∈ H, c e :=
  heldKarp_oneTree_lower_bound
    (fun _ hT ↦ sum_minOneTreeFinset_le_sum_of_isOneTree (heldKarpEdgeCost c π) hconn hdeg hT) hH
end MinOneTree

/-! ### Held–Karp subgradient update and dual inequalities -/

section Subgradient
variable {V : Type*}

/-- One Held–Karp subgradient ascent step on vertex multipliers `π : V → ℝ` along the degree
residual `(T.filter (v ∈ ·)).card - 2` of a `1`-tree `T`. -/
def heldKarpSubgradientStep [DecidableEq V] (π : V → ℝ) (T : Finset (Sym2 V)) (step : ℝ)
    (v : V) : ℝ :=
  π v + step * (((T.filter (v ∈ ·)).card : ℝ) - 2)

/-- Definitional formula for `SimpleGraph.heldKarpSubgradientStep`. -/
theorem heldKarpSubgradientStep_def [DecidableEq V] (π : V → ℝ) (T : Finset (Sym2 V))
    (step : ℝ) :
    heldKarpSubgradientStep π T step =
      fun v ↦ π v + step * (((T.filter (v ∈ ·)).card : ℝ) - 2) := by rfl

/-- Pointwise evaluation of `SimpleGraph.heldKarpSubgradientStep`. -/
@[simp, grind =] theorem heldKarpSubgradientStep_apply [DecidableEq V] (π : V → ℝ)
    (T : Finset (Sym2 V)) (step : ℝ) (v : V) :
    heldKarpSubgradientStep π T step v =
      π v + step * (((T.filter (v ∈ ·)).card : ℝ) - 2) := by rfl

private lemma sum_degree_residual_eq_zero [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} {T : Finset (Sym2 V)} (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) :
    ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) = 0 := by
  have hsum_nat : ∑ v : V, (T.filter (v ∈ ·)).card = 2 * T.card := by
    calc
      ∑ v : V, (T.filter (v ∈ ·)).card
          = ∑ v : V, ∑ e ∈ T, if v ∈ e then 1 else 0 :=
            Finset.sum_congr rfl fun v _ ↦ by rw [Finset.card_filter]
      _ = ∑ e ∈ T, ∑ v : V, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ T, e.toFinset.card :=
            Finset.sum_congr rfl fun e _ ↦ by rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ _ ∈ T, 2 := Finset.sum_congr rfl fun e he ↦ Sym2.card_toFinset_of_not_isDiag e
            (G.not_isDiag_of_mem_edgeSet (hT.1 (Finset.mem_coe.mpr he)))
      _ = 2 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hT.card_eq] at hsum_nat
  have hsum : ∑ v : V, ((T.filter (v ∈ ·)).card : ℝ) = 2 * (Fintype.card V : ℝ) := by
    exact_mod_cast hsum_nat
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- The Held–Karp subgradient step preserves `∑ v : V, π v` for any `1`-tree `T`. -/
theorem sum_heldKarpSubgradientStep [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (π : V → ℝ) {T : Finset (Sym2 V)} (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) (step : ℝ) :
    ∑ v : V, heldKarpSubgradientStep π T step v = ∑ v : V, π v := by
  simp_rw [heldKarpSubgradientStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_degree_residual_eq_zero hT, mul_zero, add_zero]

/-- Exact affine change in `∑ e ∈ T, heldKarpEdgeCost c π e - 2 * ∑ π` between `π` and `π'`. -/
theorem sum_heldKarpEdgeCost_sub_eq [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (c : Sym2 V → ℝ) (π π' : V → ℝ) {T : Finset (Sym2 V)}
    (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) :
    (∑ e ∈ T, heldKarpEdgeCost c π' e - 2 * ∑ v : V, π' v) -
        (∑ e ∈ T, heldKarpEdgeCost c π e - 2 * ∑ v : V, π v) =
      ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) * (π' v - π v) := by
  have hndiag : ∀ e ∈ T, ¬ e.IsDiag :=
    fun e he ↦ G.not_isDiag_of_mem_edgeSet (hT.1 (Finset.mem_coe.mpr he))
  rw [sum_heldKarpEdgeCost_eq c π' hndiag, sum_heldKarpEdgeCost_eq c π hndiag]
  have hsum_eq : (∑ e ∈ T, c e + ∑ v : V, (T.filter (v ∈ ·)).card • π' v - 2 * ∑ v : V, π' v) -
      (∑ e ∈ T, c e + ∑ v : V, (T.filter (v ∈ ·)).card • π v - 2 * ∑ v : V, π v) =
      (∑ v : V, ((T.filter (v ∈ ·)).card : ℝ) * π' v - ∑ v : V, 2 * π' v) -
      (∑ v : V, ((T.filter (v ∈ ·)).card : ℝ) * π v - ∑ v : V, 2 * π v) := by
    simp only [nsmul_eq_mul, Finset.mul_sum]; ring
  rw [hsum_eq, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

/-- Exact evaluation of `∑ e ∈ T, heldKarpEdgeCost c π' e` after one step along `T`. -/
theorem sum_heldKarpEdgeCost_subgradientStep [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (c : Sym2 V → ℝ) (π : V → ℝ) {T : Finset (Sym2 V)}
    (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) (step : ℝ) :
    ∑ e ∈ T, heldKarpEdgeCost c (heldKarpSubgradientStep π T step) e =
      ∑ e ∈ T, heldKarpEdgeCost c π e +
        step * ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) ^ 2 := by
  have h1 := sum_heldKarpEdgeCost_sub_eq c π (heldKarpSubgradientStep π T step) hT
  rw [sum_heldKarpSubgradientStep π hT step] at h1
  have h2 : ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) *
      (heldKarpSubgradientStep π T step v - π v) =
      step * ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by
      rw [heldKarpSubgradientStep_apply]; ring
  linarith

/-- **Held–Karp Dual Subgradient Inequality**: if `T'` minimizes `heldKarpEdgeCost c π'` among
`1`-trees of `G` at `v₀`, then its Lagrangian value is bounded by the affine tangent of any
`1`-tree `T` at `π`. -/
theorem heldKarp_subgradient_dual_le [Fintype V] [DecidableEq V] {G : SimpleGraph V} {v₀ : V}
    (c : Sym2 V → ℝ) (π π' : V → ℝ) {T T' : Finset (Sym2 V)}
    (hT : G.IsOneTree v₀ (T : Set (Sym2 V)))
    (hT'min : ∀ S : Finset (Sym2 V), G.IsOneTree v₀ (S : Set (Sym2 V)) →
      ∑ e ∈ T', heldKarpEdgeCost c π' e ≤ ∑ e ∈ S, heldKarpEdgeCost c π' e) :
    ∑ e ∈ T', heldKarpEdgeCost c π' e - 2 * ∑ v : V, π' v ≤
      (∑ e ∈ T, heldKarpEdgeCost c π e - 2 * ∑ v : V, π v) +
        ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) * (π' v - π v) := by
  linarith [hT'min T hT, sum_heldKarpEdgeCost_sub_eq c π π' hT]

/-- **Held–Karp Fejér Distance Inequality**: for any `1`-tree `T`, `step ≥ 0`, and target `π_star`
with `L_star ≤ ∑ e ∈ T, heldKarpEdgeCost c π_star e - 2 * ∑ π_star`, the squared Euclidean
distance obeys the Polyak subgradient bound. -/
theorem heldKarpSubgradientStep_sq_dist_le [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {v₀ : V} (c : Sym2 V → ℝ) (π π_star : V → ℝ) {T : Finset (Sym2 V)}
    (hT : G.IsOneTree v₀ (T : Set (Sym2 V))) {step L_star : ℝ} (hstep : 0 ≤ step)
    (hL : L_star ≤ ∑ e ∈ T, heldKarpEdgeCost c π_star e - 2 * ∑ v : V, π_star v) :
    ∑ v : V, (heldKarpSubgradientStep π T step v - π_star v) ^ 2 ≤
      ∑ v : V, (π v - π_star v) ^ 2 -
        2 * step * (L_star - (∑ e ∈ T, heldKarpEdgeCost c π e - 2 * ∑ v : V, π v)) +
        step ^ 2 * ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) ^ 2 := by
  have haff := sum_heldKarpEdgeCost_sub_eq c π π_star hT
  have hdot : ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) * (π v - π_star v) ≤
      (∑ e ∈ T, heldKarpEdgeCost c π e - 2 * ∑ v : V, π v) - L_star := by
    have hneg : ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) * (π v - π_star v) =
        - ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) * (π_star v - π v) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun v _ ↦ by ring
    linarith
  have hexp : ∑ v : V, (heldKarpSubgradientStep π T step v - π_star v) ^ 2 =
      ∑ v : V, (π v - π_star v) ^ 2 +
        2 * step * ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) * (π v - π_star v) +
        step ^ 2 * ∑ v : V, (((T.filter (v ∈ ·)).card : ℝ) - 2) ^ 2 := by
    have hpt : ∀ v : V, (heldKarpSubgradientStep π T step v - π_star v) ^ 2 =
        (π v - π_star v) ^ 2 +
          2 * step * ((((T.filter (v ∈ ·)).card : ℝ) - 2) * (π v - π_star v)) +
          step ^ 2 * (((T.filter (v ∈ ·)).card : ℝ) - 2) ^ 2 := fun v ↦ by
      rw [heldKarpSubgradientStep_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]; linarith [mul_le_mul_of_nonneg_left hdot (by linarith : 0 ≤ 2 * step)]
end Subgradient

/-! ### Non-vacuity and sharpness witnesses on `Fin 3` ($K_3$) and `Fin 4` ($K_4$) -/

section Witnesses

/-- Positive `Fin 3` ($K_3$) witness: `cycleListEdgeFinset [0, 1, 2]` is a connected `2`-regular
subgraph and a `1`-tree of `K_3` at `0` of cardinality `3`. -/
theorem isOneTree_cycleList_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsTwoRegularSubgraph (cycleListEdgeFinset [(0 : Fin 3), 1, 2]) ∧
      (⊤ : SimpleGraph (Fin 3)).IsOneTree 0 (cycleListEdgeFinset [(0 : Fin 3), 1, 2] : Set _) ∧
      (cycleListEdgeFinset [(0 : Fin 3), 1, 2]).card = 3 := by
  have hsub : (cycleListEdgeFinset [(0 : Fin 3), 1, 2] : Set (Sym2 (Fin 3))) ⊆
      (⊤ : SimpleGraph (Fin 3)).edgeSet := fun e he ↦ by
    rw [Finset.mem_coe] at he; revert e he; decide
  have hreg := isTwoRegularSubgraph_cycleListEdgeFinset (by decide) (by decide) (by decide) hsub
  exact ⟨hreg, IsOneTree.of_isTwoRegularSubgraph hreg 0, by decide⟩

/-- Negative `Fin 3` ($K_3$) witness: the `2`-edge spanning tree `{s(0, 1), s(1, 2)}` of $K_3$ is
not a `1`-tree at `0`. -/
theorem not_isOneTree_spanningTree_fin_three :
    IsSpanningTree (⊤ : SimpleGraph (Fin 3)) ({s(0, 1), s(1, 2)} : Set (Sym2 (Fin 3))) ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsOneTree 0 ({s(0, 1), s(1, 2)} : Set (Sym2 (Fin 3))) := by
  refine ⟨by simpa [optSpanningTreeFinThree_def] using isSpanningTree_optSpanningTreeFinThree,
    fun h ↦ ?_⟩
  have hc := IsOneTree.card_eq
    (T := ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3)))) (by simpa using h)
  have h2 : ({s(0, 1), s(1, 2)} : Finset (Sym2 (Fin 3))).card = 2 := by decide
  rw [h2] at hc; simp at hc

/-- Edge cost on `Sym2 (Fin 4)` assigning cost `4` to `s(0, 3)` and `s(2, 3)` and `1`
elsewhere. -/
def k4AsymEdgeCost (e : Sym2 (Fin 4)) : ℝ :=
  if e = s(0, 3) ∨ e = s(2, 3) then 4 else 1

/-- Definitional formula for `SimpleGraph.k4AsymEdgeCost`. -/
theorem k4AsymEdgeCost_def :
    k4AsymEdgeCost = fun e : Sym2 (Fin 4) ↦ if e = s(0, 3) ∨ e = s(2, 3) then 4 else 1 := by rfl

/-- Pointwise evaluation of `SimpleGraph.k4AsymEdgeCost`. -/
@[simp, grind =] theorem k4AsymEdgeCost_mk (u v : Fin 4) :
    k4AsymEdgeCost s(u, v) = if s(u, v) = s(0, 3) ∨ s(u, v) = s(2, 3) then 4 else 1 := by rfl

/-- Minimum `1`-tree `{s(0, 1), s(0, 2), s(1, 2), s(1, 3)}` at `0` on `Fin 4` for `π = 0`. -/
def k4SuboptOneTree : Finset (Sym2 (Fin 4)) :=
  {s(0, 1), s(0, 2), s(1, 2), s(1, 3)}

/-- Definitional equality for `SimpleGraph.k4SuboptOneTree`. -/
theorem k4SuboptOneTree_def :
    k4SuboptOneTree = ({s(0, 1), s(0, 2), s(1, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) := by rfl

/-- Optimal Hamiltonian tour list `[0, 1, 3, 2]` on `Fin 4` for `k4AsymEdgeCost` (cost `7`). -/
def k4OptTourList : List (Fin 4) := [0, 1, 3, 2]

/-- Definitional equality for `SimpleGraph.k4OptTourList`. -/
theorem k4OptTourList_def : k4OptTourList = ([0, 1, 3, 2] : List (Fin 4)) := by rfl

/-- Held–Karp dual multiplier `heldKarpSubgradientStep 0 k4SuboptOneTree (3 / 2)` on `Fin 4`. -/
noncomputable def k4DualMultiplier (v : Fin 4) : ℝ :=
  heldKarpSubgradientStep 0 k4SuboptOneTree (3 / 2) v

/-- Definitional equality for `SimpleGraph.k4DualMultiplier`. -/
theorem k4DualMultiplier_def :
    k4DualMultiplier = fun v : Fin 4 ↦ heldKarpSubgradientStep 0 k4SuboptOneTree (3 / 2) v := by
  rfl

/-- `k4SuboptOneTree` is a `1`-tree of `⊤ : SimpleGraph (Fin 4)` at `0`. -/
theorem isOneTree_k4SuboptOneTree :
    (⊤ : SimpleGraph (Fin 4)).IsOneTree 0 (k4SuboptOneTree : Set (Sym2 (Fin 4))) := by
  rw [isOneTree_iff_induce_isTree]
  have hsub : (k4SuboptOneTree : Set (Sym2 (Fin 4))) ⊆ (⊤ : SimpleGraph (Fin 4)).edgeSet := by
    intro e he; rw [Finset.mem_coe, k4SuboptOneTree_def] at he; revert e he; decide
  refine ⟨hsub, ?_, ?_⟩
  · rw [isTree_iff_connected_and_card]
    let K' := (fromEdgeSet (k4SuboptOneTree : Set (Sym2 (Fin 4)))).induce {v : Fin 4 | v ≠ 0}
    have hreach1 : ∀ v : {v : Fin 4 | v ≠ 0}, K'.Reachable ⟨1, by decide⟩ v := fun ⟨v, hv⟩ ↦ by
      fin_cases v
      · exact absurd rfl hv
      · exact .refl _
      · exact Adj.reachable (by simp [K', k4SuboptOneTree_def, fromEdgeSet_adj])
      · exact Adj.reachable (by simp [K', k4SuboptOneTree_def, fromEdgeSet_adj])
    have hconn : K'.Connected :=
      { preconnected := fun u v ↦ (hreach1 u).symm.trans (hreach1 v)
        nonempty := ⟨⟨1, by decide⟩⟩ }
    have hK'_edge : K'.edgeSet =
        Sym2.map (Subtype.val : {v : Fin 4 // v ≠ 0} → Fin 4) ⁻¹'
          (k4SuboptOneTree : Set (Sym2 (Fin 4))) := by
      dsimp only [K']; rw [← fromEdgeSet_preimage_sym2Map]
      exact edgeSet_fromEdgeSet_of_subset (preimage_sym2Map_subset_induce hsub)
    have hcard_e : K'.edgeSet.ncard = 2 := by
      rw [hK'_edge, ← Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        image_sym2Map_preimage_compl]
      have hf : {e ∈ (k4SuboptOneTree : Set (Sym2 (Fin 4))) | (0 : Fin 4) ∉ e} =
          ((k4SuboptOneTree.filter (0 ∉ ·) : Finset (Sym2 (Fin 4))) : Set _) := by ext e; simp
      rw [hf, Set.ncard_coe_finset, k4SuboptOneTree_def]; decide
    have hcard_v : Nat.card ↑{v : Fin 4 | v ≠ 0} = 3 := by
      have h1 : Nat.card ↑{v : Fin 4 | v ≠ 0} = Fintype.card {v : Fin 4 // v ≠ 0} :=
        Nat.card_eq_fintype_card
      rw [h1]; decide
    exact ⟨hconn, by rw [Nat.card_coe_set_eq, hcard_e, hcard_v]⟩
  · have hf : {e ∈ (k4SuboptOneTree : Set (Sym2 (Fin 4))) | (0 : Fin 4) ∈ e} =
        ((k4SuboptOneTree.filter (0 ∈ ·) : Finset (Sym2 (Fin 4))) : Set _) := by ext e; simp
    rw [hf, Set.ncard_coe_finset, k4SuboptOneTree_def]; decide

private lemma k4OptTour_facts :
    (⊤ : SimpleGraph (Fin 4)).IsTwoRegularSubgraph (cycleListEdgeFinset k4OptTourList) ∧
      ∑ e ∈ cycleListEdgeFinset k4OptTourList, k4AsymEdgeCost e = 7 := by
  have hsub : (cycleListEdgeFinset k4OptTourList : Set (Sym2 (Fin 4))) ⊆
      (⊤ : SimpleGraph (Fin 4)).edgeSet := fun e he ↦ by
    rw [Finset.mem_coe, k4OptTourList_def] at he; revert e he; decide
  have hreg := isTwoRegularSubgraph_cycleListEdgeFinset (by simp [k4OptTourList_def])
    (by simp [k4OptTourList_def]) (by decide) hsub
  have h1 : cycleListEdgeFinset k4OptTourList = {s(0, 1), s(1, 3), s(3, 2), s(2, 0)} := by
    rw [k4OptTourList_def]; decide
  refine ⟨hreg, ?_⟩
  rw [h1]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; norm_num [k4AsymEdgeCost_mk, Sym2.eq_swap]

private lemma forall_twoRegular_k4AsymEdgeCost_ge {H : Finset (Sym2 (Fin 4))}
    (hH : (⊤ : SimpleGraph (Fin 4)).IsTwoRegularSubgraph H) :
    7 ≤ ∑ e ∈ H, k4AsymEdgeCost e := by
  have hcard : H.card = 4 := by simpa using hH.card_eq
  have h3_card : (H.filter (3 ∈ ·)).card = 2 := (isTwoRegularSubgraph_iff_filter.mp hH).2.2 3
  have hexp : s(0, 3) ∈ H ∨ s(2, 3) ∈ H := by
    by_contra hnone; push Not at hnone
    have hsub : H.filter (3 ∈ ·) ⊆ {s(1, 3)} := fun e he ↦ by
      have hG := hH.1 (Finset.mem_filter.mp he).1; have he3 := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, top_adj] at hG; fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
    have hle := Finset.card_le_card hsub; rw [h3_card, Finset.card_singleton] at hle; omega
  obtain ⟨e₀, he₀_mem, he₀_val⟩ : ∃ e₀ ∈ H, k4AsymEdgeCost e₀ = 4 := by
    rcases hexp with h | h
    · exact ⟨s(0, 3), h, by norm_num [k4AsymEdgeCost_mk]⟩
    · exact ⟨s(2, 3), h, by norm_num [k4AsymEdgeCost_mk]⟩
  have hsum_erase : (3 : ℝ) ≤ ∑ e ∈ H.erase e₀, k4AsymEdgeCost e := by
    have hle := Finset.sum_le_sum (s := H.erase e₀) fun e _ ↦
      (by rw [k4AsymEdgeCost_def]; dsimp only; split_ifs <;> norm_num :
        (1 : ℝ) ≤ k4AsymEdgeCost e)
    rw [Finset.sum_const, Finset.card_erase_of_mem he₀_mem, hcard, nsmul_eq_mul] at hle
    norm_num at hle; exact hle
  rw [← Finset.add_sum_erase H k4AsymEdgeCost he₀_mem, he₀_val]; linarith

/-- **Strict Held–Karp Gap at `π = 0` on `Fin 4` ($K_4$)**: `k4SuboptOneTree` is a minimum
`1`-tree at `π = 0` of cost `4 < 7`, strictly below every connected `2`-regular subgraph. -/
theorem exists_heldKarp_strict_gap_fin_four :
    (⊤ : SimpleGraph (Fin 4)).IsOneTree 0 (k4SuboptOneTree : Set (Sym2 (Fin 4))) ∧
      ∑ e ∈ k4SuboptOneTree, k4AsymEdgeCost e = 4 ∧
      (∀ T : Finset (Sym2 (Fin 4)),
        (⊤ : SimpleGraph (Fin 4)).IsOneTree 0 (T : Set (Sym2 (Fin 4))) →
        4 ≤ ∑ e ∈ T, k4AsymEdgeCost e) ∧
      (⊤ : SimpleGraph (Fin 4)).IsTwoRegularSubgraph (cycleListEdgeFinset k4OptTourList) ∧
      ∑ e ∈ cycleListEdgeFinset k4OptTourList, k4AsymEdgeCost e = 7 ∧
      (∀ H : Finset (Sym2 (Fin 4)),
        (⊤ : SimpleGraph (Fin 4)).IsTwoRegularSubgraph H →
        7 ≤ ∑ e ∈ H, k4AsymEdgeCost e) ∧ (4 : ℝ) < 7 := by
  refine ⟨isOneTree_k4SuboptOneTree, ?_, fun T hT ↦ ?_, k4OptTour_facts.1, k4OptTour_facts.2,
    fun _ hH ↦ forall_twoRegular_k4AsymEdgeCost_ge hH, by norm_num⟩
  · rw [k4SuboptOneTree_def]; repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; norm_num [k4AsymEdgeCost_mk, Sym2.eq_swap]
  · have hle := Finset.sum_le_sum (s := T) fun e _ ↦
      (by rw [k4AsymEdgeCost_def]; dsimp only; split_ifs <;> norm_num :
        (1 : ℝ) ≤ k4AsymEdgeCost e)
    rw [Finset.sum_const, hT.card_eq, nsmul_eq_mul] at hle; norm_num at hle; exact hle

/-- **Strict Held–Karp Improvement for Nonzero `π` on `Fin 4` ($K_4$)**: the zero-sum
subgradient multiplier `k4DualMultiplier` raises the `1`-tree lower bound strictly from `4` to
`7`, closing the duality gap with `k4OptTourList`. -/
theorem exists_heldKarp_improvement_fin_four :
    k4DualMultiplier ≠ 0 ∧ ∑ v : Fin 4, k4DualMultiplier v = 0 ∧
      (∀ T : Finset (Sym2 (Fin 4)),
        (⊤ : SimpleGraph (Fin 4)).IsOneTree 0 (T : Set (Sym2 (Fin 4))) →
        7 ≤ ∑ e ∈ T, heldKarpEdgeCost k4AsymEdgeCost k4DualMultiplier e) ∧
      (∀ H : Finset (Sym2 (Fin 4)),
        (⊤ : SimpleGraph (Fin 4)).IsTwoRegularSubgraph H → 7 ≤ ∑ e ∈ H, k4AsymEdgeCost e) ∧
      ∑ e ∈ cycleListEdgeFinset k4OptTourList, k4AsymEdgeCost e = 7 := by
  have hpi_sum : ∑ v : Fin 4, k4DualMultiplier v = 0 := by
    rw [k4DualMultiplier_def, sum_heldKarpSubgradientStep 0 isOneTree_k4SuboptOneTree]; simp
  have hv : k4DualMultiplier 0 = 0 ∧ k4DualMultiplier 1 = 3 / 2 ∧
      k4DualMultiplier 2 = 0 ∧ k4DualMultiplier 3 = -3 / 2 := by
    have hc : (k4SuboptOneTree.filter ((0 : Fin 4) ∈ ·)).card = 2 ∧
        (k4SuboptOneTree.filter ((1 : Fin 4) ∈ ·)).card = 3 ∧
        (k4SuboptOneTree.filter ((2 : Fin 4) ∈ ·)).card = 2 ∧
        (k4SuboptOneTree.filter ((3 : Fin 4) ∈ ·)).card = 1 := by
      rw [k4SuboptOneTree_def]; refine ⟨by decide, by decide, by decide, by decide⟩
    simp only [k4DualMultiplier_def, heldKarpSubgradientStep_apply, Pi.zero_apply, hc.1, hc.2.1,
      hc.2.2.1, hc.2.2.2]
    exact ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hpi_ne : k4DualMultiplier ≠ 0 := fun h ↦ by
    have h1 := congrFun h 1; rw [hv.2.1] at h1; norm_num at h1
  have hlb : ∀ T : Finset (Sym2 (Fin 4)),
      (⊤ : SimpleGraph (Fin 4)).IsOneTree 0 (T : Set (Sym2 (Fin 4))) →
      7 ≤ ∑ e ∈ T, heldKarpEdgeCost k4AsymEdgeCost k4DualMultiplier e := fun T hT ↦ by
    let f := heldKarpEdgeCost k4AsymEdgeCost k4DualMultiplier
    let I₀ : Finset (Sym2 (Fin 4)) := {s(0, 1), s(0, 2), s(0, 3)}
    let I₁ : Finset (Sym2 (Fin 4)) := {s(1, 2), s(1, 3), s(2, 3)}
    have hA_sub : T.filter (0 ∈ ·) ⊆ I₀ := fun e he ↦ by
      have hG := hT.1 (Finset.mem_coe.mpr (Finset.mem_filter.mp he).1)
      have he0 := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, top_adj] at hG
        fin_cases u <;> fin_cases v <;> simp_all [I₀, Sym2.eq_swap]
    have hB_sub : T.filter (0 ∉ ·) ⊆ I₁ := fun e he ↦ by
      have hG := hT.1 (Finset.mem_coe.mpr (Finset.mem_filter.mp he).1)
      have he0 := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ u v =>
        rw [mem_edgeSet, top_adj] at hG
        fin_cases u <;> fin_cases v <;> simp_all [I₁, Sym2.eq_swap]
    have hA_card : (T.filter (0 ∈ ·)).card = 2 := hT.card_filter_mem_eq_two
    have hB_card : (T.filter (0 ∉ ·)).card = 2 := by
      have hTcard : T.card = 4 := by simpa using hT.card_eq
      have hsum_c := Finset.card_filter_add_card_filter_not (s := T) (p := (0 ∈ ·)); omega
    have hI₀_sum : ∑ e ∈ I₀, f e = 6 := by
      simp only [I₀]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [f, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; norm_num
    have hI₁_sum : ∑ e ∈ I₁, f e = 6 := by
      simp only [I₁]; repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton]; simp [f, hv.2.1, hv.2.2.1, hv.2.2.2]; norm_num
    have hI₀_le : ∀ e ∈ I₀, f e ≤ 5 / 2 := fun e he ↦ by
      rcases (by simpa [I₀] using he :
          e = s(0, 1) ∨ e = s(0, 2) ∨ e = s(0, 3)) with rfl | rfl | rfl <;>
        simp [f, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2] <;> norm_num
    have hI₁_le : ∀ e ∈ I₁, f e ≤ 5 / 2 := fun e he ↦ by
      rcases (by simpa [I₁] using he :
          e = s(1, 2) ∨ e = s(1, 3) ∨ e = s(2, 3)) with rfl | rfl | rfl <;>
        simp [f, hv.2.1, hv.2.2.1, hv.2.2.2] <;> norm_num
    have hA_lb : (7 : ℝ) / 2 ≤ ∑ e ∈ T.filter (0 ∈ ·), f e := by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hA_sub, hA_card]; decide :
          (I₀ \ T.filter (0 ∈ ·)).card = 1)
      have hsplit := Finset.sum_sdiff (f := f) hA_sub
      rw [hx, Finset.sum_singleton, hI₀_sum] at hsplit
      linarith [hI₀_le x (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1]
    have hB_lb : (7 : ℝ) / 2 ≤ ∑ e ∈ T.filter (0 ∉ ·), f e := by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hB_sub, hB_card]; decide :
          (I₁ \ T.filter (0 ∉ ·)).card = 1)
      have hsplit := Finset.sum_sdiff (f := f) hB_sub
      rw [hy, Finset.sum_singleton, hI₁_sum] at hsplit
      linarith [hI₁_le y (Finset.mem_sdiff.mp (hy ▸ Finset.mem_singleton_self y)).1]
    linarith [(Finset.sum_filter_add_sum_filter_not T (0 ∈ ·) f).symm]
  exact ⟨hpi_ne, hpi_sum, hlb, fun H hH ↦
    by simpa [hpi_sum] using heldKarp_oneTree_lower_bound hlb hH, k4OptTour_facts.2⟩
end Witnesses

end SimpleGraph

end
