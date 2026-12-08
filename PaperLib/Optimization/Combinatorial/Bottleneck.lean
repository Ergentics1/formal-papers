module

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Maximum-Weight Spanning Trees, Bottleneck Paths, and Kruskal Majorization

This module develops cut–cycle bottleneck optimality for maximum-weight spanning trees, the sharp
intra-component pair bound for finite forests, ordered Kruskal edge selection, and the Kruskal
majorization inequality on `SimpleGraph V`:

* **Cut–cycle–bottleneck optimality**: on a finite vertex type `V`, a spanning tree `T` of `G`
  maximizes `∑ e ∈ T, w e` over `[AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]`
  iff every `s(u, v) ∈ G.edgeSet` has weight at most every edge on the unique `T`-path between `u`
  and `v`, iff every `s(x, y) ∈ T` dominates all graph edges crossing `(fromEdgeSet T).edgeSide x y`
  (`SimpleGraph.spanning_tree_max_weight_cut_cycle_optimality_tfae`). Kruskal's greedy spanning
  tree `G.kruskalFinset σ` along a nonincreasing edge enumeration satisfies all three conditions.
* **Forest intra-component pair bound**: on finite `V`, for loopless acyclic `F : Finset (Sym2 V)`,
  `SimpleGraph.forestComponentPairs F` counts unordered distinct vertex pairs lying in a common
  connected component of `fromEdgeSet F` (`∑_c |C_c|.choose 2`) and obeys
  `(forestComponentPairs F).card ≤ (F.card + 1).choose 2`.
* **Ordered Kruskal selection and Kruskal majorization**: for a finite connected graph `G`,
  `SimpleGraph.Connected.kruskalEdgeSeq` enumerates `G.kruskalFinset σ` in selection order as an
  embedding `Fin (Fintype.card V - 1) ↪ Sym2 V`. Assigning each `e ∈ G.edgeFinset` its largest
  tree-path index `φ(e)` yields `w e ≤ w (kruskalEdgeSeq (φ e))` and sublevel pair counts at most
  `(j + 2).choose 2`, proving by summation by parts that
  `∑ e ∈ G.edgeFinset, w e ≤ ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (kruskalEdgeSeq j)`
  for nonnegative weights in ordered abelian groups and `ℕ`-valued weights, together with
  enumeration-free existence theorems (`SimpleGraph.exists_antitone_spanningTree_sum_le`) and
  witnesses on `Fin 3` and `Fin 4`.

## Main declarations

* `PaperLib.SimpleGraph.IsSpanningTree.forall_sdiff_mem_edges_ge_iff`,
  `SimpleGraph.spanning_tree_max_cycle_iff_cut_optimality`,
  `SimpleGraph.spanning_tree_max_weight_iff_cut_optimality`,
  `SimpleGraph.spanning_tree_max_weight_iff_cycle_optimality`,
  `SimpleGraph.spanning_tree_max_weight_cut_cycle_optimality_tfae`.
* `SimpleGraph.Connected.kruskalFinset_cycle_bottleneck`,
  `SimpleGraph.Connected.kruskalFinset_cut_bottleneck`,
  `SimpleGraph.Connected.sum_le_sum_kruskalFinset_of_isSpanningTree`,
  `SimpleGraph.Connected.kruskal_maximum_spanning_tree`.
* `SimpleGraph.forestComponentPairs`, `SimpleGraph.mem_forestComponentPairs_iff`,
  `SimpleGraph.card_forestComponentPairs_eq_sum_choose_two`,
  `SimpleGraph.card_forestComponentPairs_le_choose_two`,
  `SimpleGraph.card_forestComponentPairs_le_choose_two_of_subset_edgeSet`.
* `SimpleGraph.kruskalIndexFinset`, `SimpleGraph.Connected.kruskalIndexEmb`,
  `SimpleGraph.Connected.kruskalEdgeSeq`, `SimpleGraph.Connected.kruskalPrefix`,
  `SimpleGraph.IsTree.fundPathEdges`, `SimpleGraph.Connected.kruskalBottleneckIdx`,
  `SimpleGraph.Connected.card_filter_kruskalBottleneckIdx_le_choose_two`.
* `SimpleGraph.Connected.sum_edgeFinset_le_sum_kruskalEdgeSeq`,
  `SimpleGraph.Connected.sum_edgeFinset_le_sum_kruskalEdgeSeq_nat`,
  `SimpleGraph.sum_edgeFinset_top_le_sum_kruskalEdgeSeq`,
  `SimpleGraph.sum_edgeFinset_top_le_sum_kruskalEdgeSeq_nat`,
  `SimpleGraph.exists_antitone_spanningTree_sum_le`,
  `SimpleGraph.exists_antitone_spanningTree_sum_le_nat`,
  `SimpleGraph.exists_antitone_spanningTree_top_sum_le`,
  `SimpleGraph.exists_antitone_spanningTree_top_sum_le_nat`,
  `SimpleGraph.exists_antitone_spanningTree_top_sum_le_real`.
-/

@[expose] public section

open scoped BigOperators

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph in
/-- Cycle bottleneck optimality over `G.edgeSet \ T` is equivalent to quantifying over all edges in
`G.edgeSet`. -/
theorem IsSpanningTree.forall_sdiff_mem_edges_ge_iff {V β : Type*} {G : _root_.SimpleGraph V}
    {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) [Preorder β] (w : Sym2 V → β) :
    (∀ u v : V, s(u, v) ∈ G.edgeSet \ (T : Set (Sym2 V)) →
        ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
          ∀ f ∈ p.edges, w s(u, v) ≤ w f) ↔
      ∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
          ∀ f ∈ p.edges, w s(u, v) ≤ w f := by
  have hdual := hT.forall_sdiff_mem_edges_le_iff (fun e ↦ OrderDual.toDual (w e))
  refine ⟨fun h u v huv ↦ hdual.mp (fun _ _ h' ↦ h _ _ h') (G.mem_edgeSet.mp huv),
    fun h u v huv ↦ h u v huv.1⟩

end PaperLib.SimpleGraph

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### Maximum-weight spanning tree cut–cycle–bottleneck optimality and Kruskal's theorem -/

section MaxSpanningTreeBottleneck
variable {V β : Type*} {G : SimpleGraph V}

/-- Equivalence between cycle bottleneck optimality and fundamental cut bottleneck optimality for a
spanning tree `T` of `G` on `[Fintype V]`. -/
theorem spanning_tree_max_cycle_iff_cut_optimality [Fintype V] [Preorder β] (w : Sym2 V → β)
    {T : Finset (Sym2 V)} (hT : IsSpanningTree G T) :
    (∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
          ∀ f ∈ p.edges, w s(u, v) ≤ w f) ↔
      ∀ x y : V, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide x y) → w e ≤ w s(x, y) := by
  have hTG := (isSpanningTree_iff.mp hT).1
  have hTree := (isSpanningTree_iff.mp hT).2
  rw [← hT.forall_sdiff_mem_edges_ge_iff w]
  exact spanning_tree_cycle_iff_cut_optimality (fun e ↦ OrderDual.toDual (w e)) hTG hTree

/-- Fundamental cut bottleneck optimality implies global maximum-weight spanning tree optimality
over any ordered additive commutative monoid. -/
theorem sum_le_sum_of_cut_bottleneck [Fintype V] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] {w : Sym2 V → β} {T : Finset (Sym2 V)} (hT : IsSpanningTree G T)
    (hcut : ∀ x y : V, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
      e.Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide x y) → w e ≤ w s(x, y))
    {T' : Finset (Sym2 V)} (hT' : IsSpanningTree G T') :
    ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e := by
  classical
  have hTG := (isSpanningTree_iff.mp hT).1
  have hTree := (isSpanningTree_iff.mp hT).2
  have hedgeT := edgeSet_fromEdgeSet_of_subset hTG
  suffices ∀ n : ℕ, ∀ U : Finset (Sym2 V), IsSpanningTree G U → (T \ U).card = n →
      ∑ g ∈ U, w g ≤ ∑ g ∈ T, w g from this (T \ T').card T' hT' rfl
  intro n; induction n with
  | zero =>
    intro U hU hcard0
    have hTU : T ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0)
    have hcardT := hT.card_add_one; have hcardU := hU.card_add_one
    rw [Finset.eq_of_subset_of_card_le hTU (by omega)]
  | succ m ih =>
    intro U hU hcard
    obtain ⟨f, hfTU⟩ := Finset.card_pos.mp (by omega : 0 < (T \ U).card)
    obtain ⟨hfT, hfU⟩ := Finset.mem_sdiff.mp hfTU
    induction f using Sym2.inductionOn with | _ x y =>
      have hadjT : (fromEdgeSet (T : Set (Sym2 V))).Adj x y := by
        rw [← mem_edgeSet, hedgeT]; exact hfT
      have hbr := isAcyclic_iff_forall_adj_isBridge.mp hTree.isAcyclic hadjT
      have hUT := (isSpanningTree_iff.mp hU).1
      have hUtree := (isSpanningTree_iff.mp hU).2
      obtain ⟨q, hq, -⟩ := hUtree.existsUnique_path x y
      obtain ⟨d, hdq, hd1, hd2⟩ := q.exists_boundary_dart
        ((fromEdgeSet (T : Set (Sym2 V))).edgeSide x y)
        (Finset.mem_coe.mpr (self_mem_edgeSide _ x y))
        (fun hy ↦ hbr.notMem_edgeSide (Finset.mem_coe.mp hy))
      let e : Sym2 V := d.edge
      have he_edges : e ∈ q.edges := List.mem_map_of_mem hdq
      have heU : e ∈ U := Finset.mem_coe.mp
        (edgeSet_fromEdgeSet_of_subset hUT ▸ q.edges_subset_edgeSet he_edges)
      have hcr : e.Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide x y) :=
        Sym2.crosses_mk_iff.mpr (Or.inl ⟨hd1, hd2⟩)
      have heT : e ∉ T := fun hm ↦ hfU (((hTree.mem_and_crosses_edgeSide_iff_eq hadjT
        (hedgeT.symm ▸ Finset.mem_coe.mpr hm)).mp hcr) ▸ heU)
      let U' : Finset (Sym2 V) := (U \ {e}) ∪ {s(x, y)}
      have hadjG : G.Adj x y := G.mem_edgeSet.mp (hTG hfT)
      have hU'tree := hU.sdiff_singleton_union_singleton_of_mem_edges hadjG hfU hq he_edges
      have hU'eq : U' = insert s(x, y) (U.erase e) := by
        dsimp only [U']; rw [Finset.sdiff_singleton_eq_erase, Finset.union_singleton]
      have hsdiff : T \ U' = (T \ U).erase s(x, y) := by
        ext g; simp only [hU'eq, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun ⟨hgT, hgnot⟩ ↦ ⟨by rintro rfl; exact hgnot (Or.inl rfl), hgT,
            fun hgU ↦ hgnot (Or.inr ⟨fun hge ↦ heT (hge ▸ hgT), hgU⟩)⟩,
          fun ⟨hne, hgT, hgU⟩ ↦ ⟨hgT, fun h ↦ h.elim hne fun h2 ↦ hgU h2.2⟩⟩
      have hcard' : (T \ U').card = m := by rw [hsdiff, Finset.card_erase_of_mem hfTU, hcard]; rfl
      refine le_trans ?_ (ih U' hU'tree hcard')
      rw [hU'eq, Finset.sum_insert (fun h ↦ hfU (Finset.mem_of_mem_erase h)),
        ← Finset.add_sum_erase U w heU]
      exact add_le_add (hcut x y hfT e (hUT heU) hcr) le_rfl

/-- Cycle bottleneck optimality implies global maximum-weight spanning tree optimality over any
ordered additive commutative monoid on `[Finite V]`. -/
theorem sum_le_sum_of_cycle_bottleneck [Finite V] [AddCommMonoid β] [Preorder β]
    [IsOrderedAddMonoid β] {w : Sym2 V → β} {T : Finset (Sym2 V)} (hT : IsSpanningTree G T)
    (hcyc : ∀ u v : V, s(u, v) ∈ G.edgeSet →
      ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, w s(u, v) ≤ w f)
    {T' : Finset (Sym2 V)} (hT' : IsSpanningTree G T') :
    ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e := by
  let _ := Fintype.ofFinite V
  exact sum_le_sum_of_cut_bottleneck hT
    ((spanning_tree_max_cycle_iff_cut_optimality w hT).mp hcyc) hT'

/-- Equivalence between global maximum-weight spanning tree optimality and cycle bottleneck
optimality over a linearly ordered cancellative additive monoid on `[Finite V]`. -/
theorem spanning_tree_max_weight_iff_cycle_optimality [Finite V] [AddCommMonoid β]
    [LinearOrder β] [IsOrderedCancelAddMonoid β] (w : Sym2 V → β) {T : Finset (Sym2 V)}
    (hT : IsSpanningTree G T) :
    (∀ T' : Finset (Sym2 V), IsSpanningTree G T' → ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e) ↔
      ∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
          ∀ f ∈ p.edges, w s(u, v) ≤ w f := by
  classical
  have hTG := (isSpanningTree_iff.mp hT).1
  have hedgeT := edgeSet_fromEdgeSet_of_subset hTG
  rw [← hT.forall_sdiff_mem_edges_ge_iff w]
  refine ⟨fun hopt u v huv p hp f hf ↦ ?_, fun hcyc _ hT' ↦
    sum_le_sum_of_cycle_bottleneck hT ((hT.forall_sdiff_mem_edges_ge_iff w).mp hcyc) hT'⟩
  have hfT : f ∈ T := Finset.mem_coe.mp (hedgeT ▸ p.edges_subset_edgeSet hf)
  have hle := hopt ((T \ {f}) ∪ {s(u, v)})
    (hT.sdiff_singleton_union_singleton_of_mem_edges (G.mem_edgeSet.mp huv.1) huv.2 hp hf)
  have hTeq : (T \ {f}) ∪ {s(u, v)} = insert s(u, v) (T.erase f) := by
    rw [Finset.sdiff_singleton_eq_erase, Finset.union_singleton]
  rw [← Finset.add_sum_erase T w hfT, hTeq,
    Finset.sum_insert (fun h ↦ huv.2 (Finset.mem_of_mem_erase h))] at hle
  exact le_of_add_le_add_right hle

/-- Equivalence between global maximum-weight spanning tree optimality and fundamental cut
bottleneck optimality over a linearly ordered cancellative additive monoid. -/
theorem spanning_tree_max_weight_iff_cut_optimality [Fintype V] [AddCommMonoid β]
    [LinearOrder β] [IsOrderedCancelAddMonoid β] (w : Sym2 V → β) {T : Finset (Sym2 V)}
    (hT : IsSpanningTree G T) :
    (∀ T' : Finset (Sym2 V), IsSpanningTree G T' → ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e) ↔
      ∀ x y : V, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide x y) → w e ≤ w s(x, y) :=
  (spanning_tree_max_weight_iff_cycle_optimality w hT).trans
    (spanning_tree_max_cycle_iff_cut_optimality w hT)

/-- **Maximum-Weight Spanning Tree Cut–Cycle–Bottleneck Optimality** (`List.TFAE`). -/
theorem spanning_tree_max_weight_cut_cycle_optimality_tfae [Fintype V] [AddCommMonoid β]
    [LinearOrder β] [IsOrderedCancelAddMonoid β] {T : Finset (Sym2 V)} (hT : IsSpanningTree G T)
    (w : Sym2 V → β) :
    [∀ T' : Finset (Sym2 V), IsSpanningTree G T' → ∑ e ∈ T', w e ≤ ∑ e ∈ T, w e,
      ∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet (T : Set (Sym2 V))).Walk u v, p.IsPath →
          ∀ f ∈ p.edges, w s(u, v) ≤ w f,
      ∀ x y : V, s(x, y) ∈ T → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (T : Set (Sym2 V))).edgeSide x y) → w e ≤ w s(x, y)].TFAE := by
  tfae_have 1 ↔ 2 := spanning_tree_max_weight_iff_cycle_optimality w hT
  tfae_have 2 ↔ 3 := spanning_tree_max_cycle_iff_cut_optimality w hT
  tfae_finish

end MaxSpanningTreeBottleneck

section KruskalBottleneck
variable {V β : Type*} {m : ℕ}

/-- `G.kruskalChain σ` is monotone with respect to subset inclusion. -/
theorem kruskalChain_mono (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Fin m ≃ ↥G.edgeFinset) :
    Monotone (G.kruskalChain σ) := by
  classical
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  rw [kruskalChain_succ]
  split_ifs
  · exact Finset.subset_insert _ _
  · exact Finset.Subset.rfl

private lemma exists_lt_of_mem_kruskalChain {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : Fin m ≃ ↥G.edgeFinset} {k : Fin (m + 1)} {f : Sym2 V} (hf : f ∈ G.kruskalChain σ k) :
    ∃ j : Fin m, j.val < k.val ∧ (σ j).val = f := by
  classical
  induction k using Fin.induction with
  | zero => simp at hf
  | succ i ih =>
    rw [kruskalChain_succ] at hf
    split_ifs at hf with hA
    · rcases Finset.mem_insert.mp hf with rfl | hf'
      · exact ⟨i, Nat.lt_succ_self i.val, rfl⟩
      · obtain ⟨j, hj, rfl⟩ := ih hf'
        exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := ih hf
      exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

/-- **Kruskal Cycle Bottleneck Property**: for a connected graph `G` with finite edge set and any
enumeration `σ` ordering `w` nonincreasingly into a preorder `β`, every edge `s(u, v) ∈ G.edgeSet`
has weight at most every edge along any `T`-path between `u` and `v` in `T = G.kruskalFinset σ`. -/
theorem Connected.kruskalFinset_cycle_bottleneck {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) [Preorder β] {w : Sym2 V → β} {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Antitone (fun i ↦ w (σ i))) (u v : V) (huv : s(u, v) ∈ G.edgeSet)
    (p : (fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).Walk u v) (hp : p.IsPath)
    {f : Sym2 V} (hf : f ∈ p.edges) : w s(u, v) ≤ w f := by
  have hST := hG.isSpanningTree_kruskalFinset σ
  have hTG := (isSpanningTree_iff.mp hST).1
  have hTree := (isSpanningTree_iff.mp hST).2
  let i : Fin m := σ.symm ⟨s(u, v), mem_edgeFinset.mpr huv⟩
  have hi : (σ i).val = s(u, v) := congrArg Subtype.val (σ.apply_symm_apply _)
  by_cases hmem : s(u, v) ∈ G.kruskalFinset σ
  · have hadjT : (fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).Adj u v := by
      rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hTG]; exact hmem
    have hp_eq : p = Walk.cons hadjT Walk.nil := Subtype.ext_iff.mp
      ((hTree.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, Walk.IsPath.of_adj hadjT⟩)
    rw [hp_eq] at hf
    obtain rfl : f = s(u, v) := by simpa using hf
    exact le_rfl
  · have hnot_succ : (σ i).val ∉ G.kruskalChain σ i.succ := fun hm ↦
      hmem (hi ▸ kruskalFinset_def G σ ▸ G.kruskalChain_mono σ (Fin.le_last i.succ) hm)
    have hreach : (fromEdgeSet (G.kruskalChain σ i.castSucc : Set (Sym2 V))).Reachable u v := by
      by_contra hnr
      exact hnot_succ ((G.mem_kruskalChain_succ_iff_not_reachable σ i hi).mpr hnr)
    obtain ⟨q⟩ := hreach
    classical
    let q₀ := q.toPath
    have hsub : G.kruskalChain σ i.castSucc ⊆ G.kruskalFinset σ := by
      rw [kruskalFinset_def]
      exact G.kruskalChain_mono σ (Fin.le_last i.castSucc)
    have hle : fromEdgeSet (G.kruskalChain σ i.castSucc : Set (Sym2 V)) ≤
        fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V)) :=
      fromEdgeSet_mono (Finset.coe_subset.mpr hsub)
    have hq_edges : ∀ e ∈ q₀.val.edges, e ∈ (fromEdgeSet (G.kruskalFinset σ : Set _)).edgeSet :=
      fun e he ↦ edgeSet_mono hle (q₀.val.edges_subset_edgeSet he)
    have hp_eq : p = q₀.val.transfer _ hq_edges := Subtype.ext_iff.mp
      ((hTree.isAcyclic.subsingleton_path u v).elim ⟨p, hp⟩ ⟨_, q₀.property.transfer hq_edges⟩)
    have hf_q : f ∈ q₀.val.edges := by rwa [hp_eq, Walk.edges_transfer] at hf
    have hf_chain : f ∈ G.kruskalChain σ i.castSucc := by
      have hmemE := q₀.val.edges_subset_edgeSet hf_q
      rw [edgeSet_fromEdgeSet] at hmemE
      exact Finset.mem_coe.mp hmemE.1
    obtain ⟨j, hj, rfl⟩ := exists_lt_of_mem_kruskalChain hf_chain
    rw [← hi]
    exact hwσ (Fin.le_iff_val_le_val.mpr hj.le)

/-- **Kruskal Cut Bottleneck Property**: for a finite connected graph `G` and nonincreasing `σ`,
every tree edge in `G.kruskalFinset σ` dominates all edges crossing its fundamental cut. -/
theorem Connected.kruskalFinset_cut_bottleneck [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) [Preorder β] {w : Sym2 V → β} {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Antitone (fun i ↦ w (σ i))) (x y : V) (hxy : s(x, y) ∈ G.kruskalFinset σ)
    (e : Sym2 V) (he : e ∈ G.edgeSet)
    (hcr : e.Crosses ((fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).edgeSide x y)) :
    w e ≤ w s(x, y) :=
  (spanning_tree_max_cycle_iff_cut_optimality w (hG.isSpanningTree_kruskalFinset σ)).mp
    (hG.kruskalFinset_cycle_bottleneck hwσ) x y hxy e he hcr

/-- When `G` is connected on `[Finite V]` and `σ` orders `w` nonincreasingly into an ordered
additive commutative monoid, `G.kruskalFinset σ` maximizes `∑ e ∈ T', w e` over all spanning trees
`T'` of `G`. -/
theorem Connected.sum_le_sum_kruskalFinset_of_isSpanningTree [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]
    {w : Sym2 V → β} {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i)))
    {T' : Finset (Sym2 V)} (hT' : IsSpanningTree G T') :
    ∑ e ∈ T', w e ≤ ∑ e ∈ G.kruskalFinset σ, w e :=
  sum_le_sum_of_cycle_bottleneck (hG.isSpanningTree_kruskalFinset σ)
    (hG.kruskalFinset_cycle_bottleneck hwσ) hT'

/-- **Kruskal's Maximum-Weight Spanning Tree Theorem**: on a finite connected graph `G`, for any
enumeration `σ` ordering `w` nonincreasingly, `G.kruskalFinset σ` is a spanning tree of size
`Fintype.card V - 1` satisfying global maximum-weight optimality, cycle bottleneck optimality, and
fundamental cut bottleneck optimality. -/
theorem Connected.kruskal_maximum_spanning_tree [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : Sym2 V → β} {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i))) :
    IsSpanningTree G (G.kruskalFinset σ) ∧
      (G.kruskalFinset σ).card + 1 = Fintype.card V ∧
      (G.kruskalFinset σ).card = Fintype.card V - 1 ∧
      (∀ T' : Finset (Sym2 V), IsSpanningTree G T' →
        ∑ e ∈ T', w e ≤ ∑ e ∈ G.kruskalFinset σ, w e) ∧
      (∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).Walk u v, p.IsPath →
          ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      (∀ x y : V, s(x, y) ∈ G.kruskalFinset σ → ∀ e ∈ G.edgeSet,
        e.Crosses ((fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).edgeSide x y) →
          w e ≤ w s(x, y)) :=
  ⟨hG.isSpanningTree_kruskalFinset σ, hG.card_kruskalFinset_add_one σ, hG.card_kruskalFinset σ,
    fun _ hT' ↦ hG.sum_le_sum_kruskalFinset_of_isSpanningTree hwσ hT',
    hG.kruskalFinset_cycle_bottleneck hwσ, hG.kruskalFinset_cut_bottleneck hwσ⟩

end KruskalBottleneck

/-! ### Forest intra-component pair bound -/

section ForestComponentPairs

private lemma toFinset_injective {α : Type*} [DecidableEq α] :
    Function.Injective (Sym2.toFinset : Sym2 α → Finset α) :=
  fun _ _ h ↦ Sym2.ext fun x ↦ by simpa only [Sym2.mem_toFinset] using Finset.ext_iff.mp h x

private lemma choose_two_succ_succ_eq (k : ℕ) :
    (k + 2).choose 2 = (k + 1).choose 2 + (k + 1) := by
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma choose_two_add_le (p q : ℕ) :
    (p + 1).choose 2 + (q + 1).choose 2 ≤ (p + q + 1).choose 2 := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [choose_two_succ_succ_eq k, show p + (k + 1) + 1 = (p + k) + 2 from by omega,
      choose_two_succ_succ_eq (p + k)]
    omega

private lemma sum_choose_two_succ_le {ι : Type*} {C : Finset ι} (hC : C.Nonempty) (a : ι → ℕ) :
    ∑ c ∈ C, (a c + 1).choose 2 ≤ ((∑ c ∈ C, a c) + 1).choose 2 := by
  induction C using Finset.cons_induction with
  | empty => exact absurd rfl hC.ne_empty
  | cons x C' hx ih =>
    rcases C'.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Finset.sum_cons, Finset.sum_cons]
      exact (Nat.add_le_add_left (ih hne) _).trans (choose_two_add_le (a x) (∑ c ∈ C', a c))

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of unordered distinct vertex pairs `e ∈ (⊤ : SimpleGraph V).edgeFinset` whose
endpoints are reachable from one another in `fromEdgeSet (F : Set (Sym2 V))`. -/
noncomputable def forestComponentPairs (F : Finset (Sym2 V)) : Finset (Sym2 V) := by
  classical
  exact (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
    Sym2.lift ⟨(fromEdgeSet (F : Set (Sym2 V))).Reachable, fun _ _ ↦ propext reachable_comm⟩ e

/-- Definitional formula for `SimpleGraph.forestComponentPairs`. -/
theorem forestComponentPairs_def (F : Finset (Sym2 V))
    [DecidablePred fun e : Sym2 V ↦
      Sym2.lift ⟨(fromEdgeSet (F : Set (Sym2 V))).Reachable, fun _ _ ↦ propext reachable_comm⟩ e] :
    forestComponentPairs F = (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
      Sym2.lift ⟨(fromEdgeSet (F : Set (Sym2 V))).Reachable,
        fun _ _ ↦ propext reachable_comm⟩ e := by
  dsimp only [forestComponentPairs]; congr 1

/-- Membership of `s(u, v)` in `forestComponentPairs F` holds iff `u ≠ v` and `u, v` are reachable
in `fromEdgeSet (F : Set (Sym2 V))`. -/
@[simp, grind =] theorem mem_forestComponentPairs_iff {F : Finset (Sym2 V)} {u v : V} :
    s(u, v) ∈ forestComponentPairs F ↔
      u ≠ v ∧ (fromEdgeSet (F : Set (Sym2 V))).Reachable u v := by
  classical
  simp [forestComponentPairs_def]

/-- Every pair in `forestComponentPairs F` is an edge of `(⊤ : SimpleGraph V)`. -/
theorem forestComponentPairs_subset_edgeFinset_top (F : Finset (Sym2 V)) :
    forestComponentPairs F ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  classical
  rw [forestComponentPairs_def]
  exact Finset.filter_subset _ _

/-- No element of `forestComponentPairs F` is diagonal. -/
theorem not_isDiag_of_mem_forestComponentPairs {F : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ forestComponentPairs F) : ¬ e.IsDiag :=
  (⊤ : SimpleGraph V).not_isDiag_of_mem_edgeFinset (forestComponentPairs_subset_edgeFinset_top F he)

/-- `forestComponentPairs` is monotone with respect to edge-finset inclusion. -/
theorem forestComponentPairs_mono {F₁ F₂ : Finset (Sym2 V)} (h : F₁ ⊆ F₂) :
    forestComponentPairs F₁ ⊆ forestComponentPairs F₂ := fun e ↦ by
  induction e using Sym2.inductionOn with | _ u v =>
    simp only [mem_forestComponentPairs_iff]
    exact And.imp_right fun hr ↦ hr.mono (fromEdgeSet_mono (Finset.coe_subset.mpr h))

/-- Every loopless edge finset `F` is contained in `forestComponentPairs F`. -/
theorem subset_forestComponentPairs_of_disjoint_diagSet {F : Finset (Sym2 V)}
    (hdj : Disjoint (F : Set (Sym2 V)) Sym2.diagSet) : F ⊆ forestComponentPairs F := fun e he ↦ by
  have hnd : ¬ e.IsDiag := Set.disjoint_left.mp hdj he
  induction e using Sym2.inductionOn with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    exact mem_forestComponentPairs_iff.mpr
      ⟨huv, Adj.reachable (by simp [fromEdgeSet_adj, he, huv])⟩

/-- The empty edge set has no distinct reachable vertex pairs. -/
@[simp, grind =] theorem forestComponentPairs_empty :
    forestComponentPairs (∅ : Finset (Sym2 V)) = ∅ := by
  ext e; induction e using Sym2.inductionOn with | _ u v => simp

/-- When `fromEdgeSet F` is preconnected, `forestComponentPairs F` equals
`(⊤ : SimpleGraph V).edgeFinset`. -/
theorem forestComponentPairs_eq_edgeFinset_top_of_preconnected {F : Finset (Sym2 V)}
    (hF : (fromEdgeSet (F : Set (Sym2 V))).Preconnected) :
    forestComponentPairs F = (⊤ : SimpleGraph V).edgeFinset := by
  ext e; induction e using Sym2.inductionOn with | _ u v => simp [hF u v]

/-- **Exact Component-Fiber Formula**: `(forestComponentPairs F).card` equals the sum of
`c.supp.ncard.choose 2` over all connected components `c` of `fromEdgeSet F`. -/
theorem card_forestComponentPairs_eq_sum_choose_two (F : Finset (Sym2 V))
    [Fintype (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent] :
    (forestComponentPairs F).card =
      ∑ c : (fromEdgeSet (F : Set (Sym2 V))).ConnectedComponent, c.supp.ncard.choose 2 := by
  let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  let _ : DecidableEq H.ConnectedComponent := Classical.decEq _
  let S : H.ConnectedComponent → Finset V :=
    fun c ↦ Finset.univ.filter (fun v : V ↦ H.connectedComponentMk v = c)
  have himg : (forestComponentPairs F).image Sym2.toFinset =
      Finset.univ.biUnion (fun c : H.ConnectedComponent ↦ (S c).powersetCard 2) := by
    ext A; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_powersetCard]
    refine ⟨fun ⟨e, he, hAe⟩ ↦ ?_, fun ⟨c, hAS, hcard⟩ ↦ ?_⟩
    · induction e using Sym2.inductionOn with | _ u v =>
        obtain ⟨huv, hr⟩ := mem_forestComponentPairs_iff.mp he
        have hrH : H.Reachable v u := hr.symm
        rw [← hAe, Sym2.toFinset_mk_eq]
        refine ⟨H.connectedComponentMk u, fun x hx ↦ ?_, Finset.card_pair huv⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · obtain rfl := Finset.mem_singleton.mp hx'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ConnectedComponent.eq.mpr hrH⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard
      have hu : H.connectedComponentMk u = c :=
        (Finset.mem_filter.mp (hAS (Finset.mem_insert_self u {v}))).2
      have hv : H.connectedComponentMk v = c :=
        (Finset.mem_filter.mp (hAS (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)))).2
      exact ⟨s(u, v), mem_forestComponentPairs_iff.mpr
        ⟨huv, ConnectedComponent.eq.mp (hu.trans hv.symm)⟩, Sym2.toFinset_mk_eq⟩
  have hdisj : ((Finset.univ : Finset H.ConnectedComponent) : Set _).PairwiseDisjoint
      (fun c ↦ (S c).powersetCard 2) := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun A hA₁ hA₂ ↦ by
      obtain ⟨hsub₁, hcard⟩ := Finset.mem_powersetCard.mp hA₁
      have hsub₂ := (Finset.mem_powersetCard.mp hA₂).1
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hx₁ : H.connectedComponentMk x = c₁ := (Finset.mem_filter.mp (hsub₁ hx)).2
      have hx₂ : H.connectedComponentMk x = c₂ := (Finset.mem_filter.mp (hsub₂ hx)).2
      exact hne (hx₁.symm.trans hx₂)
  rw [← Finset.card_image_of_injective _ toFinset_injective, himg, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.card_powersetCard 2 (S c)]
  let _ : DecidablePred (· ∈ c.supp) := Classical.decPred _
  have hSc : (S c : Set V) = c.supp := by ext v; simp [S]
  rw [← hSc, Set.ncard_coe_finset]

/-- **Forest Intra-Component Pair Bound**: for any finite vertex type `V` and any loopless acyclic
edge finset `F : Finset (Sym2 V)`, `(forestComponentPairs F).card ≤ (F.card + 1).choose 2`. -/
theorem card_forestComponentPairs_le_choose_two {F : Finset (Sym2 V)}
    (hdj : Disjoint (F : Set (Sym2 V)) Sym2.diagSet)
    (hF : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    (forestComponentPairs F).card ≤ (F.card + 1).choose 2 := by
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · have h0 : forestComponentPairs F = ∅ := Finset.eq_empty_of_isEmpty _
    simp [h0]
  · classical
    let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
    have : DecidableRel H.Adj := Classical.decRel H.Adj
    have hpos : ∀ c : H.ConnectedComponent, 1 ≤ c.supp.ncard := fun c ↦ by
      obtain ⟨v, hv⟩ := c.nonempty_supp
      rw [← Set.coe_toFinset c.supp, Set.ncard_coe_finset]
      exact Finset.card_pos.mpr ⟨v, Set.mem_toFinset.mpr hv⟩
    have hsum_V : ∑ c : H.ConnectedComponent, c.supp.ncard = Fintype.card V := by
      rw [H.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card]
    have hforest : F.card + Fintype.card H.ConnectedComponent = Fintype.card V := by
      have hf := card_add_card_connectedComponent_fromEdgeSet_fintype hdj hF
      rwa [Nat.card_eq_fintype_card] at hf
    have hsplit : ∑ c : H.ConnectedComponent, (c.supp.ncard - 1 + 1) = Fintype.card V := by
      rw [← hsum_V]
      exact Finset.sum_congr rfl fun c _ ↦ Nat.sub_add_cancel (hpos c)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsplit
    have hsum_sub : ∑ c : H.ConnectedComponent, (c.supp.ncard - 1) = F.card := by omega
    have hC_ne : (Finset.univ : Finset H.ConnectedComponent).Nonempty := by
      obtain ⟨v⟩ := hNonempty
      exact ⟨H.connectedComponentMk v, Finset.mem_univ _⟩
    rw [card_forestComponentPairs_eq_sum_choose_two F]
    change ∑ c : H.ConnectedComponent, c.supp.ncard.choose 2 ≤ (F.card + 1).choose 2
    have hrew : ∑ c : H.ConnectedComponent, c.supp.ncard.choose 2 =
        ∑ c : H.ConnectedComponent, (c.supp.ncard - 1 + 1).choose 2 :=
      Finset.sum_congr rfl fun c _ ↦ by rw [Nat.sub_add_cancel (hpos c)]
    rw [hrew, ← hsum_sub]
    exact sum_choose_two_succ_le hC_ne fun c ↦ c.supp.ncard - 1

/-- Convenience form of `card_forestComponentPairs_le_choose_two` for an acyclic edge finset
`F ⊆ G.edgeSet` of a simple graph `G`. -/
theorem card_forestComponentPairs_le_choose_two_of_subset_edgeSet {G : SimpleGraph V}
    {F : Finset (Sym2 V)} (hFG : (F : Set (Sym2 V)) ⊆ G.edgeSet)
    (hF : (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic) :
    (forestComponentPairs F).card ≤ (F.card + 1).choose 2 :=
  card_forestComponentPairs_le_choose_two
    (Set.disjoint_left.mpr fun _ he ↦ G.not_isDiag_of_mem_edgeSet (hFG he)) hF

end ForestComponentPairs

/-! ### Ordered Kruskal selection, prefix forests, and bottleneck index -/

section OrderedKruskal
variable {V β : Type*} {m : ℕ}

/-- The finset of step indices `i : Fin m` whose edge `(σ i).val` is accepted into
`G.kruskalFinset σ`. -/
noncomputable def kruskalIndexFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) : Finset (Fin m) := by
  classical exact Finset.univ.filter fun i : Fin m ↦ (σ i).val ∈ G.kruskalFinset σ

/-- Definitional formula for `SimpleGraph.kruskalIndexFinset`. -/
theorem kruskalIndexFinset_def (G : SimpleGraph V) [Fintype G.edgeSet] (σ : Fin m ≃ ↥G.edgeFinset)
    [DecidablePred fun i : Fin m ↦ (σ i).val ∈ G.kruskalFinset σ] :
    G.kruskalIndexFinset σ = Finset.univ.filter fun i : Fin m ↦ (σ i).val ∈ G.kruskalFinset σ := by
  dsimp only [kruskalIndexFinset]; congr 1

/-- Membership characterization for `G.kruskalIndexFinset σ`. -/
@[simp, grind =] theorem mem_kruskalIndexFinset_iff {G : SimpleGraph V} [Fintype G.edgeSet]
    {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m} :
    i ∈ G.kruskalIndexFinset σ ↔ (σ i).val ∈ G.kruskalFinset σ := by
  classical simp [kruskalIndexFinset_def]

/-- Mapping `G.kruskalIndexFinset σ` along `σ` recovers `G.kruskalFinset σ`. -/
theorem map_kruskalIndexFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) :
    (G.kruskalIndexFinset σ).map (σ.toEmbedding.trans (Function.Embedding.subtype _)) =
      G.kruskalFinset σ := by
  have hsub : (G.kruskalFinset σ : Set (Sym2 V)) ⊆ G.edgeSet :=
    (isSpanningForest_iff.mp (G.isSpanningForest_kruskalFinset σ)).1
  ext e; simp only [Finset.mem_map, mem_kruskalIndexFinset_iff, Function.Embedding.trans_apply,
    Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
  refine ⟨fun ⟨i, hi, hval⟩ ↦ hval ▸ hi, fun he ↦ ?_⟩
  let x : ↥G.edgeFinset := ⟨e, mem_edgeFinset.mpr (hsub he)⟩
  refine ⟨σ.symm x, ?_, congrArg Subtype.val (σ.apply_symm_apply x)⟩
  rwa [congrArg Subtype.val (σ.apply_symm_apply x)]

/-- `G.kruskalIndexFinset σ` has the same cardinality as `G.kruskalFinset σ`. -/
@[simp] theorem card_kruskalIndexFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) :
    (G.kruskalIndexFinset σ).card = (G.kruskalFinset σ).card := by
  rw [← G.map_kruskalIndexFinset σ, Finset.card_map]

/-- When `G` is connected on `[Fintype V]`, `(G.kruskalIndexFinset σ).card = Fintype.card V - 1`. -/
theorem Connected.card_kruskalIndexFinset [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    (G.kruskalIndexFinset σ).card = Fintype.card V - 1 := by
  rw [G.card_kruskalIndexFinset σ, hG.card_kruskalFinset σ]

/-- The strictly increasing order embedding `Fin (Fintype.card V - 1) ↪o Fin m` enumerating the
indices accepted by Kruskal's algorithm on a finite connected graph `G`. -/
noncomputable def Connected.kruskalIndexEmb [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    Fin (Fintype.card V - 1) ↪o Fin m :=
  (G.kruskalIndexFinset σ).orderEmbOfFin (hG.card_kruskalIndexFinset σ)

/-- Definitional formula for `SimpleGraph.Connected.kruskalIndexEmb`. -/
theorem Connected.kruskalIndexEmb_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    hG.kruskalIndexEmb σ =
      (G.kruskalIndexFinset σ).orderEmbOfFin (hG.card_kruskalIndexFinset σ) := rfl

/-- The ordered Kruskal edge sequence `Fin (Fintype.card V - 1) ↪ Sym2 V` listing the edges of
`G.kruskalFinset σ` in selection order along `σ`. -/
noncomputable def Connected.kruskalEdgeSeq [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    Fin (Fintype.card V - 1) ↪ Sym2 V :=
  (hG.kruskalIndexEmb σ).toEmbedding.trans (σ.toEmbedding.trans (Function.Embedding.subtype _))

/-- Definitional formula for `SimpleGraph.Connected.kruskalEdgeSeq`. -/
theorem Connected.kruskalEdgeSeq_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    hG.kruskalEdgeSeq σ = (hG.kruskalIndexEmb σ).toEmbedding.trans
      (σ.toEmbedding.trans (Function.Embedding.subtype _)) := rfl

/-- Evaluation of `SimpleGraph.Connected.kruskalEdgeSeq` at `j`. -/
@[simp, grind =] theorem Connected.kruskalEdgeSeq_apply [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (j : Fin (Fintype.card V - 1)) :
    hG.kruskalEdgeSeq σ j = (σ (hG.kruskalIndexEmb σ j)).val := rfl

/-- The image of `Finset.univ` under `hG.kruskalEdgeSeq σ` is `G.kruskalFinset σ`. -/
@[simp] theorem Connected.map_kruskalEdgeSeq_univ [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    Finset.univ.map (hG.kruskalEdgeSeq σ) = G.kruskalFinset σ := by
  rw [kruskalEdgeSeq_def, ← Finset.map_map, kruskalIndexEmb_def, Finset.map_orderEmbOfFin_univ,
    G.map_kruskalIndexFinset σ]

/-- Every edge in `hG.kruskalEdgeSeq σ` belongs to `G.kruskalFinset σ`. -/
theorem Connected.kruskalEdgeSeq_mem_kruskalFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (j : Fin (Fintype.card V - 1)) :
    hG.kruskalEdgeSeq σ j ∈ G.kruskalFinset σ := by
  rw [← hG.map_kruskalEdgeSeq_univ σ]
  exact Finset.mem_map_of_mem _ (Finset.mem_univ j)

/-- Every edge in `hG.kruskalEdgeSeq σ` belongs to `G.edgeFinset`. -/
theorem Connected.kruskalEdgeSeq_mem_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (j : Fin (Fintype.card V - 1)) :
    hG.kruskalEdgeSeq σ j ∈ G.edgeFinset := by
  rw [kruskalEdgeSeq_apply]
  exact (σ (hG.kruskalIndexEmb σ j)).prop

/-- `Finset.univ.map (hG.kruskalEdgeSeq σ)` is a spanning tree of `G`. -/
theorem Connected.isSpanningTree_map_kruskalEdgeSeq [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    IsSpanningTree G (Finset.univ.map (hG.kruskalEdgeSeq σ)) := by
  rw [hG.map_kruskalEdgeSeq_univ σ]
  exact hG.isSpanningTree_kruskalFinset σ

/-- Whenever `σ` orders `w` nonincreasingly into a preorder `β`, `hG.kruskalEdgeSeq σ` also orders
`w` nonincreasingly. -/
theorem Connected.antitone_kruskalEdgeSeq [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) [Preorder β] {w : Sym2 V → β} {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Antitone (fun i ↦ w (σ i))) :
    Antitone (fun j : Fin (Fintype.card V - 1) ↦ w (hG.kruskalEdgeSeq σ j)) :=
  fun _ _ hj ↦ hwσ ((hG.kruskalIndexEmb σ).monotone hj)

/-- The `r`-th inclusive prefix `{hG.kruskalEdgeSeq σ j | j ≤ r}` of the ordered Kruskal edge
sequence. -/
noncomputable def Connected.kruskalPrefix [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (r : Fin (Fintype.card V - 1)) :
    Finset (Sym2 V) :=
  (Finset.Iic r).map (hG.kruskalEdgeSeq σ)

/-- Definitional formula for `SimpleGraph.Connected.kruskalPrefix`. -/
theorem Connected.kruskalPrefix_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (r : Fin (Fintype.card V - 1)) :
    hG.kruskalPrefix σ r = (Finset.Iic r).map (hG.kruskalEdgeSeq σ) := rfl

/-- Membership characterization for `hG.kruskalPrefix σ r`. -/
@[simp, grind =] theorem Connected.mem_kruskalPrefix_iff [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    {r : Fin (Fintype.card V - 1)} {e : Sym2 V} :
    e ∈ hG.kruskalPrefix σ r ↔ ∃ j ≤ r, hG.kruskalEdgeSeq σ j = e := by
  simp [kruskalPrefix_def]

/-- The `r`-th Kruskal prefix has cardinality `r.val + 1`. -/
@[simp, grind =] theorem Connected.card_kruskalPrefix [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (r : Fin (Fintype.card V - 1)) :
    (hG.kruskalPrefix σ r).card = r.val + 1 := by
  rw [kruskalPrefix_def, Finset.card_map, Fin.card_Iic]

/-- `hG.kruskalPrefix σ` is monotone in `r : Fin (Fintype.card V - 1)`. -/
theorem Connected.kruskalPrefix_mono [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) :
    Monotone (hG.kruskalPrefix σ) := fun _ _ hij ↦
  Finset.map_subset_map.mpr (Finset.Iic_subset_Iic.mpr hij)

/-- Every Kruskal prefix is contained in `G.kruskalFinset σ`. -/
theorem Connected.kruskalPrefix_subset_kruskalFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (r : Fin (Fintype.card V - 1)) :
    hG.kruskalPrefix σ r ⊆ G.kruskalFinset σ := by
  rw [kruskalPrefix_def, ← hG.map_kruskalEdgeSeq_univ σ]
  exact Finset.map_subset_map.mpr (Finset.subset_univ _)

/-- Every Kruskal prefix is a subset of `G.edgeSet`. -/
theorem Connected.kruskalPrefix_subset_edgeSet [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (r : Fin (Fintype.card V - 1)) :
    (hG.kruskalPrefix σ r : Set (Sym2 V)) ⊆ G.edgeSet :=
  (Finset.coe_subset.mpr (hG.kruskalPrefix_subset_kruskalFinset σ r)).trans
    (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).1

/-- Every Kruskal prefix is disjoint from `Sym2.diagSet`. -/
theorem Connected.disjoint_kruskalPrefix_diagSet [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (r : Fin (Fintype.card V - 1)) :
    Disjoint (hG.kruskalPrefix σ r : Set (Sym2 V)) Sym2.diagSet :=
  Set.disjoint_left.mpr fun _ he ↦
    G.not_isDiag_of_mem_edgeSet (hG.kruskalPrefix_subset_edgeSet σ r he)

/-- Every Kruskal prefix generates an acyclic forest on `V`. -/
theorem Connected.isAcyclic_fromEdgeSet_kruskalPrefix [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (r : Fin (Fintype.card V - 1)) :
    (fromEdgeSet (hG.kruskalPrefix σ r : Set (Sym2 V))).IsAcyclic :=
  (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.isAcyclic.anti
    (fromEdgeSet_mono (Finset.coe_subset.mpr (hG.kruskalPrefix_subset_kruskalFinset σ r)))

/-- For a tree `H` and an unordered pair `e : Sym2 V`, `hH.fundPathEdges e` is the well-defined
finset of edges traversed by the unique path in `H` between the endpoints of `e`. -/
noncomputable def IsTree.fundPathEdges {H : SimpleGraph V} (hH : H.IsTree) (e : Sym2 V) :
    Finset (Sym2 V) := by
  classical
  exact Sym2.lift ⟨fun u v ↦ (Classical.choose (hH.existsUnique_path u v).exists).edges.toFinset,
    fun u v ↦ by
      dsimp only
      set p := Classical.choose (hH.existsUnique_path u v).exists
      have hp : p.IsPath := Classical.choose_spec (hH.existsUnique_path u v).exists
      set q := Classical.choose (hH.existsUnique_path v u).exists
      have hq : q.IsPath := Classical.choose_spec (hH.existsUnique_path v u).exists
      have hqp : q = p.reverse := Subtype.ext_iff.mp
        ((hH.isAcyclic.subsingleton_path v u).elim ⟨q, hq⟩ ⟨p.reverse, hp.reverse⟩)
      rw [hqp, Walk.edges_reverse, List.toFinset_reverse]⟩ e

/-- Definitional formula for `SimpleGraph.IsTree.fundPathEdges`. -/
theorem IsTree.fundPathEdges_def [DecidableEq V] {H : SimpleGraph V} (hH : H.IsTree) (e : Sym2 V) :
    hH.fundPathEdges e = Sym2.lift
      ⟨fun u v ↦ (Classical.choose (hH.existsUnique_path u v).exists).edges.toFinset,
        fun u v ↦ by
          dsimp only
          set p := Classical.choose (hH.existsUnique_path u v).exists
          have hp : p.IsPath := Classical.choose_spec (hH.existsUnique_path u v).exists
          set q := Classical.choose (hH.existsUnique_path v u).exists
          have hq : q.IsPath := Classical.choose_spec (hH.existsUnique_path v u).exists
          have hqp : q = p.reverse := Subtype.ext_iff.mp
            ((hH.isAcyclic.subsingleton_path v u).elim ⟨q, hq⟩ ⟨p.reverse, hp.reverse⟩)
          rw [hqp, Walk.edges_reverse, List.toFinset_reverse]⟩ e := by
  dsimp only [fundPathEdges]
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl

/-- Along any path `p : H.Walk u v` in a tree `H`, `f ∈ hH.fundPathEdges s(u, v) ↔ f ∈ p.edges`. -/
theorem IsTree.mem_fundPathEdges_iff {H : SimpleGraph V} (hH : H.IsTree)
    {u v : V} {p : H.Walk u v} (hp : p.IsPath) {f : Sym2 V} :
    f ∈ hH.fundPathEdges s(u, v) ↔ f ∈ p.edges := by
  classical
  rw [fundPathEdges_def, Sym2.lift_mk]
  dsimp only
  set q := Classical.choose (hH.existsUnique_path u v).exists
  have hq : q.IsPath := Classical.choose_spec (hH.existsUnique_path u v).exists
  have hpq : q = p := Subtype.ext_iff.mp ((hH.isAcyclic.subsingleton_path u v).elim ⟨q, hq⟩ ⟨p, hp⟩)
  rw [hpq, List.mem_toFinset]

/-- Existential membership characterization for `hH.fundPathEdges s(u, v)`. -/
@[simp, grind =] theorem IsTree.mem_fundPathEdges_iff_exists {H : SimpleGraph V} (hH : H.IsTree)
    {u v : V} {f : Sym2 V} :
    f ∈ hH.fundPathEdges s(u, v) ↔ ∃ p : H.Walk u v, p.IsPath ∧ f ∈ p.edges := by
  obtain ⟨p, hp, huniq⟩ := hH.existsUnique_path u v
  rw [hH.mem_fundPathEdges_iff hp]
  exact ⟨fun hf ↦ ⟨p, hp, hf⟩, fun ⟨q, hq, hf⟩ ↦ huniq q hq ▸ hf⟩

/-- Whenever `e : Sym2 V` is non-diagonal, `hH.fundPathEdges e` is nonempty. -/
theorem IsTree.fundPathEdges_nonempty_of_not_isDiag {H : SimpleGraph V} (hH : H.IsTree)
    {e : Sym2 V} (he : ¬ e.IsDiag) : (hH.fundPathEdges e).Nonempty := by
  induction e using Sym2.inductionOn with | _ u v =>
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using he
    obtain ⟨p, hp, -⟩ := hH.existsUnique_path u v
    cases p with
    | nil => exact absurd rfl huv
    | cons hadj p' =>
      exact ⟨_, (hH.mem_fundPathEdges_iff hp).mpr (List.mem_cons_self)⟩

/-- For `e : ↥G.edgeFinset`, `hG.kruskalPathIdxFinset σ e` is the finset of indices
`r : Fin (Fintype.card V - 1)` whose Kruskal tree edge `hG.kruskalEdgeSeq σ r` lies on the unique
tree path between the endpoints of `e`. -/
noncomputable def Connected.kruskalPathIdxFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset) :
    Finset (Fin (Fintype.card V - 1)) := by
  classical
  exact Finset.univ.filter fun r : Fin (Fintype.card V - 1) ↦
    hG.kruskalEdgeSeq σ r ∈
      (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.fundPathEdges e.val

/-- Definitional formula for `SimpleGraph.Connected.kruskalPathIdxFinset`. -/
theorem Connected.kruskalPathIdxFinset_def [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset)
    [DecidablePred fun r : Fin (Fintype.card V - 1) ↦
      hG.kruskalEdgeSeq σ r ∈
        (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.fundPathEdges e.val] :
    hG.kruskalPathIdxFinset σ e = Finset.univ.filter fun r : Fin (Fintype.card V - 1) ↦
      hG.kruskalEdgeSeq σ r ∈
        (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.fundPathEdges e.val := by
  dsimp only [kruskalPathIdxFinset]; congr 1

/-- Membership characterization for `hG.kruskalPathIdxFinset σ e`. -/
@[simp, grind =] theorem Connected.mem_kruskalPathIdxFinset_iff [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset)
    {r : Fin (Fintype.card V - 1)} :
    r ∈ hG.kruskalPathIdxFinset σ e ↔
      hG.kruskalEdgeSeq σ r ∈
        (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.fundPathEdges e.val := by
  classical
  rw [kruskalPathIdxFinset_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ r, h⟩⟩

/-- For every edge `e : ↥G.edgeFinset`, `hG.kruskalPathIdxFinset σ e` is nonempty. -/
theorem Connected.kruskalPathIdxFinset_nonempty [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset) :
    (hG.kruskalPathIdxFinset σ e).Nonempty := by
  have hST := isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)
  rcases e with ⟨e_val, he_prop⟩
  have hnd : ¬ e_val.IsDiag := G.not_isDiag_of_mem_edgeFinset he_prop
  obtain ⟨f, hf⟩ := hST.2.fundPathEdges_nonempty_of_not_isDiag hnd
  have hfT : f ∈ G.kruskalFinset σ := by
    induction e_val using Sym2.inductionOn with | _ u v =>
      obtain ⟨p, hp, -⟩ := hST.2.existsUnique_path u v
      have hf_edges := (hST.2.mem_fundPathEdges_iff hp).mp hf
      exact Finset.mem_coe.mp
        (edgeSet_fromEdgeSet_of_subset hST.1 ▸ p.edges_subset_edgeSet hf_edges)
  rw [← hG.map_kruskalEdgeSeq_univ σ, Finset.mem_map] at hfT
  obtain ⟨r, -, rfl⟩ := hfT
  exact ⟨r, (hG.mem_kruskalPathIdxFinset_iff σ ⟨e_val, he_prop⟩).mpr hf⟩

/-- For each edge `e : ↥G.edgeFinset`, `hG.kruskalBottleneckIdx σ e` is the largest index
`r : Fin (Fintype.card V - 1)` such that `hG.kruskalEdgeSeq σ r` lies on the unique path between
the endpoints of `e` in `fromEdgeSet (G.kruskalFinset σ)`. -/
noncomputable def Connected.kruskalBottleneckIdx [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset) :
    Fin (Fintype.card V - 1) :=
  (hG.kruskalPathIdxFinset σ e).max' (hG.kruskalPathIdxFinset_nonempty σ e)

/-- Definitional formula for `SimpleGraph.Connected.kruskalBottleneckIdx`. -/
theorem Connected.kruskalBottleneckIdx_def [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset) :
    hG.kruskalBottleneckIdx σ e =
      (hG.kruskalPathIdxFinset σ e).max' (hG.kruskalPathIdxFinset_nonempty σ e) := rfl

/-- `hG.kruskalEdgeSeq σ (hG.kruskalBottleneckIdx σ e)` belongs to the unique path in
`fromEdgeSet (G.kruskalFinset σ)` between the endpoints `u, v` of `e`. -/
theorem Connected.kruskalEdgeSeq_kruskalBottleneckIdx_mem_edges [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset)
    {u v : V} (huv : e.val = s(u, v))
    {p : (fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).Walk u v} (hp : p.IsPath) :
    hG.kruskalEdgeSeq σ (hG.kruskalBottleneckIdx σ e) ∈ p.edges := by
  have hmem : hG.kruskalBottleneckIdx σ e ∈ hG.kruskalPathIdxFinset σ e :=
    Finset.max'_mem _ (hG.kruskalPathIdxFinset_nonempty σ e)
  have hf := (hG.mem_kruskalPathIdxFinset_iff σ e).mp hmem
  rw [huv] at hf
  exact ((isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.mem_fundPathEdges_iff hp).mp
    hf

/-- Every index `r` whose Kruskal tree edge `hG.kruskalEdgeSeq σ r` lies on the path `p` between the
endpoints of `e` satisfies `r ≤ hG.kruskalBottleneckIdx σ e`. -/
theorem Connected.le_kruskalBottleneckIdx_of_mem_edges [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset)
    {u v : V} (huv : e.val = s(u, v))
    {p : (fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).Walk u v} (hp : p.IsPath)
    {r : Fin (Fintype.card V - 1)} (hr : hG.kruskalEdgeSeq σ r ∈ p.edges) :
    r ≤ hG.kruskalBottleneckIdx σ e := by
  refine Finset.le_max' (hG.kruskalPathIdxFinset σ e) r
    ((hG.mem_kruskalPathIdxFinset_iff σ e).mpr ?_)
  rw [huv]
  exact ((isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2.mem_fundPathEdges_iff hp).mpr
    hr

/-- **Bottleneck Weight Domination**: when `σ` orders `w` nonincreasingly into a preorder `β`, each
`e : ↥G.edgeFinset` satisfies `w e.val ≤ w (hG.kruskalEdgeSeq σ (hG.kruskalBottleneckIdx σ e))`. -/
theorem Connected.weight_le_kruskalEdgeSeq_kruskalBottleneckIdx [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) [Preorder β] {w : Sym2 V → β}
    {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i))) (e : ↥G.edgeFinset) :
    w e.val ≤ w (hG.kruskalEdgeSeq σ (hG.kruskalBottleneckIdx σ e)) := by
  have hTree := (isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)).2
  rcases e with ⟨e_val, he_prop⟩
  induction e_val using Sym2.inductionOn with | _ u v =>
    obtain ⟨p, hp, -⟩ := hTree.existsUnique_path u v
    have hmem := hG.kruskalEdgeSeq_kruskalBottleneckIdx_mem_edges σ ⟨s(u, v), he_prop⟩ rfl hp
    exact hG.kruskalFinset_cycle_bottleneck hwσ u v (mem_edgeFinset.mp he_prop) p hp hmem

/-- Every edge `e : ↥G.edgeFinset` belongs to the intra-component pairs of the prefix forest
`hG.kruskalPrefix σ (hG.kruskalBottleneckIdx σ e)`. -/
theorem Connected.mem_forestComponentPairs_kruskalPrefix_kruskalBottleneckIdx [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected)
    (σ : Fin m ≃ ↥G.edgeFinset) (e : ↥G.edgeFinset) :
    e.val ∈ forestComponentPairs (hG.kruskalPrefix σ (hG.kruskalBottleneckIdx σ e)) := by
  have hST := isSpanningTree_iff.mp (hG.isSpanningTree_kruskalFinset σ)
  rcases e with ⟨e_val, he_prop⟩
  induction e_val using Sym2.inductionOn with | _ u v =>
    have hadjG : G.Adj u v := G.mem_edgeSet.mp (mem_edgeFinset.mp he_prop)
    obtain ⟨p, hp, -⟩ := hST.2.existsUnique_path u v
    have hp_sub : ∀ f ∈ p.edges, f ∈ (fromEdgeSet (hG.kruskalPrefix σ
        (hG.kruskalBottleneckIdx σ ⟨s(u, v), he_prop⟩) : Set _)).edgeSet := by
      intro f hf
      have hfT : f ∈ G.kruskalFinset σ :=
        Finset.mem_coe.mp (edgeSet_fromEdgeSet_of_subset hST.1 ▸ p.edges_subset_edgeSet hf)
      rw [← hG.map_kruskalEdgeSeq_univ σ, Finset.mem_map] at hfT
      obtain ⟨r, -, rfl⟩ := hfT
      have hr_le := hG.le_kruskalBottleneckIdx_of_mem_edges σ ⟨s(u, v), he_prop⟩ rfl hp hf
      rw [edgeSet_fromEdgeSet_of_subset (hG.kruskalPrefix_subset_edgeSet σ _)]
      exact Finset.mem_coe.mpr ((hG.mem_kruskalPrefix_iff σ).mpr ⟨r, hr_le, rfl⟩)
    exact mem_forestComponentPairs_iff.mpr ⟨hadjG.ne, (p.transfer _ hp_sub).reachable⟩

/-- **Sublevel Pair Bound**: for each `j : Fin (Fintype.card V - 1)`, at most `(j.val + 2).choose 2`
edges `e : ↥G.edgeFinset` satisfy `hG.kruskalBottleneckIdx σ e ≤ j`. -/
theorem Connected.card_filter_kruskalBottleneckIdx_le_choose_two [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (j : Fin (Fintype.card V - 1)) :
    (Finset.univ.filter (fun e : ↥G.edgeFinset ↦ hG.kruskalBottleneckIdx σ e ≤ j)).card ≤
      (j.val + 2).choose 2 := by
  classical
  let sub := Finset.univ.filter (fun e : ↥G.edgeFinset ↦ hG.kruskalBottleneckIdx σ e ≤ j)
  have hmap_sub : sub.map (Function.Embedding.subtype _) ⊆
      forestComponentPairs (hG.kruskalPrefix σ j) := by
    intro x hx
    rw [Finset.mem_map] at hx
    obtain ⟨e, he, rfl⟩ := hx
    have hj : hG.kruskalBottleneckIdx σ e ≤ j := (Finset.mem_filter.mp he).2
    exact forestComponentPairs_mono (hG.kruskalPrefix_mono σ hj)
      (hG.mem_forestComponentPairs_kruskalPrefix_kruskalBottleneckIdx σ e)
  have hle₁ := Finset.card_le_card hmap_sub
  rw [Finset.card_map] at hle₁
  have hle₂ := card_forestComponentPairs_le_choose_two
    (hG.disjoint_kruskalPrefix_diagSet σ j) (hG.isAcyclic_fromEdgeSet_kruskalPrefix σ j)
  rw [hG.card_kruskalPrefix σ j] at hle₂
  exact hle₁.trans hle₂

/-- `G.edgeFinset.attach` form of `Connected.card_filter_kruskalBottleneckIdx_le_choose_two`. -/
theorem Connected.card_attach_filter_kruskalBottleneckIdx_le_choose_two [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) (σ : Fin m ≃ ↥G.edgeFinset)
    (j : Fin (Fintype.card V - 1)) :
    (G.edgeFinset.attach.filter (fun e ↦ hG.kruskalBottleneckIdx σ e ≤ j)).card ≤
      (j.val + 2).choose 2 := by
  have heq : G.edgeFinset.attach = Finset.univ := Finset.eq_univ_iff_forall.mpr fun _ ↦
    Finset.mem_attach _ _
  rw [heq]
  exact hG.card_filter_kruskalBottleneckIdx_le_choose_two σ j

end OrderedKruskal

/-! ### The Kruskal majorization inequality and antitone spanning-tree existence -/

section KruskalMajorization

private lemma sum_zsmul_sub_by_parts {M : Type*} [AddCommGroup M] (k : ℕ) (s : Fin (k + 2) → ℤ)
    (v : Fin (k + 1) → M) (hs0 : s 0 = 0) :
    ∑ i : Fin (k + 1), (s i.succ - s i.castSucc) • v i =
      (∑ j : Fin k, s j.castSucc.succ • (v j.castSucc - v j.succ)) +
        s (Fin.last (k + 1)) • v (Fin.last k) := by
  simp only [sub_smul, Finset.sum_sub_distrib, smul_sub]
  rw [Fin.sum_univ_castSucc (f := fun i : Fin (k + 1) ↦ s i.succ • v i),
    Fin.sum_univ_succ (f := fun i : Fin (k + 1) ↦ s i.castSucc • v i)]
  have hmid : ∑ j : Fin k, s j.succ.castSucc • v j.succ =
      ∑ j : Fin k, s j.castSucc.succ • v j.succ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl]
  rw [show (0 : Fin (k + 1)).castSucc = 0 from rfl, hs0, zero_smul, zero_add,
    show (Fin.last k).succ = Fin.last (k + 1) from rfl, hmid]
  abel

private lemma sum_comp_le_sum_succ_nsmul {α β : Type*} [Fintype α] [AddCommGroup β]
    [LinearOrder β] [IsOrderedAddMonoid β] (d : ℕ) (φ : α → Fin d) (v : Fin d → β)
    (hv_anti : Antitone v) (hv_nn : ∀ j : Fin d, 0 ≤ v j)
    (hcard : ∀ j : Fin d,
      (Finset.univ.filter (fun e : α ↦ φ e ≤ j)).card ≤ (j.val + 2).choose 2) :
    ∑ e : α, v (φ e) ≤ ∑ j : Fin d, (j.val + 1) • v j := by
  classical
  cases d with
  | zero =>
    have : IsEmpty α := ⟨fun a ↦ Fin.elim0 (φ a)⟩
    simp
  | succ k =>
    have hfib : ∑ e : α, v (φ e) =
        ∑ i : Fin (k + 1), (Finset.univ.filter (fun e : α ↦ φ e = i)).card • v i := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := φ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2], Finset.sum_const]
    rw [hfib]
    let s : Fin (k + 2) → ℤ :=
      fun r ↦ ((Finset.univ.filter (fun e : α ↦ (φ e).val < r.val)).card : ℤ)
    let b : Fin (k + 2) → ℤ := fun r ↦ ((r.val + 1).choose 2 : ℤ)
    have hs_diff : ∀ i : Fin (k + 1),
        s i.succ - s i.castSucc = ((Finset.univ.filter (fun e : α ↦ φ e = i)).card : ℤ) :=
      fun i ↦ by
        have hunion : Finset.univ.filter (fun e : α ↦ (φ e).val < i.succ.val) =
            Finset.univ.filter (fun e ↦ (φ e).val < i.castSucc.val) ∪
              Finset.univ.filter (fun e ↦ φ e = i) := by
          ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
          omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun e : α ↦ (φ e).val < i.castSucc.val))
            (Finset.univ.filter (fun e ↦ φ e = i)) :=
          Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ by simp [heq] at hlt
        dsimp only [s]
        rw [hunion, Finset.card_union_of_disjoint hdisj]
        omega
    have hb_diff : ∀ i : Fin (k + 1), b i.succ - b i.castSucc = ((i.val + 1 : ℕ) : ℤ) := fun i ↦ by
      dsimp only [b]
      rw [Fin.val_succ, Fin.val_castSucc, choose_two_succ_succ_eq i.val]
      omega
    have hs_le_b_mid : ∀ j : Fin k, s j.castSucc.succ ≤ b j.castSucc.succ := fun j ↦ by
      dsimp only [s, b]
      have hfilt : Finset.univ.filter (fun e : α ↦ (φ e).val < j.castSucc.succ.val) =
          Finset.univ.filter (fun e ↦ φ e ≤ j.castSucc) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Fin.val_castSucc, Fin.le_iff_val_le_val]
        omega
      rw [hfilt, Fin.val_succ, Fin.val_castSucc]
      exact Int.ofNat_le.mpr (hcard j.castSucc)
    have hs_le_b_last : s (Fin.last (k + 1)) ≤ b (Fin.last (k + 1)) := by
      dsimp only [s, b]
      have hfilt : Finset.univ.filter (fun e : α ↦ (φ e).val < (Fin.last (k + 1)).val) =
          Finset.univ.filter (fun e ↦ φ e ≤ Fin.last k) := by
        ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_last,
          Fin.le_iff_val_le_val]
        exact ⟨fun _ ↦ Nat.le_of_lt_succ (φ e).isLt, fun _ ↦ (φ e).isLt⟩
      rw [hfilt, Fin.val_last]
      simpa only [Fin.val_last] using Int.ofNat_le.mpr (hcard (Fin.last k))
    have hlhs : ∑ i : Fin (k + 1), (Finset.univ.filter (fun e : α ↦ φ e = i)).card • v i =
        ∑ i : Fin (k + 1), (s i.succ - s i.castSucc) • v i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hs_diff i, natCast_zsmul]
    have hrhs : ∑ i : Fin (k + 1), (i.val + 1) • v i =
        ∑ i : Fin (k + 1), (b i.succ - b i.castSucc) • v i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hb_diff i, natCast_zsmul]
    rw [hlhs, hrhs, sum_zsmul_sub_by_parts k s v (by simp [s]),
      sum_zsmul_sub_by_parts k b v (by simp [b])]
    refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
      (zsmul_le_zsmul_left (hv_nn (Fin.last k)) hs_le_b_last)
    exact zsmul_le_zsmul_left (sub_nonneg.mpr (hv_anti (Fin.castSucc_le_succ j)))
      (hs_le_b_mid j)

variable {V : Type*}

/-- **Kruskal Majorization Theorem**: on a finite connected graph `G`, for any nonnegative edge
weight `w : Sym2 V → β` into a linearly ordered abelian group and any enumeration `σ` ordering `w`
nonincreasingly on `G.edgeFinset`, `∑ e ∈ G.edgeFinset, w e` is bounded above by
`∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (hG.kruskalEdgeSeq σ j)`. -/
theorem Connected.sum_edgeFinset_le_sum_kruskalEdgeSeq [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) {β : Type*} [AddCommGroup β] [LinearOrder β]
    [IsOrderedAddMonoid β] {w : Sym2 V → β} (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) {m : ℕ}
    {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i))) :
    ∑ e ∈ G.edgeFinset, w e ≤
      ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (hG.kruskalEdgeSeq σ j) := by
  have hdom : ∑ e ∈ G.edgeFinset, w e ≤
      ∑ e : ↥G.edgeFinset, w (hG.kruskalEdgeSeq σ (hG.kruskalBottleneckIdx σ e)) := by
    rw [← Finset.sum_attach G.edgeFinset,
      show G.edgeFinset.attach = Finset.univ from Finset.eq_univ_iff_forall.mpr fun _ ↦
        Finset.mem_attach _ _]
    exact Finset.sum_le_sum fun e _ ↦ hG.weight_le_kruskalEdgeSeq_kruskalBottleneckIdx hwσ e
  exact hdom.trans (sum_comp_le_sum_succ_nsmul (Fintype.card V - 1) (hG.kruskalBottleneckIdx σ)
    (fun j ↦ w (hG.kruskalEdgeSeq σ j)) (hG.antitone_kruskalEdgeSeq hwσ)
    (fun j ↦ hw _ (hG.kruskalEdgeSeq_mem_edgeFinset σ j))
    (hG.card_filter_kruskalBottleneckIdx_le_choose_two σ))

/-- **Kruskal Majorization Theorem (`ℕ` weights)**: on a finite connected graph `G`, for any
`w : Sym2 V → ℕ` and any enumeration `σ` ordering `w` nonincreasingly on `G.edgeFinset`,
`∑ e ∈ G.edgeFinset, w e` is bounded above by
`∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (hG.kruskalEdgeSeq σ j)`. -/
theorem Connected.sum_edgeFinset_le_sum_kruskalEdgeSeq_nat [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (hG : G.Connected) {w : Sym2 V → ℕ} {m : ℕ}
    {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i))) :
    ∑ e ∈ G.edgeFinset, w e ≤
      ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (hG.kruskalEdgeSeq σ j) := by
  have hZ := hG.sum_edgeFinset_le_sum_kruskalEdgeSeq (w := fun e ↦ (w e : ℤ))
    (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ hij ↦ Int.ofNat_le.mpr (hwσ hij))
  simp only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum] at hZ ⊢
  exact Int.ofNat_le.mp hZ

/-- **Kruskal Majorization on `(⊤ : SimpleGraph V)`**: for a nonempty finite vertex type `V`, any
nonnegative `w : Sym2 V → β` into a linearly ordered abelian group, and any nonincreasing
enumeration `σ` of `(⊤ : SimpleGraph V).edgeFinset`,
`∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, w e` is bounded by
`∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (connected_top.kruskalEdgeSeq σ j)`. -/
theorem sum_edgeFinset_top_le_sum_kruskalEdgeSeq [Fintype V] [DecidableEq V] [Nonempty V]
    {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] {w : Sym2 V → β}
    (hw : ∀ e ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ w e) {m : ℕ}
    {σ : Fin m ≃ ↥(⊤ : SimpleGraph V).edgeFinset} (hwσ : Antitone (fun i ↦ w (σ i))) :
    ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, w e ≤
      ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (connected_top.kruskalEdgeSeq σ j) :=
  connected_top.sum_edgeFinset_le_sum_kruskalEdgeSeq hw hwσ

/-- `ℕ`-weight specialization of `sum_edgeFinset_top_le_sum_kruskalEdgeSeq` on
`(⊤ : SimpleGraph V)`. -/
theorem sum_edgeFinset_top_le_sum_kruskalEdgeSeq_nat [Fintype V] [DecidableEq V] [Nonempty V]
    {w : Sym2 V → ℕ} {m : ℕ} {σ : Fin m ≃ ↥(⊤ : SimpleGraph V).edgeFinset}
    (hwσ : Antitone (fun i ↦ w (σ i))) :
    ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, w e ≤
      ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (connected_top.kruskalEdgeSeq σ j) :=
  connected_top.sum_edgeFinset_le_sum_kruskalEdgeSeq_nat hwσ

/-- **Antitone Spanning-Tree Majorization Existence**: for any finite connected graph `G` and any
nonnegative `w : Sym2 V → β` into a linearly ordered abelian group, there exists an ordered edge
embedding `e : Fin (Fintype.card V - 1) ↪ Sym2 V` forming a spanning tree of `G` with nonincreasing
weights, cycle bottleneck optimality, and Kruskal majorization
`∑ f ∈ G.edgeFinset, w f ≤ ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (e j)`. -/
theorem exists_antitone_spanningTree_sum_le [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β]
    {w : Sym2 V → β} (hw : ∀ f ∈ G.edgeFinset, 0 ≤ w f) :
    ∃ e : Fin (Fintype.card V - 1) ↪ Sym2 V,
      IsSpanningTree G (Finset.univ.map e) ∧
      Antitone (fun j ↦ w (e j)) ∧
      (∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet ((Finset.univ.map e : Finset (Sym2 V)) : Set (Sym2 V))).Walk u v,
          p.IsPath → ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      ∑ f ∈ G.edgeFinset, w f ≤ ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (e j) := by
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone (fun x : ↥G.edgeFinset ↦ w x.val)
  refine ⟨hG.kruskalEdgeSeq σ, hG.isSpanningTree_map_kruskalEdgeSeq σ,
    hG.antitone_kruskalEdgeSeq hwσ, ?_, hG.sum_edgeFinset_le_sum_kruskalEdgeSeq hw hwσ⟩
  intro u v huv p hp f hf
  have heq : ∀ g ∈ p.edges, g ∈ (fromEdgeSet (G.kruskalFinset σ : Set (Sym2 V))).edgeSet := by
    rw [← hG.map_kruskalEdgeSeq_univ σ]
    exact fun _ hg ↦ p.edges_subset_edgeSet hg
  exact hG.kruskalFinset_cycle_bottleneck hwσ u v huv (p.transfer _ heq) (hp.transfer heq)
    (by rwa [Walk.edges_transfer])

/-- `ℕ`-weight form of `exists_antitone_spanningTree_sum_le` on a finite connected graph `G`. -/
theorem exists_antitone_spanningTree_sum_le_nat [Fintype V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (hG : G.Connected) (w : Sym2 V → ℕ) :
    ∃ e : Fin (Fintype.card V - 1) ↪ Sym2 V,
      IsSpanningTree G (Finset.univ.map e) ∧
      Antitone (fun j ↦ w (e j)) ∧
      (∀ u v : V, s(u, v) ∈ G.edgeSet →
        ∀ p : (fromEdgeSet ((Finset.univ.map e : Finset (Sym2 V)) : Set (Sym2 V))).Walk u v,
          p.IsPath → ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      ∑ f ∈ G.edgeFinset, w f ≤ ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (e j) := by
  obtain ⟨e, hST, hanti, hcyc, hsum⟩ :=
    exists_antitone_spanningTree_sum_le hG (w := fun f ↦ (w f : ℤ)) (fun _ _ ↦ Nat.cast_nonneg _)
  refine ⟨e, hST, fun _ _ hij ↦ Int.ofNat_le.mp (hanti hij),
    fun u v huv p hp f hf ↦ Int.ofNat_le.mp (hcyc u v huv p hp f hf), ?_⟩
  simp only [nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_sum] at hsum ⊢
  exact Int.ofNat_le.mp hsum

/-- Specialization of `exists_antitone_spanningTree_sum_le` to `(⊤ : SimpleGraph V)` on any
nonempty finite vertex type `V`. -/
theorem exists_antitone_spanningTree_top_sum_le [Fintype V] [DecidableEq V] [Nonempty V]
    {β : Type*} [AddCommGroup β] [LinearOrder β] [IsOrderedAddMonoid β] {w : Sym2 V → β}
    (hw : ∀ f ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ w f) :
    ∃ e : Fin (Fintype.card V - 1) ↪ Sym2 V,
      IsSpanningTree (⊤ : SimpleGraph V) (Finset.univ.map e) ∧
      Antitone (fun j ↦ w (e j)) ∧
      (∀ u v : V, s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet →
        ∀ p : (fromEdgeSet ((Finset.univ.map e : Finset (Sym2 V)) : Set (Sym2 V))).Walk u v,
          p.IsPath → ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      ∑ f ∈ (⊤ : SimpleGraph V).edgeFinset, w f ≤
        ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (e j) :=
  exists_antitone_spanningTree_sum_le connected_top hw

/-- `ℕ`-weight specialization of `exists_antitone_spanningTree_top_sum_le` on
`(⊤ : SimpleGraph V)`. -/
theorem exists_antitone_spanningTree_top_sum_le_nat [Fintype V] [DecidableEq V] [Nonempty V]
    (w : Sym2 V → ℕ) :
    ∃ e : Fin (Fintype.card V - 1) ↪ Sym2 V,
      IsSpanningTree (⊤ : SimpleGraph V) (Finset.univ.map e) ∧
      Antitone (fun j ↦ w (e j)) ∧
      (∀ u v : V, s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet →
        ∀ p : (fromEdgeSet ((Finset.univ.map e : Finset (Sym2 V)) : Set (Sym2 V))).Walk u v,
          p.IsPath → ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      ∑ f ∈ (⊤ : SimpleGraph V).edgeFinset, w f ≤
        ∑ j : Fin (Fintype.card V - 1), (j.val + 1) • w (e j) :=
  exists_antitone_spanningTree_sum_le_nat connected_top w

/-- `ℝ`-weight specialization of `exists_antitone_spanningTree_top_sum_le` on `(⊤ : SimpleGraph V)`
with scalar coefficients `((j.val : ℝ) + 1) * w (e j)`. -/
theorem exists_antitone_spanningTree_top_sum_le_real [Fintype V] [DecidableEq V] [Nonempty V]
    {w : Sym2 V → ℝ} (hw : ∀ f ∈ (⊤ : SimpleGraph V).edgeFinset, 0 ≤ w f) :
    ∃ e : Fin (Fintype.card V - 1) ↪ Sym2 V,
      IsSpanningTree (⊤ : SimpleGraph V) (Finset.univ.map e) ∧
      Antitone (fun j ↦ w (e j)) ∧
      (∀ u v : V, s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet →
        ∀ p : (fromEdgeSet ((Finset.univ.map e : Finset (Sym2 V)) : Set (Sym2 V))).Walk u v,
          p.IsPath → ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      ∑ f ∈ (⊤ : SimpleGraph V).edgeFinset, w f ≤
        ∑ j : Fin (Fintype.card V - 1), ((j.val : ℝ) + 1) * w (e j) := by
  obtain ⟨e, hST, hanti, hcyc, hsum⟩ := exists_antitone_spanningTree_top_sum_le hw
  refine ⟨e, hST, hanti, hcyc, hsum.trans_eq ?_⟩
  exact Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end KruskalMajorization

/-! ### Non-vacuity, equality, and strict separation witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- Edge weights `(3, 2, 1)` on `s(0, 1)`, `s(1, 2)`, `s(0, 2)` of `⊤ : SimpleGraph (Fin 3)`. -/
def triangleEdgeWeight (e : Sym2 (Fin 3)) : ℤ :=
  if e = s(0, 1) then 3 else if e = s(1, 2) then 2 else if e = s(0, 2) then 1 else 0

/-- Definitional formula for `SimpleGraph.triangleEdgeWeight`. -/
theorem triangleEdgeWeight_def : triangleEdgeWeight = fun e : Sym2 (Fin 3) ↦
    if e = s(0, 1) then 3 else if e = s(1, 2) then 2 else if e = s(0, 2) then 1 else 0 := rfl

/-- Pointwise evaluation of `SimpleGraph.triangleEdgeWeight`. -/
@[grind =] theorem triangleEdgeWeight_apply (e : Sym2 (Fin 3)) : triangleEdgeWeight e =
    if e = s(0, 1) then 3 else if e = s(1, 2) then 2 else if e = s(0, 2) then 1 else 0 := rfl

/-- The `2`-edge ordered spanning tree sequence `0 ↦ s(0, 1)`, `1 ↦ s(1, 2)` on `Fin 3`. -/
def optTreeEdgeSeqFinThree : Fin 2 ↪ Sym2 (Fin 3) where
  toFun j := if j = 0 then s(0, 1) else s(1, 2)
  inj' j₁ j₂ h := by fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Definitional formula for `SimpleGraph.optTreeEdgeSeqFinThree`. -/
theorem optTreeEdgeSeqFinThree_def (j : Fin 2) :
    optTreeEdgeSeqFinThree j = if j = 0 then s(0, 1) else s(1, 2) := rfl

/-- Evaluation of `optTreeEdgeSeqFinThree` at `0`. -/
@[simp, grind =] theorem optTreeEdgeSeqFinThree_zero :
    optTreeEdgeSeqFinThree 0 = s(0, 1) := rfl

/-- Evaluation of `optTreeEdgeSeqFinThree` at `1`. -/
@[simp, grind =] theorem optTreeEdgeSeqFinThree_one :
    optTreeEdgeSeqFinThree 1 = s(1, 2) := rfl

/-- Mapping `Finset.univ` under `optTreeEdgeSeqFinThree` recovers `optSpanningTreeFinThree`. -/
@[simp] theorem map_optTreeEdgeSeqFinThree_univ :
    Finset.univ.map optTreeEdgeSeqFinThree = optSpanningTreeFinThree := by
  ext e; simp [Fin.exists_fin_two, eq_comm]

/-- **Equality Witness on `Fin 3` ($K_3$)**: constant weight `w = 1` attains exact equality
`3 = 1 * 1 + 2 * 1` in the Kruskal majorization inequality on `⊤ : SimpleGraph (Fin 3)`. -/
theorem kruskal_majorization_eq_const_one_fin_three :
    let w : Sym2 (Fin 3) → ℕ := fun _ ↦ 1
    IsSpanningTree (⊤ : SimpleGraph (Fin 3)) (Finset.univ.map optTreeEdgeSeqFinThree) ∧
      Antitone (fun j : Fin 2 ↦ w (optTreeEdgeSeqFinThree j)) ∧
      (∀ u v : Fin 3, s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet →
        ∀ p : (fromEdgeSet ((Finset.univ.map optTreeEdgeSeqFinThree : Finset _) : Set _)).Walk u v,
          p.IsPath → ∀ f ∈ p.edges, w s(u, v) ≤ w f) ∧
      ∑ f ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, w f = 3 ∧
      ∑ j : Fin 2, (j.val + 1) • w (optTreeEdgeSeqFinThree j) = 3 := by
  refine ⟨by simpa using isSpanningTree_optSpanningTreeFinThree, fun _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ _ _ ↦ le_rfl, by decide, by decide⟩

private lemma cycle_bottleneck_optSpanningTreeFinThree :
    ∀ u v : Fin 3, s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet →
      ∀ p : (fromEdgeSet (optSpanningTreeFinThree : Set (Sym2 (Fin 3)))).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, triangleEdgeWeight s(u, v) ≤ triangleEdgeWeight f := by
  have hT := isSpanningTree_optSpanningTreeFinThree
  refine (hT.forall_sdiff_mem_edges_ge_iff triangleEdgeWeight).mp fun u v huv p _ f hf ↦ ?_
  have hedge := edgeSet_fromEdgeSet_of_subset (isSpanningTree_iff.mp hT).1
  have hf_mem : f ∈ optSpanningTreeFinThree := Finset.mem_coe.mp (hedge ▸ p.edges_subset_edgeSet hf)
  have hf_ge : 2 ≤ triangleEdgeWeight f := by
    rcases mem_optSpanningTreeFinThree_iff.mp hf_mem with rfl | rfl <;> decide
  have huv_le : triangleEdgeWeight s(u, v) ≤ 1 := by
    obtain ⟨h1, h2⟩ := huv; rw [mem_edgeSet, top_adj] at h1
    fin_cases u <;> fin_cases v <;> simp_all [triangleEdgeWeight_apply]
  omega

/-- **Strict Majorization and Optimal Bottleneck Witness on `Fin 3` ($K_3$)**: edge weights
`(3, 2, 1)` give strict Kruskal majorization `6 < 1 * 3 + 2 * 2 = 7` and a `2`-edge spanning tree
of weight `5 > 4` satisfying maximum-weight, cycle bottleneck, and cut bottleneck optimality. -/
theorem exists_max_spanning_tree_strict_majorization_fin_three :
    ∑ f ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, triangleEdgeWeight f = 6 ∧
    ∑ j : Fin 2, (j.val + 1) • triangleEdgeWeight (optTreeEdgeSeqFinThree j) = 7 ∧
    ∑ f ∈ (⊤ : SimpleGraph (Fin 3)).edgeFinset, triangleEdgeWeight f <
      ∑ j : Fin 2, (j.val + 1) • triangleEdgeWeight (optTreeEdgeSeqFinThree j) ∧
    Antitone (fun j : Fin 2 ↦ triangleEdgeWeight (optTreeEdgeSeqFinThree j)) ∧
    ∑ e ∈ suboptSpanningTreeFinThree, triangleEdgeWeight e <
      ∑ e ∈ optSpanningTreeFinThree, triangleEdgeWeight e ∧
    (∀ T' : Finset (Sym2 (Fin 3)), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T' →
      ∑ e ∈ T', triangleEdgeWeight e ≤ ∑ e ∈ optSpanningTreeFinThree, triangleEdgeWeight e) ∧
    (∀ u v : Fin 3, s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet →
      ∀ p : (fromEdgeSet (optSpanningTreeFinThree : Set _)).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, triangleEdgeWeight s(u, v) ≤ triangleEdgeWeight f) ∧
    (∀ x y : Fin 3, s(x, y) ∈ optSpanningTreeFinThree →
      ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
        e.Crosses ((fromEdgeSet (optSpanningTreeFinThree : Set _)).edgeSide x y) →
          triangleEdgeWeight e ≤ triangleEdgeWeight s(x, y)) := by
  have hT := isSpanningTree_optSpanningTreeFinThree
  have hcyc := cycle_bottleneck_optSpanningTreeFinThree
  refine ⟨by decide, by decide, by decide,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [triangleEdgeWeight_apply],
    by decide, (spanning_tree_max_weight_iff_cycle_optimality triangleEdgeWeight hT).mpr hcyc,
    hcyc, (spanning_tree_max_cycle_iff_cut_optimality triangleEdgeWeight hT).mp hcyc⟩

/-- **Negative Bottleneck Witness on `Fin 3` ($K_3$)**: `suboptSpanningTreeFinThree` is a spanning
tree of $K_3$ that fails global maximum-weight optimality, cycle bottleneck optimality, and cut
bottleneck optimality under `triangleEdgeWeight`. -/
theorem exists_spanning_tree_not_bottleneck_optimal_fin_three :
    IsSpanningTree (⊤ : SimpleGraph (Fin 3)) suboptSpanningTreeFinThree ∧
    ¬ (∀ T' : Finset (Sym2 (Fin 3)), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T' →
      ∑ e ∈ T', triangleEdgeWeight e ≤ ∑ e ∈ suboptSpanningTreeFinThree, triangleEdgeWeight e) ∧
    ¬ (∀ u v : Fin 3, s(u, v) ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet →
      ∀ p : (fromEdgeSet (suboptSpanningTreeFinThree : Set _)).Walk u v, p.IsPath →
        ∀ f ∈ p.edges, triangleEdgeWeight s(u, v) ≤ triangleEdgeWeight f) ∧
    ¬ (∀ x y : Fin 3, s(x, y) ∈ suboptSpanningTreeFinThree →
      ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet,
        e.Crosses ((fromEdgeSet (suboptSpanningTreeFinThree : Set _)).edgeSide x y) →
          triangleEdgeWeight e ≤ triangleEdgeWeight s(x, y)) := by
  have hT := isSpanningTree_suboptSpanningTreeFinThree
  have hnot_max : ¬ ∀ T' : Finset (Sym2 (Fin 3)), IsSpanningTree (⊤ : SimpleGraph (Fin 3)) T' →
      ∑ e ∈ T', triangleEdgeWeight e ≤ ∑ e ∈ suboptSpanningTreeFinThree, triangleEdgeWeight e :=
    fun h ↦ absurd (h optSpanningTreeFinThree isSpanningTree_optSpanningTreeFinThree) (by decide)
  exact ⟨hT, hnot_max,
    mt (spanning_tree_max_weight_iff_cycle_optimality triangleEdgeWeight hT).mpr hnot_max,
    mt (spanning_tree_max_weight_iff_cut_optimality triangleEdgeWeight hT).mpr hnot_max⟩

/-- Positive and negative membership witnesses and exact pair counts for `forestComponentPairs` on
`Fin 3`. -/
theorem mem_and_notMem_forestComponentPairs_fin_three :
    s((0 : Fin 3), 1) ∈ forestComponentPairs ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) ∧
    s((0 : Fin 3), 2) ∉ forestComponentPairs ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) ∧
    (forestComponentPairs ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3)))).card = 1 ∧
    (forestComponentPairs optSpanningTreeFinThree).card = 3 := by
  have hdj1 : Disjoint
      (({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) Sym2.diagSet := by
    rw [Finset.coe_singleton, Set.disjoint_singleton_left]; decide
  have hmem : s((0 : Fin 3), 1) ∈
      forestComponentPairs ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) :=
    subset_forestComponentPairs_of_disjoint_diagSet hdj1 (Finset.mem_singleton_self _)
  have hnot : s((0 : Fin 3), 2) ∉
      forestComponentPairs ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) := by
    rw [mem_forestComponentPairs_iff]
    rintro ⟨-, ⟨w⟩⟩
    have hinv : ∀ x y : Fin 3,
        (fromEdgeSet (({s((0 : Fin 3), 1)} : Finset _) : Set _)).Walk x y →
          (x = 2 ↔ y = 2) := fun x y p ↦ by
      induction p with
      | nil => rfl
      | @cons a b c hadj _ ih =>
        rw [← ih]; rw [fromEdgeSet_adj] at hadj
        fin_cases a <;> fin_cases b <;> simp_all
    exact absurd ((hinv 0 2 w).mpr rfl) (by decide)
  have heq1 : forestComponentPairs ({s((0 : Fin 3), 1)} : Finset (Sym2 (Fin 3))) =
      {s((0 : Fin 3), 1)} := by
    have hle := card_forestComponentPairs_le_choose_two hdj1
      ((isSpanningTree_iff.mp isSpanningTree_optSpanningTreeFinThree).2.isAcyclic.anti
        (fromEdgeSet_mono (by simp)))
    exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
      (by simpa using hle)).symm
  have heq3 : forestComponentPairs optSpanningTreeFinThree =
      (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
    forestComponentPairs_eq_edgeFinset_top_of_preconnected
      (isSpanningTree_iff.mp isSpanningTree_optSpanningTreeFinThree).2.connected.preconnected
  exact ⟨hmem, hnot, by rw [heq1]; decide, by rw [heq3]; decide⟩

/-- Strict-inequality witness on `Fin 4`: the `2`-edge matching `{s(0, 1), s(2, 3)}` is loopless
and acyclic, yet `(forestComponentPairs F).card = 2 < 3 = (F.card + 1).choose 2`. -/
theorem strict_card_forestComponentPairs_matching_fin_four :
    let F : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    Disjoint (F : Set (Sym2 (Fin 4))) Sym2.diagSet ∧
      (fromEdgeSet (F : Set (Sym2 (Fin 4)))).IsAcyclic ∧
      (forestComponentPairs F).card = 2 ∧
      (forestComponentPairs F).card < (F.card + 1).choose 2 := by
  intro F
  have hdj : Disjoint (F : Set (Sym2 (Fin 4))) Sym2.diagSet := by
    rw [Set.disjoint_left]; intro e he
    rcases Finset.mem_coe.mp he |> Finset.mem_insert.mp with rfl | he'
    · decide
    · obtain rfl := Finset.mem_singleton.mp he'; decide
  have hinv : ∀ x y : Fin 4, (fromEdgeSet (F : Set (Sym2 (Fin 4)))).Walk x y →
      (x.val < 2 ↔ y.val < 2) := fun x y p ↦ by
    induction p with
    | nil => rfl
    | @cons a b c hadj _ ih =>
      rw [← ih]; rw [fromEdgeSet_adj] at hadj
      fin_cases a <;> fin_cases b <;> simp_all [F]
  have hacyc : (fromEdgeSet (F : Set (Sym2 (Fin 4)))).IsAcyclic := by
    intro v c hc
    have hsub : c.edges.toFinset ⊆ F := fun e he ↦ by
      have hm := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [edgeSet_fromEdgeSet] at hm; exact Finset.mem_coe.mp hm.1
    have hcard_eq : c.edges.toFinset.card = c.edges.length :=
      List.toFinset_card_of_nodup hc.edges_nodup
    have hlen : c.edges.length ≤ F.card := hcard_eq ▸ Finset.card_le_card hsub
    have h3 := hc.three_le_length
    have hFcard : F.card = 2 := by decide
    rw [Walk.length_edges] at hlen; omega
  have heq : forestComponentPairs F = F := by
    refine le_antisymm (fun e he ↦ ?_) (subset_forestComponentPairs_of_disjoint_diagSet hdj)
    induction e using Sym2.inductionOn with | _ u v =>
      obtain ⟨huv, ⟨w⟩⟩ := mem_forestComponentPairs_iff.mp he
      have hlt := hinv u v w
      fin_cases u <;> fin_cases v <;> simp_all [F]
  refine ⟨hdj, hacyc, ?_, ?_⟩ <;> rw [heq] <;> decide

end Witnesses

end SimpleGraph

end
