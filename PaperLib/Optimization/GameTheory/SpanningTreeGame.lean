module

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import PaperLib.Optimization.GameTheory.PermutationallyConvex

import PaperLib.Combinatorics.SimpleGraph.RootedTreePoset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Cost Spanning Tree Games

This module develops minimum cost spanning tree (MCST) cooperative cost games and proves
Granot–Huberman's Theorem 2:

* **MCST cost function**: `SimpleGraph.mcstCost`, spanning-tree attainment
  (`SimpleGraph.exists_isSpanningTree_mcstCost`), singleton/pair/star upper bounds, and
  rooted MCST cost functions `SimpleGraph.rootedMcstCost` and `SimpleGraph.rootedVertexMcstCost`.
* **Granot–Huberman Theorem 2**: cut-optimality exchange along a rooted global minimum spanning
  tree proves `SimpleGraph.rootedVertexMcstCost_isPermutationallyConvexCost` and
  `SimpleGraph.mcstCost_rooted_isPermutationallyConvexCost`, yielding nonemptiness of both the
  MCST cost core and the MCST savings-game core.
* **Concrete witness**: a four-vertex positive-weight MCST game whose cost core is nonempty and
  which is permutationally convex yet not cost-submodular
  (`SimpleGraph.exists_fin4_mcst_permutationallyConvex_not_submodular`).

## Main declarations

* `SimpleGraph.mcstCost`, `SimpleGraph.mcstCost_le_sum_of_isSpanningTree`,
  `SimpleGraph.exists_isSpanningTree_mcstCost`, `SimpleGraph.mcstCost_singleton`,
  `SimpleGraph.mcstCost_pair`, `SimpleGraph.mcstCost_insert_le_add_of_adj`,
  `SimpleGraph.mcstCost_le_sum_star`.
* `SimpleGraph.rootedMcstCost`, `SimpleGraph.rootedVertexMcstCost`,
  `SimpleGraph.rootedVertexMcstCost_eq_mcstCost_of_mem`.
* `SimpleGraph.rootedVertexMcstCost_isPermutationallyConvexCost`,
  `SimpleGraph.mcstCost_rooted_isPermutationallyConvexCost`,
  `SimpleGraph.rootedMcstCost_costCore_nonempty`,
  `SimpleGraph.rootedVertexMcstCost_costCore_nonempty`,
  `SimpleGraph.mcst_savingsGame_core_nonempty`,
  `SimpleGraph.exists_fin4_mcst_permutationallyConvex_not_submodular`.
-/

public section

open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

section MCSTCost

variable {V : Type*}

/-- Minimum spanning tree cost of the induced subgraph `G.induce U` with edge weights
`w : Sym2 V → ℝ`. Defaults to `0` via `sInf ∅` when `G.induce U` has no spanning tree. -/
noncomputable def mcstCost (G : SimpleGraph V) (w : Sym2 V → ℝ) (U : Finset V) : ℝ :=
  sInf {cost : ℝ | ∃ T : Finset (Sym2 ↥(U : Set V)),
    IsSpanningTree (G.induce (U : Set V)) T ∧ cost = ∑ e ∈ T, w (e.map Subtype.val)}

lemma mcstCost_def (G : SimpleGraph V) (w : Sym2 V → ℝ) (U : Finset V) :
    G.mcstCost w U = sInf {cost : ℝ | ∃ T : Finset (Sym2 ↥(U : Set V)),
      IsSpanningTree (G.induce (U : Set V)) T ∧ cost = ∑ e ∈ T, w (e.map Subtype.val)} := by
  rfl

private lemma bddBelow_mcstCost_set (G : SimpleGraph V) (w : Sym2 V → ℝ) (U : Finset V) :
    BddBelow {cost : ℝ | ∃ T : Finset (Sym2 ↥(U : Set V)),
      IsSpanningTree (G.induce (U : Set V)) T ∧ cost = ∑ e ∈ T, w (e.map Subtype.val)} := by
  classical
  let _ : Fintype ↥(U : Set V) := inferInstance
  let S : Finset ℝ := Finset.univ.image fun T : Finset (Sym2 ↥(U : Set V)) ↦
    ∑ e ∈ T, w (e.map Subtype.val)
  refine S.bddBelow.mono ?_
  rintro cost ⟨T, _, rfl⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨T, Finset.mem_univ T, rfl⟩)

/-- The MCST cost of `U` is at most the weight of any spanning tree of `G.induce U`. -/
theorem mcstCost_le_sum_of_isSpanningTree (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {U : Finset V} {T : Finset (Sym2 ↥(U : Set V))}
    (hT : IsSpanningTree (G.induce (U : Set V)) T) :
    G.mcstCost w U ≤ ∑ e ∈ T, w (e.map Subtype.val) := by
  rw [mcstCost_def]
  exact csInf_le (bddBelow_mcstCost_set G w U) ⟨T, hT, rfl⟩

/-- Whenever `G.induce U` is connected, `G.mcstCost w U` is attained by a spanning tree. -/
theorem exists_isSpanningTree_mcstCost (G : SimpleGraph V) (w : Sym2 V → ℝ) {U : Finset V}
    (hconn : (G.induce (U : Set V)).Connected) :
    ∃ T : Finset (Sym2 ↥(U : Set V)),
      IsSpanningTree (G.induce (U : Set V)) T ∧
      ∑ e ∈ T, w (e.map Subtype.val) = G.mcstCost w U := by
  classical
  let H := G.induce (U : Set V)
  let _ : Fintype ↥(U : Set V) := inferInstance
  let _ : Fintype H.edgeSet := inferInstance
  let F : Finset (Finset (Sym2 ↥(U : Set V))) :=
    Finset.univ.filter fun T ↦ IsSpanningTree H (T : Set _)
  have hFne : F.Nonempty := by
    let e0 : Fin H.edgeFinset.card ≃ ↥H.edgeFinset := H.edgeFinset.equivFin.symm
    exact ⟨H.kruskalFinset e0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hconn.isSpanningTree_kruskalFinset e0⟩⟩
  obtain ⟨T₀, hT₀F, hT₀min⟩ := F.exists_min_image (fun T ↦ ∑ e ∈ T, w (e.map Subtype.val)) hFne
  have hT₀ : IsSpanningTree H (T₀ : Set _) := (Finset.mem_filter.mp hT₀F).2
  refine ⟨T₀, hT₀, le_antisymm ?_ (mcstCost_le_sum_of_isSpanningTree G w hT₀)⟩
  rw [mcstCost_def]
  refine le_csInf ⟨∑ e ∈ T₀, w (e.map Subtype.val), T₀, hT₀, rfl⟩ ?_
  rintro cost ⟨T', hT', rfl⟩
  exact hT₀min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)

private lemma isSpanningTree_of_connected_of_card {W : Type*} [Fintype W]
    {H : SimpleGraph W} (T : Finset (Sym2 W)) (hTH : (T : Set (Sym2 W)) ⊆ H.edgeSet)
    (hconn : (fromEdgeSet (T : Set (Sym2 W))).Connected) (hcard : T.card + 1 = Fintype.card W) :
    IsSpanningTree H (T : Set (Sym2 W)) := by
  classical
  let G_T := fromEdgeSet (T : Set (Sym2 W))
  let _ : Fintype G_T.edgeSet := inferInstance
  let e0 : Fin G_T.edgeFinset.card ≃ ↥G_T.edgeFinset := G_T.edgeFinset.equivFin.symm
  have hB : IsSpanningTree G_T (G_T.kruskalFinset e0 : Set (Sym2 W)) :=
    hconn.isSpanningTree_kruskalFinset e0
  have hBsub : G_T.kruskalFinset e0 ⊆ T := by
    intro e he
    have heG : e ∈ G_T.edgeSet := hB.1 he
    have hdj : Disjoint (T : Set (Sym2 W)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun _ hx ↦ H.not_isDiag_of_mem_edgeSet (hTH hx)
    have hedge : G_T.edgeSet = (T : Set (Sym2 W)) := by
      rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj]
    rw [hedge] at heG
    exact Finset.mem_coe.mp heG
  have hBcard : (G_T.kruskalFinset e0).card = T.card := by
    have h1 := hB.card_add_one
    omega
  have hBeq : G_T.kruskalFinset e0 = T := Finset.eq_of_subset_of_card_le hBsub hBcard.ge
  refine ⟨hTH, ?_⟩
  rw [← hBeq]
  exact hB.2

private lemma connected_induce_singleton (G : SimpleGraph V) (r : V) :
    (G.induce ({r} : Finset V) : SimpleGraph ↥(({r} : Finset V) : Set V)).Connected :=
  { preconnected := fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ by
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hu hv
      subst hu hv
      exact Reachable.refl _
    nonempty := ⟨⟨r, by simp⟩⟩ }

/-- The MCST cost of any singleton vertex set `{r}` is `0`. -/
theorem mcstCost_singleton (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) :
    G.mcstCost w {r} = 0 := by
  classical
  have hconn := connected_induce_singleton G r
  obtain ⟨T, hT, hsum⟩ := exists_isSpanningTree_mcstCost G w hconn
  have hcard1 : Fintype.card ↥(({r} : Finset V) : Set V) = 1 := by simp
  have hTcard : T.card + 1 = 1 := by
    simpa [hcard1] using hT.card_add_one
  have hTempty : T = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [← hsum, hTempty, Finset.sum_empty]

/-- The MCST cost of an adjacent vertex pair `{u, v}` equals `w s(u, v)`. -/
theorem mcstCost_pair [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {u v : V}
    (huv : G.Adj u v) : G.mcstCost w {u, v} = w s(u, v) := by
  classical
  let U : Finset V := {u, v}
  let H := G.induce (U : Set V)
  let u' : ↥(U : Set V) := ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_self u {v})⟩
  let v' : ↥(U : Set V) :=
    ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))⟩
  have hadj' : H.Adj u' v' := huv
  have hconn : H.Connected :=
    { preconnected := fun a b ↦ by
        have ha : a = u' ∨ a = v' := by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp a.2) with h | h
          · left; exact Subtype.ext h
          · right; exact Subtype.ext (Finset.mem_singleton.mp h)
        have hb : b = u' ∨ b = v' := by
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp b.2) with h | h
          · left; exact Subtype.ext h
          · right; exact Subtype.ext (Finset.mem_singleton.mp h)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact Reachable.refl _
        · exact hadj'.reachable
        · exact hadj'.symm.reachable
        · exact Reachable.refl _
      nonempty := ⟨u'⟩ }
  obtain ⟨T, hT, hsum⟩ := exists_isSpanningTree_mcstCost G w hconn
  have hUcard : Fintype.card ↥(U : Set V) = 2 := by
    simpa [Fintype.card_coe, U] using Finset.card_pair huv.ne
  have hTcard : T.card = 1 := by
    have h := hT.card_add_one
    omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hTcard
  have heH : e ∈ H.edgeSet := hT.1 (Finset.mem_singleton_self e)
  have he_eq : e = s(u', v') := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := heH
      have ha : a = u' ∨ a = v' := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp a.2) with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext (Finset.mem_singleton.mp h)
      have hb : b = u' ∨ b = v' := by
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp b.2) with h | h
        · left; exact Subtype.ext h
        · right; exact Subtype.ext (Finset.mem_singleton.mp h)
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab.ne
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hab.ne
  rw [← hsum, he_eq, Finset.sum_singleton, Sym2.map_mk]

/-- Adjoining a vertex `b ∉ U` adjacent to `r ∈ U` increases the MCST cost by at most
`w s(r, b)`. -/
theorem mcstCost_insert_le_add_of_adj [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {U : Finset V} {r b : V} (hrU : r ∈ U) (hbU : b ∉ U) (hrb : G.Adj r b)
    (hUconn : (G.induce (U : Set V)).Connected) :
    G.mcstCost w (insert b U) ≤ G.mcstCost w U + w s(r, b) := by
  classical
  obtain ⟨T_U, hT_U, hsum_U⟩ := exists_isSpanningTree_mcstCost G w hUconn
  let ι : ↥(U : Set V) ↪ ↥((insert b U : Finset V) : Set V) :=
    ⟨Set.inclusion (Finset.coe_subset.mpr (Finset.subset_insert b U)),
      Set.inclusion_injective _⟩
  let e_map : Sym2 ↥(U : Set V) ↪ Sym2 ↥((insert b U : Finset V) : Set V) :=
    ⟨Sym2.map ι, Sym2.map.injective ι.injective⟩
  let r' : ↥((insert b U : Finset V) : Set V) :=
    ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hrU)⟩
  let b' : ↥((insert b U : Finset V) : Set V) :=
    ⟨b, Finset.mem_coe.mpr (Finset.mem_insert_self b U)⟩
  let T' : Finset (Sym2 ↥((insert b U : Finset V) : Set V)) :=
    insert s(r', b') (T_U.map e_map)
  have hnot : s(r', b') ∉ T_U.map e_map := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨e, _, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hsym : s(ι x, ι y) = s(r', b') := by
        simpa [e_map, Sym2.map_mk] using he
      rcases Sym2.eq_iff.mp hsym with ⟨_, hy⟩ | ⟨hx, _⟩
      · have hy' : y.1 = b := congrArg Subtype.val hy
        exact hbU (hy' ▸ Finset.mem_coe.mp y.2)
      · have hx' : x.1 = b := congrArg Subtype.val hx
        exact hbU (hx' ▸ Finset.mem_coe.mp x.2)
  have hTH : (T' : Set _) ⊆ (G.induce ((insert b U : Finset V) : Set V)).edgeSet := by
    intro e he
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | hmem
    · exact hrb
    · rcases Finset.mem_map.mp hmem with ⟨e0, he0, rfl⟩
      induction e0 using Sym2.ind with
      | _ x y =>
        simpa [e_map, Sym2.map_mk, ι] using hT_U.1 (Finset.mem_coe.mpr he0)
  have hTconn :
      (fromEdgeSet (T' : Set (Sym2 ↥((insert b U : Finset V) : Set V)))).Connected := by
    have hreach_r : ∀ v : ↥((insert b U : Finset V) : Set V),
        (fromEdgeSet (T' : Set (Sym2 ↥((insert b U : Finset V) : Set V)))).Reachable r' v := by
      intro ⟨v, hv⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hv) with rfl | hvU
      · exact Adj.reachable (by
          rw [fromEdgeSet_adj]
          exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
            fun h ↦ hrb.ne (congrArg Subtype.val h)⟩)
      · let r0 : ↥(U : Set V) := ⟨r, Finset.mem_coe.mpr hrU⟩
        let v0 : ↥(U : Set V) := ⟨v, Finset.mem_coe.mpr hvU⟩
        obtain ⟨wk⟩ := hT_U.2.connected r0 v0
        have hw : (fromEdgeSet (T_U : Set _)).Walk r0 v0 →
            (fromEdgeSet (T' : Set _)).Walk r' ⟨v, hv⟩ := fun p ↦
          Walk.map ⟨ι, fun {x y} hxy ↦ by
            rw [fromEdgeSet_adj] at hxy ⊢
            refine ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_map.mpr ⟨s(x, y), hxy.1, by simp [e_map, Sym2.map_mk]⟩)),
              fun h ↦ hxy.2 (ι.injective h)⟩⟩ p
        exact ⟨hw wk⟩
    exact { preconnected := fun u v ↦ (hreach_r u).symm.trans (hreach_r v), nonempty := ⟨r'⟩ }
  have hTcard : T'.card + 1 = Fintype.card ↥((insert b U : Finset V) : Set V) := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_map]
    have h1 := hT_U.card_add_one
    have h2 : Fintype.card ↥((insert b U : Finset V) : Set V) = Fintype.card ↥(U : Set V) + 1 := by
      have ha : Fintype.card ↥((insert b U : Finset V) : Set V) = (insert b U).card := by simp
      have hb : Fintype.card ↥(U : Set V) = U.card := by simp
      rw [ha, hb, Finset.card_insert_of_notMem hbU]
    omega
  have hT' : IsSpanningTree (G.induce ((insert b U : Finset V) : Set V)) (T' : Set _) :=
    isSpanningTree_of_connected_of_card T' hTH hTconn hTcard
  refine (mcstCost_le_sum_of_isSpanningTree G w hT').trans_eq ?_
  rw [Finset.sum_insert hnot, Finset.sum_map, Sym2.map_mk]
  have hsub : ∀ e ∈ T_U, w ((e_map e).map Subtype.val) = w (e.map Subtype.val) := by
    intro e _
    induction e using Sym2.ind with
    | _ x y => simp [e_map, Sym2.map_mk, ι]
  rw [Finset.sum_congr rfl hsub, hsum_U, add_comm]

/-- Star upper bound: if `r ∉ B` is adjacent to every vertex of `B`, then the MCST cost of
`insert r B` is at most `∑ b ∈ B, w s(r, b)`. -/
theorem mcstCost_le_sum_star [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V)
    (B : Finset V) (hrB : r ∉ B) (hadj : ∀ b ∈ B, G.Adj r b) :
    G.mcstCost w (insert r B) ≤ ∑ b ∈ B, w s(r, b) := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simpa using (mcstCost_singleton G w r).le
  | @insert b B' hbB' ih =>
    have hrB' : r ∉ B' := fun h ↦ hrB (Finset.mem_insert_of_mem h)
    have hrb : G.Adj r b := hadj b (Finset.mem_insert_self b B')
    have hadj' : ∀ x ∈ B', G.Adj r x := fun x hx ↦ hadj x (Finset.mem_insert_of_mem hx)
    have hconn' : (G.induce ((insert r B' : Finset V) : Set V)).Connected := by
      have hreach_r : ∀ x (hx : x ∈ ((insert r B' : Finset V) : Set V)),
          (G.induce ((insert r B' : Finset V) : Set V)).Reachable
            ⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self r B')⟩ ⟨x, hx⟩ := by
        intro x hx
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxB'
        · exact Reachable.refl _
        · exact Adj.reachable (hadj' x hxB')
      exact
        { preconnected := fun u v ↦ (hreach_r u.1 u.2).symm.trans (hreach_r v.1 v.2)
          nonempty := ⟨⟨r, Finset.mem_coe.mpr (Finset.mem_insert_self r B')⟩⟩ }
    have hb_not : b ∉ insert r B' := by
      intro h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact hrb.ne rfl
      · exact hbB' h'
    have hstep := mcstCost_insert_le_add_of_adj G w (Finset.mem_insert_self r B') hb_not hrb hconn'
    rw [Finset.insert_comm] at hstep
    rw [Finset.sum_insert hbB']
    linarith [ih hrB' hadj']

/-- Rooted MCST cost game on the consumer type `{v : V // v ≠ r}`, associating to each consumer
coalition `U` the minimum spanning tree cost of `G.induce ({r} ∪ U)`. -/
noncomputable def rootedMcstCost [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V)
    (U : Finset {v : V // v ≠ r}) : ℝ :=
  G.mcstCost w (insert r (U.map (Function.Embedding.subtype _)))

lemma rootedMcstCost_def [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V)
    (U : Finset {v : V // v ≠ r}) :
    G.rootedMcstCost w r U = G.mcstCost w (insert r (U.map (Function.Embedding.subtype _))) := by
  rfl

@[simp]
lemma rootedMcstCost_empty [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) :
    G.rootedMcstCost w r ∅ = 0 := by
  rw [rootedMcstCost_def, Finset.map_empty]
  convert G.mcstCost_singleton w r
  simp

@[simp]
lemma rootedMcstCost_singleton [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) {r : V}
    (b : {v : V // v ≠ r}) (hrb : G.Adj r b.1) :
    G.rootedMcstCost w r {b} = w s(r, b.1) := by
  rw [rootedMcstCost_def, Finset.map_singleton, Function.Embedding.coe_subtype]
  exact G.mcstCost_pair w hrb

/-- Rooted MCST cost function over the full vertex set `V` (including `r` as a zero-cost dummy
vertex), sending `U : Finset V` to `G.mcstCost w (insert r U)`. -/
noncomputable def rootedVertexMcstCost [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (r : V) (U : Finset V) : ℝ :=
  G.mcstCost w (insert r U)

lemma rootedVertexMcstCost_def [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V)
    (U : Finset V) : G.rootedVertexMcstCost w r U = G.mcstCost w (insert r U) := by
  rfl

@[simp]
lemma rootedVertexMcstCost_empty [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) :
    G.rootedVertexMcstCost w r ∅ = 0 := by
  rw [rootedVertexMcstCost_def]
  convert G.mcstCost_singleton w r
  simp

@[simp]
lemma rootedVertexMcstCost_singleton_root [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (r : V) : G.rootedVertexMcstCost w r {r} = 0 := by
  rw [rootedVertexMcstCost_def, Finset.insert_eq_of_mem (Finset.mem_singleton_self r)]
  exact G.mcstCost_singleton w r

/-- When `r ∈ U`, `rootedVertexMcstCost` coincides with `mcstCost`. -/
lemma rootedVertexMcstCost_eq_mcstCost_of_mem [DecidableEq V] (G : SimpleGraph V)
    (w : Sym2 V → ℝ) {r : V} {U : Finset V} (hrU : r ∈ U) :
    G.rootedVertexMcstCost w r U = G.mcstCost w U := by
  rw [rootedVertexMcstCost_def, Finset.insert_eq_of_mem hrU]

section GranotHubermanTheorem2

private lemma exists_global_mst [Finite V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    (hG : G.Connected) :
    ∃ T₀ : Finset (Sym2 V), IsSpanningTree G (T₀ : Set (Sym2 V)) ∧
      ∀ T' : Finset (Sym2 V), IsSpanningTree G (T' : Set (Sym2 V)) →
        ∑ e ∈ T₀, w e ≤ ∑ e ∈ T', w e := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := inferInstance
  let F : Finset (Finset (Sym2 V)) := Finset.univ.filter fun T ↦ IsSpanningTree G (T : Set _)
  have hFne : F.Nonempty := by
    let e0 : Fin G.edgeFinset.card ≃ ↥G.edgeFinset := G.edgeFinset.equivFin.symm
    exact ⟨G.kruskalFinset e0, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hG.isSpanningTree_kruskalFinset e0⟩⟩
  obtain ⟨T₀, hT₀F, hT₀min⟩ := F.exists_min_image (fun T ↦ ∑ e ∈ T, w e) hFne
  exact ⟨T₀, (Finset.mem_filter.mp hT₀F).2, fun T' hT' ↦
    hT₀min T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)⟩

private lemma isSpanningTree_induce_equiv {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {U : Finset V} {T_sub : Finset (Sym2 ↥(U : Set V))}
    (hT : IsSpanningTree (G.induce (U : Set V)) (T_sub : Set _)) :
    let T_V : Finset (Sym2 V) :=
      T_sub.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    (T_V : Set (Sym2 V)) ⊆ G.edgeSet ∧ T_V.card = T_sub.card ∧
      ∑ e ∈ T_V, w e = ∑ e ∈ T_sub, w (e.map Subtype.val) := by
  classical
  let emb : Sym2 ↥(U : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  refine ⟨?_, Finset.card_map _, ?_⟩
  · intro e he
    rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨e0, he0, rfl⟩
    induction e0 using Sym2.ind with
    | _ x y => exact hT.1 (Finset.mem_coe.mpr he0)
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => rfl

private lemma subtree_connected_of_parent_closed
    {T₀ : Finset (Sym2 V)} (hH : (fromEdgeSet (T₀ : Set (Sym2 V))).IsTree)
    {r : V} {U : Finset V} (hrU : r ∈ U)
    (hclosed : ∀ v ∈ U, v ≠ r → hH.treeParent r v ∈ U)
    {E_U : Finset (Sym2 ↥(U : Set V))}
    (hE_U : ∀ v (hv : v ∈ U) (hvr : v ≠ r),
      s(⟨hH.treeParent r v, Finset.mem_coe.mpr (hclosed v hv hvr)⟩,
        ⟨v, Finset.mem_coe.mpr hv⟩) ∈ E_U) :
    (fromEdgeSet (E_U : Set (Sym2 ↥(U : Set V)))).Connected := by
  have hreach_r : ∀ n : ℕ, ∀ v : V, (fromEdgeSet (T₀ : Set (Sym2 V))).dist r v ≤ n →
      ∀ (hv : v ∈ U), (fromEdgeSet (E_U : Set (Sym2 ↥(U : Set V)))).Reachable
        ⟨r, Finset.mem_coe.mpr hrU⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := by
    intro n
    induction n with
    | zero =>
      intro v hvdist hv
      have hvr : v = r := (hH.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hvdist)).symm
      subst hvr
      exact Reachable.refl _
    | succ n ih =>
      intro v hvdist hv
      by_cases hvr : v = r
      · subst hvr
        exact Reachable.refl _
      · have hlen := hH.vertexLength_treeParent_add_one hvr
        rw [vertexLength_def, vertexLength_def] at hlen
        have hp_dist : (fromEdgeSet (T₀ : Set (Sym2 V))).dist r (hH.treeParent r v) ≤ n := by
          omega
        have hp_mem : hH.treeParent r v ∈ U := hclosed v hv hvr
        have hreach_p := ih (hH.treeParent r v) hp_dist hp_mem
        have hadj : (fromEdgeSet (E_U : Set (Sym2 ↥(U : Set V)))).Adj
            ⟨hH.treeParent r v, Finset.mem_coe.mpr hp_mem⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := by
          rw [fromEdgeSet_adj]
          refine ⟨Finset.mem_coe.mpr (hE_U v hv hvr), fun h ↦ ?_⟩
          exact (hH.isChild_treeParent hvr).ne (congrArg Subtype.val h)
        exact hreach_p.trans hadj.reachable
  exact
    { preconnected := fun u v ↦
        (hreach_r _ u.1 le_rfl (Finset.mem_coe.mp u.2)).symm.trans
          (hreach_r _ v.1 le_rfl (Finset.mem_coe.mp v.2))
      nonempty := ⟨⟨r, Finset.mem_coe.mpr hrU⟩⟩ }

private lemma linearExtension_root_eq_zero [Fintype V] {G : SimpleGraph V} {r : V}
    {T₀ : Finset (Sym2 V)} (hT₀ : IsSpanningTree G (T₀ : Set (Sym2 V)))
    (τ : V ≃ Fin (Fintype.card V))
    (hτ : ∀ x y : V, hT₀.2.IsAncestor r x y → τ x ≤ τ y) :
    (τ r : ℕ) = 0 := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hanc : hT₀.2.IsAncestor r r (τ.symm ⟨0, hpos⟩) := hT₀.2.isAncestor_root r _
  simpa [Fin.le_def] using hτ r (τ.symm ⟨0, hpos⟩) hanc

private lemma prefixCoalition_ancestor_closed [Fintype V] {G : SimpleGraph V} {r : V}
    {T₀ : Finset (Sym2 V)} (hT₀ : IsSpanningTree G (T₀ : Set (Sym2 V)))
    (τ : V ≃ Fin (Fintype.card V))
    (hτ : ∀ x y : V, hT₀.2.IsAncestor r x y → τ x ≤ τ y)
    {m : ℕ} ⦃x y : V⦄ (hyP : y ∈ GameTheory.prefixCoalition τ m)
    (hxy : hT₀.2.IsAncestor r x y) : x ∈ GameTheory.prefixCoalition τ m := by
  rw [GameTheory.mem_prefixCoalition_iff] at hyP ⊢
  exact lt_of_le_of_lt (hτ x y hxy) hyP

private lemma tree_edgeFinset_eq {G : SimpleGraph V} {T₀ : Finset (Sym2 V)}
    [Fintype (fromEdgeSet (T₀ : Set (Sym2 V))).edgeSet]
    (hT₀ : IsSpanningTree G (T₀ : Set (Sym2 V))) :
    (fromEdgeSet (T₀ : Set (Sym2 V))).edgeFinset = T₀ := by
  have hdj : Disjoint (T₀ : Set (Sym2 V)) Sym2.diagSet :=
    Set.disjoint_left.mpr fun _ hx ↦ G.not_isDiag_of_mem_edgeSet (hT₀.1 hx)
  have hedge : (fromEdgeSet (T₀ : Set (Sym2 V))).edgeSet = (T₀ : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, sdiff_eq_left.mpr hdj]
  ext e
  simp only [mem_edgeFinset]
  change e ∈ (fromEdgeSet (T₀ : Set (Sym2 V))).edgeSet ↔ e ∈ (T₀ : Set (Sym2 V))
  rw [hedge]

private lemma prefix_tree_edges_card [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V}
    {T₀ : Finset (Sym2 V)} (hT₀ : IsSpanningTree G (T₀ : Set (Sym2 V)))
    (τ : V ≃ Fin (Fintype.card V))
    (hτ : ∀ x y : V, hT₀.2.IsAncestor r x y → τ x ≤ τ y)
    {m : ℕ} (hm1 : 1 ≤ m) :
    (T₀.filter fun e ↦ ∀ v ∈ e, v ∈ GameTheory.prefixCoalition τ m).card + 1 =
      (GameTheory.prefixCoalition τ m).card := by
  classical
  let H := fromEdgeSet (T₀ : Set (Sym2 V))
  have hH : H.IsTree := hT₀.2
  have hτr : (τ r : ℕ) = 0 := linearExtension_root_eq_zero hT₀ τ hτ
  let P := GameTheory.prefixCoalition τ m
  let E_P := T₀.filter fun e ↦ ∀ v ∈ e, v ∈ P
  have hrP : r ∈ P := by
    rw [GameTheory.mem_prefixCoalition_iff, hτr]
    exact hm1
  let _ : Fintype H.edgeSet := inferInstance
  have hedgeFinH : H.edgeFinset = T₀ := tree_edgeFinset_eq hT₀
  have hbij : E_P.card = (P.erase r).card := by
    refine Finset.card_bij (fun e he ↦ ((hH.treeParentEdgeEquiv r).symm
        ⟨e, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he).1⟩).1) ?_ ?_ ?_
    · intro e he
      set w0 := (hH.treeParentEdgeEquiv r).symm
        ⟨e, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he).1⟩
      have hw_eq : e = s(hH.treeParent r w0.1, w0.1) := by
        have h := congrArg Subtype.val ((hH.treeParentEdgeEquiv r).apply_symm_apply
          ⟨e, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he).1⟩)
        rw [IsTree.treeParentEdgeEquiv_apply_coe] at h
        exact h.symm
      have hwP : w0.1 ∈ P := (Finset.mem_filter.mp he).2 w0.1 (hw_eq ▸ Sym2.mem_mk_right _ _)
      exact Finset.mem_erase.mpr ⟨w0.2, hwP⟩
    · intro e₁ he₁ e₂ he₂ hval
      set w₁ := (hH.treeParentEdgeEquiv r).symm
        ⟨e₁, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he₁).1⟩
      set w₂ := (hH.treeParentEdgeEquiv r).symm
        ⟨e₂, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he₂).1⟩
      have h1 : (hH.treeParentEdgeEquiv r w₁ : H.edgeFinset) =
          ⟨e₁, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he₁).1⟩ :=
        (hH.treeParentEdgeEquiv r).apply_symm_apply _
      have h2 : (hH.treeParentEdgeEquiv r w₂ : H.edgeFinset) =
          ⟨e₂, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he₂).1⟩ :=
        (hH.treeParentEdgeEquiv r).apply_symm_apply _
      rw [Subtype.ext hval] at h1
      exact congrArg Subtype.val (h1.symm.trans h2)
    · intro v hv
      rcases Finset.mem_erase.mp hv with ⟨hvr, hvP⟩
      let e : Sym2 V := ((hH.treeParentEdgeEquiv r ⟨v, hvr⟩ : H.edgeFinset) : Sym2 V)
      have he_mem : e ∈ E_P := by
        refine Finset.mem_filter.mpr ⟨?_, fun u hu ↦ ?_⟩
        · rw [← hedgeFinH, mem_edgeFinset]
          exact hH.adj_treeParent hvr
        · change u ∈ ((hH.treeParentEdgeEquiv r ⟨v, hvr⟩ : H.edgeFinset) : Sym2 V) at hu
          rw [IsTree.treeParentEdgeEquiv_apply_coe] at hu
          rcases Sym2.mem_iff.mp hu with rfl | rfl
          · exact prefixCoalition_ancestor_closed hT₀ τ hτ hvP (hH.treeParent_isAncestor hvr)
          · exact hvP
      refine ⟨e, he_mem, ?_⟩
      have hinv : (hH.treeParentEdgeEquiv r).symm
          ⟨e, by rw [hedgeFinH]; exact (Finset.mem_filter.mp he_mem).1⟩ = ⟨v, hvr⟩ := by
        convert (hH.treeParentEdgeEquiv r).symm_apply_apply ⟨v, hvr⟩
      exact congrArg Subtype.val hinv
  rw [hbij, Finset.card_erase_of_mem hrP]
  have hpos : 0 < P.card := Finset.card_pos.mpr ⟨r, hrP⟩
  change P.card - 1 + 1 = P.card
  omega

private lemma prefix_mst_optimality [Fintype V] [DecidableEq V] (G : SimpleGraph V) (w : Sym2 V → ℝ)
    {r : V} {T₀ : Finset (Sym2 V)} (hT₀ : IsSpanningTree G (T₀ : Set (Sym2 V)))
    (hT₀min : ∀ T' : Finset (Sym2 V), IsSpanningTree G (T' : Set (Sym2 V)) →
      ∑ e ∈ T₀, w e ≤ ∑ e ∈ T', w e)
    (τ : V ≃ Fin (Fintype.card V))
    (hτ : ∀ x y : V, hT₀.2.IsAncestor r x y → τ x ≤ τ y)
    {m : ℕ} (hm1 : 1 ≤ m) :
    let P := GameTheory.prefixCoalition τ m
    let E_P := T₀.filter fun e ↦ ∀ v ∈ e, v ∈ P
    G.mcstCost w P = ∑ e ∈ E_P, w e := by
  classical
  let H := fromEdgeSet (T₀ : Set (Sym2 V))
  have hH : H.IsTree := hT₀.2
  have hτr : (τ r : ℕ) = 0 := linearExtension_root_eq_zero hT₀ τ hτ
  let P := GameTheory.prefixCoalition τ m
  have hrP : r ∈ P := by
    rw [GameTheory.mem_prefixCoalition_iff, hτr]
    exact hm1
  let E_P : Finset (Sym2 V) := T₀.filter fun e ↦ ∀ v ∈ e, v ∈ P
  let _ : Fintype H.edgeSet := inferInstance
  have hedgeFinH : H.edgeFinset = T₀ := tree_edgeFinset_eq hT₀
  have hE_P_card : E_P.card + 1 = P.card := prefix_tree_edges_card hT₀ τ hτ hm1
  let embV : Sym2 ↥(P : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let E_P_sub : Finset (Sym2 ↥(P : Set V)) := Finset.univ.filter fun e ↦ embV e ∈ E_P
  have hE_P_sub_map : E_P_sub.map embV = E_P := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, E_P_sub]
    constructor
    · rintro ⟨e0, he0, rfl⟩
      exact he0
    · intro he
      have hall : ∀ v ∈ e, v ∈ (P : Set V) := fun v hv ↦
        Finset.mem_coe.mpr ((Finset.mem_filter.mp he).2 v hv)
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, hall u (Sym2.mem_mk_left _ _)⟩,
          ⟨v, hall v (Sym2.mem_mk_right _ _)⟩), ?_, ?_⟩
        · simpa [embV, Sym2.map_mk] using he
        · simp [embV, Sym2.map_mk]
  have hE_P_sub_H : (E_P_sub : Set _) ⊆ (G.induce (P : Set V)).edgeSet := by
    intro e he
    have he_map : embV e ∈ E_P := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have he_T₀ : embV e ∈ T₀ := (Finset.mem_filter.mp he_map).1
    induction e using Sym2.ind with
    | _ u v =>
      simpa [embV, Sym2.map_mk] using hT₀.1 (Finset.mem_coe.mpr he_T₀)
  have hE_P_sub_conn : (fromEdgeSet (E_P_sub : Set (Sym2 ↥(P : Set V)))).Connected := by
    refine subtree_connected_of_parent_closed hH hrP
      (fun v hv hvr ↦ prefixCoalition_ancestor_closed hT₀ τ hτ hv (hH.treeParent_isAncestor hvr))
      fun v hv hvr ↦ ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨?_, fun u hu ↦ ?_⟩⟩
    · simp only [embV, Function.Embedding.coeFn_mk, Sym2.map_mk]
      have hmemH : s(hH.treeParent r v, v) ∈ H.edgeFinset :=
        mem_edgeFinset.mpr (hH.adj_treeParent hvr)
      rwa [hedgeFinH] at hmemH
    · simp only [embV, Function.Embedding.coeFn_mk, Sym2.map_mk] at hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact prefixCoalition_ancestor_closed hT₀ τ hτ hv (hH.treeParent_isAncestor hvr)
      · exact hv
  have hE_P_sub_card : E_P_sub.card + 1 = Fintype.card ↥(P : Set V) := by
    have hcm := Finset.card_map embV (s := E_P_sub)
    rw [hE_P_sub_map] at hcm
    have hP_card : Fintype.card ↥(P : Set V) = P.card := by simp
    rw [← hcm, hP_card]
    exact hE_P_card
  have hE_P_tree : IsSpanningTree (G.induce (P : Set V)) (E_P_sub : Set _) :=
    isSpanningTree_of_connected_of_card E_P_sub hE_P_sub_H hE_P_sub_conn hE_P_sub_card
  have hle : G.mcstCost w P ≤ ∑ e ∈ E_P, w e := by
    refine (mcstCost_le_sum_of_isSpanningTree G w hE_P_tree).trans_eq ?_
    rw [← hE_P_sub_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ x y => simp [embV, Sym2.map_mk]
  have hge : ∑ e ∈ E_P, w e ≤ G.mcstCost w P := by
    have hPconn : (G.induce (P : Set V)).Connected := hE_P_tree.connected_graph
    obtain ⟨T', hT', hsum'⟩ := exists_isSpanningTree_mcstCost G w hPconn
    rw [← hsum']
    obtain ⟨hT'G, hT'card, hT'sum⟩ := isSpanningTree_induce_equiv w hT'
    let T'_V : Finset (Sym2 V) :=
      T'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
    let T_rest : Finset (Sym2 V) := T₀ \ E_P
    let T'' : Finset (Sym2 V) := T'_V ∪ T_rest
    have hdisj : Disjoint T'_V T_rest := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_map.mp he1 with ⟨e0, _, rfl⟩
      have hall : ∀ v ∈ e0.map Subtype.val, v ∈ P := by
        induction e0 using Sym2.ind with
        | _ x y =>
          intro v hv
          rw [Sym2.map_mk] at hv
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact Finset.mem_coe.mp x.2
          · exact Finset.mem_coe.mp y.2
      have heT₀ : e0.map Subtype.val ∈ T₀ := (Finset.mem_sdiff.mp he2).1
      have heNotEP : e0.map Subtype.val ∉ E_P := (Finset.mem_sdiff.mp he2).2
      exact heNotEP (Finset.mem_filter.mpr ⟨heT₀, hall⟩)
    have hT''G : (T'' : Set (Sym2 V)) ⊆ G.edgeSet := by
      intro e he
      rcases Finset.mem_union.mp (Finset.mem_coe.mp he) with he1 | he2
      · exact hT'G (Finset.mem_coe.mpr he1)
      · exact hT₀.1 (Finset.mem_coe.mpr (Finset.mem_sdiff.mp he2).1)
    have hT''card : T''.card + 1 = Fintype.card V := by
      rw [Finset.card_union_of_disjoint hdisj, hT'card]
      have hP_card : Fintype.card ↥(P : Set V) = P.card := by simp
      have h1 : T'.card + 1 = P.card := by
        have := hT'.card_add_one
        omega
      have h2 : E_P ⊆ T₀ := Finset.filter_subset _ T₀
      have h3 : T_rest.card = T₀.card - E_P.card := Finset.card_sdiff_of_subset h2
      have hle : E_P.card ≤ T₀.card := Finset.card_le_card h2
      have hcEP : E_P.card + 1 = P.card := hE_P_card
      have h4 : T₀.card + 1 = Fintype.card V := by
        rw [← hedgeFinH]
        exact hH.card_edgeFinset_add_one r
      omega
    have hT''conn : (fromEdgeSet (T'' : Set (Sym2 V))).Connected := by
      have hreach_r : ∀ n : ℕ, ∀ v : V, (fromEdgeSet (T₀ : Set (Sym2 V))).dist r v ≤ n →
          (fromEdgeSet (T'' : Set (Sym2 V))).Reachable r v := by
        intro n
        induction n with
        | zero =>
          intro v hvdist
          have hvr : v = r :=
            (hH.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hvdist)).symm
          subst hvr
          exact Reachable.refl _
        | succ n ih =>
          intro v hvdist
          by_cases hvP : v ∈ P
          · obtain ⟨wk⟩ := hT'.2.connected
              ⟨r, Finset.mem_coe.mpr hrP⟩ ⟨v, Finset.mem_coe.mpr hvP⟩
            have hw : (fromEdgeSet (T' : Set (Sym2 ↥(P : Set V)))).Walk
                ⟨r, Finset.mem_coe.mpr hrP⟩ ⟨v, Finset.mem_coe.mpr hvP⟩ →
                (fromEdgeSet (T'' : Set (Sym2 V))).Walk r v :=
              Walk.map ⟨Subtype.val, fun {x y} hxy ↦ by
                rw [fromEdgeSet_adj] at hxy ⊢
                refine ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr
                  ⟨s(x, y), hxy.1, by simp [Sym2.map_mk]⟩)),
                  fun h ↦ hxy.2 (Subtype.val_injective h)⟩⟩
            exact ⟨hw wk⟩
          · have hvr : v ≠ r := fun h ↦ hvP (h ▸ hrP)
            have hlen := hH.vertexLength_treeParent_add_one hvr
            rw [vertexLength_def, vertexLength_def] at hlen
            dsimp only [H] at hlen
            have hp_reach := ih (hH.treeParent r v) (by omega)
            have hedge_rest : s(hH.treeParent r v, v) ∈ T_rest := by
              refine Finset.mem_sdiff.mpr ⟨?_, fun hmem ↦ hvP ((Finset.mem_filter.mp hmem).2 v
                (Sym2.mem_mk_right _ _))⟩
              rw [← hedgeFinH, mem_edgeFinset]
              exact hH.adj_treeParent hvr
            have hadj : (fromEdgeSet (T'' : Set (Sym2 V))).Adj (hH.treeParent r v) v := by
              rw [fromEdgeSet_adj]
              exact ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ hedge_rest),
                (hH.isChild_treeParent hvr).ne⟩
            exact hp_reach.trans hadj.reachable
      exact
        { preconnected := fun u v ↦ (hreach_r _ u le_rfl).symm.trans (hreach_r _ v le_rfl)
          nonempty := ⟨r⟩ }
    have hT'' : IsSpanningTree G (T'' : Set (Sym2 V)) :=
      isSpanningTree_of_connected_of_card T'' hT''G hT''conn hT''card
    have hmin := hT₀min T'' hT''
    have hT₀_split : ∑ e ∈ T₀, w e = ∑ e ∈ E_P, w e + ∑ e ∈ T_rest, w e := by
      have hu : E_P ∪ T_rest = T₀ := Finset.union_sdiff_of_subset (Finset.filter_subset _ T₀)
      have hd : Disjoint E_P T_rest := disjoint_sdiff_self_right
      rw [← hu, Finset.sum_union hd]
    rw [hT₀_split, Finset.sum_union hdisj, hT'sum] at hmin
    linarith
  exact le_antisymm hle hge

private lemma prefix_mcst_marginal_antitone [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V)
    (hconn : ∀ U : Finset V, r ∈ U → (G.induce (U : Set V)).Connected)
    {T₀ : Finset (Sym2 V)} (hT₀ : IsSpanningTree G (T₀ : Set (Sym2 V)))
    (hT₀min : ∀ T' : Finset (Sym2 V), IsSpanningTree G (T' : Set (Sym2 V)) →
      ∑ e ∈ T₀, w e ≤ ∑ e ∈ T', w e)
    (τ : V ≃ Fin (Fintype.card V))
    (hτ : ∀ x y : V, hT₀.2.IsAncestor r x y → τ x ≤ τ y)
    {j' k' : ℕ} (hj' : 1 ≤ j') (hj'k' : j' ≤ k')
    (S' : Finset V) (hdisj' : Disjoint S' (GameTheory.prefixCoalition τ k')) :
    G.mcstCost w (GameTheory.prefixCoalition τ k' ∪ S') -
      G.mcstCost w (GameTheory.prefixCoalition τ k') ≤
      G.mcstCost w (GameTheory.prefixCoalition τ j' ∪ S') -
        G.mcstCost w (GameTheory.prefixCoalition τ j') := by
  classical
  let H := fromEdgeSet (T₀ : Set (Sym2 V))
  have hH : H.IsTree := hT₀.2
  have hτr : (τ r : ℕ) = 0 := linearExtension_root_eq_zero hT₀ τ hτ
  let Pj := GameTheory.prefixCoalition τ j'
  let Pk := GameTheory.prefixCoalition τ k'
  let E_P : ℕ → Finset (Sym2 V) := fun m ↦
    T₀.filter fun e ↦ ∀ v ∈ e, v ∈ GameTheory.prefixCoalition τ m
  have hrPj : r ∈ Pj := by
    rw [GameTheory.mem_prefixCoalition_iff, hτr]
    exact hj'
  have hrPk : r ∈ Pk := by
    rw [GameTheory.mem_prefixCoalition_iff, hτr]
    exact hj'.trans hj'k'
  have hPjPk : Pj ⊆ Pk := GameTheory.prefixCoalition_mono τ hj'k'
  have hPj_opt := prefix_mst_optimality G w hT₀ hT₀min τ hτ hj'
  have hPk_opt := prefix_mst_optimality G w hT₀ hT₀min τ hτ (hj'.trans hj'k')
  have hPjS_conn : (G.induce ((Pj ∪ S' : Finset V) : Set V)).Connected :=
    hconn (Pj ∪ S') (Finset.mem_union_left _ hrPj)
  obtain ⟨Tstar, hTstar, hTstar_sum⟩ := exists_isSpanningTree_mcstCost G w hPjS_conn
  obtain ⟨hTstarG, hTstarCard, hTstarSum⟩ := isSpanningTree_induce_equiv w hTstar
  let emb : Sym2 ↥((Pj ∪ S' : Finset V) : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let Tstar_V : Finset (Sym2 V) := Tstar.map emb
  let E_diff : Finset (Sym2 V) := E_P k' \ E_P j'
  have hE_sub : E_P j' ⊆ E_P k' := by
    intro e he
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp he).1, fun v hv ↦
      hPjPk ((Finset.mem_filter.mp he).2 v hv)⟩
  let _ : Fintype H.edgeSet := inferInstance
  have hedgeFinH : H.edgeFinset = T₀ := tree_edgeFinset_eq hT₀
  have hdiff_sub_Pk : ∀ e ∈ E_diff, ∃ v ∈ Pk \ Pj, v ≠ r ∧
      e = s(hH.treeParent r v, v) ∧ hH.treeParent r v ∈ Pk := by
    intro e he
    have heT₀ : e ∈ T₀ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
    have hePk : ∀ u ∈ e, u ∈ Pk := (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2
    have heNotPj : ¬ ∀ u ∈ e, u ∈ Pj := fun h ↦
      (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr ⟨heT₀, h⟩)
    set w0 := (hH.treeParentEdgeEquiv r).symm ⟨e, by rw [hedgeFinH]; exact heT₀⟩
    have hw0_eq : e = s(hH.treeParent r w0.1, w0.1) := by
      have h := congrArg Subtype.val ((hH.treeParentEdgeEquiv r).apply_symm_apply
        ⟨e, by rw [hedgeFinH]; exact heT₀⟩)
      rw [IsTree.treeParentEdgeEquiv_apply_coe] at h
      exact h.symm
    have hw0Pk : w0.1 ∈ Pk := hePk w0.1 (hw0_eq ▸ Sym2.mem_mk_right _ _)
    have hpPk : hH.treeParent r w0.1 ∈ Pk :=
      prefixCoalition_ancestor_closed hT₀ τ hτ hw0Pk (hH.treeParent_isAncestor w0.2)
    have hw0NotPj : w0.1 ∉ Pj := by
      intro hw0Pj
      apply heNotPj
      intro u hu
      rw [hw0_eq] at hu
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact prefixCoalition_ancestor_closed hT₀ τ hτ hw0Pj (hH.treeParent_isAncestor w0.2)
      · exact hw0Pj
    exact ⟨w0.1, Finset.mem_sdiff.mpr ⟨hw0Pk, hw0NotPj⟩, w0.2, hw0_eq, hpPk⟩
  have hdisj_comb : Disjoint Tstar_V E_diff := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_map.mp he1 with ⟨e0, _, rfl⟩
    obtain ⟨v, hvdiff, _, heq, _⟩ := hdiff_sub_Pk (emb e0) he2
    have hv_in : v ∈ Pj ∪ S' := by
      induction e0 using Sym2.ind with
      | _ x y =>
        have hmem : v ∈ s(x.1, y.1) := by
          have hs : s(x.1, y.1) = s(hH.treeParent r v, v) := by
            simpa [emb, Sym2.map_mk] using heq
          rw [hs]
          exact Sym2.mem_mk_right _ _
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact Finset.mem_coe.mp x.2
        · exact Finset.mem_coe.mp y.2
    rcases Finset.mem_union.mp hv_in with hvPj | hvS'
    · exact (Finset.mem_sdiff.mp hvdiff).2 hvPj
    · exact Finset.disjoint_left.mp hdisj' hvS' (Finset.mem_sdiff.mp hvdiff).1
  let T_comb : Finset (Sym2 V) := Tstar_V ∪ E_diff
  let emb_k : Sym2 ↥((Pk ∪ S' : Finset V) : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let T_comb_sub : Finset (Sym2 ↥((Pk ∪ S' : Finset V) : Set V)) :=
    Finset.univ.filter fun e ↦ emb_k e ∈ T_comb
  have hT_comb_map : T_comb_sub.map emb_k = T_comb := by
    ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, T_comb_sub]
    constructor
    · rintro ⟨e0, he0, rfl⟩
      exact he0
    · intro he
      have hall : ∀ u ∈ e, u ∈ Pk ∪ S' := by
        rcases Finset.mem_union.mp he with he1 | he2
        · rcases Finset.mem_map.mp he1 with ⟨e0, _, rfl⟩
          induction e0 using Sym2.ind with
          | _ x y =>
            intro u hu
            simp only [emb, Function.Embedding.coeFn_mk, Sym2.map_mk] at hu
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact Finset.mem_union.mpr (Or.imp_left (fun hx ↦ hPjPk hx)
                (Finset.mem_union.mp (Finset.mem_coe.mp x.2)))
            · exact Finset.mem_union.mpr (Or.imp_left (fun hy ↦ hPjPk hy)
                (Finset.mem_union.mp (Finset.mem_coe.mp y.2)))
        · intro u hu
          have he2_mem : e ∈ E_P k' := (Finset.mem_sdiff.mp he2).1
          exact Finset.mem_union_left _ ((Finset.mem_filter.mp he2_mem).2 u hu)
      induction e using Sym2.ind with
      | _ u v =>
        refine ⟨s(⟨u, Finset.mem_coe.mpr (hall u (Sym2.mem_mk_left _ _))⟩,
          ⟨v, Finset.mem_coe.mpr (hall v (Sym2.mem_mk_right _ _))⟩), ?_, ?_⟩
        · simpa [emb_k, Sym2.map_mk] using he
        · simp [emb_k, Sym2.map_mk]
  have hT_comb_H :
      (T_comb_sub : Set _) ⊆ (G.induce ((Pk ∪ S' : Finset V) : Set V)).edgeSet := by
    intro e he
    have he_map : emb_k e ∈ T_comb := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have he_G : emb_k e ∈ G.edgeSet := by
      rcases Finset.mem_union.mp he_map with he1 | he2
      · exact hTstarG (Finset.mem_coe.mpr he1)
      · exact hT₀.1 (Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_sdiff.mp he2).1).1)
    induction e using Sym2.ind with
    | _ u v =>
      simpa [emb_k, Sym2.map_mk] using he_G
  have hE_diff_card : E_diff.card = (Pk \ Pj).card := by
    rw [Finset.card_sdiff_of_subset hE_sub, Finset.card_sdiff_of_subset hPjPk]
    have hc1 : (E_P j').card + 1 = Pj.card := prefix_tree_edges_card hT₀ τ hτ hj'
    have hc2 : (E_P k').card + 1 = Pk.card :=
      prefix_tree_edges_card hT₀ τ hτ (hj'.trans hj'k')
    omega
  have hT_comb_card :
      T_comb_sub.card + 1 = Fintype.card ↥((Pk ∪ S' : Finset V) : Set V) := by
    have hcm := Finset.card_map emb_k (s := T_comb_sub)
    rw [hT_comb_map] at hcm
    have h1 : Tstar.card + 1 = (Pj ∪ S').card := by
      simpa [Fintype.card_coe] using hTstar.card_add_one
    have hdisj_Pj : Disjoint S' Pj := hdisj'.mono_right hPjPk
    have hcup1 : (Pj ∪ S').card = Pj.card + S'.card := by
      rw [Finset.union_comm, Finset.card_union_of_disjoint hdisj_Pj, add_comm]
    have hcup2 : (Pk ∪ S').card = Pk.card + S'.card := by
      rw [Finset.union_comm, Finset.card_union_of_disjoint hdisj', add_comm]
    have hdiff : (Pk \ Pj).card = Pk.card - Pj.card := Finset.card_sdiff_of_subset hPjPk
    have hle : Pj.card ≤ Pk.card := Finset.card_le_card hPjPk
    have hc_rhs : Fintype.card ↥((Pk ∪ S' : Finset V) : Set V) = (Pk ∪ S').card := by simp
    rw [← hcm, Finset.card_union_of_disjoint hdisj_comb, hTstarCard, hE_diff_card, hc_rhs]
    omega
  have hT_comb_conn :
      (fromEdgeSet (T_comb_sub : Set (Sym2 ↥((Pk ∪ S' : Finset V) : Set V)))).Connected := by
    have hreach_r : ∀ n : ℕ, ∀ v : V,
        (fromEdgeSet (T₀ : Set (Sym2 V))).dist r v ≤ n → ∀ (hv : v ∈ Pk ∪ S'),
        (fromEdgeSet
            (T_comb_sub : Set (Sym2 ↥((Pk ∪ S' : Finset V) : Set V)))).Reachable
          ⟨r, Finset.mem_coe.mpr (Finset.mem_union_left _ hrPk)⟩
          ⟨v, Finset.mem_coe.mpr hv⟩ := by
      intro n
      induction n with
      | zero =>
        intro v hvdist hv
        have hvr : v = r :=
          (hH.connected.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hvdist)).symm
        subst hvr
        exact Reachable.refl _
      | succ n ih =>
        intro v hvdist hv
        by_cases hvPjS : v ∈ Pj ∪ S'
        · obtain ⟨wk⟩ := hTstar.2.connected
            ⟨r, Finset.mem_coe.mpr (Finset.mem_union_left _ hrPj)⟩
            ⟨v, Finset.mem_coe.mpr hvPjS⟩
          let ι_jk : ↥((Pj ∪ S' : Finset V) : Set V) → ↥((Pk ∪ S' : Finset V) : Set V) :=
            fun x ↦ ⟨x.1, Finset.mem_coe.mpr (Finset.mem_union.mpr
              (Or.imp_left (fun hx ↦ hPjPk hx)
                (Finset.mem_union.mp (Finset.mem_coe.mp x.2))))⟩
          let f_hom :
              (fromEdgeSet (Tstar : Set (Sym2 ↥((Pj ∪ S' : Finset V) : Set V)))) →g
              (fromEdgeSet (T_comb_sub : Set (Sym2 ↥((Pk ∪ S' : Finset V) : Set V)))) :=
            ⟨ι_jk, fun {x y} hxy ↦ by
              rw [fromEdgeSet_adj] at hxy ⊢
              refine ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_union_left _ (Finset.mem_map.mpr
                  ⟨s(x, y), hxy.1, by simp [emb, emb_k, Sym2.map_mk, ι_jk]⟩)⟩),
                fun h ↦ hxy.2 (Subtype.ext
                  (congrArg (fun z : ↥((Pk ∪ S' : Finset V) : Set V) ↦ z.1) h))⟩⟩
          exact ⟨wk.map f_hom⟩
        · have hvPk : v ∈ Pk := (Finset.mem_union.mp hv).elim id fun h ↦
            False.elim (hvPjS (Finset.mem_union_right _ h))
          have hvNotPj : v ∉ Pj := fun h ↦ hvPjS (Finset.mem_union_left _ h)
          have hvr : v ≠ r := fun h ↦ hvNotPj (h ▸ hrPj)
          have hpPk : hH.treeParent r v ∈ Pk :=
            prefixCoalition_ancestor_closed hT₀ τ hτ hvPk (hH.treeParent_isAncestor hvr)
          have hp_mem : hH.treeParent r v ∈ Pk ∪ S' := Finset.mem_union_left _ hpPk
          have hlen := hH.vertexLength_treeParent_add_one hvr
          rw [vertexLength_def, vertexLength_def] at hlen
          dsimp only [H] at hlen
          have hreach_p := ih (hH.treeParent r v) (by omega) hp_mem
          have he_diff : s(hH.treeParent r v, v) ∈ E_diff := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨?_, fun u hu ↦ ?_⟩, fun h ↦ ?_⟩
            · rw [← hedgeFinH, mem_edgeFinset]; exact hH.adj_treeParent hvr
            · rcases Sym2.mem_iff.mp hu with rfl | rfl
              · exact hpPk
              · exact hvPk
            · exact hvNotPj ((Finset.mem_filter.mp h).2 v (Sym2.mem_mk_right _ _))
          have hadj :
              (fromEdgeSet (T_comb_sub : Set (Sym2 ↥((Pk ∪ S' : Finset V) : Set V)))).Adj
                ⟨hH.treeParent r v, Finset.mem_coe.mpr hp_mem⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := by
            rw [fromEdgeSet_adj]
            refine ⟨Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.mem_union_right _ he_diff⟩), fun h ↦ ?_⟩
            exact (hH.isChild_treeParent hvr).ne (congrArg Subtype.val h)
          exact hreach_p.trans hadj.reachable
    exact
      { preconnected := fun u v ↦
          (hreach_r _ u.1 le_rfl (Finset.mem_coe.mp u.2)).symm.trans
            (hreach_r _ v.1 le_rfl (Finset.mem_coe.mp v.2))
        nonempty := ⟨⟨r, Finset.mem_coe.mpr (Finset.mem_union_left _ hrPk)⟩⟩ }
  have hT_comb :
      IsSpanningTree (G.induce ((Pk ∪ S' : Finset V) : Set V)) (T_comb_sub : Set _) :=
    isSpanningTree_of_connected_of_card T_comb_sub hT_comb_H hT_comb_conn hT_comb_card
  have hle_comb := mcstCost_le_sum_of_isSpanningTree G w hT_comb
  have hsum_comb : ∑ e ∈ T_comb_sub, w (e.map Subtype.val) =
      G.mcstCost w Pk - G.mcstCost w Pj + G.mcstCost w (Pj ∪ S') := by
    have hmap_sum : ∑ e ∈ T_comb_sub, w (e.map Subtype.val) = ∑ e ∈ T_comb, w e := by
      rw [← hT_comb_map, Finset.sum_map]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ x y => simp [emb_k, Sym2.map_mk]
    rw [hmap_sum, Finset.sum_union hdisj_comb, hTstarSum, hTstar_sum]
    have hdiff_sum : ∑ e ∈ E_diff, w e = ∑ e ∈ E_P k', w e - ∑ e ∈ E_P j', w e := by
      have hs := Finset.sum_sdiff hE_sub (f := w)
      change ∑ e ∈ E_diff, w e + ∑ e ∈ E_P j', w e = ∑ e ∈ E_P k', w e at hs
      linarith
    rw [hdiff_sum, hPj_opt, hPk_opt]
    ring
  rw [hsum_comb] at hle_comb
  linarith

/-- **Granot–Huberman Theorem 2 (full-vertex form)**: if `G` is connected and every induced
subgraph containing `r` is connected (e.g. `r` is adjacent to all other vertices), then
`G.rootedVertexMcstCost w r` is permutationally convex. -/
theorem rootedVertexMcstCost_isPermutationallyConvexCost [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (hG : G.Connected)
    (hconn : ∀ U : Finset V, r ∈ U → (G.induce (U : Set V)).Connected) :
    GameTheory.IsPermutationallyConvexCost (G.rootedVertexMcstCost w r) := by
  classical
  obtain ⟨T₀, hT₀, hT₀min⟩ := exists_global_mst G w hG
  let H := fromEdgeSet (T₀ : Set (Sym2 V))
  have hH : H.IsTree := hT₀.2
  obtain ⟨τ, hτ⟩ := hH.exists_linearExtension_isAncestor r
  have hτr : (τ r : ℕ) = 0 := linearExtension_root_eq_zero hT₀ τ hτ
  refine GameTheory.isPermutationallyConvexCost_iff.mpr
    ⟨τ, GameTheory.isPermutationallyConvexCostOn_iff.mpr fun j k hjk _ S hdisj ↦ ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · have hrk : r ∈ GameTheory.prefixCoalition τ k := by
        rw [GameTheory.mem_prefixCoalition_iff, hτr]
        exact hk1
      have hP1 : GameTheory.prefixCoalition τ 1 = {r} := by
        ext x
        rw [GameTheory.mem_prefixCoalition_iff, Finset.mem_singleton]
        constructor
        · intro hx
          exact τ.injective (Fin.ext ((by omega : (τ x : ℕ) = 0).trans hτr.symm))
        · rintro rfl
          omega
      have hstep := prefix_mcst_marginal_antitone G w r hconn hT₀ hT₀min τ hτ
        (le_refl 1) hk1 S hdisj
      have h_eq1 : G.rootedVertexMcstCost w r (GameTheory.prefixCoalition τ 0 ∪ S) =
          G.mcstCost w (GameTheory.prefixCoalition τ 1 ∪ S) := by
        rw [GameTheory.prefixCoalition_zero, Finset.empty_union, hP1,
          rootedVertexMcstCost_def, Finset.singleton_union]
      have h1_cost : G.mcstCost w (GameTheory.prefixCoalition τ 1) = 0 := by
        rw [hP1]
        exact G.mcstCost_singleton w r
      rw [rootedVertexMcstCost_eq_mcstCost_of_mem G w hrk,
        rootedVertexMcstCost_eq_mcstCost_of_mem G w (Finset.mem_union_left _ hrk),
        h_eq1, GameTheory.prefixCoalition_zero, rootedVertexMcstCost_empty, sub_zero]
      linarith
  · have hrj : r ∈ GameTheory.prefixCoalition τ j := by
      rw [GameTheory.mem_prefixCoalition_iff, hτr]
      exact hj1
    have hrk : r ∈ GameTheory.prefixCoalition τ k := by
      rw [GameTheory.mem_prefixCoalition_iff, hτr]
      exact lt_of_lt_of_le hj1 hjk
    have hstep := prefix_mcst_marginal_antitone G w r hconn hT₀ hT₀min τ hτ hj1 hjk S hdisj
    rw [rootedVertexMcstCost_eq_mcstCost_of_mem G w hrk,
      rootedVertexMcstCost_eq_mcstCost_of_mem G w (Finset.mem_union_left _ hrk),
      rootedVertexMcstCost_eq_mcstCost_of_mem G w hrj,
      rootedVertexMcstCost_eq_mcstCost_of_mem G w (Finset.mem_union_left _ hrj)]
    exact hstep

/-- **Granot–Huberman Theorem 2 (1981/1982)**: if `G` is connected and every induced subgraph
containing `r` is connected, then the rooted MCST cost function `G.rootedMcstCost w r` on the
consumer set `{v : V // v ≠ r}` is permutationally convex. -/
theorem mcstCost_rooted_isPermutationallyConvexCost [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (hG : G.Connected)
    (hconn : ∀ U : Finset V, r ∈ U → (G.induce (U : Set V)).Connected) :
    GameTheory.IsPermutationallyConvexCost (G.rootedMcstCost w r) := by
  classical
  obtain ⟨T₀, hT₀, hT₀min⟩ := exists_global_mst G w hG
  let H := fromEdgeSet (T₀ : Set (Sym2 V))
  have hH : H.IsTree := hT₀.2
  obtain ⟨τ, hτ⟩ := hH.exists_linearExtension_isAncestor r
  have hτr : (τ r : ℕ) = 0 := linearExtension_root_eq_zero hT₀ τ hτ
  let ι := {v : V // v ≠ r}
  have hτ_pos : ∀ x : ι, 0 < (τ x.1 : ℕ) := by
    intro x
    by_contra h0
    exact x.2 (τ.injective (Fin.ext (by omega)))
  have hcardι : Fintype.card ι + 1 = Fintype.card V := by
    have h1 : Fintype.card {v : V // ¬ v = r} = Fintype.card V - Fintype.card {v : V // v = r} :=
      Fintype.card_subtype_compl (fun v : V ↦ v = r)
    have h2 : Fintype.card {v : V // v = r} = 1 := Fintype.card_subtype_eq r
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    rw [h2] at h1
    change Fintype.card ι = Fintype.card V - 1 at h1
    omega
  let f : ι → Fin (Fintype.card ι) := fun x ↦ ⟨(τ x.1 : ℕ) - 1, by
    have := (τ x.1).isLt
    have := hτ_pos x
    omega⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have h1 : (τ x.1 : ℕ) - 1 = (τ y.1 : ℕ) - 1 := congrArg Fin.val hxy
    have hx := hτ_pos x
    have hy := hτ_pos y
    exact Subtype.ext (τ.injective (Fin.ext (by omega)))
  let σ : ι ≃ Fin (Fintype.card ι) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
  have hσ_val : ∀ x : ι, (σ x : ℕ) = (τ x.1 : ℕ) - 1 := fun x ↦ by
    simp [σ, f]
  have hpref : ∀ m : ℕ,
      (GameTheory.prefixCoalition σ m).map (Function.Embedding.subtype _) ∪ {r} =
        GameTheory.prefixCoalition τ (m + 1) := by
    intro m
    ext v
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coe_subtype,
      Finset.mem_singleton, GameTheory.mem_prefixCoalition_iff]
    constructor
    · rintro (⟨⟨u, hur⟩, hu, rfl⟩ | rfl)
      · rw [hσ_val] at hu
        have := hτ_pos ⟨u, hur⟩
        omega
      · omega
    · intro hv
      by_cases hvr : v = r
      · exact Or.inr hvr
      · refine Or.inl ⟨⟨v, hvr⟩, ?_, rfl⟩
        rw [hσ_val]
        change (τ v : ℕ) - 1 < m
        have := hτ_pos ⟨v, hvr⟩
        change 0 < (τ v : ℕ) at this
        omega
  have hpref_ins : ∀ m : ℕ,
      insert r ((GameTheory.prefixCoalition σ m).map (Function.Embedding.subtype _)) =
        GameTheory.prefixCoalition τ (m + 1) := by
    intro m
    rw [← Finset.singleton_union, Finset.union_comm, hpref m]
  refine GameTheory.isPermutationallyConvexCost_iff.mpr
    ⟨σ, GameTheory.isPermutationallyConvexCostOn_iff.mpr fun j k hjk _ S hdisj ↦ ?_⟩
  let S' : Finset V := S.map (Function.Embedding.subtype _)
  have hdisj' : Disjoint S' (GameTheory.prefixCoalition τ (k + 1)) := by
    rw [Finset.disjoint_left]
    intro v hvS' hvP
    rcases Finset.mem_map.mp hvS' with ⟨x, hxS, rfl⟩
    rw [← hpref_ins k, Finset.mem_insert] at hvP
    rcases hvP with hxr | hxP
    · exact x.2 hxr
    · rcases Finset.mem_map.mp hxP with ⟨y, hyP, hyx⟩
      exact Finset.disjoint_left.mp hdisj hxS (Subtype.ext hyx.symm ▸ hyP)
  have hcost_pref : ∀ m : ℕ, G.rootedMcstCost w r (GameTheory.prefixCoalition σ m) =
      G.mcstCost w (GameTheory.prefixCoalition τ (m + 1)) := by
    intro m
    rw [rootedMcstCost_def, hpref_ins m]
  have hcost_union : ∀ m : ℕ, G.rootedMcstCost w r (GameTheory.prefixCoalition σ m ∪ S) =
      G.mcstCost w (GameTheory.prefixCoalition τ (m + 1) ∪ S') := by
    intro m
    rw [rootedMcstCost_def, Finset.map_union, ← Finset.insert_union, hpref_ins m]
  rw [hcost_pref k, hcost_union k, hcost_pref j, hcost_union j]
  exact prefix_mcst_marginal_antitone G w r hconn hT₀ hT₀min τ hτ
    (Nat.succ_pos j) (Nat.succ_le_succ hjk) S' hdisj'

/-- The cost core of any rooted MCST game under the Granot–Huberman hypotheses is nonempty. -/
theorem rootedMcstCost_costCore_nonempty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (hG : G.Connected)
    (hconn : ∀ U : Finset V, r ∈ U → (G.induce (U : Set V)).Connected) :
    (GameTheory.costCore (G.rootedMcstCost w r)).Nonempty :=
  (G.mcstCost_rooted_isPermutationallyConvexCost w r hG hconn).costCore_nonempty
    (G.rootedMcstCost_empty w r)

/-- The cost core of any full-vertex rooted MCST game under the Granot–Huberman hypotheses is
nonempty. -/
theorem rootedVertexMcstCost_costCore_nonempty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (hG : G.Connected)
    (hconn : ∀ U : Finset V, r ∈ U → (G.induce (U : Set V)).Connected) :
    (GameTheory.costCore (G.rootedVertexMcstCost w r)).Nonempty :=
  (G.rootedVertexMcstCost_isPermutationallyConvexCost w r hG hconn).costCore_nonempty
    (G.rootedVertexMcstCost_empty w r)

/-- The savings game of any rooted MCST game under the Granot–Huberman hypotheses has a nonempty
core. -/
theorem mcst_savingsGame_core_nonempty [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : Sym2 V → ℝ) (r : V) (d : {v : V // v ≠ r} → ℝ)
    (hG : G.Connected) (hconn : ∀ U : Finset V, r ∈ U → (G.induce (U : Set V)).Connected) :
    (GameTheory.CooperativeGame.ofCostSavings (G.rootedMcstCost w r)
      (G.rootedMcstCost_empty w r) d).core.Nonempty :=
  (G.mcstCost_rooted_isPermutationallyConvexCost w r hG hconn).ofCostSavings_core_nonempty
    (G.rootedMcstCost_empty w r) d

/-- There exists a positive edge-weight function on `⊤ : SimpleGraph (Fin 4)` whose rooted MCST
cost function `SimpleGraph.rootedMcstCost ⊤ w 0` has a nonempty cost core and is permutationally
convex, yet fails cost-submodularity `c(S ∪ T) + c(S ∩ T) ≤ c(S) + c(T)`. -/
theorem exists_fin4_mcst_permutationallyConvex_not_submodular :
    ∃ (w : Sym2 (Fin 4) → ℝ), (∀ e, 0 < w e) ∧
      (GameTheory.costCore ((⊤ : SimpleGraph (Fin 4)).rootedMcstCost w 0)).Nonempty ∧
      GameTheory.IsPermutationallyConvexCost
        ((⊤ : SimpleGraph (Fin 4)).rootedMcstCost w 0) ∧
      ∃ S T : Finset {v : Fin 4 // v ≠ 0},
        (⊤ : SimpleGraph (Fin 4)).rootedMcstCost w 0 S +
          (⊤ : SimpleGraph (Fin 4)).rootedMcstCost w 0 T <
          (⊤ : SimpleGraph (Fin 4)).rootedMcstCost w 0 (S ∪ T) +
            (⊤ : SimpleGraph (Fin 4)).rootedMcstCost w 0 (S ∩ T) := by
  classical
  let pairWeight : ℕ → ℕ → ℝ := fun a b ↦
    if (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 3) then 4
    else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) then 2
    else 10
  let w : Sym2 (Fin 4) → ℝ := Sym2.lift ⟨fun x y ↦ pairWeight (min x.1 y.1) (max x.1 y.1), by
    intro x y
    simp [min_comm, max_comm]⟩
  have hw_pos : ∀ e, 0 < w e := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [w, Sym2.lift_mk, pairWeight]
      split_ifs <;> norm_num
  have hw_ge2 : ∀ e, 2 ≤ w e := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [w, Sym2.lift_mk, pairWeight]
      split_ifs <;> norm_num
  have hw_root : ∀ v : Fin 4, v ≠ 0 → 4 ≤ w s(0, v) := by
    intro v hv
    fin_cases v
    · exact absurd rfl hv
    · simp only [w, Sym2.lift_mk, pairWeight]; norm_num
    · simp only [w, Sym2.lift_mk, pairWeight]; norm_num
    · simp only [w, Sym2.lift_mk, pairWeight]; norm_num
  let G : SimpleGraph (Fin 4) := ⊤
  have hG : G.Connected :=
    ⟨fun x y ↦ if h : x = y then h ▸ Reachable.refl _ else Adj.reachable ((top_adj x y).mpr h)⟩
  have hconn : ∀ U : Finset (Fin 4), (0 : Fin 4) ∈ U →
      (G.induce (U : Set (Fin 4))).Connected := by
    intro U h0U
    exact
      { preconnected := fun x y ↦
          if h : x = y then h ▸ Reachable.refl _
          else Adj.reachable (Subtype.coe_ne_coe.mpr h)
        nonempty := ⟨⟨0, Finset.mem_coe.mpr h0U⟩⟩ }
  refine ⟨w, hw_pos, G.rootedMcstCost_costCore_nonempty w 0 hG hconn,
    G.mcstCost_rooted_isPermutationallyConvexCost w 0 hG hconn, ?_⟩
  let b1 : {v : Fin 4 // v ≠ 0} := ⟨1, by decide⟩
  let b2 : {v : Fin 4 // v ≠ 0} := ⟨2, by decide⟩
  let b3 : {v : Fin 4 // v ≠ 0} := ⟨3, by decide⟩
  let S : Finset {v : Fin 4 // v ≠ 0} := {b1, b2}
  let T : Finset {v : Fin 4 // v ≠ 0} := {b2, b3}
  refine ⟨S, T, ?_⟩
  have hST_inter : S ∩ T = {b2} := by
    ext ⟨v, hv⟩
    fin_cases v <;> simp [S, T, b1, b2, b3]
  have hc_inter : G.rootedMcstCost w 0 (S ∩ T) = 10 := by
    rw [hST_inter, G.rootedMcstCost_singleton w b2 ((top_adj 0 b2.1).mpr b2.2.symm)]
    simp [b2, w, pairWeight]
  have hc_S : G.rootedMcstCost w 0 S ≤ 6 := by
    let U₁ : Finset (Fin 4) := {0, 1, 2}
    have hS_eq : insert (0 : Fin 4) (S.map (Function.Embedding.subtype _)) = U₁ := by
      ext v
      fin_cases v <;> simp [S, U₁, b1, b2]
    let v0 : ↥(U₁ : Set (Fin 4)) := ⟨0, by simp [U₁]⟩
    let v1 : ↥(U₁ : Set (Fin 4)) := ⟨1, by simp [U₁]⟩
    let v2 : ↥(U₁ : Set (Fin 4)) := ⟨2, by simp [U₁]⟩
    let T₁ : Finset (Sym2 ↥(U₁ : Set (Fin 4))) := {s(v0, v1), s(v1, v2)}
    have hT₁H : (T₁ : Set _) ⊆ (G.induce (U₁ : Set (Fin 4))).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | hmem
      · exact (by decide : (0 : Fin 4) ≠ 1)
      · rw [Finset.mem_singleton.mp hmem]
        exact (by decide : (1 : Fin 4) ≠ 2)
    have hT₁conn : (fromEdgeSet (T₁ : Set (Sym2 ↥(U₁ : Set (Fin 4))))).Connected := by
      have hv : ∀ x : ↥(U₁ : Set (Fin 4)),
          (fromEdgeSet (T₁ : Set (Sym2 ↥(U₁ : Set (Fin 4))))).Reachable v1 x := by
        intro ⟨x, hx⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx12
        · exact Adj.reachable (by
            rw [fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _),
              fun h ↦ (by decide : (1 : Fin 4) ≠ 0) (congrArg Subtype.val h)⟩)
        · rcases Finset.mem_insert.mp hx12 with rfl | hx2
          · exact Reachable.refl _
          · rcases Finset.mem_singleton.mp hx2 with rfl
            exact Adj.reachable (by
              rw [fromEdgeSet_adj]
              exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                fun h ↦ (by decide : (1 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩)
      exact { preconnected := fun x y ↦ (hv x).symm.trans (hv y), nonempty := ⟨v1⟩ }
    have hne1 : s(v0, v1) ≠ s(v1, v2) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Subtype.val h1)
      · exact (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val h1)
    have hcardU₁ : Fintype.card ↥(U₁ : Set (Fin 4)) = 3 := by
      have : Fintype.card ↥(U₁ : Set (Fin 4)) = U₁.card := by simp
      rw [this]
      decide
    have hT₁card : T₁.card + 1 = Fintype.card ↥(U₁ : Set (Fin 4)) := by
      rw [Finset.card_pair hne1, hcardU₁]
    have hT₁ : IsSpanningTree (G.induce (U₁ : Set (Fin 4))) (T₁ : Set _) :=
      isSpanningTree_of_connected_of_card T₁ hT₁H hT₁conn hT₁card
    rw [rootedMcstCost_def, hS_eq]
    refine (mcstCost_le_sum_of_isSpanningTree G w hT₁).trans ?_
    rw [Finset.sum_pair hne1]
    simp only [Sym2.map_mk, w, Sym2.lift_mk, pairWeight, v0, v1, v2]
    norm_num
  have hc_T : G.rootedMcstCost w 0 T ≤ 6 := by
    let U₂ : Finset (Fin 4) := {0, 2, 3}
    have hT_eq : insert (0 : Fin 4) (T.map (Function.Embedding.subtype _)) = U₂ := by
      ext v
      fin_cases v <;> simp [T, U₂, b2, b3]
    let u0 : ↥(U₂ : Set (Fin 4)) := ⟨0, by simp [U₂]⟩
    let u2 : ↥(U₂ : Set (Fin 4)) := ⟨2, by simp [U₂]⟩
    let u3 : ↥(U₂ : Set (Fin 4)) := ⟨3, by simp [U₂]⟩
    let T₂ : Finset (Sym2 ↥(U₂ : Set (Fin 4))) := {s(u0, u3), s(u3, u2)}
    have hT₂H : (T₂ : Set _) ⊆ (G.induce (U₂ : Set (Fin 4))).edgeSet := by
      intro e he
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp he) with rfl | hmem
      · exact (by decide : (0 : Fin 4) ≠ 3)
      · rw [Finset.mem_singleton.mp hmem]
        exact (by decide : (3 : Fin 4) ≠ 2)
    have hT₂conn : (fromEdgeSet (T₂ : Set (Sym2 ↥(U₂ : Set (Fin 4))))).Connected := by
      have hv : ∀ x : ↥(U₂ : Set (Fin 4)),
          (fromEdgeSet (T₂ : Set (Sym2 ↥(U₂ : Set (Fin 4))))).Reachable u3 x := by
        intro ⟨x, hx⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hx23
        · exact Adj.reachable (by
            rw [fromEdgeSet_adj]
            exact ⟨Finset.mem_coe.mpr (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _),
              fun h ↦ (by decide : (3 : Fin 4) ≠ 0) (congrArg Subtype.val h)⟩)
        · rcases Finset.mem_insert.mp hx23 with rfl | hx3
          · exact Adj.reachable (by
              rw [fromEdgeSet_adj]
              exact ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
                fun h ↦ (by decide : (3 : Fin 4) ≠ 2) (congrArg Subtype.val h)⟩)
          · rcases Finset.mem_singleton.mp hx3 with rfl
            exact Reachable.refl _
      exact { preconnected := fun x y ↦ (hv x).symm.trans (hv y), nonempty := ⟨u3⟩ }
    have hne2 : s(u0, u3) ≠ s(u3, u2) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact (by decide : (0 : Fin 4) ≠ 3) (congrArg Subtype.val h1)
      · exact (by decide : (0 : Fin 4) ≠ 2) (congrArg Subtype.val h1)
    have hcardU₂ : Fintype.card ↥(U₂ : Set (Fin 4)) = 3 := by
      have : Fintype.card ↥(U₂ : Set (Fin 4)) = U₂.card := by simp
      rw [this]
      decide
    have hT₂card : T₂.card + 1 = Fintype.card ↥(U₂ : Set (Fin 4)) := by
      rw [Finset.card_pair hne2, hcardU₂]
    have hT₂ : IsSpanningTree (G.induce (U₂ : Set (Fin 4))) (T₂ : Set _) :=
      isSpanningTree_of_connected_of_card T₂ hT₂H hT₂conn hT₂card
    rw [rootedMcstCost_def, hT_eq]
    refine (mcstCost_le_sum_of_isSpanningTree G w hT₂).trans ?_
    rw [Finset.sum_pair hne2]
    simp only [Sym2.map_mk, w, Sym2.lift_mk, pairWeight, u0, u2, u3]
    norm_num
  have hc_union : 8 ≤ G.rootedMcstCost w 0 (S ∪ T) := by
    have hST_union :
        insert (0 : Fin 4) ((S ∪ T).map (Function.Embedding.subtype _)) = Finset.univ := by
      ext v
      fin_cases v <;> simp [S, T, b1, b2, b3]
    rw [rootedMcstCost_def, hST_union]
    have hU_conn := hconn Finset.univ (Finset.mem_univ 0)
    obtain ⟨T_all, hT_all, hsum_all⟩ := exists_isSpanningTree_mcstCost G w hU_conn
    rw [← hsum_all]
    let r' : ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
      ⟨0, Finset.mem_coe.mpr (Finset.mem_univ 0)⟩
    let a' : ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) :=
      ⟨1, Finset.mem_coe.mpr (Finset.mem_univ 1)⟩
    obtain ⟨wk⟩ := hT_all.2.connected r' a'
    have hne : r' ≠ a' := fun h ↦ (by decide : (0 : Fin 4) ≠ 1) (congrArg Subtype.val h)
    have hex : ∃ u, (fromEdgeSet (T_all : Set (Sym2 _))).Adj r' u := by
      clear hsum_all
      generalize ha' : a' = x at wk
      cases wk with
      | nil => exact absurd ha'.symm hne
      | @cons _ u _ hadj _ => exact ⟨u, hadj⟩
    obtain ⟨u, hadj⟩ := hex
    have hadj' := (fromEdgeSet_adj _).mp hadj
    let e₀ := s(r', u)
    have he₀_mem : e₀ ∈ T_all := Finset.mem_coe.mp hadj'.1
    have hu_ne : u.1 ≠ 0 := fun h ↦ hadj'.2 (Subtype.ext h).symm
    have he₀_wt : 4 ≤ w (e₀.map Subtype.val) := by
      simpa [e₀, Sym2.map_mk, r'] using hw_root u.1 hu_ne
    have hcard_all : T_all.card = 3 := by
      have h := hT_all.card_add_one
      have hc : Fintype.card ↥((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) = 4 := by simp
      rw [hc] at h
      omega
    have hcard_erase : (T_all.erase e₀).card = 2 := by
      rw [Finset.card_erase_of_mem he₀_mem, hcard_all]
    have hrest_ge : 4 ≤ ∑ e ∈ T_all.erase e₀, w (e.map Subtype.val) := by
      have h1 : ∑ _e ∈ T_all.erase e₀, (2 : ℝ) ≤ ∑ e ∈ T_all.erase e₀, w (e.map Subtype.val) :=
        Finset.sum_le_sum fun e _ ↦ hw_ge2 _
      rw [Finset.sum_const, nsmul_eq_mul, hcard_erase] at h1
      norm_num at h1
      linarith
    rw [← Finset.add_sum_erase T_all (fun e ↦ w (e.map Subtype.val)) he₀_mem]
    linarith
  linarith

end GranotHubermanTheorem2

end MCSTCost

end SimpleGraph
