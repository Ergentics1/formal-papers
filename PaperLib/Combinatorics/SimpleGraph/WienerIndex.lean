module

public import PaperLib.Combinatorics.DistanceSpectrum.SignlessLaplacian
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.VertexSpan.Metric

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Wiener Index, Tree Edge-Cut Formula, Self-Centered Graphs, and Degree-Transmission Bounds

This module develops the Wiener index `SimpleGraph.wienerIndex` of a finite simple graph,
Wiener's edge-cut decomposition theorem for finite trees, closed-form evaluations on canonical
graph families (empty, complete, complete bipartite, star, and path graphs), `d`-self-centered
graphs `SimpleGraph.IsSelfCentered`, vertex-level and global degree-transmission bounds relating
`SimpleGraph.wienerIndex`, edge count `#G.edgeFinset`, and self-centeredness of diameter `2`, and
the characterization of bipartite graphs of radius `1` as stars, proved under standard Lean axioms.

## Main declarations

* `SimpleGraph.wienerIndex`, `SimpleGraph.wienerIndex_def`, `SimpleGraph.even_sum_transmission`,
  `SimpleGraph.two_mul_wienerIndex`, `SimpleGraph.two_mul_wienerIndex_eq_sum`,
  `SimpleGraph.wienerIndex_eq_sum_sym2`, `SimpleGraph.wienerIndex_eq_zero_of_subsingleton`,
  `SimpleGraph.wienerIndex_bot`, `SimpleGraph.wienerIndex_top`,
  `SimpleGraph.Iso.wienerIndex_eq`, `SimpleGraph.Connected.wienerIndex_pos`,
  `SimpleGraph.card_edgeFinset_completeBipartiteGraph`,
  `SimpleGraph.transmission_completeBipartiteGraph_inl`,
  `SimpleGraph.transmission_completeBipartiteGraph_inr`,
  `SimpleGraph.wienerIndex_completeBipartiteGraph`, `SimpleGraph.wienerIndex_starGraph`,
  `SimpleGraph.wienerIndex_starGraph_option`, `SimpleGraph.wienerIndex_pathGraph`: Wiener index of
  finite simple graphs, parity of total transmission, ordered-pair and unordered-pair (`Sym2`)
  representations, isomorphism invariance, and closed forms on empty, complete, complete bipartite,
  star, and path graphs.
* `SimpleGraph.IsTree.wienerIndex_eq_sum_edge_cuts`: Wiener's edge-cut theorem expressing the
  Wiener index of any finite tree as the sum over edges `e = s(u, v)` of the product of the two
  bridge-component cardinalities `(T.bridgeReachSet u v).ncard * (T.bridgeReachSet v u).ncard`.
* `SimpleGraph.IsSelfCentered`, `SimpleGraph.isSelfCentered_def`, `SimpleGraph.isSelfCentered_iff`,
  `SimpleGraph.Iso.isSelfCentered_iff`, `SimpleGraph.IsSelfCentered.eccent_eq`,
  `SimpleGraph.IsSelfCentered.radius_eq`, `SimpleGraph.IsSelfCentered.ediam_eq`,
  `SimpleGraph.IsSelfCentered.diam_eq`, `SimpleGraph.IsSelfCentered.connected`,
  `SimpleGraph.isSelfCentered_iff_radius_eq_and_ediam_eq`, `SimpleGraph.isSelfCentered_top`,
  `SimpleGraph.isSelfCentered_completeBipartiteGraph`, `SimpleGraph.isSelfCentered_cycleGraph`:
  graphs of constant finite eccentricity `d`.
* `SimpleGraph.Connected.two_mul_card_sub_two_sub_degree_le_transmission`,
  `SimpleGraph.Connected.two_mul_card_sub_one_le_transmission_add_degree`,
  `SimpleGraph.Connected.transmission_eq_two_mul_card_sub_two_sub_degree_iff`,
  `SimpleGraph.Connected.card_mul_pred_le_wienerIndex_add_card_edgeFinset`,
  `SimpleGraph.Connected.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two`,
  `SimpleGraph.Connected.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_isSelfCentered`:
  local and global degree-transmission bounds `n * (n - 1) ≤ W(G) + |E(G)|` and equality
  characterizations via `ediam ≤ 2` and `IsSelfCentered 2`.
* `SimpleGraph.IsBipartite.isStar_of_radius_eq_one`,
  `SimpleGraph.isStar_iff_isBipartite_and_radius_eq_one`: bipartite graphs of radius `1` are
  stars.
* Concrete `[Nontrivial]` witnesses and sharpness counterexamples:
  `SimpleGraph.wienerIndex_starGraph_fin_three`,
  `SimpleGraph.wienerIndex_pathGraph_four`,
  `SimpleGraph.isSelfCentered_completeBipartiteGraph_two_three_witness`,
  `SimpleGraph.not_isSelfCentered_two_completeGraph_fin_three_witness`,
  `SimpleGraph.wienerIndex_pathGraph_four_witness`,
  `SimpleGraph.isBipartite_radius_one_star_witnesses`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Wiener Index -/

section WienerIndex

variable {V W : Type*}

private lemma even_double_sum_of_symm_diag_zero [Fintype V] (f : V → V → ℕ)
    (hsymm : ∀ u v, f u v = f v u) (hdiag : ∀ v, f v v = 0) :
    Even (∑ u : V, ∑ v : V, f u v) := by
  let e := Fintype.equivFin V
  let g : Fin (Fintype.card V) → Fin (Fintype.card V) → ℕ :=
    fun i j ↦ f (e.symm i) (e.symm j)
  have h1 : (∑ u : V, ∑ v : V, f u v) =
      ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V), g p.1 p.2 := by
    calc (∑ u : V, ∑ v : V, f u v)
        = ∑ i : Fin (Fintype.card V), ∑ v : V, f (e.symm i) v :=
          (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ i : Fin (Fintype.card V), ∑ j : Fin (Fintype.card V), g i j :=
          Finset.sum_congr rfl fun _ _ ↦ (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
      _ = ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V), g p.1 p.2 :=
          (Fintype.sum_prod_type fun p : Fin (Fintype.card V) × Fin (Fintype.card V) ↦
            g p.1 p.2).symm
  have hsplit : ∀ p : Fin (Fintype.card V) × Fin (Fintype.card V),
      g p.1 p.2 = (if p.1 < p.2 then g p.1 p.2 else 0) +
        (if p.2 < p.1 then g p.1 p.2 else 0) := fun ⟨i, j⟩ ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.asymm]
    · simp [g, hdiag]
    · simp [hji, hji.asymm]
  have hcomm : (∑ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        if p.2 < p.1 then g p.1 p.2 else 0) =
      ∑ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        if p.1 < p.2 then g p.1 p.2 else 0 := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨i, j⟩ ↦ ?_
    simp [g, hsymm]
  rw [h1, Finset.sum_congr rfl fun p _ ↦ hsplit p, Finset.sum_add_distrib, hcomm, ← two_mul]
  exact even_two_mul _

/-- The *Wiener index* `W(G)` of a finite simple graph `G`, defined as half the sum of all vertex
transmissions (equivalently, the sum of shortest-path distances over unordered pairs of distinct
vertices when `G` is connected; disconnected pairs contribute `0` via `SimpleGraph.dist`). -/
noncomputable def wienerIndex (G : SimpleGraph V) [Fintype V] : ℕ :=
  (∑ u : V, G.transmission u) / 2

/-- Definitional unfolding of `SimpleGraph.wienerIndex`. -/
theorem wienerIndex_def (G : SimpleGraph V) [Fintype V] :
    G.wienerIndex = (∑ u : V, G.transmission u) / 2 := rfl

/-- The sum of all vertex transmissions in a finite simple graph is always even. -/
theorem even_sum_transmission (G : SimpleGraph V) [Fintype V] :
    Even (∑ u : V, G.transmission u) := by
  simp_rw [transmission_def]
  exact even_double_sum_of_symm_diag_zero G.dist (fun _ _ ↦ G.dist_comm) (fun _ ↦ G.dist_self)

/-- Twice the Wiener index equals the sum of all vertex transmissions. -/
theorem two_mul_wienerIndex (G : SimpleGraph V) [Fintype V] :
    2 * G.wienerIndex = ∑ u : V, G.transmission u := by
  rw [wienerIndex_def]
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp G.even_sum_transmission)

/-- Twice the Wiener index equals the full ordered-pair shortest-path distance sum. -/
theorem two_mul_wienerIndex_eq_sum [Fintype V] (G : SimpleGraph V) :
    2 * G.wienerIndex = ∑ u : V, ∑ v : V, G.dist u v := by
  simp_rw [G.two_mul_wienerIndex, G.transmission_def]

private lemma sum_dist_eq_two_mul_sum_sym2 [Fintype V] (G : SimpleGraph V) :
    ∑ u : V, ∑ v : V, G.dist u v =
      2 * ∑ e : Sym2 V, Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e := by
  classical
  let f : Sym2 V → ℕ := Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩
  have h1 : ∑ e : Sym2 V, f e = ∑ e ∈ (Finset.univ : Finset V).sym2, f e := by
    rw [Finset.sym2_univ]
  rw [h1, ← Finset.image_diag_union_image_offDiag]
  have hdisj : Disjoint ((Finset.univ : Finset V).diag.image Sym2.mk.uncurry)
      ((Finset.univ : Finset V).offDiag.image Sym2.mk.uncurry) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨⟨p1, p2⟩, hp, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨⟨q1, q2⟩, hq, hpq⟩ := Finset.mem_image.mp hz2
    change s(q1, q2) = s(p1, p2) at hpq
    exact Finset.not_isDiag_mk_of_mem_offDiag hq (hpq ▸ Finset.isDiag_mk_of_mem_diag hp)
  rw [Finset.sum_union hdisj, mul_add]
  have hdiag_sym : ∑ z ∈ (Finset.univ : Finset V).diag.image Sym2.mk.uncurry, f z = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    have heq : a = b := (Finset.mem_diag.mp hab).2
    subst heq
    change G.dist a a = 0
    simp
  have hoff_sym :
      2 * ∑ z ∈ (Finset.univ : Finset V).offDiag.image Sym2.mk.uncurry, f z =
        ∑ p ∈ (Finset.univ : Finset V).offDiag, G.dist p.1 p.2 := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
      (fun p hp ↦ Finset.mem_image_of_mem Sym2.mk.uncurry hp)]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hz
    have hne : a ≠ b := (Finset.mem_offDiag.mp hab).2.2
    have hset : {p ∈ (Finset.univ : Finset V).offDiag | Sym2.mk.uncurry p = s(a, b)} =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Function.uncurry_apply_pair, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp,
        by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩); exacts [⟨hne, .inl ⟨rfl, rfl⟩⟩,
          ⟨hne.symm, .inr ⟨rfl, rfl⟩⟩]⟩
    change 2 * f s(a, b) =
      ∑ p ∈ {p ∈ (Finset.univ : Finset V).offDiag | Sym2.mk.uncurry p = s(a, b)}, G.dist p.1 p.2
    rw [hset, Finset.sum_pair fun h ↦ hne (Prod.mk.inj h).1]
    change 2 * G.dist a b = G.dist a b + G.dist b a
    rw [G.dist_comm (u := b) (v := a), two_mul]
  have hdiag_univ : ∑ p ∈ (Finset.univ : Finset V).diag, G.dist p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [(Finset.mem_diag.mp hp).2, dist_self]
  have hprod : ∑ u : V, ∑ v : V, G.dist u v =
      ∑ p ∈ (Finset.univ : Finset V).offDiag, G.dist p.1 p.2 := by
    rw [← Fintype.sum_prod_type']
    change ∑ p ∈ (Finset.univ : Finset (V × V)), G.dist p.1 p.2 = _
    rw [← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _), hdiag_univ, zero_add]
  omega

/-- The Wiener index equals the sum of shortest-path distances over all unordered vertex pairs
`Sym2 V` (with diagonal pairs contributing `G.dist u u = 0`). -/
theorem wienerIndex_eq_sum_sym2 [Fintype V] (G : SimpleGraph V) :
    G.wienerIndex = ∑ e : Sym2 V, Sym2.lift ⟨G.dist, fun _ _ ↦ G.dist_comm⟩ e := by
  have h2 := G.two_mul_wienerIndex_eq_sum.trans (sum_dist_eq_two_mul_sum_sym2 G)
  exact Nat.eq_of_mul_eq_mul_left (by decide) h2

/-- Every finite simple graph on a subsingleton vertex type has Wiener index `0`. -/
@[simp, grind =]
theorem wienerIndex_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) [Fintype V] :
    G.wienerIndex = 0 := by
  rw [wienerIndex_def]
  simp [G.transmission_eq_zero_of_subsingleton]

/-- The empty simple graph on any finite vertex type has Wiener index `0`. -/
@[simp, grind =]
theorem wienerIndex_bot [Fintype V] : (⊥ : SimpleGraph V).wienerIndex = 0 := by
  rw [wienerIndex_def]
  simp

/-- The complete graph `⊤` on `V` has Wiener index `|V| * (|V| - 1) / 2`. -/
theorem wienerIndex_top [Fintype V] :
    (⊤ : SimpleGraph V).wienerIndex = Fintype.card V * (Fintype.card V - 1) / 2 := by
  rw [wienerIndex_def]
  simp [transmission_top]

/-- Graph isomorphisms preserve `SimpleGraph.wienerIndex`. -/
theorem Iso.wienerIndex_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.wienerIndex = H.wienerIndex := by
  rw [wienerIndex_def, wienerIndex_def]
  congr 1
  exact Fintype.sum_equiv e.toEquiv (fun v ↦ G.transmission v) (fun w ↦ H.transmission w)
    fun v ↦ (e.transmission_eq v).symm

/-- Every connected finite simple graph on a nontrivial vertex type has strictly positive Wiener
index. -/
theorem Connected.wienerIndex_pos [Nontrivial V] [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) : 0 < G.wienerIndex := by
  obtain ⟨u⟩ := hG.nonempty
  have hpos : 0 < ∑ v : V, G.transmission v :=
    lt_of_lt_of_le (hG.transmission_pos u) <|
      Finset.single_le_sum (f := G.transmission) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
  have h2 := G.two_mul_wienerIndex
  omega

private lemma sum_dist_sum_type_const [Fintype V] (f : V → ℕ) (a : V) (c : ℕ)
    (h0 : f a = 0) (hc : ∀ x, x ≠ a → f x = c) :
    ∑ x : V, f x = c * (Fintype.card V - 1) := by
  classical
  have hite : ∀ x : V, f x = if x = a then 0 else c := fun x ↦ by
    split_ifs with h
    · exact h ▸ h0
    · exact hc x h
  simp only [hite, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
  have hfilt : (Finset.univ.filter fun x : V ↦ ¬ x = a) = Finset.univ.erase a := by
    ext x; simp
  rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, mul_comm]

/-- The complete bipartite graph `completeBipartiteGraph α β` on finite vertex parts has
`|α| * |β|` edges. -/
theorem card_edgeFinset_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β]
    [Fintype (completeBipartiteGraph α β).edgeSet] :
    #(completeBipartiteGraph α β).edgeFinset = Fintype.card α * Fintype.card β := by
  apply ENat.natCast_inj.mp
  rw [edgeFinset_card, ← ENat.card_eq_coe_fintype_card, ENat.card_coe_set_eq,
    encard_edgeSet_completeBipartiteGraph, Nat.cast_mul, ENat.card_eq_coe_fintype_card,
    ENat.card_eq_coe_fintype_card]

/-- On finite parts with nonempty right part `β`, every left vertex `.inl a` of
`completeBipartiteGraph α β` has transmission `2 * (|α| - 1) + |β|`. -/
theorem transmission_completeBipartiteGraph_inl {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty β] (a : α) :
    (completeBipartiteGraph α β).transmission (.inl a) =
      2 * (Fintype.card α - 1) + Fintype.card β := by
  rw [transmission_def, Fintype.sum_sum_type]
  have hl : ∑ a' : α, (completeBipartiteGraph α β).dist (.inl a) (.inl a') =
      2 * (Fintype.card α - 1) :=
    sum_dist_sum_type_const _ a 2 (by simp) fun a' hne ↦
      dist_completeBipartiteGraph_inl_inl_of_ne hne.symm
  have hr : ∑ b : β, (completeBipartiteGraph α β).dist (.inl a) (.inr b) = Fintype.card β := by
    simp [dist_completeBipartiteGraph_inl_inr]
  rw [hl, hr]

/-- On finite parts with nonempty left part `α`, every right vertex `.inr b` of
`completeBipartiteGraph α β` has transmission `|α| + 2 * (|β| - 1)`. -/
theorem transmission_completeBipartiteGraph_inr {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] (b : β) :
    (completeBipartiteGraph α β).transmission (.inr b) =
      Fintype.card α + 2 * (Fintype.card β - 1) := by
  rw [transmission_def, Fintype.sum_sum_type]
  have hl : ∑ a : α, (completeBipartiteGraph α β).dist (.inr b) (.inl a) = Fintype.card α := by
    simp [dist_completeBipartiteGraph_inr_inl]
  have hr : ∑ b' : β, (completeBipartiteGraph α β).dist (.inr b) (.inr b') =
      2 * (Fintype.card β - 1) :=
    sum_dist_sum_type_const _ b 2 (by simp) fun b' hne ↦
      dist_completeBipartiteGraph_inr_inr_of_ne hne.symm
  rw [hl, hr]

/-- On nonempty finite parts `α` and `β`, the Wiener index of `completeBipartiteGraph α β` equals
`|α| * (|α| - 1) + |α| * |β| + |β| * (|β| - 1)`. (Nonemptiness of both parts ensures
connectedness so intra-part distances are `2` rather than the disconnected default `0`.) -/
theorem wienerIndex_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] :
    (completeBipartiteGraph α β).wienerIndex =
      Fintype.card α * (Fintype.card α - 1) +
        Fintype.card α * Fintype.card β +
        Fintype.card β * (Fintype.card β - 1) := by
  have h2 := (completeBipartiteGraph α β).two_mul_wienerIndex
  rw [Fintype.sum_sum_type] at h2
  simp only [transmission_completeBipartiteGraph_inl, transmission_completeBipartiteGraph_inr,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at h2
  have hring :
      Fintype.card α * (2 * (Fintype.card α - 1) + Fintype.card β) +
          Fintype.card β * (Fintype.card α + 2 * (Fintype.card β - 1)) =
        2 * (Fintype.card α * (Fintype.card α - 1) + Fintype.card α * Fintype.card β +
          Fintype.card β * (Fintype.card β - 1)) := by
    ring
  omega

end WienerIndex

/-! ### 2. Wiener's Edge-Cut Theorem for Finite Trees and Canonical Tree Families -/

section TreeCut

private lemma mem_edges_uniquePath_iff_mem_bridgeReachSet {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {x y : V} (hxy : T.Adj x y) (u v : V) :
    s(x, y) ∈ (hT.uniquePath u v).edges ↔
      (u ∈ T.bridgeReachSet x y ∧ v ∈ T.bridgeReachSet y x) ∨
        (u ∈ T.bridgeReachSet y x ∧ v ∈ T.bridgeReachSet x y) := by
  have hbr : T.IsBridge s(x, y) := hT.isBridge_of_adj hxy
  have hbr' : T.IsBridge s(y, x) := by rwa [Sym2.eq_swap]
  constructor
  · intro hmem
    rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y u with hu | hu <;>
      rcases hT.connected.preconnected.mem_bridgeReachSet_or_swap x y v with hv | hv
    · exact absurd hmem
        (hbr.notMem_edges_of_isPath_of_mem_bridgeReachSet (hT.uniquePath_isPath u v) hu hv)
    · exact .inl ⟨hu, hv⟩
    · exact .inr ⟨hu, hv⟩
    · exact absurd (by rwa [Sym2.eq_swap])
        (hbr'.notMem_edges_of_isPath_of_mem_bridgeReachSet (hT.uniquePath_isPath u v) hu hv)
  · intro h
    by_contra hnot
    have hreach : (T.deleteEdges {s(x, y)}).Reachable u v :=
      reachable_deleteEdges_iff_exists_walk.mpr ⟨hT.uniquePath u v, hnot⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
        (mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hu).trans hreach)) hv
    · exact Set.disjoint_left.mp hbr.disjoint_bridgeReachSet
        (mem_bridgeReachSet.mpr ((mem_bridgeReachSet.mp hv).trans hreach.symm)) hu

/-- **Wiener's Edge-Cut Theorem**: for any finite tree `T`, the Wiener index equals the sum over
all edges `e = s(u, v)` of `T` of the product of the cardinalities of the two bridge reachability
components separated by `e`. -/
theorem IsTree.wienerIndex_eq_sum_edge_cuts {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) :
    T.wienerIndex =
      ∑ e ∈ T.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (T.bridgeReachSet u v).ncard * (T.bridgeReachSet v u).ncard,
          fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  let g : Sym2 V → ℕ :=
    Sym2.lift ⟨fun u v ↦ (T.bridgeReachSet u v).ncard * (T.bridgeReachSet v u).ncard,
      fun _ _ ↦ mul_comm _ _⟩
  have hdist : ∀ u v : V,
      T.dist u v = ∑ e ∈ T.edgeFinset, if e ∈ (hT.uniquePath u v).edges then 1 else 0 := by
    intro u v
    let p := hT.uniquePath u v
    have hp : p.IsPath := hT.uniquePath_isPath u v
    have hsub : p.edges.toFinset ⊆ T.edgeFinset := by
      intro e he
      rw [List.mem_toFinset] at he
      exact mem_edgeFinset.mpr (p.edges_subset_edgeSet he)
    calc
      T.dist u v = p.length := (hT.uniquePath_length_eq_dist u v).symm
      _ = p.edges.length := (Walk.length_edges p).symm
      _ = #p.edges.toFinset := (List.toFinset_card_of_nodup hp.isTrail.edges_nodup).symm
      _ = #(T.edgeFinset.filter (· ∈ p.edges.toFinset)) := by
        rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      _ = ∑ e ∈ T.edgeFinset, if e ∈ p.edges then 1 else 0 := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        simp [List.mem_toFinset]
  have htwo : 2 * T.wienerIndex = 2 * ∑ e ∈ T.edgeFinset, g e := by
    rw [two_mul_wienerIndex_eq_sum]
    simp_rw [hdist]
    have hswap1 : ∑ u : V, ∑ v : V, ∑ e ∈ T.edgeFinset,
        (if e ∈ (hT.uniquePath u v).edges then 1 else 0) =
        ∑ u : V, ∑ e ∈ T.edgeFinset, ∑ v : V,
          (if e ∈ (hT.uniquePath u v).edges then 1 else 0) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T.Adj x y := mem_edgeFinset.mp he
      have hbr : T.IsBridge s(x, y) := hT.isBridge_of_adj hxy
      let A : Finset V := (T.bridgeReachSet x y).toFinset
      let B : Finset V := (T.bridgeReachSet y x).toFinset
      have hdisj : Disjoint A B := by
        rw [← Finset.disjoint_coe]
        simpa [A, B] using hbr.disjoint_bridgeReachSet
      have hA_card : #A = (T.bridgeReachSet x y).ncard :=
        (Set.ncard_eq_toFinset_card' (T.bridgeReachSet x y)).symm
      have hB_card : #B = (T.bridgeReachSet y x).ncard :=
        (Set.ncard_eq_toFinset_card' (T.bridgeReachSet y x)).symm
      have hterm : ∀ u v : V,
          (if s(x, y) ∈ (hT.uniquePath u v).edges then 1 else 0) =
            (if u ∈ A ∧ v ∈ B then 1 else 0) + (if u ∈ B ∧ v ∈ A then 1 else 0) := by
        intro u v
        have hiff := mem_edges_uniquePath_iff_mem_bridgeReachSet hT hxy u v
        have huAB : ¬ (u ∈ A ∧ u ∈ B) := fun ⟨ha, hb⟩ ↦ Finset.disjoint_left.mp hdisj ha hb
        have hvAB : ¬ (v ∈ A ∧ v ∈ B) := fun ⟨ha, hb⟩ ↦ Finset.disjoint_left.mp hdisj ha hb
        simp only [A, B, Set.mem_toFinset] at huAB hvAB ⊢
        by_cases h1 : u ∈ T.bridgeReachSet x y <;> by_cases h2 : v ∈ T.bridgeReachSet y x <;>
          by_cases h3 : u ∈ T.bridgeReachSet y x <;> by_cases h4 : v ∈ T.bridgeReachSet x y <;>
          simp_all
      have hsum_uv : ∑ u : V, ∑ v : V,
          (if s(x, y) ∈ (hT.uniquePath u v).edges then 1 else 0) =
          #A * #B + #B * #A := by
        simp_rw [hterm, Finset.sum_add_distrib]
        have hAB : (∑ u : V, ∑ v : V, if u ∈ A ∧ v ∈ B then 1 else 0) = #A * #B := by
          have h1 : ∀ u : V, (∑ v : V, if u ∈ A ∧ v ∈ B then 1 else 0) =
              if u ∈ A then #B else 0 := fun u ↦ by
            by_cases hu : u ∈ A <;> simp [hu]
          simp_rw [h1]
          simp [smul_eq_mul]
        have hBA : (∑ u : V, ∑ v : V, if u ∈ B ∧ v ∈ A then 1 else 0) = #B * #A := by
          have h1 : ∀ u : V, (∑ v : V, if u ∈ B ∧ v ∈ A then 1 else 0) =
              if u ∈ B then #A else 0 := fun u ↦ by
            by_cases hu : u ∈ B <;> simp [hu]
          simp_rw [h1]
          simp [smul_eq_mul]
        rw [hAB, hBA]
      rw [hsum_uv, hA_card, hB_card]
      change _ = 2 * ((T.bridgeReachSet x y).ncard * (T.bridgeReachSet y x).ncard)
      ring
  exact Nat.eq_of_mul_eq_mul_left (by decide) htwo

/-- The Wiener index of the star graph `starGraph r` on a finite vertex type `V` equals
`(Fintype.card V - 1) ^ 2`. -/
theorem wienerIndex_starGraph {V : Type*} [Fintype V] (r : V) :
    (starGraph r).wienerIndex = (Fintype.card V - 1) ^ 2 := by
  classical
  have hdist : ∀ u v : V, (starGraph r).dist u v =
      if u = v then 0 else if u = r ∨ v = r then 1 else 2 := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ↓reduceIte]
      by_cases hur : u = r ∨ v = r
      · simp only [hur, ↓reduceIte, dist_eq_one_iff_adj]
        exact starGraph_adj.mpr ⟨huv, hur⟩
      · simp only [hur, ↓reduceIte]
        push Not at hur
        have hadj1 : (starGraph r).Adj u r := starGraph_center_adj' hur.1.symm
        have hadj2 : (starGraph r).Adj r v := starGraph_center_adj hur.2.symm
        have hed_le : (starGraph r).edist u v ≤ 2 :=
          (Walk.cons hadj1 (.cons hadj2 .nil)).edist_le
        have hed_gt : 1 < (starGraph r).edist u v := by
          refine lt_of_le_of_ne (Order.one_le_iff_pos.mpr (edist_pos_of_ne huv)) ?_
          intro h1
          have hadj : (starGraph r).Adj u v := edist_eq_one_iff_adj.mp h1.symm
          rw [starGraph_adj] at hadj
          rcases hadj.2 with rfl | rfl
          · exact hur.1 rfl
          · exact hur.2 rfl
        have hed2 : (starGraph r).edist u v = 2 :=
          le_antisymm hed_le (Order.add_one_le_of_lt hed_gt)
        rw [dist, hed2]
        rfl
  have htwo : 2 * (starGraph r).wienerIndex = 2 * (Fintype.card V - 1) ^ 2 := by
    rw [two_mul_wienerIndex_eq_sum]
    simp_rw [hdist]
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    have hcard_erase : #(Finset.univ.erase r : Finset V) = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]
    have hsum_r : ∑ v : V, (if r = v then 0 else if r = r ∨ v = r then 1 else 2) =
        Fintype.card V - 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      simp only [↓reduceIte, zero_add]
      have hconst : ∑ v ∈ Finset.univ.erase r,
          (if r = v then 0 else if True ∨ v = r then 1 else 2) =
          ∑ _v ∈ Finset.univ.erase r, 1 :=
        Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1.symm]
      rw [hconst, Finset.sum_const, smul_eq_mul, mul_one, hcard_erase]
    have hsum_ne : ∀ u ∈ Finset.univ.erase r,
        ∑ v : V, (if u = v then 0 else if u = r ∨ v = r then 1 else 2) =
          1 + 2 * (Fintype.card V - 2) := by
      intro u hu
      rw [Finset.mem_erase] at hu
      have hur : u ≠ r := hu.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have h0 : (if u = r then 0 else if u = r ∨ r = r then 1 else 2) = 1 := by
        simp [hur]
      rw [h0]
      have hrest : ∑ v ∈ Finset.univ.erase r,
          (if u = v then 0 else if u = r ∨ v = r then 1 else 2) =
          ∑ _v ∈ (Finset.univ.erase r).erase u, 2 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩)]
        simp only [↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [Finset.mem_erase, Finset.mem_erase] at hv
        simp [hv.1.symm, hur, hv.2.1]
      rw [hrest, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hur, Finset.mem_univ u⟩), hcard_erase]
      omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hsum_r,
      Finset.sum_congr rfl hsum_ne, Finset.sum_const, smul_eq_mul, hcard_erase]
    rcases Nat.eq_or_lt_of_le hcard with h1 | h2
    · simp [← h1]
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h2
      rw [hk]
      have hk1 : 2 + k - 1 = k + 1 := by omega
      have hk2 : 2 + k - 2 = k := by omega
      rw [hk1, hk2]
      ring
  exact Nat.eq_of_mul_eq_mul_left (by decide) htwo

/-- The Wiener index of the `α`-leaf star graph `starGraph (none : Option α)` equals
`Fintype.card α ^ 2`. -/
theorem wienerIndex_starGraph_option {α : Type*} [Fintype α] :
    (starGraph (none : Option α)).wienerIndex = Fintype.card α ^ 2 := by
  rw [wienerIndex_starGraph, Fintype.card_option, Nat.add_sub_cancel]

private lemma two_mul_sum_fin_sub (n : ℕ) :
    2 * ∑ i : Fin n, (n - i.val) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub]
    have hmul : 2 * (n + 1 + ∑ i : Fin n, (n - i.val)) =
        2 * (n + 1) + 2 * ∑ i : Fin n, (n - i.val) := by ring
    rw [hmul, ih]
    ring

private lemma sum_natAbs_fin (n : ℕ) :
    ∑ u : Fin (n + 1), ∑ v : Fin (n + 1), Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) =
      2 * (n + 2).choose 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hsplit : ∀ u : Fin (n + 1),
        ∑ v : Fin (n + 2), Int.natAbs (((Fin.castSucc u).val : ℤ) - (v.val : ℤ)) =
          (∑ v : Fin (n + 1), Int.natAbs ((u.val : ℤ) - (v.val : ℤ))) +
            ((n + 1) - u.val) := by
      intro u
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      congr 1
      omega
    have hrow :
        ∑ v : Fin (n + 2), Int.natAbs (((Fin.last (n + 1)).val : ℤ) - (v.val : ℤ)) =
          ∑ v : Fin (n + 1), ((n + 1) - v.val) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, Fin.val_castSucc]
      have hself : Int.natAbs (((n + 1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) = 0 := by simp
      rw [hself, add_zero]
      exact Finset.sum_congr rfl fun v _ ↦ by omega
    rw [hrow]
    simp_rw [hsplit, Finset.sum_add_distrib, ih]
    have hsub := two_mul_sum_fin_sub (n + 1)
    have hchoose : 2 * (n + 2).choose 2 = (n + 1) * (n + 2) := by
      rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
      have hdvd : 2 ∣ (n + 2) * (n + 1) := (Nat.even_mul_pred_self (n + 2)).two_dvd
      rw [Nat.mul_div_cancel' hdvd, mul_comm]
    have hsucc : (n + 3).choose 3 = (n + 2).choose 2 + (n + 2).choose 3 :=
      Nat.choose_succ_succ (n + 2) 2
    rw [show n + 1 + 2 = n + 3 from rfl, hsucc, mul_add, hchoose, ← hsub]
    omega

/-- The Wiener index of the `(n + 1)`-vertex path graph `pathGraph (n + 1)` (with `n` edges)
equals `(n + 2).choose 3`. -/
theorem wienerIndex_pathGraph (n : ℕ) :
    (pathGraph (n + 1)).wienerIndex = (n + 2).choose 3 := by
  have hnatDist : ∀ u v : Fin (n + 1),
      (pathGraph (n + 1)).dist u v = Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) := fun u v ↦ by
    rw [dist_pathGraph_eq_natDist, Nat.dist]
    omega
  have htwo : 2 * (pathGraph (n + 1)).wienerIndex = 2 * (n + 2).choose 3 := by
    rw [two_mul_wienerIndex_eq_sum]
    simp_rw [hnatDist]
    exact sum_natAbs_fin n
  exact Nat.eq_of_mul_eq_mul_left (by decide) htwo

end TreeCut

/-! ### 3. Self-Centered Graphs -/

section SelfCentered

variable {V W : Type*}

/-- A simple graph `G` is `d`-*self-centered* if every vertex has eccentricity `d`. -/
def IsSelfCentered (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ u : V, G.eccent u = d

/-- Definitional unfolding of `SimpleGraph.IsSelfCentered`. -/
theorem isSelfCentered_def (G : SimpleGraph V) (d : ℕ) :
    G.IsSelfCentered d = ∀ u : V, G.eccent u = d := rfl

/-- Equivalences characterizing `SimpleGraph.IsSelfCentered` via vertex eccentricities. -/
@[simp, grind =]
theorem isSelfCentered_iff (G : SimpleGraph V) (d : ℕ) :
    G.IsSelfCentered d ↔ ∀ u : V, G.eccent u = d := Iff.rfl

/-- Graph isomorphisms preserve `SimpleGraph.IsSelfCentered`. -/
theorem Iso.isSelfCentered_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (d : ℕ) :
    G.IsSelfCentered d ↔ H.IsSelfCentered d := by
  simp only [SimpleGraph.isSelfCentered_iff]
  refine ⟨fun h w ↦ ?_, fun h u ↦ ?_⟩
  · have he := e.eccent_eq (e.symm w)
    rw [e.apply_symm_apply] at he
    rw [he, h]
  · rw [← e.eccent_eq u, h]

/-- Every vertex in a `d`-self-centered graph has eccentricity `d`. -/
theorem IsSelfCentered.eccent_eq {G : SimpleGraph V} {d : ℕ} (h : G.IsSelfCentered d) (u : V) :
    G.eccent u = d := h u

/-- On a nonempty vertex type, a `d`-self-centered graph has radius `d`. -/
theorem IsSelfCentered.radius_eq [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSelfCentered d) : G.radius = d := by
  simp [radius, h.eccent_eq]

/-- On a nonempty vertex type, a `d`-self-centered graph has extended diameter `d`. -/
theorem IsSelfCentered.ediam_eq [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSelfCentered d) : G.ediam = d := by
  simp [ediam, h.eccent_eq]

/-- On a nonempty vertex type, a `d`-self-centered graph has `ℕ`-valued diameter `d`. -/
theorem IsSelfCentered.diam_eq [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSelfCentered d) : G.diam = d := by
  rw [diam, h.ediam_eq, ENat.toNat_natCast]

/-- Every `d`-self-centered graph on a nonempty vertex type is connected. -/
theorem IsSelfCentered.connected [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (h : G.IsSelfCentered d) : G.Connected :=
  G.connected_of_ediam_ne_top (by rw [h.ediam_eq]; exact ENat.natCast_ne_top d)

/-- On a nonempty vertex type, `G` is `d`-self-centered if and only if both its radius and extended
diameter equal `d`. -/
theorem isSelfCentered_iff_radius_eq_and_ediam_eq [Nonempty V] {G : SimpleGraph V} {d : ℕ} :
    G.IsSelfCentered d ↔ G.radius = d ∧ G.ediam = d :=
  ⟨fun h ↦ ⟨h.radius_eq, h.ediam_eq⟩, fun ⟨hr, hed⟩ u ↦
    le_antisymm ((G.eccent_le_ediam (u := u)).trans_eq hed) (hr ▸ G.radius_le_eccent (u := u))⟩

/-- On a nontrivial vertex type, the complete graph `⊤` is `1`-self-centered. -/
theorem isSelfCentered_top [Nontrivial V] : (⊤ : SimpleGraph V).IsSelfCentered 1 :=
  fun _ ↦ by simp

/-- When both parts are nontrivial, `completeBipartiteGraph α β` is `2`-self-centered. -/
theorem isSelfCentered_completeBipartiteGraph {α β : Type*} [Nontrivial α] [Nontrivial β] :
    (completeBipartiteGraph α β).IsSelfCentered 2 :=
  fun v ↦ eccent_completeBipartiteGraph v

/-- Every cycle graph `cycleGraph n` is `(n / 2)`-self-centered. -/
theorem isSelfCentered_cycleGraph (n : ℕ) : (cycleGraph n).IsSelfCentered (n / 2) :=
  fun i ↦ eccent_cycleGraph i

end SelfCentered

/-! ### 4. Degree-Transmission Bounds and Bipartite Radius-1 Stars -/

section BoundsAndStars

variable {V : Type*} {G : SimpleGraph V}

private lemma transmission_eq_degree_add_sum_nonneighbors [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    G.transmission v =
      G.degree v + ∑ u ∈ (Finset.univ.erase v) \ G.neighborFinset v, G.dist v u := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hsplit : Finset.univ.erase v =
      G.neighborFinset v ∪ ((Finset.univ.erase v) \ G.neighborFinset v) :=
    (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint (G.neighborFinset v) ((Finset.univ.erase v) \ G.neighborFinset v) :=
    disjoint_sdiff_self_right
  rw [transmission_def, ← Finset.add_sum_erase Finset.univ (fun u ↦ G.dist v u) (Finset.mem_univ v),
    dist_self, zero_add]
  conv_lhs => rw [hsplit, Finset.sum_union hdisj]
  have hdeg : ∑ u ∈ G.neighborFinset v, G.dist v u = G.degree v := by
    have h1 : ∀ u ∈ G.neighborFinset v, G.dist v u = 1 := fun u hu ↦
      dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset v u).mp hu)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one,
      card_neighborFinset_eq_degree]
  rw [hdeg]

private lemma card_neighborFinset_add_nonneighbors [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (v : V) :
    G.degree v + #((Finset.univ.erase v) \ G.neighborFinset v) = Fintype.card V - 1 := by
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
    Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne.symm, Finset.mem_univ w⟩
  have hcard : #(Finset.univ.erase v) = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  rw [← hcard, ← card_neighborFinset_eq_degree, Finset.card_sdiff_of_subset hsub]
  have hle : #(G.neighborFinset v) ≤ #(Finset.univ.erase v) := Finset.card_le_card hsub
  omega

/-- **Vertex degree-transmission lower bound (additive form)**: in any connected finite simple
graph `G`, every vertex `v` satisfies `2 * (|V| - 1) ≤ G.transmission v + G.degree v`. -/
theorem Connected.two_mul_card_sub_one_le_transmission_add_degree [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    2 * (Fintype.card V - 1) ≤ G.transmission v + G.degree v := by
  classical
  let R := (Finset.univ.erase v) \ G.neighborFinset v
  have htr := transmission_eq_degree_add_sum_nonneighbors (G := G) v
  have hcard := card_neighborFinset_add_nonneighbors (G := G) v
  have hsum : 2 * #R ≤ ∑ u ∈ R, G.dist v u := by
    calc 2 * #R = ∑ _u ∈ R, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ R, G.dist v u := by
        refine Finset.sum_le_sum fun u hu ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hu
        exact hG.one_lt_dist_of_ne_of_not_adj hu.1.1.symm hu.2
  change G.transmission v = G.degree v + ∑ u ∈ R, G.dist v u at htr
  change G.degree v + #R = Fintype.card V - 1 at hcard
  omega

/-- **Vertex degree-transmission lower bound**: in any connected finite simple graph `G`, every
vertex `v` satisfies `2 * (|V| - 1) - G.degree v ≤ G.transmission v`. -/
theorem Connected.two_mul_card_sub_two_sub_degree_le_transmission [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) :
    2 * (Fintype.card V - 1) - G.degree v ≤ G.transmission v :=
  Nat.sub_le_of_le_add (hG.two_mul_card_sub_one_le_transmission_add_degree v)

/-- Equality holds in `SimpleGraph.Connected.two_mul_card_sub_two_sub_degree_le_transmission` at a
vertex `v` if and only if `G.eccent v ≤ 2`. -/
theorem Connected.transmission_eq_two_mul_card_sub_two_sub_degree_iff [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    G.transmission v = 2 * (Fintype.card V - 1) - G.degree v ↔ G.eccent v ≤ 2 := by
  classical
  let R := (Finset.univ.erase v) \ G.neighborFinset v
  have htr : G.transmission v = G.degree v + ∑ u ∈ R, G.dist v u :=
    transmission_eq_degree_add_sum_nonneighbors v
  have hcard : G.degree v + #R = Fintype.card V - 1 := card_neighborFinset_add_nonneighbors v
  have hdeg_le : G.degree v ≤ 2 * (Fintype.card V - 1) := by omega
  have hge : ∀ u ∈ R, 2 ≤ G.dist v u := fun u hu ↦ by
    rw [Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset] at hu
    exact hG.one_lt_dist_of_ne_of_not_adj hu.1.1.symm hu.2
  have hR_eq : (G.transmission v = 2 * (Fintype.card V - 1) - G.degree v) ↔
      (∑ u ∈ R, G.dist v u = ∑ _u ∈ R, 2) := by
    rw [htr, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  rw [hR_eq, eq_comm, Finset.sum_eq_sum_iff_of_le hge, eccent_le_iff]
  constructor
  · intro h u
    rw [← (hG v u).coe_dist_eq_edist]
    have hle : G.dist v u ≤ 2 := by
      rcases eq_or_ne u v with rfl | huv
      · simp
      · by_cases hadj : G.Adj v u
        · rw [dist_eq_one_iff_adj.mpr hadj]; decide
        · have huR : u ∈ R := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩, (G.mem_neighborFinset v u).not.mpr hadj⟩
          exact (h u huR).symm.le
    exact_mod_cast hle
  · intro h u hu
    have hle : G.dist v u ≤ 2 := by
      have hu' := h u
      rw [← (hG v u).coe_dist_eq_edist] at hu'
      exact_mod_cast hu'
    exact le_antisymm (hge u hu) hle

/-- **Wiener-edge lower bound**: in any connected finite simple graph `G`,
`|V| * (|V| - 1) ≤ G.wienerIndex + #G.edgeFinset`. -/
theorem Connected.card_mul_pred_le_wienerIndex_add_card_edgeFinset [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) ≤ G.wienerIndex + #G.edgeFinset := by
  have hsum : ∑ _v : V, (2 * (Fintype.card V - 1)) ≤ ∑ v : V, (G.transmission v + G.degree v) :=
    Finset.sum_le_sum fun v _ ↦ hG.two_mul_card_sub_one_le_transmission_add_degree v
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← G.two_mul_wienerIndex, G.sum_degrees_eq_twice_card_edges] at hsum
  have hring : Fintype.card V * (2 * (Fintype.card V - 1)) =
      2 * (Fintype.card V * (Fintype.card V - 1)) := by ring
  rw [hring] at hsum
  omega

/-- Equality holds in `SimpleGraph.Connected.card_mul_pred_le_wienerIndex_add_card_edgeFinset` if
and only if `G.ediam ≤ 2`. -/
theorem Connected.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) :
    Fintype.card V * (Fintype.card V - 1) = G.wienerIndex + #G.edgeFinset ↔ G.ediam ≤ 2 := by
  have hle : ∀ v ∈ (Finset.univ : Finset V),
      2 * (Fintype.card V - 1) ≤ G.transmission v + G.degree v :=
    fun v _ ↦ hG.two_mul_card_sub_one_le_transmission_add_degree v
  have hlhs : 2 * (Fintype.card V * (Fintype.card V - 1)) =
      ∑ _v : V, (2 * (Fintype.card V - 1)) := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; ring
  have hrhs : 2 * (G.wienerIndex + #G.edgeFinset) =
      ∑ v : V, (G.transmission v + G.degree v) := by
    rw [Finset.sum_add_distrib, ← G.two_mul_wienerIndex, G.sum_degrees_eq_twice_card_edges]; ring
  have hmul : (Fintype.card V * (Fintype.card V - 1) = G.wienerIndex + #G.edgeFinset) ↔
      (∑ _v : V, (2 * (Fintype.card V - 1)) = ∑ v : V, (G.transmission v + G.degree v)) := by
    rw [← hlhs, ← hrhs]
    omega
  rw [hmul, Finset.sum_eq_sum_iff_of_le hle, ediam_le_iff]
  constructor
  · intro h u v
    have hdeg_le : G.degree u ≤ 2 * (Fintype.card V - 1) := by
      have := G.degree_lt_card_verts u
      omega
    have heq : G.transmission u = 2 * (Fintype.card V - 1) - G.degree u := by
      have := h u (Finset.mem_univ u)
      omega
    exact ((hG.transmission_eq_two_mul_card_sub_two_sub_degree_iff u).mp heq) |>
      (eccent_le_iff u 2).mp <| v
  · intro h v _
    have hecc : G.eccent v ≤ 2 := (eccent_le_iff v 2).mpr fun w ↦ h v w
    have heq := (hG.transmission_eq_two_mul_card_sub_two_sub_degree_iff v).mpr hecc
    have hdeg_le : G.degree v ≤ 2 * (Fintype.card V - 1) := by
      have := G.degree_lt_card_verts v
      omega
    omega

/-- In a connected finite simple graph with `(2 : ℕ∞) ≤ G.radius`, equality holds in
`SimpleGraph.Connected.card_mul_pred_le_wienerIndex_add_card_edgeFinset` if and only if `G` is
`2`-self-centered (`G.IsSelfCentered 2`). -/
theorem Connected.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_isSelfCentered [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) (hr : (2 : ℕ∞) ≤ G.radius) :
    Fintype.card V * (Fintype.card V - 1) = G.wienerIndex + #G.edgeFinset ↔
      G.IsSelfCentered 2 := by
  have : Nonempty V := hG.nonempty
  rw [hG.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_ediam_le_two]
  refine ⟨fun hed u ↦ ?_, fun hsc ↦ hsc.ediam_eq.le⟩
  exact le_antisymm (G.eccent_le_ediam.trans hed) (hr.trans G.radius_le_eccent)

/-- Every bipartite simple graph on a nontrivial vertex type of radius `1` is a star graph. -/
theorem IsBipartite.isStar_of_radius_eq_one [Nontrivial V] {G : SimpleGraph V}
    (hbip : G.IsBipartite) (hrad : G.radius = 1) : G.IsStar := by
  obtain ⟨r, hr⟩ := G.exists_eccent_eq_radius
  have huniv : G.IsUniversal r := fun v hrv ↦ (G.eccent_eq_one_iff r).mp (hr.trans hrad) v hrv
  obtain ⟨c⟩ := hbip
  refine isStar_iff_exists_starGraph.mpr ⟨r, ?_⟩
  ext u v
  rw [starGraph_adj]
  refine ⟨fun hadj ↦ ⟨hadj.ne, ?_⟩, fun ⟨hne, hrv⟩ ↦ ?_⟩
  · by_contra hno
    push Not at hno
    have hcu : c u ≠ c r := (c.valid (huniv hno.1.symm)).symm
    have hcv : c v ≠ c r := (c.valid (huniv hno.2.symm)).symm
    have hcuv : c u ≠ c v := c.valid hadj
    generalize c r = cr at hcu hcv
    generalize c u = cu at hcu hcuv
    generalize c v = cv at hcv hcuv
    fin_cases cr <;> fin_cases cu <;> fin_cases cv <;> simp_all
  · rcases hrv with rfl | rfl
    · exact huniv hne
    · exact (huniv hne.symm).symm

/-- On a nontrivial vertex type, a simple graph is a star if and only if it is bipartite and has
radius `1`. -/
theorem isStar_iff_isBipartite_and_radius_eq_one [Nontrivial V] {G : SimpleGraph V} :
    G.IsStar ↔ G.IsBipartite ∧ G.radius = 1 :=
  ⟨fun h ↦ ⟨h.isBipartite, h.radius_eq_one⟩, fun ⟨hbip, hrad⟩ ↦ hbip.isStar_of_radius_eq_one hrad⟩

end BoundsAndStars

/-! ### 5. Concrete Witnesses and Sharpness -/

section Witnesses

/-- Concrete witness: the `3`-leaf star graph `starGraph (none : Option (Fin 3))` has Wiener index
`9`. -/
theorem wienerIndex_starGraph_fin_three :
    (starGraph (none : Option (Fin 3))).wienerIndex = 9 := by
  rw [wienerIndex_starGraph_option]
  decide

/-- Concrete witness: the `4`-vertex path graph `pathGraph 4` has Wiener index `10`. -/
theorem wienerIndex_pathGraph_four : (pathGraph 4).wienerIndex = 10 := by
  rw [wienerIndex_pathGraph 3]
  decide

/-- Concrete `[Nontrivial]` equality witness for `SimpleGraph.IsSelfCentered 2` and the
Wiener-edge bound: `completeBipartiteGraph (Fin 2) (Fin 3)` is `2`-self-centered, has Wiener index
`14` and `6` edges, and attains `5 * 4 = 14 + 6`. -/
theorem isSelfCentered_completeBipartiteGraph_two_three_witness
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 3)).Adj] :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    Nontrivial (Fin 2 ⊕ Fin 3) ∧
      G.IsSelfCentered 2 ∧
      G.wienerIndex = 14 ∧
      #G.edgeFinset = 6 ∧
      Fintype.card (Fin 2 ⊕ Fin 3) * (Fintype.card (Fin 2 ⊕ Fin 3) - 1) =
        G.wienerIndex + #G.edgeFinset := by
  intro G
  have hsc : G.IsSelfCentered 2 := isSelfCentered_completeBipartiteGraph
  have hw : G.wienerIndex = 14 := by
    rw [wienerIndex_completeBipartiteGraph]
    decide
  have he : #G.edgeFinset = 6 := by
    rw [card_edgeFinset_completeBipartiteGraph]
    decide
  have hcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
  refine ⟨inferInstance, hsc, hw, he, ?_⟩
  rw [hcard, hw, he]

/-- Sharpness witness for `(2 : ℕ∞) ≤ G.radius` in
`SimpleGraph.Connected.card_mul_pred_eq_wienerIndex_add_card_edgeFinset_iff_isSelfCentered`:
`(⊤ : SimpleGraph (Fin 3))` satisfies `3 * 2 = 6 = wienerIndex + #edgeFinset` and
`IsSelfCentered 1`, yet has `radius = 1` and `¬ IsSelfCentered 2`. -/
theorem not_isSelfCentered_two_completeGraph_fin_three_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    Nontrivial (Fin 3) ∧
      G.IsSelfCentered 1 ∧
      ¬ G.IsSelfCentered 2 ∧
      G.radius = 1 ∧
      G.wienerIndex = 3 ∧
      #G.edgeFinset = 3 ∧
      Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) = G.wienerIndex + #G.edgeFinset := by
  intro G
  have hsc1 : G.IsSelfCentered 1 := isSelfCentered_top
  have hnot2 : ¬ G.IsSelfCentered 2 := fun h ↦ by
    have h0 := h 0
    simp [G] at h0
  have hrad : G.radius = 1 := hsc1.radius_eq
  have hw : G.wienerIndex = 3 := by
    rw [wienerIndex_top]
    decide
  have he : #G.edgeFinset = 3 := by
    rw [card_edgeFinset_top_eq_card_choose_two]
    decide
  have hcard : Fintype.card (Fin 3) = 3 := by decide
  refine ⟨inferInstance, hsc1, hnot2, hrad, hw, he, ?_⟩
  rw [hcard, hw, he]

/-- Strict-inequality witness for the Wiener-edge bound: `pathGraph 4` has `wienerIndex = 10`,
`3` edges, `4 * 3 = 12 < 10 + 3`, `ediam = 3`, and `¬ (pathGraph 4).IsSelfCentered 2`. -/
theorem wienerIndex_pathGraph_four_witness :
    let G := pathGraph 4
    Nontrivial (Fin 4) ∧
      G.wienerIndex = 10 ∧
      #G.edgeFinset = 3 ∧
      Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) < G.wienerIndex + #G.edgeFinset ∧
      G.ediam = 3 ∧
      ¬ G.IsSelfCentered 2 := by
  intro G
  have hw : G.wienerIndex = 10 := wienerIndex_pathGraph_four
  have he : #G.edgeFinset = 3 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : ∑ v : Fin 4, G.degree v = 6 := by
      have hsub : ∀ v : Fin 4, G.degree v = #(Finset.univ.filter fun w : Fin 4 ↦ G.Adj v w) :=
        fun v ↦ by rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      simp_rw [hsub]
      decide
    omega
  have hed : G.ediam = 3 := by
    refine le_antisymm (ediam_le_iff.mpr fun u v ↦ ?_) ?_
    · refine le_trans (G.edist_le_eccent (u := u) (v := v)) ?_
      dsimp only [G]
      rw [eccent_pathGraph]
      norm_cast
      omega
    · calc (3 : ℕ∞) = (pathGraph 4).eccent 0 := by simp [eccent_pathGraph]
        _ ≤ G.ediam := G.eccent_le_ediam
  have hnot2 : ¬ G.IsSelfCentered 2 := fun h ↦ by
    have h0 := h 0
    simp [G, eccent_pathGraph] at h0
  have hcard : Fintype.card (Fin 4) = 4 := by decide
  refine ⟨inferInstance, hw, he, ?_, hed, hnot2⟩
  rw [hcard, hw, he]
  decide

/-- Positive and hypothesis-sharpness witnesses for
`SimpleGraph.IsBipartite.isStar_of_radius_eq_one`: `starGraph (0 : Fin 3)` is bipartite of
radius `1` and hence a star, `(⊤ : SimpleGraph (Fin 3))` has radius `1` but is neither bipartite
nor a star, and `cycleGraph 4` is bipartite of radius `2` and not a star. -/
theorem isBipartite_radius_one_star_witnesses :
    ((starGraph (0 : Fin 3)).IsBipartite ∧ (starGraph (0 : Fin 3)).radius = 1 ∧
      (starGraph (0 : Fin 3)).IsStar) ∧
      ((⊤ : SimpleGraph (Fin 3)).radius = 1 ∧ ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite ∧
        ¬ (⊤ : SimpleGraph (Fin 3)).IsStar) ∧
      ((cycleGraph 4).IsBipartite ∧ (cycleGraph 4).radius = 2 ∧ ¬ (cycleGraph 4).IsStar) := by
  have hstar_bip : (starGraph (0 : Fin 3)).IsBipartite := IsBipartite.starGraph (0 : Fin 3)
  have hstar_rad : (starGraph (0 : Fin 3)).radius = 1 :=
    (isStar_starGraph (0 : Fin 3)).radius_eq_one
  have hstar : (starGraph (0 : Fin 3)).IsStar :=
    hstar_bip.isStar_of_radius_eq_one hstar_rad
  have htop_rad : (⊤ : SimpleGraph (Fin 3)).radius = 1 := radius_top_eq_one
  have htop_nbip : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
    rintro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h02 : c 0 ≠ c 2 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    generalize c 0 = a at h01 h02
    generalize c 1 = b at h01 h12
    generalize c 2 = d at h02 h12
    fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
  have htop_nstar : ¬ (⊤ : SimpleGraph (Fin 3)).IsStar :=
    fun h ↦ htop_nbip h.isBipartite
  have hcyc_bip : (cycleGraph 4).IsBipartite :=
    ⟨Coloring.mk (fun i ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)⟩
  have hcyc_rad : (cycleGraph 4).radius = 2 := by
    simpa using radius_cycleGraph (n := 4) (by decide)
  exact ⟨⟨hstar_bip, hstar_rad, hstar⟩, ⟨htop_rad, htop_nbip, htop_nstar⟩,
    ⟨hcyc_bip, hcyc_rad, not_isStar_cycleGraph_four⟩⟩

end Witnesses

end SimpleGraph
