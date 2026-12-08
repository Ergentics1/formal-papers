/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SimpleGraph.FeedbackVertexSet
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Tactic.FinCases

/-!
# Total Dominating Sets, Total Domination Number, and Coupon Colorings

Reusable foundations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for
total dominating sets (`PaperLib.SimpleGraph.IsTotalDominatingSet`), the total domination number
$\gamma_t(G)$ (`PaperLib.SimpleGraph.totalDominationNumber`), general domination comparisons
($\gamma(G) \le \gamma_t(G) \le 2\gamma(G)$), disjoint-union and indexed-union additivity, exact
evaluations on complete and star graphs, the local coupon property
(`PaperLib.SimpleGraph.HasCouponProperty`), $k$-coupon colorings
(`PaperLib.SimpleGraph.IsCouponColoring`, `PaperLib.SimpleGraph.HasCouponColoring`), the coupon
coloring number $\chi_c(G)$ (`PaperLib.SimpleGraph.couponColoringNumber`), total-domination
partition equivalences for $2$-coupon colorings, bipartite double cover invariance, and exact
characterizations for cycle graphs and complete graphs on canonical `Mathlib` `SimpleGraph`
carriers.

## Main definitions

- `PaperLib.SimpleGraph.IsTotalDominatingSet`: predicate that every vertex has a neighbor in `S`.
- `PaperLib.SimpleGraph.totalDominationNumber`: minimum cardinality $\gamma_t(G)$ of a total
  dominating set of a finite graph `G` (defaulting to `0` when an isolated vertex exists).
- `PaperLib.SimpleGraph.HasCouponProperty`: local rainbow-neighborhood property at a vertex `v`.
- `PaperLib.SimpleGraph.IsCouponColoring`: vertex coloring in which every vertex has the coupon
  property.
- `PaperLib.SimpleGraph.HasCouponColoring`: existence of a `k`-coupon coloring on a nonempty
  graph.
- `PaperLib.SimpleGraph.couponColoringNumber`: coupon coloring number $\chi_c(G)$ as a supremum in
  `ℕ`.

## Main results

- **Total dominating sets**: `PaperLib.SimpleGraph.isTotalDominatingSet_def`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_iff`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_empty_iff`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_univ_iff`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_iff_setNeighborSet_eq_univ`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_coe_iff_finsetNeighborFinset_eq_univ`,
  `PaperLib.SimpleGraph.IsTotalDominatingSet.nonempty`,
  `PaperLib.SimpleGraph.IsTotalDominatingSet.hasNoIsolatedVertices`,
  `PaperLib.SimpleGraph.IsTotalDominatingSet.isDominatingSet`,
  `PaperLib.SimpleGraph.IsTotalDominatingSet.mono`,
  `PaperLib.SimpleGraph.IsTotalDominatingSet.of_le`,
  `PaperLib.SimpleGraph.Iso.isTotalDominatingSet_image_iff`,
  `PaperLib.SimpleGraph.decidableIsTotalDominatingSetCoe`,
  `PaperLib.SimpleGraph.exists_isTotalDominatingSet_nontrivial`,
  `PaperLib.SimpleGraph.exists_not_isTotalDominatingSet_nontrivial`.
- **Isolated-vertex-free helpers**: `PaperLib.SimpleGraph.HasNoIsolatedVertices.of_le`,
  `PaperLib.SimpleGraph.Iso.hasNoIsolatedVertices_iff`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.top`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.starGraph`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.connected`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.sum`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.sigmaGraph`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.toSimpleGraph`,
  `PaperLib.SimpleGraph.hasNoIsolatedVertices_iff_one_le_minDegree`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.one_le_maxDegree`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.nontrivial_of_nonempty`,
  `PaperLib.SimpleGraph.HasNoIsolatedVertices.nontrivial_connectedComponent`.
- **Total domination number, unions & families**:
  `PaperLib.SimpleGraph.totalDominationNumber_def`,
  `PaperLib.SimpleGraph.exists_isTotalDominatingSet_card_eq_totalDominationNumber`,
  `PaperLib.SimpleGraph.totalDominationNumber_le_of_isTotalDominatingSet`,
  `PaperLib.SimpleGraph.totalDominationNumber_le_card`,
  `PaperLib.SimpleGraph.two_le_totalDominationNumber_of_nonempty`,
  `PaperLib.SimpleGraph.dominationNumber_le_totalDominationNumber`,
  `PaperLib.SimpleGraph.totalDominationNumber_le_two_mul_dominationNumber`,
  `PaperLib.SimpleGraph.totalDominationNumber_of_isEmpty`,
  `PaperLib.SimpleGraph.Iso.totalDominationNumber_eq`,
  `PaperLib.SimpleGraph.totalDominationNumber_le_of_le`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_sum_iff`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_sum_disjSum_iff`,
  `PaperLib.SimpleGraph.totalDominationNumber_sum`,
  `PaperLib.SimpleGraph.isTotalDominatingSet_sigmaGraph_iff`,
  `PaperLib.SimpleGraph.totalDominationNumber_sigmaGraph`,
  `PaperLib.SimpleGraph.totalDominationNumber_top`,
  `PaperLib.SimpleGraph.totalDominationNumber_starGraph`,
  `PaperLib.SimpleGraph.totalDominationNumber_top_fin_two`,
  `PaperLib.SimpleGraph.totalDominationNumber_starGraph_fin_four`.
- **Coupon property & coupon colorings**: `PaperLib.SimpleGraph.hasCouponProperty_def`,
  `PaperLib.SimpleGraph.hasCouponProperty_iff`,
  `PaperLib.SimpleGraph.hasCouponProperty_iff_image_neighborSet`,
  `PaperLib.SimpleGraph.HasCouponProperty.mono`,
  `PaperLib.SimpleGraph.hasCouponProperty_congr_neighborSet`,
  `PaperLib.SimpleGraph.HasCouponProperty.comp_surjective`,
  `PaperLib.SimpleGraph.HasCouponProperty.card_le_degree`,
  `PaperLib.SimpleGraph.decidableHasCouponProperty`,
  `PaperLib.SimpleGraph.isCouponColoring_def`,
  `PaperLib.SimpleGraph.isCouponColoring_iff`,
  `PaperLib.SimpleGraph.isCouponColoring_iff_forall_isTotalDominatingSet`,
  `PaperLib.SimpleGraph.IsCouponColoring.mono`,
  `PaperLib.SimpleGraph.IsCouponColoring.comp_surjective`,
  `PaperLib.SimpleGraph.IsCouponColoring.hasNoIsolatedVertices`,
  `PaperLib.SimpleGraph.IsCouponColoring.card_le_degree`,
  `PaperLib.SimpleGraph.Iso.isCouponColoring_comp_symm_iff`,
  `PaperLib.SimpleGraph.decidableIsCouponColoring`.
- **Coupon-colorability & coupon coloring number**:
  `PaperLib.SimpleGraph.hasCouponColoring_def`, `PaperLib.SimpleGraph.hasCouponColoring_iff`,
  `PaperLib.SimpleGraph.HasCouponColoring.nonempty`,
  `PaperLib.SimpleGraph.not_hasCouponColoring_of_isEmpty`,
  `PaperLib.SimpleGraph.not_hasCouponColoring_zero`,
  `PaperLib.SimpleGraph.HasCouponColoring.hasNoIsolatedVertices`,
  `PaperLib.SimpleGraph.HasCouponColoring.mono_graph`,
  `PaperLib.SimpleGraph.HasCouponColoring.anti_colors`,
  `PaperLib.SimpleGraph.Iso.hasCouponColoring_iff`,
  `PaperLib.SimpleGraph.hasCouponColoring_one_iff`,
  `PaperLib.SimpleGraph.HasCouponColoring.le_degree`,
  `PaperLib.SimpleGraph.HasCouponColoring.le_minDegree`,
  `PaperLib.SimpleGraph.couponColoringNumber_def`,
  `PaperLib.SimpleGraph.bddAbove_hasCouponColoring_set`,
  `PaperLib.SimpleGraph.le_couponColoringNumber`,
  `PaperLib.SimpleGraph.couponColoringNumber_le_degree`,
  `PaperLib.SimpleGraph.couponColoringNumber_le_minDegree`,
  `PaperLib.SimpleGraph.couponColoringNumber_eq_zero_of_isEmpty`,
  `PaperLib.SimpleGraph.one_le_couponColoringNumber_iff`,
  `PaperLib.SimpleGraph.couponColoringNumber_eq_zero_iff`,
  `PaperLib.SimpleGraph.hasCouponColoring_of_le_couponColoringNumber`,
  `PaperLib.SimpleGraph.couponColoringNumber_mono`,
  `PaperLib.SimpleGraph.Iso.couponColoringNumber_eq`,
  `PaperLib.SimpleGraph.couponColoringNumber_bot`.
- **Two-coupon equivalences, double covers, cycles & complete graphs**:
  `PaperLib.SimpleGraph.hasCouponColoring_two_iff_exists_partition_isTotalDominatingSet`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_iff_exists_disjoint_isTotalDominatingSet`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_iff_partition_of_nonempty`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_iff_disjoint_of_nonempty`,
  `PaperLib.SimpleGraph.IsCouponColoring.bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.IsCouponColoring.of_bipartiteDoubleCover_inl`,
  `PaperLib.SimpleGraph.IsCouponColoring.of_bipartiteDoubleCover_inr`,
  `PaperLib.SimpleGraph.hasCouponColoring_bipartiteDoubleCover_iff`,
  `PaperLib.SimpleGraph.couponColoringNumber_bipartiteDoubleCover`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_cycleGraph_iff`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_cycleGraph_four`,
  `PaperLib.SimpleGraph.not_hasCouponColoring_two_cycleGraph_three`,
  `PaperLib.SimpleGraph.couponColoringNumber_cycleGraph`,
  `PaperLib.SimpleGraph.couponColoringNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.couponColoringNumber_cycleGraph_three`,
  `PaperLib.SimpleGraph.couponColoringNumber_top_of_card_le_one`,
  `PaperLib.SimpleGraph.couponColoringNumber_top`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_top_of_four_le`,
  `PaperLib.SimpleGraph.not_hasCouponColoring_two_top_fin_three`,
  `PaperLib.SimpleGraph.couponColoringNumber_top_fin_three`,
  `PaperLib.SimpleGraph.hasCouponColoring_two_top_fin_four`.

## References

- B. Chen, J. H. Kim, M. Tait, and J. Verstraete, *On coupon colorings of graphs*, Discrete
  Applied Mathematics **193** (2015), 94–101, DOI: `10.1016/j.dam.2015.04.026`.
- Y. Shi, M. Wei, J. Yue, and Y. Zhao, *Coupon coloring of some special graphs*, Journal of
  Combinatorial Optimization **33** (2017), no. 1, 156–164, DOI: `10.1007/s10878-015-9942-2`.
- M. A. Henning, *A survey of selected recent results on total domination in graphs*, Discrete
  Mathematics **309** (2009), no. 1, 32–63, DOI: `10.1016/j.disc.2007.12.044`.
- S. Thomassé and A. Yeo, *Total domination of graphs and small transversals of hypergraphs*,
  Combinatorica **27** (2007), no. 4, 473–487, DOI: `10.1007/s00493-007-2020-3`.
- R. C. Laskar, J. Pfaff, S. M. Hedetniemi, and S. T. Hedetniemi, *On the algorithmic complexity of
  total domination*, SIAM Journal on Algebraic and Discrete Methods **5** (1984), no. 3, 420–425,
  DOI: `10.1137/0605040`.
- G. Chartrand, L. Lesniak, and P. Zhang, *Graphs & Digraphs*, 6th ed., Chapman and Hall/CRC,
  2015, DOI: `10.1201/b19731`.
- J. A. Bondy and U. S. R. Murty, *Graph Theory*, Graduate Texts in Mathematics **244**, Springer,
  2008, DOI: `10.1007/978-1-84628-970-5`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, 1998,
  DOI: `10.1007/978-1-4612-0619-4`.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Total Dominating Sets -/

section TotalDomination

variable {V W : Type*}

/-- A vertex set `S` is a **total dominating set** of `G` if every vertex of `G` is adjacent to
at least one vertex in `S`. -/
@[expose] def IsTotalDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ v : V, ∃ u ∈ S, G.Adj v u

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTotalDominatingSet`. -/
lemma isTotalDominatingSet_def (G : SimpleGraph V) (S : Set V) :
    IsTotalDominatingSet G S = (∀ v : V, ∃ u ∈ S, G.Adj v u) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsTotalDominatingSet`. -/
@[grind =]
lemma isTotalDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    IsTotalDominatingSet G S ↔ ∀ v : V, ∃ u ∈ S, G.Adj v u := Iff.rfl

/-- The empty set is a total dominating set of `G` iff the vertex type is empty. -/
@[simp]
lemma isTotalDominatingSet_empty_iff (G : SimpleGraph V) :
    IsTotalDominatingSet G ∅ ↔ IsEmpty V :=
  ⟨fun h ↦ ⟨fun v ↦ let ⟨_, hu, _⟩ := h v; False.elim hu⟩, fun _ v ↦ isEmptyElim v⟩

/-- The full vertex set `Set.univ` is a total dominating set of `G` iff `G` has no isolated
vertices. -/
@[simp]
lemma isTotalDominatingSet_univ_iff (G : SimpleGraph V) :
    IsTotalDominatingSet G Set.univ ↔ G.HasNoIsolatedVertices := by
  simp [isTotalDominatingSet_iff, hasNoIsolatedVertices_iff]

/-- A set `S` is total dominating iff its open neighborhood covers the entire vertex set. -/
theorem isTotalDominatingSet_iff_setNeighborSet_eq_univ (G : SimpleGraph V) (S : Set V) :
    IsTotalDominatingSet G S ↔ G.setNeighborSet S = Set.univ := by
  simp only [isTotalDominatingSet_iff, Set.eq_univ_iff_forall, mem_setNeighborSet]
  exact forall_congr' fun v ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ adj_comm G v u

/-- A finset `S` is total dominating iff its open neighborhood finset equals `Finset.univ`. -/
theorem isTotalDominatingSet_coe_iff_finsetNeighborFinset_eq_univ [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    IsTotalDominatingSet G (S : Set V) ↔ G.finsetNeighborFinset S = Finset.univ := by
  rw [isTotalDominatingSet_iff_setNeighborSet_eq_univ, ← coe_finsetNeighborFinset,
    ← Finset.coe_univ, Finset.coe_inj]

/-- Every total dominating set of a nonempty graph is nonempty. -/
lemma IsTotalDominatingSet.nonempty [Nonempty V] {G : SimpleGraph V} {S : Set V}
    (h : IsTotalDominatingSet G S) : S.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, hu, _⟩ := h v
  exact ⟨u, hu⟩

/-- Existence of any total dominating set forces `G` to have no isolated vertices. -/
lemma IsTotalDominatingSet.hasNoIsolatedVertices {G : SimpleGraph V} {S : Set V}
    (hS : IsTotalDominatingSet G S) : G.HasNoIsolatedVertices := fun v ↦
  let ⟨u, _, hadj⟩ := hS v; ⟨u, hadj⟩

/-- Every total dominating set is a dominating set. -/
lemma IsTotalDominatingSet.isDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : IsTotalDominatingSet G S) : G.IsDominatingSet S :=
  isDominatingSet_iff.mpr fun v ↦ Or.inr (hS v)

/-- Any superset of a total dominating set is a total dominating set. -/
lemma IsTotalDominatingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : IsTotalDominatingSet G S) (hST : S ⊆ T) : IsTotalDominatingSet G T := fun v ↦
  let ⟨u, hu, hadj⟩ := hS v; ⟨u, hST hu, hadj⟩

/-- A total dominating set of a spanning subgraph `G ≤ H` is a total dominating set of `H`. -/
lemma IsTotalDominatingSet.of_le {G H : SimpleGraph V} {S : Set V}
    (hS : IsTotalDominatingSet G S) (hGH : G ≤ H) : IsTotalDominatingSet H S := fun v ↦
  let ⟨u, hu, hadj⟩ := hS v; ⟨u, hu, hGH hadj⟩

namespace Iso

/-- Graph isomorphisms preserve total dominating sets under image. -/
lemma isTotalDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) : IsTotalDominatingSet H (e '' S) ↔ IsTotalDominatingSet G S := by
  refine ⟨fun h v ↦ ?_, fun h w ↦ ?_⟩
  · obtain ⟨_, ⟨u, hu, rfl⟩, hadj⟩ := h (e v)
    exact ⟨u, hu, e.map_adj_iff.mp hadj⟩
  · obtain ⟨u, hu, hadj⟩ := h (e.symm w)
    exact ⟨e u, ⟨u, hu, rfl⟩, by simpa using e.map_adj_iff.mpr hadj⟩

end Iso

/-- Decidability of total domination for a finset in a finite decidable graph. -/
instance decidableIsTotalDominatingSetCoe [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (IsTotalDominatingSet G (S : Set V)) :=
  decidable_of_iff' (∀ v : V, ∃ u ∈ S, G.Adj v u) (isTotalDominatingSet_iff G (S : Set V))

/-- Positive witness for `PaperLib.SimpleGraph.IsTotalDominatingSet`: `Set.univ` in `⊤` on a
nontrivial type is total dominating. -/
theorem exists_isTotalDominatingSet_nontrivial [Nontrivial V] :
    ∃ S : Set V, S.Nontrivial ∧ IsTotalDominatingSet (⊤ : SimpleGraph V) S := by
  refine ⟨Set.univ, let ⟨x, y, hxy⟩ := exists_pair_ne V; ⟨x, trivial, y, trivial, hxy⟩, fun v ↦ ?_⟩
  obtain ⟨u, huv⟩ := exists_ne v
  exact ⟨u, Set.mem_univ u, huv.symm⟩

/-- Negative witness for `PaperLib.SimpleGraph.IsTotalDominatingSet`: `∅` is never total dominating
on a nontrivial type. -/
theorem exists_not_isTotalDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, ¬ IsTotalDominatingSet G S :=
  ⟨∅, by simp [not_isEmpty_of_nonempty]⟩

end TotalDomination

/-! ### 2. Isolated-Vertex-Free Graph Properties -/

section HasNoIsolated

variable {V W : Type*}

namespace HasNoIsolatedVertices

/-- Having no isolated vertices is monotone with respect to spanning subgraph inclusion. -/
lemma of_le {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : G.HasNoIsolatedVertices) : H.HasNoIsolatedVertices := fun v ↦
  let ⟨w, hw⟩ := hG v; ⟨w, hle hw⟩

/-- The complete graph on a nontrivial vertex type has no isolated vertices. -/
lemma top [Nontrivial V] : (⊤ : SimpleGraph V).HasNoIsolatedVertices :=
  fun v ↦ let ⟨w, hw⟩ := exists_ne v; ⟨w, hw.symm⟩

/-- A star graph on a nontrivial vertex type has no isolated vertices. -/
lemma starGraph [Nontrivial V] (r : V) :
    (starGraph r).HasNoIsolatedVertices := by
  intro v
  by_cases hv : v = r
  · subst hv; obtain ⟨w, hw⟩ := exists_ne v; exact ⟨w, starGraph_center_adj hw.symm⟩
  · exact ⟨r, starGraph_center_adj' (Ne.symm hv)⟩

/-- Any connected graph on a nontrivial vertex type has no isolated vertices. -/
lemma connected [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) : G.HasNoIsolatedVertices := fun v ↦ by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ hadj _ => exact ⟨u, hadj⟩

/-- The binary disjoint sum of two isolate-free graphs has no isolated vertices. -/
lemma sum {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.HasNoIsolatedVertices) (hH : H.HasNoIsolatedVertices) :
    (G ⊕g H).HasNoIsolatedVertices := by
  rintro (v | w)
  · obtain ⟨u, hu⟩ := hG v; exact ⟨.inl u, sum_adj_inl.mpr hu⟩
  · obtain ⟨u, hu⟩ := hH w; exact ⟨.inr u, sum_adj_inr.mpr hu⟩

/-- Any indexed disjoint union of isolate-free graphs has no isolated vertices. -/
lemma sigmaGraph {ι : Type*} {W : ι → Type*}
    {G : ∀ i, SimpleGraph (W i)} (hG : ∀ i, (G i).HasNoIsolatedVertices) :
    (SimpleGraph.sigmaGraph G).HasNoIsolatedVertices := by
  rintro ⟨i, v⟩
  obtain ⟨u, hu⟩ := hG i v
  exact ⟨⟨i, u⟩, (sigmaGraph_adj_mk_mk G v u).mpr hu⟩

/-- Every connected component of an isolate-free graph has no isolated vertices. -/
lemma toSimpleGraph {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (c : G.ConnectedComponent) :
    c.toSimpleGraph.HasNoIsolatedVertices := by
  rintro ⟨v, hv⟩
  obtain ⟨w, hw⟩ := hG v
  have hcw : G.connectedComponentMk w = c := by
    rw [← hv]; exact (ConnectedComponent.connectedComponentMk_eq_of_adj hw).symm
  exact ⟨⟨w, hcw⟩, (c.toSimpleGraph_adj hv hcw).mpr hw⟩

end HasNoIsolatedVertices

/-- Graph isomorphisms preserve having no isolated vertices. -/
lemma Iso.hasNoIsolatedVertices_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.HasNoIsolatedVertices ↔ H.HasNoIsolatedVertices :=
  ⟨fun h w ↦ let ⟨u, hu⟩ := h (e.symm w); ⟨e u, by simpa using e.map_adj_iff.mpr hu⟩,
   fun h v ↦ let ⟨u, hu⟩ := h (e v); ⟨e.symm u, e.map_adj_iff.mp (by simpa using hu)⟩⟩

/-- A nonempty finite graph has no isolated vertices iff its minimum degree is at least `1`. -/
lemma hasNoIsolatedVertices_iff_one_le_minDegree [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.HasNoIsolatedVertices ↔ 1 ≤ G.minDegree := by
  have h0 : G.minDegree = 0 ↔ ¬ G.HasNoIsolatedVertices := by
    rw [minDegree_eq_zero_iff, hasNoIsolatedVertices_iff]
    simp [IsIsolated]
  exact ⟨fun h ↦ Nat.pos_of_ne_zero (mt h0.mp (not_not.mpr h)),
    fun h ↦ by_contra fun hn ↦ by have := h0.mpr hn; omega⟩

/-- Any nonempty finite graph without isolated vertices has maximum degree at least `1`. -/
lemma HasNoIsolatedVertices.one_le_maxDegree [Fintype V] [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.HasNoIsolatedVertices) : 1 ≤ G.maxDegree :=
  ((hasNoIsolatedVertices_iff_one_le_minDegree G).mp hG).trans G.minDegree_le_maxDegree

/-- Any nonempty graph without isolated vertices has a nontrivial vertex type. -/
lemma HasNoIsolatedVertices.nontrivial_of_nonempty [Nonempty V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : Nontrivial V :=
  let v := Classical.arbitrary V
  let ⟨w, hw⟩ := hG v
  ⟨⟨v, w, hw.ne⟩⟩

/-- Every connected component of a graph without isolated vertices is nontrivial. -/
lemma HasNoIsolatedVertices.nontrivial_connectedComponent {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) (c : G.ConnectedComponent) : Nontrivial c := by
  have : Nonempty c := ⟨⟨c.nonempty_supp.some, c.nonempty_supp.some_mem⟩⟩
  exact HasNoIsolatedVertices.nontrivial_of_nonempty (HasNoIsolatedVertices.toSimpleGraph hG c)

end HasNoIsolated

/-! ### 3. Total Domination Number -/

section TotalDominationNumber

variable {V W : Type*}

/-- The **total domination number** $\gamma_t(G)$ of a finite graph `G`: the minimum cardinality
of a total dominating set in `G`. When `G` has no isolated vertices, `Finset.univ` is total
dominating so the infimum is taken over a nonempty set of natural numbers (note: on nonempty
graphs with an isolated vertex, the set is empty and the `Nat` infimum defaults to `0`). -/
noncomputable def totalDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧ ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = k}

/-- Definitional expansion of `PaperLib.SimpleGraph.totalDominationNumber`. -/
lemma totalDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    totalDominationNumber G =
      sInf {k | ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = k} := by
  rw [totalDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph without isolated vertices admits a total dominating finset achieving its
total domination number. -/
theorem exists_isTotalDominatingSet_card_eq_totalDominationNumber [Fintype V]
    {G : SimpleGraph V} (hG : G.HasNoIsolatedVertices) :
    ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = totalDominationNumber G := by
  rw [totalDominationNumber_def]
  exact Nat.sInf_mem (s := {k | ∃ S : Finset V, IsTotalDominatingSet G (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ,
      (Finset.coe_univ (α := V)).symm ▸ (isTotalDominatingSet_univ_iff G).mpr hG, Finset.card_univ⟩

/-- The total domination number is at most the cardinality of any total dominating finset. -/
lemma totalDominationNumber_le_of_isTotalDominatingSet [Fintype V] {G : SimpleGraph V}
    {S : Finset V} (hS : IsTotalDominatingSet G (S : Set V)) :
    totalDominationNumber G ≤ S.card := by
  rw [totalDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

/-- The total domination number of a finite isolate-free graph is at most `Fintype.card V`. -/
lemma totalDominationNumber_le_card [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : totalDominationNumber G ≤ Fintype.card V :=
  (totalDominationNumber_le_of_isTotalDominatingSet (S := Finset.univ)
    ((Finset.coe_univ (α := V)).symm ▸ (isTotalDominatingSet_univ_iff G).mpr hG)).trans_eq
    Finset.card_univ

/-- Every nonempty finite graph without isolated vertices has $\gamma_t(G) \ge 2$. -/
theorem two_le_totalDominationNumber_of_nonempty [Fintype V] [Nonempty V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : 2 ≤ totalDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  rw [← hcard]
  obtain ⟨u, hu, _⟩ := hS (Classical.arbitrary V)
  obtain ⟨w, hw, huw⟩ := hS u
  exact Finset.one_lt_card.mpr ⟨u, hu, w, hw, huw.ne⟩

/-- The domination number never exceeds the total domination number: $\gamma(G) \le \gamma_t(G)$. -/
theorem dominationNumber_le_totalDominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : G.dominationNumber ≤ totalDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  exact (G.dominationNumber_le_of_isDominatingSet hS.isDominatingSet).trans_eq hcard

/-- The total domination number is at most twice the domination number:
$\gamma_t(G) \le 2 \gamma(G)$. -/
theorem totalDominationNumber_le_two_mul_dominationNumber [Fintype V] {G : SimpleGraph V}
    (hG : G.HasNoIsolatedVertices) : totalDominationNumber G ≤ 2 * G.dominationNumber := by
  classical
  obtain ⟨D, hD, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  choose nbr hnbr using fun v : V ↦ hG v
  let S : Finset V := D ∪ D.image nbr
  have hS : IsTotalDominatingSet G (S : Set V) := by
    intro v
    by_cases hv : v ∈ D
    · exact ⟨nbr v, Finset.mem_coe.mpr (Finset.mem_union_right D
        (Finset.mem_image_of_mem nbr hv)), hnbr v⟩
    · obtain ⟨u, hu, hadj⟩ := (isDominatingSet_iff.mp hD v).resolve_left hv
      exact ⟨u, Finset.mem_coe.mpr (Finset.mem_union_left _ hu), hadj⟩
  have hle : S.card ≤ 2 * D.card := by
    calc S.card ≤ D.card + (D.image nbr).card := Finset.card_union_le D (D.image nbr)
      _ ≤ D.card + D.card := Nat.add_le_add_left Finset.card_image_le D.card
      _ = 2 * D.card := (two_mul D.card).symm
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans (hle.trans_eq (by rw [hcard]))

/-- The total domination number of an empty graph is `0`. -/
@[simp]
lemma totalDominationNumber_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    totalDominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero <|
    (totalDominationNumber_le_card (fun v ↦ isEmptyElim v)).trans_eq Fintype.card_eq_zero

/-- Isomorphic finite graphs have equal total domination numbers. -/
lemma Iso.totalDominationNumber_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) : totalDominationNumber G = totalDominationNumber H := by
  rw [totalDominationNumber_def, totalDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (Iso.isTotalDominatingSet_image_iff e (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (Iso.isTotalDominatingSet_image_iff e.symm (T : Set W)).mpr hT

/-- Total domination number is antitone with respect to spanning subgraph inclusion when the
subgraph has no isolated vertices. -/
lemma totalDominationNumber_le_of_le [Fintype V] {G H : SimpleGraph V} (hle : G ≤ H)
    (hG : G.HasNoIsolatedVertices) : totalDominationNumber H ≤ totalDominationNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
  exact (totalDominationNumber_le_of_isTotalDominatingSet (hS.of_le hle)).trans_eq hcard

end TotalDominationNumber

/-! ### 4. Disjoint Unions and Exact Graph Families -/

section SumAndExact

variable {V W : Type*}

/-- A vertex set `S` is total dominating in `G ⊕g H` iff its left and right preimages are total
dominating in `G` and `H`. -/
theorem isTotalDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) (S : Set (V ⊕ W)) :
    IsTotalDominatingSet (G ⊕g H) S ↔
      IsTotalDominatingSet G (Sum.inl ⁻¹' S) ∧ IsTotalDominatingSet H (Sum.inr ⁻¹' S) := by
  simp only [isTotalDominatingSet_iff]
  refine ⟨fun h ↦ ⟨fun u ↦ ?_, fun w ↦ ?_⟩, fun ⟨hG, hH⟩ x ↦ ?_⟩
  · obtain ⟨y, hy, hadj⟩ := h (.inl u)
    rcases y with v | v
    · exact ⟨v, hy, sum_adj_inl.mp hadj⟩
    · simp at hadj
  · obtain ⟨y, hy, hadj⟩ := h (.inr w)
    rcases y with v | v
    · simp at hadj
    · exact ⟨v, hy, sum_adj_inr.mp hadj⟩
  · rcases x with u | w
    · obtain ⟨v, hv, hadj⟩ := hG u; exact ⟨.inl v, hv, sum_adj_inl.mpr hadj⟩
    · obtain ⟨v, hv, hadj⟩ := hH w; exact ⟨.inr v, hv, sum_adj_inr.mpr hadj⟩

private lemma preimage_inl_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inl ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (s : Set V) := by ext; simp

private lemma preimage_inr_coe_disjSum (s : Finset V) (t : Finset W) :
    Sum.inr ⁻¹' ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) = (t : Set W) := by ext; simp

private lemma preimage_inl_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inl ⁻¹' (S : Set (V ⊕ W)) = (S.toLeft : Set V) := by ext; simp

private lemma preimage_inr_coe_finset (S : Finset (V ⊕ W)) :
    Sum.inr ⁻¹' (S : Set (V ⊕ W)) = (S.toRight : Set W) := by ext; simp

/-- A disjoint-sum finset `s.disjSum t` is total dominating in `G ⊕g H` iff `s` and `t` are total
dominating in `G` and `H`. -/
lemma isTotalDominatingSet_sum_disjSum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Finset V) (t : Finset W) :
    IsTotalDominatingSet (G ⊕g H) ((s.disjSum t : Finset (V ⊕ W)) : Set (V ⊕ W)) ↔
      IsTotalDominatingSet G (s : Set V) ∧ IsTotalDominatingSet H (t : Set W) := by
  rw [isTotalDominatingSet_sum_iff, preimage_inl_coe_disjSum, preimage_inr_coe_disjSum]

/-- The total domination number is additive over binary disjoint sums of isolate-free graphs:
$\gamma_t(G \oplus H) = \gamma_t(G) + \gamma_t(H)$. -/
theorem totalDominationNumber_sum [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (hG : G.HasNoIsolatedVertices) (hH : H.HasNoIsolatedVertices) :
    totalDominationNumber (G ⊕g H) = totalDominationNumber G + totalDominationNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hG
    obtain ⟨S₂, hS₂, hcard₂⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber hH
    have hdom :
        IsTotalDominatingSet (G ⊕g H) ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) :=
      (isTotalDominatingSet_sum_disjSum_iff G H S₁ S₂).mpr ⟨hS₁, hS₂⟩
    exact (totalDominationNumber_le_of_isTotalDominatingSet hdom).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isTotalDominatingSet_card_eq_totalDominationNumber
        (HasNoIsolatedVertices.sum hG hH)
    have hLR := (isTotalDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    rw [preimage_inl_coe_finset, preimage_inr_coe_finset] at hLR
    have h₁ := totalDominationNumber_le_of_isTotalDominatingSet hLR.1
    have h₂ := totalDominationNumber_le_of_isTotalDominatingSet hLR.2
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add h₁ h₂

/-- A vertex set `S` is total dominating in `sigmaGraph G` iff each fiber preimage is total
dominating in `G i`. -/
theorem isTotalDominatingSet_sigmaGraph_iff {ι : Type*} {W : ι → Type*}
    (G : ∀ i, SimpleGraph (W i)) (S : Set (Σ i, W i)) :
    IsTotalDominatingSet (sigmaGraph G) S ↔
      ∀ i, IsTotalDominatingSet (G i) (Sigma.mk i ⁻¹' S) := by
  simp only [isTotalDominatingSet_iff]
  refine ⟨fun h i u ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨⟨j, v⟩, hv, hadj⟩ := h ⟨i, u⟩
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G u v).mp hadj
    exact ⟨v, hv, hadj'⟩
  · rcases x with ⟨i, u⟩
    obtain ⟨v, hv, hadj⟩ := h i u
    exact ⟨⟨i, v⟩, hv, ⟨rfl, hadj⟩⟩

private lemma preimage_sigmaMk_coe_finset {ι : Type*} {W : ι → Type*}
    (S : Finset (Σ i, W i)) (i : ι) :
    Sigma.mk i ⁻¹' (S : Set (Σ i, W i)) =
      ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (W i)) : Set (W i)) := by
  ext; simp

private lemma preimage_sigmaMk_coe_sigma {ι : Type*} [Fintype ι] {W : ι → Type*}
    (f : ∀ i, Finset (W i)) (i : ι) :
    Sigma.mk i ⁻¹' ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) =
      (f i : Set (W i)) := by
  ext; simp

/-- The total domination number is additive over finite indexed disjoint unions of isolate-free
graphs: $\gamma_t(\bigsqcup_i G_i) = \sum_i \gamma_t(G_i)$. -/
theorem totalDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] {G : ∀ i, SimpleGraph (W i)}
    (hG : ∀ i, (G i).HasNoIsolatedVertices) :
    totalDominationNumber (sigmaGraph G) = ∑ i : ι, totalDominationNumber (G i) := by
  refine le_antisymm ?_ ?_
  · classical
    choose f hf hcard using fun i ↦
      exists_isTotalDominatingSet_card_eq_totalDominationNumber (hG i)
    have hdom : IsTotalDominatingSet (sigmaGraph G)
        ((Finset.univ.sigma f : Finset (Σ i, W i)) : Set (Σ i, W i)) :=
      (isTotalDominatingSet_sigmaGraph_iff G _).mpr fun i ↦ by
        rw [preimage_sigmaMk_coe_sigma]; exact hf i
    exact (totalDominationNumber_le_of_isTotalDominatingSet hdom).trans_eq <| by
      simp [Finset.card_sigma, hcard]
  · obtain ⟨S, hS, hcard⟩ :=
      exists_isTotalDominatingSet_card_eq_totalDominationNumber
        (HasNoIsolatedVertices.sigmaGraph hG)
    have hfib := (isTotalDominatingSet_sigmaGraph_iff G (S : Set (Σ i, W i))).mp hS
    have hle : ∀ i, totalDominationNumber (G i) ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi := hfib i
      rw [preimage_sigmaMk_coe_finset] at hi
      exact totalDominationNumber_le_of_isTotalDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, totalDominationNumber (G i)
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = totalDominationNumber (sigmaGraph G) := hcard

/-- The total domination number of any nontrivial complete graph $K_n$ ($n \ge 2$) is `2`. -/
theorem totalDominationNumber_top [Fintype V] [Nontrivial V] :
    totalDominationNumber (⊤ : SimpleGraph V) = 2 := by
  classical
  refine le_antisymm ?_ (two_le_totalDominationNumber_of_nonempty HasNoIsolatedVertices.top)
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hS : IsTotalDominatingSet (⊤ : SimpleGraph V) (({u, v} : Finset V) : Set V) := by
    intro w
    by_cases hwu : w = u
    · exact ⟨v, by simp, by simpa [hwu] using huv⟩
    · exact ⟨u, by simp, by simpa using hwu⟩
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans
    (by rw [Finset.card_pair huv])

/-- The total domination number of any nontrivial star graph $K_{1,t}$ ($t \ge 1$) is `2`. -/
theorem totalDominationNumber_starGraph [Fintype V] [Nontrivial V] (r : V) :
    totalDominationNumber (starGraph r) = 2 := by
  classical
  refine le_antisymm ?_
    (two_le_totalDominationNumber_of_nonempty (HasNoIsolatedVertices.starGraph r))
  obtain ⟨l, hlr⟩ := exists_ne r
  have hS : IsTotalDominatingSet (starGraph r) (({r, l} : Finset V) : Set V) := by
    intro w
    by_cases hwr : w = r
    · exact ⟨l, by simp, by simpa [hwr] using hlr.symm⟩
    · exact ⟨r, by simp, starGraph_center_adj' (Ne.symm hwr)⟩
  exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans
    (by rw [Finset.card_pair hlr.symm])

/-- Concrete witness: $\gamma_t(K_2) = 2$. -/
theorem totalDominationNumber_top_fin_two :
    totalDominationNumber (⊤ : SimpleGraph (Fin 2)) = 2 :=
  totalDominationNumber_top

/-- Concrete witness: $\gamma_t(K_{1,3}) = 2$. -/
theorem totalDominationNumber_starGraph_fin_four :
    totalDominationNumber (starGraph (0 : Fin 4)) = 2 :=
  totalDominationNumber_starGraph 0

end SumAndExact

/-! ### 5. Coupon Property, Coupon Colorings, and Coupon Coloring Number -/

section HasCouponProperty

variable {V α β : Type*}

/-- Vertex `v` has the **coupon property** in `G` under coloring `c : V → α` if every color in
`α` appears among the neighbors of `v`. -/
@[expose] def HasCouponProperty (G : SimpleGraph V) (c : V → α) (v : V) : Prop :=
  ∀ a : α, ∃ w : V, G.Adj v w ∧ c w = a

/-- Definitional expansion of `PaperLib.SimpleGraph.HasCouponProperty`. -/
lemma hasCouponProperty_def (G : SimpleGraph V) (c : V → α) (v : V) :
    HasCouponProperty G c v = (∀ a : α, ∃ w : V, G.Adj v w ∧ c w = a) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasCouponProperty`. -/
@[grind =]
lemma hasCouponProperty_iff (G : SimpleGraph V) (c : V → α) (v : V) :
    HasCouponProperty G c v ↔ ∀ a : α, ∃ w : V, G.Adj v w ∧ c w = a := Iff.rfl

/-- Vertex `v` has the coupon property under `c` iff `c` maps `G.neighborSet v` onto `Set.univ`. -/
theorem hasCouponProperty_iff_image_neighborSet (G : SimpleGraph V) (c : V → α) (v : V) :
    HasCouponProperty G c v ↔ c '' G.neighborSet v = Set.univ := by
  simp only [hasCouponProperty_iff, Set.eq_univ_iff_forall, Set.mem_image, mem_neighborSet]

/-- The coupon property is monotone with respect to spanning subgraph inclusion. -/
theorem HasCouponProperty.mono {G H : SimpleGraph V} (hle : G ≤ H) {c : V → α} {v : V}
    (h : HasCouponProperty G c v) : HasCouponProperty H c v := fun a ↦
  let ⟨w, hadj, hc⟩ := h a
  ⟨w, hle hadj, hc⟩

/-- The coupon property at `v` depends only on the open neighborhood `G.neighborSet v` and the
restriction of the coloring to that neighborhood. -/
theorem hasCouponProperty_congr_neighborSet {G H : SimpleGraph V} {c₁ c₂ : V → α} {v : V}
    (hN : G.neighborSet v = H.neighborSet v) (hc : ∀ w ∈ G.neighborSet v, c₁ w = c₂ w) :
    HasCouponProperty G c₁ v ↔ HasCouponProperty H c₂ v := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨w, hadj, hcw⟩ := h a
    have hwG : w ∈ G.neighborSet v := hadj
    have hwH : w ∈ H.neighborSet v := hN ▸ hwG
    exact ⟨w, hwH, (hc w hwG).symm.trans hcw⟩
  · obtain ⟨w, hadj, hcw⟩ := h a
    have hwH : w ∈ H.neighborSet v := hadj
    have hwG : w ∈ G.neighborSet v := hN.symm ▸ hwH
    exact ⟨w, hwG, (hc w hwG).trans hcw⟩

/-- Post-composing a coloring with a surjective map preserves the coupon property at `v`. -/
theorem HasCouponProperty.comp_surjective {G : SimpleGraph V} {c : V → α} {f : α → β}
    (hf : Function.Surjective f) {v : V} (h : HasCouponProperty G c v) :
    HasCouponProperty G (f ∘ c) v := fun b ↦
  let ⟨a, ha⟩ := hf b
  let ⟨w, hadj, hcw⟩ := h a
  ⟨w, hadj, by simp [hcw, ha]⟩

/-- If `v` has the coupon property under `c : V → α` for a finite color type `α`, then
`Fintype.card α ≤ G.degree v`. -/
theorem HasCouponProperty.card_le_degree {G : SimpleGraph V} [Fintype α] {c : V → α} {v : V}
    [Fintype (G.neighborSet v)] (h : HasCouponProperty G c v) : Fintype.card α ≤ G.degree v := by
  rw [← G.card_neighborSet_eq_degree v]
  refine Fintype.card_le_of_surjective (fun w : G.neighborSet v ↦ c w.1) fun a ↦ ?_
  obtain ⟨w, hadj, hcw⟩ := h a
  exact ⟨⟨w, hadj⟩, hcw⟩

/-- Decidability of the coupon property at a vertex for finite vertex and decidable color types. -/
instance decidableHasCouponProperty [Fintype V] [Fintype α] [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → α) (v : V) : Decidable (HasCouponProperty G c v) :=
  decidable_of_iff' (∀ a : α, ∃ w : V, G.Adj v w ∧ c w = a) (hasCouponProperty_iff G c v)

end HasCouponProperty

section IsCouponColoring

variable {V W α β : Type*}

/-- A coloring `c : V → α` is a **coupon coloring** of `G` if every vertex of `G` has the coupon
property under `c`. -/
@[expose] def IsCouponColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ v : V, HasCouponProperty G c v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCouponColoring`. -/
lemma isCouponColoring_def (G : SimpleGraph V) (c : V → α) :
    IsCouponColoring G c = (∀ v : V, HasCouponProperty G c v) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCouponColoring`. -/
@[grind =]
lemma isCouponColoring_iff (G : SimpleGraph V) (c : V → α) :
    IsCouponColoring G c ↔ ∀ v : V, HasCouponProperty G c v := Iff.rfl

/-- A coloring `c : V → α` is a coupon coloring of `G` iff every color class `c ⁻¹' {a}` is a
total dominating set of `G`. -/
theorem isCouponColoring_iff_forall_isTotalDominatingSet (G : SimpleGraph V) (c : V → α) :
    IsCouponColoring G c ↔ ∀ a : α, IsTotalDominatingSet G (c ⁻¹' {a}) := by
  simp only [isCouponColoring_iff, hasCouponProperty_iff, isTotalDominatingSet_iff,
    Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h a v ↦ let ⟨w, hadj, hcw⟩ := h v a; ⟨w, hcw, hadj⟩,
    fun h v a ↦ let ⟨w, hcw, hadj⟩ := h a v; ⟨w, hadj, hcw⟩⟩

/-- Coupon colorings are monotone with respect to spanning subgraph inclusion. -/
theorem IsCouponColoring.mono {G H : SimpleGraph V} (hle : G ≤ H) {c : V → α}
    (h : IsCouponColoring G c) : IsCouponColoring H c := fun v ↦
  (h v).mono hle

/-- Post-composing a coupon coloring with a surjective map yields a coupon coloring. -/
theorem IsCouponColoring.comp_surjective {G : SimpleGraph V} {c : V → α} {f : α → β}
    (hf : Function.Surjective f) (h : IsCouponColoring G c) : IsCouponColoring G (f ∘ c) :=
  fun v ↦ (h v).comp_surjective hf

/-- Any graph admitting a coupon coloring by a nonempty color type has no isolated vertices. -/
theorem IsCouponColoring.hasNoIsolatedVertices {G : SimpleGraph V} [Nonempty α] {c : V → α}
    (h : IsCouponColoring G c) : G.HasNoIsolatedVertices := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact G.hasNoIsolatedVertices_iff.mpr fun v ↦
    let ⟨w, hadj, _⟩ := h v a
    ⟨w, hadj⟩

/-- For any coupon coloring `c : V → α` with finite color type `α`, `Fintype.card α ≤ G.degree v`
at every locally finite vertex `v`. -/
theorem IsCouponColoring.card_le_degree {G : SimpleGraph V} [Fintype α] {c : V → α}
    (h : IsCouponColoring G c) (v : V) [Fintype (G.neighborSet v)] :
    Fintype.card α ≤ G.degree v :=
  (h v).card_le_degree

namespace Iso

/-- Transporting a coloring along a graph isomorphism `e : G ≃g H` preserves coupon colorings. -/
theorem isCouponColoring_comp_symm_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (c : V → α) : IsCouponColoring H (c ∘ e.symm) ↔ IsCouponColoring G c := by
  refine ⟨fun h v a ↦ ?_, fun h w a ↦ ?_⟩
  · obtain ⟨w, hadj, hcw⟩ := h (e v) a
    exact ⟨e.symm w, by simpa using e.symm.map_adj_iff.mpr hadj, hcw⟩
  · obtain ⟨v, hadj, hcv⟩ := h (e.symm w) a
    exact ⟨e v, by simpa using e.map_adj_iff.mpr hadj, by simpa using hcv⟩

end Iso

/-- Decidability of being a coupon coloring for finite vertex and decidable color types. -/
instance decidableIsCouponColoring [Fintype V] [Fintype α] [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → α) : Decidable (IsCouponColoring G c) :=
  decidable_of_iff' (∀ v : V, HasCouponProperty G c v) (isCouponColoring_iff G c)

end IsCouponColoring

section HasCouponColoring

variable {V W : Type*}

/-- A graph `G` admits a **`k`-coupon coloring** (`HasCouponColoring G k`) if `V` is nonempty
and there exists a coupon coloring `c : V → Fin k` of `G`. -/
@[expose] def HasCouponColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  Nonempty V ∧ ∃ c : V → Fin k, IsCouponColoring G c

/-- Definitional expansion of `PaperLib.SimpleGraph.HasCouponColoring`. -/
lemma hasCouponColoring_def (G : SimpleGraph V) (k : ℕ) :
    HasCouponColoring G k = (Nonempty V ∧ ∃ c : V → Fin k, IsCouponColoring G c) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.HasCouponColoring`. -/
@[grind =]
lemma hasCouponColoring_iff (G : SimpleGraph V) (k : ℕ) :
    HasCouponColoring G k ↔ Nonempty V ∧ ∃ c : V → Fin k, IsCouponColoring G c := Iff.rfl

/-- Any graph satisfying `HasCouponColoring G k` has a nonempty vertex type. -/
lemma HasCouponColoring.nonempty {G : SimpleGraph V} {k : ℕ} (h : HasCouponColoring G k) :
    Nonempty V := h.1

/-- An empty graph admits no `k`-coupon coloring for any `k`. -/
lemma not_hasCouponColoring_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (k : ℕ) :
    ¬ HasCouponColoring G k := fun h ↦
  not_nonempty_iff.mpr ‹IsEmpty V› h.nonempty

/-- No graph admits a `0`-coupon coloring. -/
lemma not_hasCouponColoring_zero (G : SimpleGraph V) : ¬ HasCouponColoring G 0 := by
  rintro ⟨⟨v⟩, c, _⟩
  exact Fin.elim0 (c v)

/-- If `0 < k` and `G` admits a `k`-coupon coloring, then `G` has no isolated vertices. -/
theorem HasCouponColoring.hasNoIsolatedVertices {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (h : HasCouponColoring G k) : G.HasNoIsolatedVertices := by
  have hne : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨_, _, hc⟩ := h
  exact hc.hasNoIsolatedVertices

/-- Coupon-colorability is monotone with respect to spanning subgraph inclusion. -/
theorem HasCouponColoring.mono_graph {G H : SimpleGraph V} (hle : G ≤ H) {k : ℕ}
    (h : HasCouponColoring G k) : HasCouponColoring H k :=
  let ⟨hV, c, hc⟩ := h
  ⟨hV, c, hc.mono hle⟩

/-- Reducing the number of colors (`0 < k₁ ≤ k₂`) preserves `k`-coupon-colorability. -/
theorem HasCouponColoring.anti_colors {G : SimpleGraph V} {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (hle : k₁ ≤ k₂) (h : HasCouponColoring G k₂) : HasCouponColoring G k₁ := by
  obtain ⟨hV, c, hc⟩ := h
  let f : Fin k₂ → Fin k₁ := fun i ↦ if hi : i.val < k₁ then ⟨i.val, hi⟩ else ⟨0, hk₁⟩
  have hf : Function.Surjective f := fun j ↦
    ⟨⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩, by simp [f, j.isLt]⟩
  exact ⟨hV, f ∘ c, hc.comp_surjective hf⟩

/-- Graph isomorphisms preserve and reflect `k`-coupon-colorability. -/
theorem Iso.hasCouponColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : HasCouponColoring G k ↔ HasCouponColoring H k := by
  refine ⟨fun ⟨hV, c, hc⟩ ↦ ⟨hV.map e, c ∘ e.symm, (Iso.isCouponColoring_comp_symm_iff e c).mpr hc⟩,
    fun ⟨hW, c, hc⟩ ↦ ⟨hW.map e.symm, c ∘ e, ?_⟩⟩
  have hiff := Iso.isCouponColoring_comp_symm_iff e.symm c
  simpa using hiff.mpr hc

/-- A graph admits a `1`-coupon coloring iff its vertex type is nonempty and it has no isolated
vertices. -/
theorem hasCouponColoring_one_iff (G : SimpleGraph V) :
    HasCouponColoring G 1 ↔ Nonempty V ∧ G.HasNoIsolatedVertices := by
  refine ⟨fun h ↦ ⟨h.nonempty, h.hasNoIsolatedVertices one_pos⟩, fun ⟨hV, hno⟩ ↦ ?_⟩
  refine ⟨hV, fun _ ↦ 0, fun v a ↦ ?_⟩
  obtain ⟨w, hadj⟩ := hno v
  exact ⟨w, hadj, Subsingleton.elim _ _⟩

/-- If `HasCouponColoring G k`, then `k ≤ G.degree v` at every locally finite vertex `v`. -/
theorem HasCouponColoring.le_degree {G : SimpleGraph V} {k : ℕ} (h : HasCouponColoring G k)
    (v : V) [Fintype (G.neighborSet v)] : k ≤ G.degree v := by
  obtain ⟨_, c, hc⟩ := h
  simpa using hc.card_le_degree v

/-- In a finite graph, any `k`-coupon coloring satisfies `k ≤ G.minDegree`. -/
theorem HasCouponColoring.le_minDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (h : HasCouponColoring G k) : k ≤ G.minDegree := by
  have hV : Nonempty V := h.nonempty
  exact G.le_minDegree_of_forall_le_degree k fun v ↦ h.le_degree v

end HasCouponColoring

section CouponColoringNumber

variable {V W : Type*}

/-- The **coupon coloring number** $\chi_c(G)$ of a graph `G`: the supremum of all `k ≥ 1` for
which `G` admits a `k`-coupon coloring (defaulting to `0` if `G` is empty or has an isolated
vertex). -/
noncomputable def couponColoringNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | 0 < k ∧ HasCouponColoring G k}

/-- Definitional expansion of `PaperLib.SimpleGraph.couponColoringNumber`. -/
lemma couponColoringNumber_def (G : SimpleGraph V) :
    couponColoringNumber G = sSup {k : ℕ | 0 < k ∧ HasCouponColoring G k} := by
  rw [couponColoringNumber]

/-- In any locally finite graph, the set of valid coupon color counts is bounded above. -/
theorem bddAbove_hasCouponColoring_set (G : SimpleGraph V) [G.LocallyFinite] :
    BddAbove {k : ℕ | 0 < k ∧ HasCouponColoring G k} := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun k hk ↦ absurd hk.2 (not_hasCouponColoring_of_isEmpty G k)⟩
  · obtain ⟨v⟩ := hV
    exact ⟨G.degree v, fun _ hk ↦ hk.2.le_degree v⟩

/-- Every positive `k` admitting a `k`-coupon coloring of a locally finite graph `G` satisfies
`k ≤ couponColoringNumber G`. -/
theorem le_couponColoringNumber {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ} (hk : 0 < k)
    (h : HasCouponColoring G k) : k ≤ couponColoringNumber G :=
  le_csSup (bddAbove_hasCouponColoring_set G) ⟨hk, h⟩

/-- In any locally finite graph `G`, `couponColoringNumber G ≤ G.degree v` for every `v`. -/
theorem couponColoringNumber_le_degree (G : SimpleGraph V) [G.LocallyFinite] (v : V) :
    couponColoringNumber G ≤ G.degree v := by
  rw [couponColoringNumber_def]
  exact csSup_le' fun _ hk ↦ hk.2.le_degree v

/-- In any finite graph `G`, `couponColoringNumber G ≤ G.minDegree`. -/
theorem couponColoringNumber_le_minDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    couponColoringNumber G ≤ G.minDegree := by
  rw [couponColoringNumber_def]
  exact csSup_le' fun _ hk ↦ hk.2.le_minDegree

/-- The coupon coloring number of an empty graph is `0`. -/
theorem couponColoringNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    couponColoringNumber G = 0 := by
  have hset : {k : ℕ | 0 < k ∧ HasCouponColoring G k} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun k hk ↦ not_hasCouponColoring_of_isEmpty G k hk.2
  rw [couponColoringNumber_def, hset, csSup_empty]; rfl

/-- For a locally finite graph `G`, `1 ≤ couponColoringNumber G` iff `V` is nonempty and `G` has
no isolated vertices. -/
theorem one_le_couponColoringNumber_iff (G : SimpleGraph V) [G.LocallyFinite] :
    1 ≤ couponColoringNumber G ↔ Nonempty V ∧ G.HasNoIsolatedVertices := by
  refine ⟨fun h1 ↦ ?_,
    fun h ↦ le_couponColoringNumber one_pos ((hasCouponColoring_one_iff G).mpr h)⟩
  have hne : {k : ℕ | 0 < k ∧ HasCouponColoring G k}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : couponColoringNumber G = 0 := by
      rw [couponColoringNumber_def, hempty, csSup_empty]; rfl
    omega
  obtain ⟨hk, hcol⟩ := Nat.sSup_mem hne (bddAbove_hasCouponColoring_set G)
  exact ⟨hcol.nonempty, hcol.hasNoIsolatedVertices hk⟩

/-- For a locally finite graph `G`, `couponColoringNumber G = 0` iff `V` is empty or `G` has an
isolated vertex. -/
theorem couponColoringNumber_eq_zero_iff (G : SimpleGraph V) [G.LocallyFinite] :
    couponColoringNumber G = 0 ↔ IsEmpty V ∨ ¬ G.HasNoIsolatedVertices := by
  have h := (one_le_couponColoringNumber_iff G).not
  rw [Nat.not_le, Nat.lt_one_iff, not_and_or, not_nonempty_iff] at h
  exact h

/-- In a locally finite graph `G`, any positive `k ≤ couponColoringNumber G` admits a `k`-coupon
coloring. -/
theorem hasCouponColoring_of_le_couponColoringNumber {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hk : 0 < k) (hle : k ≤ couponColoringNumber G) : HasCouponColoring G k := by
  have hpos : 0 < couponColoringNumber G := lt_of_lt_of_le hk hle
  have hne : {m : ℕ | 0 < m ∧ HasCouponColoring G m}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h0 : couponColoringNumber G = 0 := by
      rw [couponColoringNumber_def, hempty, csSup_empty]; rfl
    omega
  have hmem := Nat.sSup_mem hne (bddAbove_hasCouponColoring_set G)
  exact hmem.2.anti_colors hk hle

/-- The coupon coloring number is monotone under spanning subgraph inclusion when the supergraph
is locally finite. -/
theorem couponColoringNumber_mono {G H : SimpleGraph V} [H.LocallyFinite] (hle : G ≤ H) :
    couponColoringNumber G ≤ couponColoringNumber H := by
  rw [couponColoringNumber_def]
  exact csSup_le' fun _ hk ↦ le_couponColoringNumber hk.1 (hk.2.mono_graph hle)

/-- Isomorphic graphs have equal coupon coloring numbers. -/
theorem Iso.couponColoringNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    couponColoringNumber G = couponColoringNumber H := by
  rw [couponColoringNumber_def, couponColoringNumber_def]
  congr 1
  ext k
  exact and_congr_right fun _ ↦ Iso.hasCouponColoring_iff e k

/-- The edgeless graph `⊥` has coupon coloring number `0`. -/
theorem couponColoringNumber_bot (V : Type*) : couponColoringNumber (⊥ : SimpleGraph V) = 0 := by
  rw [couponColoringNumber_def]
  refine Nat.eq_zero_of_le_zero (csSup_le' fun k hk ↦ ?_)
  exfalso
  obtain ⟨⟨v⟩, c, hc⟩ := hk.2
  have ha : Fin k := ⟨0, hk.1⟩
  obtain ⟨_, hadj, _⟩ := hc v ha
  exact hadj

end CouponColoringNumber

/-! ### 6. Two-Coupon Colorings and Total Dominating Sets -/

section TwoCouponTFAE

variable {V : Type*}

/-- A graph `G` has a `2`-coupon coloring iff `V` is nonempty and can be partitioned into two
disjoint total dominating sets. -/
theorem hasCouponColoring_two_iff_exists_partition_isTotalDominatingSet (G : SimpleGraph V) :
    HasCouponColoring G 2 ↔
      Nonempty V ∧ ∃ S₀ S₁ : Set V, Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧
        IsTotalDominatingSet G S₀ ∧ IsTotalDominatingSet G S₁ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hV, c, hc⟩
    refine ⟨hV, c ⁻¹' {0}, c ⁻¹' {1}, ?_, ?_, ?_, ?_⟩
    · refine Set.disjoint_left.mpr fun v hv₀ hv₁ ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hv₀ hv₁
      exact absurd (hv₀.symm.trans hv₁) (by decide)
    · ext v
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      match c v with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    · exact (isCouponColoring_iff_forall_isTotalDominatingSet G c).mp hc 0
    · exact (isCouponColoring_iff_forall_isTotalDominatingSet G c).mp hc 1
  · rintro ⟨hV, S₀, S₁, hdisj, huniv, hS₀, hS₁⟩
    classical
    refine ⟨hV, fun v ↦ if v ∈ S₀ then 0 else 1, ?_⟩
    rw [isCouponColoring_iff_forall_isTotalDominatingSet]
    intro a
    fin_cases a
    · convert hS₀ using 1
      ext v
      simp
    · convert hS₁ using 1
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      by_cases hv₀ : v ∈ S₀
      · have hv₁ : v ∉ S₁ := fun hv₁ ↦ Set.disjoint_left.mp hdisj hv₀ hv₁
        simp [hv₀, hv₁]
      · have hv₁ : v ∈ S₁ := (huniv ▸ Set.mem_univ v).resolve_left hv₀
        simp [hv₀, hv₁]

/-- A graph `G` has a `2`-coupon coloring iff `V` is nonempty and admits two disjoint total
dominating sets. -/
theorem hasCouponColoring_two_iff_exists_disjoint_isTotalDominatingSet (G : SimpleGraph V) :
    HasCouponColoring G 2 ↔
      Nonempty V ∧ ∃ S₀ S₁ : Set V, Disjoint S₀ S₁ ∧
        IsTotalDominatingSet G S₀ ∧ IsTotalDominatingSet G S₁ := by
  rw [hasCouponColoring_two_iff_exists_partition_isTotalDominatingSet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨S₀, S₁, hdisj, _, hS₀, hS₁⟩ ↦ ⟨S₀, S₁, hdisj, hS₀, hS₁⟩,
    fun ⟨S₀, S₁, hdisj, hS₀, hS₁⟩ ↦ ?_⟩
  exact ⟨S₀, S₀ᶜ, disjoint_compl_right, Set.union_compl_self S₀, hS₀,
    hS₁.mono hdisj.subset_compl_left⟩

/-- A nonempty graph `G` has a `2`-coupon coloring iff its vertex set partitions into two
disjoint total dominating sets. -/
theorem hasCouponColoring_two_iff_partition_of_nonempty (G : SimpleGraph V) [Nonempty V] :
    HasCouponColoring G 2 ↔
      ∃ S₀ S₁ : Set V, Disjoint S₀ S₁ ∧ S₀ ∪ S₁ = Set.univ ∧
        IsTotalDominatingSet G S₀ ∧ IsTotalDominatingSet G S₁ := by
  rw [hasCouponColoring_two_iff_exists_partition_isTotalDominatingSet]
  exact and_iff_right ‹Nonempty V›

/-- A nonempty graph `G` has a `2`-coupon coloring iff it admits two disjoint total dominating
sets. -/
theorem hasCouponColoring_two_iff_disjoint_of_nonempty (G : SimpleGraph V) [Nonempty V] :
    HasCouponColoring G 2 ↔
      ∃ S₀ S₁ : Set V, Disjoint S₀ S₁ ∧
        IsTotalDominatingSet G S₀ ∧ IsTotalDominatingSet G S₁ := by
  rw [hasCouponColoring_two_iff_exists_disjoint_isTotalDominatingSet]
  exact and_iff_right ‹Nonempty V›

end TwoCouponTFAE

/-! ### 7. Bipartite Double Cover Invariance -/

section BipartiteDoubleCover

variable {V α : Type*}

/-- Lifting a coupon coloring `c : V → α` of `G` identically to both parts gives a coupon coloring
`Sum.elim c c` of `G.bipartiteDoubleCover`. -/
theorem IsCouponColoring.bipartiteDoubleCover {G : SimpleGraph V} {c : V → α}
    (hc : IsCouponColoring G c) : IsCouponColoring G.bipartiteDoubleCover (Sum.elim c c) := by
  rintro (v | v) a <;> obtain ⟨w, hadj, hcw⟩ := hc v a
  · exact ⟨.inr w, hadj, hcw⟩
  · exact ⟨.inl w, hadj, hcw⟩

/-- Restricting a coupon coloring of `G.bipartiteDoubleCover` to the left part `Sum.inl` yields
a coupon coloring of `G`. -/
theorem IsCouponColoring.of_bipartiteDoubleCover_inl {G : SimpleGraph V} {c : V ⊕ V → α}
    (hc : IsCouponColoring G.bipartiteDoubleCover c) : IsCouponColoring G (c ∘ Sum.inl) := by
  intro v a
  obtain ⟨w | w, hadj, hcw⟩ := hc (.inr v) a
  · exact ⟨w, hadj, hcw⟩
  · exact False.elim hadj

/-- Restricting a coupon coloring of `G.bipartiteDoubleCover` to the right part `Sum.inr` yields
a coupon coloring of `G`. -/
theorem IsCouponColoring.of_bipartiteDoubleCover_inr {G : SimpleGraph V} {c : V ⊕ V → α}
    (hc : IsCouponColoring G.bipartiteDoubleCover c) : IsCouponColoring G (c ∘ Sum.inr) := by
  intro v a
  obtain ⟨w | w, hadj, hcw⟩ := hc (.inl v) a
  · exact False.elim hadj
  · exact ⟨w, hadj, hcw⟩

/-- A graph `G` admits a `k`-coupon coloring iff its bipartite double cover
`G.bipartiteDoubleCover` admits a `k`-coupon coloring. -/
@[grind =]
theorem hasCouponColoring_bipartiteDoubleCover_iff (G : SimpleGraph V) (k : ℕ) :
    HasCouponColoring G.bipartiteDoubleCover k ↔ HasCouponColoring G k := by
  refine ⟨fun ⟨hVV, c, hc⟩ ↦ ?_, fun ⟨hV, c, hc⟩ ↦ ?_⟩
  · have hV : Nonempty V := hVV.elim (Sum.elim Nonempty.intro Nonempty.intro)
    exact ⟨hV, c ∘ Sum.inl, hc.of_bipartiteDoubleCover_inl⟩
  · exact ⟨hV.map Sum.inl, Sum.elim c c, hc.bipartiteDoubleCover⟩

/-- The bipartite double cover `G.bipartiteDoubleCover` has the same coupon coloring number as
`G`. -/
@[grind =]
theorem couponColoringNumber_bipartiteDoubleCover (G : SimpleGraph V) :
    couponColoringNumber G.bipartiteDoubleCover = couponColoringNumber G := by
  rw [couponColoringNumber_def, couponColoringNumber_def]
  congr 1
  ext k
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hasCouponColoring_bipartiteDoubleCover_iff]

end BipartiteDoubleCover

/-! ### 8. Exact Cycle and Complete-Graph Characterizations -/

section CyclesAndComplete

private lemma isCouponColoring_cycleGraph_two_iff {m : ℕ} (c : Fin (m + 3) → Fin 2) :
    IsCouponColoring (cycleGraph (m + 3)) c ↔ ∀ u : Fin (m + 3), c u ≠ c (u + 2) := by
  have hneigh : ∀ v : Fin (m + 3),
      HasCouponProperty (cycleGraph (m + 3)) c v ↔ c (v - 1) ≠ c (v + 1) := by
    intro v
    rw [hasCouponProperty_iff]
    refine ⟨fun h heq ↦ ?_, fun hne a ↦ ?_⟩
    · let a : Fin 2 := if c (v - 1) = 0 then 1 else 0
      obtain ⟨w, hadj, hcw⟩ := h a
      have hw : w ∈ (cycleGraph (m + 3)).neighborSet v := hadj
      rw [cycleGraph_neighborSet (n := m + 1)] at hw
      rcases hw with rfl | rfl
      · dsimp only [a] at hcw; split_ifs at hcw with h0
        · rw [h0] at hcw; exact absurd hcw (by decide)
        · exact h0 hcw
      · rw [← heq] at hcw; dsimp only [a] at hcw; split_ifs at hcw with h0
        · rw [h0] at hcw; exact absurd hcw (by decide)
        · exact h0 hcw
    · have hmem1 : (cycleGraph (m + 3)).Adj v (v - 1) := by
        rw [← mem_neighborSet, cycleGraph_neighborSet (n := m + 1)]; exact Or.inl rfl
      have hmem2 : (cycleGraph (m + 3)).Adj v (v + 1) := by
        rw [← mem_neighborSet, cycleGraph_neighborSet (n := m + 1)]; exact Or.inr rfl
      match a, h1 : c (v - 1), h2 : c (v + 1) with
      | 0, 0, _ => exact ⟨v - 1, hmem1, h1⟩
      | 0, 1, 0 => exact ⟨v + 1, hmem2, h2⟩
      | 0, 1, 1 => exact absurd (h1.trans h2.symm) hne
      | 1, 0, 0 => exact absurd (h1.trans h2.symm) hne
      | 1, 0, 1 => exact ⟨v + 1, hmem2, h2⟩
      | 1, 1, _ => exact ⟨v - 1, hmem1, h1⟩
  rw [isCouponColoring_iff]
  refine ⟨fun h u ↦ ?_, fun h v ↦ (hneigh v).mpr ?_⟩
  · have hv := (hneigh (u + 1)).mp (h (u + 1))
    have h1 : u + 1 - 1 = u := add_sub_cancel_right u 1
    have h2 : u + 1 + 1 = u + 2 := by rw [add_assoc]; rfl
    rwa [h1, h2] at hv
  · have hsub : v - 1 + 2 = v + 1 := by
      rw [show (2 : Fin (m + 3)) = 1 + 1 from rfl, ← add_assoc, sub_add_cancel]
    simpa [hsub] using h (v - 1)

private lemma finTwo_eq_iff_ne_of_ne {x y z : Fin 2} (hxy : x ≠ y) : x = z ↔ y ≠ z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp_all

/-- For every `n ≥ 3`, the cycle graph `cycleGraph n` admits a `2`-coupon coloring iff `4 ∣ n`. -/
theorem hasCouponColoring_two_cycleGraph_iff {n : ℕ} (hn : 3 ≤ n) :
    HasCouponColoring (cycleGraph n) 2 ↔ 4 ∣ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨fun ⟨_, c, hc⟩ ↦ ?_, fun h4 ↦ ?_⟩
  · rw [isCouponColoring_cycleGraph_two_iff] at hc
    let f : ℕ → Fin (m + 3) := fun t ↦ ⟨t % (m + 3), Nat.mod_lt t (by omega)⟩
    let g : ℕ → Fin 2 := fun j ↦ c (f (2 * j))
    have hstep : ∀ j : ℕ, g (j + 1) ≠ g j := fun j ↦ by
      have hcast : f (2 * (j + 1)) = f (2 * j) + 2 := by
        ext
        change (2 * (j + 1)) % (m + 3) = ((2 * j) % (m + 3) + 2 % (m + 3)) % (m + 3)
        rw [mul_add, mul_one, Nat.add_mod]
      simpa only [g, hcast] using (hc (f (2 * j))).symm
    have heven : ∀ j : ℕ, g j = g 0 ↔ Even j := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [finTwo_eq_iff_ne_of_ne (hstep j), ne_eq, ih, Nat.even_add_one]
    by_contra hndvd
    let k : ℕ := if 2 ∣ m + 3 then (m + 3) / 2 else m + 3
    have hk_odd : Odd k := by
      by_cases h2 : 2 ∣ m + 3
      · obtain ⟨t, ht⟩ := h2
        have hnt : ¬ 2 ∣ t := fun ⟨s, hs⟩ ↦ hndvd ⟨s, by rw [ht, hs, ← mul_assoc]; rfl⟩
        have hodd : Odd t := Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr hnt)
        simpa [k, ht] using hodd
      · simpa [k, h2] using Nat.not_even_iff_odd.mp (even_iff_two_dvd.not.mpr h2)
    have hdvd : (m + 3) ∣ 2 * k := by
      by_cases h2 : 2 ∣ m + 3
      · obtain ⟨t, ht⟩ := h2
        have hk_eq : k = t := by simp [k, ht]
        rw [hk_eq, ← ht]
      · have hk_eq : k = m + 3 := by simp [k, h2]
        rw [hk_eq]
        exact dvd_mul_left (m + 3) 2
    have hgk : g k = g 0 := by
      have hzero : f (2 * k) = f 0 := Fin.ext (by
        change (2 * k) % (m + 3) = 0 % (m + 3)
        rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd hdvd])
      simp [g, hzero]
    exact Nat.not_even_iff_odd.mpr hk_odd ((heven k).mp hgk)
  · refine ⟨inferInstance, fun v ↦ ⟨(v.val / 2) % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [isCouponColoring_cycleGraph_two_iff]
    intro u heq
    obtain ⟨q, _hq⟩ := h4
    have hu_lt : u.val < m + 3 := u.isLt
    have h2_val : ((2 : Fin (m + 3))).val = 2 := by
      change 2 % (m + 3) = 2; exact Nat.mod_eq_of_lt (by omega)
    have hadd_val : (u + 2).val = (u.val + 2) % (m + 3) := by rw [Fin.val_add, h2_val]
    have hval_eq : (u.val / 2) % 2 = ((u + 2).val / 2) % 2 := by simpa [Fin.ext_iff] using heq
    rw [hadd_val] at hval_eq
    by_cases hwrap : u.val + 2 < m + 3
    · rw [Nat.mod_eq_of_lt hwrap] at hval_eq
      omega
    · have hmod : (u.val + 2) % (m + 3) = u.val + 2 - (m + 3) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hval_eq
      omega

/-- The `4`-cycle `cycleGraph 4` admits a `2`-coupon coloring. -/
theorem hasCouponColoring_two_cycleGraph_four : HasCouponColoring (cycleGraph 4) 2 :=
  (hasCouponColoring_two_cycleGraph_iff (by decide)).mpr (by decide)

/-- The triangle `cycleGraph 3` does not admit a `2`-coupon coloring. -/
theorem not_hasCouponColoring_two_cycleGraph_three : ¬ HasCouponColoring (cycleGraph 3) 2 :=
  mt (hasCouponColoring_two_cycleGraph_iff (by decide)).mp (by decide)

/-- For every `n ≥ 3`, `couponColoringNumber (cycleGraph n) = if 4 ∣ n then 2 else 1`. -/
theorem couponColoringNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    couponColoringNumber (cycleGraph n) = if 4 ∣ n then 2 else 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : 1 ≤ couponColoringNumber (cycleGraph (m + 3)) := by
    refine (one_le_couponColoringNumber_iff (cycleGraph (m + 3))).mpr ⟨inferInstance, ?_⟩
    exact (cycleGraph (m + 3)).hasNoIsolatedVertices_iff.mpr fun v ↦
      ⟨v + 1, by simp [cycleGraph_adj]⟩
  have hdeg : couponColoringNumber (cycleGraph (m + 3)) ≤ 2 := by
    calc couponColoringNumber (cycleGraph (m + 3))
        ≤ (cycleGraph (m + 3)).degree 0 := couponColoringNumber_le_degree (cycleGraph (m + 3)) 0
      _ = 2 := cycleGraph_degree_three_le (n := m) (v := 0)
  by_cases h4 : 4 ∣ m + 3
  · simp only [h4, ↓reduceIte]
    exact le_antisymm hdeg
      (le_couponColoringNumber (by decide) ((hasCouponColoring_two_cycleGraph_iff hn).mpr h4))
  · simp only [h4, ↓reduceIte]
    have hne : couponColoringNumber (cycleGraph (m + 3)) ≠ 2 := fun heq ↦
      h4 ((hasCouponColoring_two_cycleGraph_iff hn).mp
        (hasCouponColoring_of_le_couponColoringNumber (by decide) heq.ge))
    omega

/-- The `4`-cycle `cycleGraph 4` has coupon coloring number `2`. -/
theorem couponColoringNumber_cycleGraph_four : couponColoringNumber (cycleGraph 4) = 2 := by
  simpa using couponColoringNumber_cycleGraph (n := 4) (by decide)

/-- The triangle `cycleGraph 3` has coupon coloring number `1`. -/
theorem couponColoringNumber_cycleGraph_three : couponColoringNumber (cycleGraph 3) = 1 := by
  simpa using couponColoringNumber_cycleGraph (n := 3) (by decide)

/-- Any complete graph on at most `1` vertex has coupon coloring number `0`. -/
theorem couponColoringNumber_top_of_card_le_one {V : Type*} [Fintype V]
    (hcard : Fintype.card V ≤ 1) : couponColoringNumber (⊤ : SimpleGraph V) = 0 := by
  classical
  refine (couponColoringNumber_eq_zero_iff (⊤ : SimpleGraph V)).mpr ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
  · exact Or.inl (Fintype.card_eq_zero_iff.mp h0)
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard
    right
    intro hno
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    obtain ⟨w, hvw⟩ := hno v
    exact hvw.ne (Subsingleton.elim v w)

/-- Every finite complete graph `K_V` with `2 ≤ Fintype.card V` satisfies
`couponColoringNumber (⊤ : SimpleGraph V) = Fintype.card V / 2`. -/
theorem couponColoringNumber_top {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V) :
    couponColoringNumber (⊤ : SimpleGraph V) = Fintype.card V / 2 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [couponColoringNumber_def]
    refine csSup_le' fun k hk ↦ ?_
    obtain ⟨_, c, hc⟩ := hk.2
    have hclass : ∀ a : Fin k, 2 ≤ (Finset.univ.filter fun v : V ↦ c v = a).card := by
      intro a
      obtain ⟨v₀⟩ := hk.2.nonempty
      obtain ⟨x, _, hcx⟩ := hc v₀ a
      obtain ⟨y, hxy, hcy⟩ := hc x a
      exact Finset.one_lt_card.mpr
        ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩,
         y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩, hxy.ne⟩
    have hsum :
        ∑ a : Fin k, (Finset.univ.filter fun v : V ↦ c v = a).card = Fintype.card V := by
      rw [← Finset.card_biUnion fun a _ b _ hab ↦
        Finset.disjoint_filter.mpr fun v _ ha hb ↦ hab (ha.symm.trans hb)]
      congr 1
      ext v
      simp
    have h2k : 2 * k ≤ Fintype.card V := by
      calc 2 * k
          = ∑ _a : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ a : Fin k, (Finset.univ.filter fun v : V ↦ c v = a).card :=
            Finset.sum_le_sum fun a _ ↦ hclass a
        _ = Fintype.card V := hsum
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  · set k : ℕ := Fintype.card V / 2
    have hk_pos : 0 < k := Nat.div_pos hcard (by decide)
    have _h2k : 2 * k ≤ Fintype.card V := Nat.mul_div_le (Fintype.card V) 2
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    let c : V → Fin k := fun v ↦
      ⟨if (e v).val < 2 * k then (e v).val % k else 0,
        by split_ifs <;> [exact Nat.mod_lt _ hk_pos; exact hk_pos]⟩
    refine le_couponColoringNumber hk_pos ⟨hne, c, fun v a ↦ ?_⟩
    let u₁ : V := e.symm ⟨a.val, by omega⟩
    let u₂ : V := e.symm ⟨k + a.val, by omega⟩
    have hu_ne : u₁ ≠ u₂ := fun heq ↦ by
      have hval := congrArg (fun x ↦ (e x).val) heq
      simp only [u₁, u₂, Equiv.apply_symm_apply] at hval
      omega
    have hcu₁ : c u₁ = a := Fin.ext <| by
      have hlt : a.val < 2 * k := by omega
      simp only [c, u₁, Equiv.apply_symm_apply, hlt, ↓reduceIte, Nat.mod_eq_of_lt a.isLt]
    have hcu₂ : c u₂ = a := Fin.ext <| by
      have hlt : k + a.val < 2 * k := by omega
      simp only [c, u₂, Equiv.apply_symm_apply, hlt, ↓reduceIte]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt a.isLt]
    by_cases hv : v = u₁
    · exact ⟨u₂, by simpa [hv] using hu_ne, hcu₂⟩
    · exact ⟨u₁, by simp [hv], hcu₁⟩

/-- Every finite complete graph on at least `4` vertices admits a `2`-coupon coloring. -/
theorem hasCouponColoring_two_top_of_four_le {V : Type*} [Finite V] (hcard : 4 ≤ Nat.card V) :
    HasCouponColoring (⊤ : SimpleGraph V) 2 := by
  have hfin : Fintype V := Fintype.ofFinite V
  have hfcard : 4 ≤ Fintype.card V := by simpa [Nat.card_eq_fintype_card] using hcard
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hne : Nonempty V := ⟨e.symm ⟨0, by omega⟩⟩
  let c : V → Fin 2 := fun v ↦ if (e v).val < 2 then 0 else 1
  have hpick : ∀ (v : V) (a : Fin 2) {i j : ℕ} (hi : i < Fintype.card V)
      (hj : j < Fintype.card V), i ≠ j → c (e.symm ⟨i, hi⟩) = a → c (e.symm ⟨j, hj⟩) = a →
        ∃ w : V, (⊤ : SimpleGraph V).Adj v w ∧ c w = a := by
    intro v a i j hi hj hij hci hcj
    by_cases hv : v = e.symm ⟨i, hi⟩
    · refine ⟨e.symm ⟨j, hj⟩, ?_, hcj⟩
      simp only [top_adj, ne_eq]
      intro h
      apply hij
      have heq : (⟨i, hi⟩ : Fin (Fintype.card V)) = ⟨j, hj⟩ := e.symm.injective (hv.symm.trans h)
      simpa [Fin.ext_iff] using heq
    · exact ⟨e.symm ⟨i, hi⟩, by simp [hv], hci⟩
  refine ⟨hne, c, fun v a ↦ ?_⟩
  fin_cases a
  · exact hpick v 0 (i := 0) (j := 1) (by omega) (by omega) (by decide) (by simp [c]) (by simp [c])
  · exact hpick v 1 (i := 2) (j := 3) (by omega) (by omega) (by decide) (by simp [c]) (by simp [c])

/-- The complete graph `K₃` on `Fin 3` does not admit a `2`-coupon coloring. -/
theorem not_hasCouponColoring_two_top_fin_three :
    ¬ HasCouponColoring (⊤ : SimpleGraph (Fin 3)) 2 := by
  rintro ⟨_, c, hc⟩
  let S₀ : Finset (Fin 3) := Finset.univ.filter fun v ↦ c v = 0
  let S₁ : Finset (Fin 3) := Finset.univ.filter fun v ↦ c v = 1
  have hcard_ge : ∀ a : Fin 2, 2 ≤ (Finset.univ.filter fun v : Fin 3 ↦ c v = a).card := by
    intro a
    obtain ⟨x, _, hcx⟩ := hc 0 a
    obtain ⟨y, hy, hcy⟩ := hc x a
    have hxmem : x ∈ Finset.univ.filter fun v : Fin 3 ↦ c v = a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx⟩
    have hymem : y ∈ Finset.univ.filter fun v : Fin 3 ↦ c v = a :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩
    have hxy : x ≠ y := by simpa using hy
    exact Finset.one_lt_card.mpr ⟨x, hxmem, y, hymem, hxy⟩
  have hS₀ : 2 ≤ S₀.card := hcard_ge 0
  have hS₁ : 2 ≤ S₁.card := hcard_ge 1
  have hdisj : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun v hv₀ hv₁ ↦ by
    have h0 := (Finset.mem_filter.mp hv₀).2
    have h1 := (Finset.mem_filter.mp hv₁).2
    exact absurd (h0.symm.trans h1) (by decide)
  have hsum : S₀.card + S₁.card ≤ (Finset.univ : Finset (Fin 3)).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- The complete graph `K₃` on `Fin 3` has coupon coloring number `1`. -/
theorem couponColoringNumber_top_fin_three :
    couponColoringNumber (⊤ : SimpleGraph (Fin 3)) = 1 := by
  simpa using couponColoringNumber_top (V := Fin 3) (by decide)

/-- The complete graph `K₄` on `Fin 4` admits a `2`-coupon coloring. -/
theorem hasCouponColoring_two_top_fin_four : HasCouponColoring (⊤ : SimpleGraph (Fin 4)) 2 :=
  hasCouponColoring_two_top_of_four_le (V := Fin 4) (by simp)

end CyclesAndComplete

end PaperLib.SimpleGraph
