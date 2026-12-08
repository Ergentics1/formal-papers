module

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

import PaperLib.Combinatorics.Matroid.FinsetUnion
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Edge-Cut Characterization, Crossing Edges, and the Nash-Williams--Tutte Theorem

This module develops finite edge boundaries, the cut characterization of $k$-edge-connectivity,
vertex-partition crossing edge counts, the spanning-tree packing predicate and number $\tau(G)$,
and the Nash-Williams--Tutte spanning-tree packing theorem (1961) on canonical `SimpleGraph V`:

1. **Edge boundaries and cut characterization**: `SimpleGraph.edgeBoundaryFinset` collects the
   edges of a finite simple graph $G$ crossing a vertex subset $S \subseteq V$, proving the
   complement symmetry, neighborhood-difference counting formula, induced-subgraph degree identity
   $\sum_{v \in S} d_G(v) = 2 |E(G[S])| + |\partial_G S|$, isomorphism invariance of
   `IsEdgeConnected` and `edgeConnectivity`, and the cut characterization
   `G.IsEdgeConnected k ↔ ∀ S, S.Nonempty → Sᶜ.Nonempty → k ≤ |∂_G S|`.
2. **Vertex-partition crossing edge counts**: `SimpleGraph.crossingEdgeFinset` collects the edges
   of $G$ whose endpoints lie in distinct parts of a `Finpartition` $\pi$ of `Finset.univ`,
   proving monotonicity, induced-edge decomposition
   $e_G(\pi) + \sum_{P \in \pi} |E(G[P])| = |E(G)|$, double-counting
   $2 e_G(\pi) = \sum_{P \in \pi} |\partial_G P|$, the clique upper bound
   $|E(G)| \le \sum_{P \in \pi} \binom{|P|}{2} + e_G(\pi)$, and isomorphism invariance.
3. **Spanning-tree packings and $\tau(G)$**: `SimpleGraph.HasSpanningTreePacking G k` (existence
   of $k$ pairwise edge-disjoint spanning trees of $G$) and the `ℕ∞`-valued packing number
   `SimpleGraph.spanningTreePackingNumber G`, with threshold equivalences, monotonicity,
   isomorphism invariance, bridge to `PaperLib.SimpleGraph.IsSpanningTree`, and boundary
   evaluations.
4. **Nash-Williams--Tutte Theorem (1961)**: combining `SimpleGraph.graphicMatroid` with
   `Matroid.finUnion`, proves that a finite connected graph $G$ packs $k$ edge-disjoint spanning
   trees if and only if $k (|\pi| - 1) \le e_G(\pi)$ for every vertex partition $\pi$, yielding
   $\tau(K_n) = \lfloor n / 2 \rfloor$ for $n \ge 2$ and concrete `[Nontrivial]` witnesses.

## Main declarations

- `SimpleGraph.edgeBoundaryFinset`, `SimpleGraph.IsEdgeConnected.le_card_edgeBoundaryFinset`,
  `SimpleGraph.isEdgeConnected_iff_forall_card_edgeBoundaryFinset`,
  `SimpleGraph.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset`,
  `SimpleGraph.Iso.isEdgeConnected_iff`, `SimpleGraph.Iso.edgeConnectivity_eq`.
- `SimpleGraph.crossingEdgeFinset`, `SimpleGraph.card_crossingEdgeFinset_add_sum_card_induce`,
  `SimpleGraph.two_mul_card_crossingEdgeFinset_eq_sum_card_edgeBoundaryFinset`,
  `SimpleGraph.card_edgeFinset_le_sum_choose_add_card_crossingEdgeFinset`,
  `SimpleGraph.Iso.card_crossingEdgeFinset_eq`.
- `SimpleGraph.HasSpanningTreePacking`, `SimpleGraph.spanningTreePackingNumber`,
  `SimpleGraph.hasSpanningTreePacking_one_iff_connected`,
  `SimpleGraph.hasSpanningTreePacking_iff_exists_pairwiseDisjoint_isSpanningTree`,
  `SimpleGraph.hasSpanningTreePacking_iff_le_spanningTreePackingNumber`,
  `SimpleGraph.Iso.spanningTreePackingNumber_eq`.
- `SimpleGraph.Connected.hasSpanningTreePacking_iff_forall_finpartition`,
  `SimpleGraph.Connected.le_spanningTreePackingNumber_iff_forall_finpartition`,
  `SimpleGraph.hasSpanningTreePacking_top_of_two_mul_le`,
  `SimpleGraph.spanningTreePackingNumber_top`.
- `SimpleGraph.hasSpanningTreePacking_top_fin_four_two`,
  `SimpleGraph.not_hasSpanningTreePacking_top_fin_four_three`,
  `SimpleGraph.spanningTreePackingNumber_top_fin_four`,
  `SimpleGraph.spanningTreePackingNumber_top_fin_three`,
  `SimpleGraph.not_hasSpanningTreePacking_one_bot_fin_two`,
  `SimpleGraph.spanningTreePackingNumber_bot_fin_two`.
-/

@[expose] public section

open Finset Function
open scoped BigOperators

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Edge Boundary Finset and Cut Characterization of Edge Connectivity -/

section EdgeBoundary

variable {V W : Type*}

/-- The finset of edges of a finite simple graph `G` with one endpoint in `S` and the other in
`Sᶜ`. -/
def edgeBoundaryFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ S) ∧ ∃ v ∈ e, v ∉ S

/-- Definitional expansion of `SimpleGraph.edgeBoundaryFinset`. -/
theorem edgeBoundaryFinset_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (S : Finset V) :
    G.edgeBoundaryFinset S =
      G.edgeFinset.filter fun e ↦ (∃ u ∈ e, u ∈ S) ∧ ∃ v ∈ e, v ∉ S := rfl

/-- An unordered pair lies in `G.edgeBoundaryFinset S` if and only if it is an edge of `G` crossing
`(S : Set V)`. -/
@[simp, grind =]
theorem mem_edgeBoundaryFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {e : Sym2 V} :
    e ∈ G.edgeBoundaryFinset S ↔ e ∈ G.edgeSet ∧ e.Crosses (S : Set V) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [edgeBoundaryFinset_def, Finset.mem_filter, mem_edgeFinset, Sym2.crosses_mk_iff,
      Sym2.mem_iff, Finset.mem_coe]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨⟨u, rfl | rfl, hu⟩, ⟨v, rfl | rfl, hv⟩⟩
      · exact (hv hu).elim
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact (hv hu).elim
    · rintro (⟨hx, hy⟩ | ⟨hy, hx⟩)
      · exact ⟨⟨x, Or.inl rfl, hx⟩, ⟨y, Or.inr rfl, hy⟩⟩
      · exact ⟨⟨y, Or.inr rfl, hy⟩, ⟨x, Or.inl rfl, hx⟩⟩

/-- Displayed-pair membership in `G.edgeBoundaryFinset S`. -/
theorem sym2_mem_edgeBoundaryFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {S : Finset V} {u v : V} :
    s(u, v) ∈ G.edgeBoundaryFinset S ↔
      G.Adj u v ∧ ((u ∈ S ∧ v ∉ S) ∨ (v ∈ S ∧ u ∉ S)) := by
  simp only [mem_edgeBoundaryFinset_iff, mem_edgeSet, Sym2.crosses_mk_iff, Finset.mem_coe]

/-- Complement symmetry of `SimpleGraph.edgeBoundaryFinset`. -/
@[simp, grind =]
theorem edgeBoundaryFinset_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    G.edgeBoundaryFinset Sᶜ = G.edgeBoundaryFinset S := by
  ext e
  simp only [mem_edgeBoundaryFinset_iff, Finset.coe_compl, Sym2.crosses_compl]

/-- The edge boundary of the empty vertex set is empty. -/
@[simp, grind =]
theorem edgeBoundaryFinset_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeBoundaryFinset ∅ = ∅ := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y => simp

/-- The edge boundary of the full vertex set is empty. -/
@[simp, grind =]
theorem edgeBoundaryFinset_univ [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.edgeBoundaryFinset Finset.univ = ∅ := by
  rw [← Finset.compl_empty, edgeBoundaryFinset_compl, edgeBoundaryFinset_empty]

/-- The number of edges crossing `S` equals the sum over `v ∈ S` of neighbors outside `S`. -/
theorem card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (G.edgeBoundaryFinset S).card = ∑ v ∈ S, (G.neighborFinset v \ S).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨v, w⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hp
    exact sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hp.2.1, Or.inl ⟨hp.1, hp.2.2⟩⟩
  · rintro ⟨v₁, w₁⟩ hp₁ ⟨v₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (hp₂.2.2 hp₁.1).elim
  · intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, (⟨hu, hv⟩ | ⟨hv, hu⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
      · refine ⟨⟨u, v⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset]
        exact ⟨hu, huv, hv⟩
      · refine ⟨⟨v, u⟩, ?_, Sym2.eq_swap⟩
        simp only [Finset.mem_sigma, Finset.mem_sdiff, mem_neighborFinset]
        exact ⟨hv, huv.symm, hu⟩

/-- Degree sum over a vertex subset `S` decomposes into twice the internal edges of `G[S]` plus the
edge boundary of `S`. -/
theorem sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∑ v ∈ S, G.degree v =
      2 * (G.induce (S : Set V)).edgeFinset.card + (G.edgeBoundaryFinset S).card := by
  have hdeg_split : ∀ v ∈ S,
      G.degree v = (G.neighborFinset v ∩ S).card + (G.neighborFinset v \ S).card := fun v _ ↦ by
    rw [← card_neighborFinset_eq_degree, Finset.card_inter_add_card_sdiff]
  have hind : ∑ v ∈ S, (G.neighborFinset v ∩ S).card =
      2 * (G.induce (S : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges (G := G.induce (S : Set V)),
      ← Finset.sum_attach S fun v ↦ (G.neighborFinset v ∩ S).card]
    refine Finset.sum_equiv (Equiv.refl _) (fun x ↦ by simp) fun ⟨v, hv⟩ _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ (fun _ _ _ _ h ↦
      congrArg Subtype.val h) ?_
    · intro w hw
      simp only [Finset.mem_inter, mem_neighborFinset] at hw
      simp only [mem_neighborFinset, induce_adj]; exact hw.1
    · rintro ⟨w, hw⟩ hmem
      simp only [mem_neighborFinset, induce_adj] at hmem
      exact ⟨w, Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hmem, hw⟩, rfl⟩
  calc
    ∑ v ∈ S, G.degree v
      = ∑ v ∈ S, ((G.neighborFinset v ∩ S).card + (G.neighborFinset v \ S).card) :=
        Finset.sum_congr rfl hdeg_split
    _ = (∑ v ∈ S, (G.neighborFinset v ∩ S).card) +
          ∑ v ∈ S, (G.neighborFinset v \ S).card := Finset.sum_add_distrib
    _ = 2 * (G.induce (S : Set V)).edgeFinset.card + (G.edgeBoundaryFinset S).card := by
        rw [hind, card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]

/-- **Cut characterization of `k`-edge-connectivity**: a finite simple graph `G` is
`k`-edge-connected if and only if every proper nonempty vertex subset `S` has at least `k` edges
in its edge boundary. -/
theorem isEdgeConnected_iff_forall_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} :
    G.IsEdgeConnected k ↔
      ∀ S : Finset V, S.Nonempty → Sᶜ.Nonempty → k ≤ (G.edgeBoundaryFinset S).card := by
  constructor
  · intro hconn S ⟨u, hu⟩ ⟨v, hv⟩
    by_contra! hlt
    have henc : (G.edgeBoundaryFinset S : Set (Sym2 V)).encard < (k : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard]
      exact_mod_cast hlt
    obtain ⟨p⟩ := isEdgeConnected_iff.mp hconn henc u v
    obtain ⟨d, -, hd1, hd2⟩ :=
      p.exists_boundary_dart (S : Set V) hu (by simpa [Finset.mem_compl] using hv)
    have hadj := deleteEdges_adj.mp d.adj
    exact hadj.2 (sym2_mem_edgeBoundaryFinset_iff.mpr ⟨hadj.1, Or.inl ⟨hd1, hd2⟩⟩)
  · intro hcut
    rw [isEdgeConnected_iff]
    intro F hF u v
    by_contra hnr
    classical
    let S : Finset V := Finset.univ.filter fun x ↦ (G.deleteEdges F).Reachable u x
    have hS : S.Nonempty := ⟨u, by simp [S]⟩
    have hSc : Sᶜ.Nonempty := ⟨v, by simp [S, hnr]⟩
    have hsub : (G.edgeBoundaryFinset S : Set (Sym2 V)) ⊆ F := by
      intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        obtain ⟨hxy, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩ := sym2_mem_edgeBoundaryFinset_iff.mp he
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          by_contra hnotF
          exact hy (hx.trans (deleteEdges_adj.mpr ⟨hxy, hnotF⟩).reachable)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          by_contra hnotF
          exact hx (hy.trans (deleteEdges_adj.mpr ⟨hxy.symm, by rwa [Sym2.eq_swap]⟩).reachable)
    have hle : ((G.edgeBoundaryFinset S).card : ℕ∞) ≤ F.encard := by
      rw [← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hsub
    have hk : (k : ℕ∞) ≤ ((G.edgeBoundaryFinset S).card : ℕ∞) := by
      exact_mod_cast hcut S hS hSc
    exact not_lt_of_ge (hk.trans hle) hF

/-- Every proper nonempty vertex subset of a `k`-edge-connected finite graph has edge boundary of
size at least `k`. -/
theorem IsEdgeConnected.le_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (h : G.IsEdgeConnected k)
    {S : Finset V} (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) :
    k ≤ (G.edgeBoundaryFinset S).card :=
  isEdgeConnected_iff_forall_card_edgeBoundaryFinset.mp h S hS hSc

private lemma isEdgeConnected_map_iso {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ∞}
    (e : G ≃g H) (h : G.IsEdgeConnected k) : H.IsEdgeConnected k := by
  rw [isEdgeConnected_iff] at h ⊢
  intro s hs u v
  let s' : Set (Sym2 V) := Sym2.map e ⁻¹' s
  have hs' : s'.encard < k :=
    (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage (Sym2.map e) s)
      (Sym2.map.injective e.injective).injOn).trans_lt hs
  have hreach := (h hs' (e.symm u) (e.symm v)).map
    { toFun := e
      map_rel' := fun {a b} hab ↦ by
        rw [deleteEdges_adj] at hab ⊢
        exact ⟨e.map_adj_iff.mpr hab.1, fun hmem ↦ hab.2 (by simpa [s'] using hmem)⟩ }
  simpa using hreach

/-- Graph isomorphisms preserve and reflect `k`-edge-connectivity. -/
theorem Iso.isEdgeConnected_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ∞}
    (e : G ≃g H) : H.IsEdgeConnected k ↔ G.IsEdgeConnected k :=
  ⟨isEdgeConnected_map_iso e.symm, isEdgeConnected_map_iso e⟩

/-- Graph isomorphisms preserve global edge connectivity. -/
theorem Iso.edgeConnectivity_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.edgeConnectivity = G.edgeConnectivity :=
  ENat.eq_of_forall_natCast_le_iff fun _ ↦ by
    rw [← isEdgeConnected_iff_le_edgeConnectivity, ← isEdgeConnected_iff_le_edgeConnectivity,
      e.isEdgeConnected_iff]

end EdgeBoundary

/-! ### 2. Vertex-Partition Crossing Edge Counts -/

section CrossingEdges

variable {V W : Type*}

/-- The finset of edges of a finite simple graph `G` whose endpoints lie in distinct parts of a
vertex partition `π` of `Finset.univ`. -/
def crossingEdgeFinset (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e ↦ ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P

/-- Definitional expansion of `SimpleGraph.crossingEdgeFinset`. -/
theorem crossingEdgeFinset_def (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (π : Finpartition (Finset.univ : Finset V)) :
    G.crossingEdgeFinset π =
      G.edgeFinset.filter fun e ↦ ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P := rfl

/-- Membership characterization for `SimpleGraph.crossingEdgeFinset`. -/
@[simp, grind =]
theorem mem_crossingEdgeFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)} {e : Sym2 V} :
    e ∈ G.crossingEdgeFinset π ↔
      e ∈ G.edgeSet ∧ ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P := by
  simp only [crossingEdgeFinset_def, Finset.mem_filter, mem_edgeFinset]

/-- Displayed-pair membership in `G.crossingEdgeFinset π`: `s(u, v)` crosses `π` if and only if
`G.Adj u v` and `u, v` lie in distinct parts of `π`. -/
theorem sym2_mem_crossingEdgeFinset_iff [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {π : Finpartition (Finset.univ : Finset V)} {u v : V} :
    s(u, v) ∈ G.crossingEdgeFinset π ↔ G.Adj u v ∧ π.part u ≠ π.part v := by
  rw [mem_crossingEdgeFinset_iff, mem_edgeSet]
  refine and_congr Iff.rfl ⟨fun h hEq ↦ ?_, fun hne P hP hsub ↦ ?_⟩
  · refine h (π.part u) (π.part_mem.mpr (Finset.mem_univ u)) fun x hx ↦ ?_
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact π.mem_part_self.mpr (Finset.mem_univ _)
    · rw [hEq]; exact π.mem_part_self.mpr (Finset.mem_univ _)
  · have hu : π.part u = P := (π.part_eq_iff_mem hP).mpr (hsub u (Sym2.mem_mk_left u v))
    have hv : π.part v = P := (π.part_eq_iff_mem hP).mpr (hsub v (Sym2.mem_mk_right u v))
    exact hne (hu.trans hv.symm)

/-- Crossing edges form a subset of `G.edgeFinset`. -/
theorem crossingEdgeFinset_subset_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    G.crossingEdgeFinset π ⊆ G.edgeFinset :=
  Finset.filter_subset _ _

/-- Crossing edge sets are monotone under graph inclusion. -/
@[gcongr]
theorem crossingEdgeFinset_mono [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H)
    (π : Finpartition (Finset.univ : Finset V)) :
    G.crossingEdgeFinset π ⊆ H.crossingEdgeFinset π := fun e he ↦ by
  rw [mem_crossingEdgeFinset_iff] at he ⊢
  exact ⟨edgeSet_mono hGH he.1, he.2⟩

/-- Every edge of `G` either crosses `π` or lies inside a unique induced subgraph `G[P]`
(`P ∈ π.parts`). -/
theorem card_crossingEdgeFinset_add_sum_card_induce [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    (G.crossingEdgeFinset π).card +
        ∑ P ∈ π.parts, (G.induce (P : Set V)).edgeFinset.card = G.edgeFinset.card := by
  let inside : Finset V → Finset (Sym2 V) :=
    fun P ↦ G.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ P
  have hcard_inside : ∀ P ∈ π.parts,
      (G.induce (P : Set V)).edgeFinset.card = (inside P).card := fun P _ ↦ by
    refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_
    · intro e he
      induction e using Sym2.inductionOn with
      | _ x y =>
        simp only [mem_edgeFinset, mem_edgeSet, induce_adj] at he
        simp only [inside, Finset.mem_filter, mem_edgeFinset, Sym2.map_mk]
        exact ⟨he, fun v hv ↦ (Sym2.mem_iff.mp hv).elim (· ▸ x.2) (· ▸ y.2)⟩
    · intro e he
      induction e using Sym2.inductionOn with
      | _ u v =>
        simp only [inside, Finset.mem_filter, mem_edgeFinset, mem_edgeSet] at he
        exact ⟨s(⟨u, he.2 u (Sym2.mem_mk_left _ _)⟩, ⟨v, he.2 v (Sym2.mem_mk_right _ _)⟩),
          by simpa only [mem_edgeFinset, mem_edgeSet, induce_adj] using he.1, rfl⟩
  have hpw : (π.parts : Set (Finset V)).PairwiseDisjoint inside := by
    intro P₁ hP₁ P₂ hP₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.inductionOn with
    | _ u v =>
      simp only [inside, Finset.mem_filter] at he₁ he₂
      exact hne (π.eq_of_mem_parts hP₁ hP₂
        (he₁.2 u (Sym2.mem_mk_left u v)) (he₂.2 u (Sym2.mem_mk_left u v)))
  have hdisj : Disjoint (G.crossingEdgeFinset π) (π.parts.biUnion inside) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨P, hP, heP⟩ := Finset.mem_biUnion.mp he₂
    exact (mem_crossingEdgeFinset_iff.mp he₁).2 P hP (Finset.mem_filter.mp heP).2
  have hunion : G.crossingEdgeFinset π ∪ π.parts.biUnion inside = G.edgeFinset := by
    ext e
    simp only [Finset.mem_union, mem_crossingEdgeFinset_iff, Finset.mem_biUnion, inside,
      Finset.mem_filter, mem_edgeFinset]
    refine ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun ⟨_, _, he, _⟩ ↦ he), fun he ↦ ?_⟩
    by_cases h : ∀ P ∈ π.parts, ¬ ∀ v ∈ e, v ∈ P
    · exact Or.inl ⟨he, h⟩
    · push Not at h
      obtain ⟨P, hP, hsub⟩ := h
      exact Or.inr ⟨P, hP, he, hsub⟩
  rw [Finset.sum_congr rfl hcard_inside, ← Finset.card_biUnion hpw,
    ← Finset.card_union_of_disjoint hdisj, hunion]

/-- Double-counting crossing edges against part boundaries:
`2 * (G.crossingEdgeFinset π).card = ∑ P ∈ π.parts, (G.edgeBoundaryFinset P).card`. -/
theorem two_mul_card_crossingEdgeFinset_eq_sum_card_edgeBoundaryFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    2 * (G.crossingEdgeFinset π).card = ∑ P ∈ π.parts, (G.edgeBoundaryFinset P).card := by
  have hhand : ∑ P ∈ π.parts, ∑ v ∈ P, G.degree v = 2 * G.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    conv_rhs => rw [← π.biUnion_parts]
    rw [Finset.sum_biUnion π.supIndep.pairwiseDisjoint]
    rfl
  have hsum : ∑ P ∈ π.parts, ∑ v ∈ P, G.degree v =
      2 * (∑ P ∈ π.parts, (G.induce (P : Set V)).edgeFinset.card) +
        ∑ P ∈ π.parts, (G.edgeBoundaryFinset P).card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ ↦
      G.sum_degree_eq_two_mul_card_induce_add_card_edgeBoundaryFinset P
  have hsplit := G.card_crossingEdgeFinset_add_sum_card_induce π
  omega

/-- Partition size bound: the number of edges of `G` is at most the sum of clique sizes over parts
of `π` plus the number of edges crossing `π`. -/
theorem card_edgeFinset_le_sum_choose_add_card_crossingEdgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Finpartition (Finset.univ : Finset V)) :
    G.edgeFinset.card ≤
      (∑ P ∈ π.parts, P.card.choose 2) + (G.crossingEdgeFinset π).card := by
  rw [← G.card_crossingEdgeFinset_add_sum_card_induce π, add_comm]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun P _ ↦ ?_) _
  have hle : (G.induce (P : Set V)).edgeFinset.card ≤ (⊤ : SimpleGraph P).edgeFinset.card :=
    Finset.card_le_card (edgeFinset_mono le_top)
  rwa [card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe] at hle

/-- Graph isomorphisms preserve the number of edges crossing corresponding vertex partitions. -/
theorem Iso.card_crossingEdgeFinset_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (π : Finpartition (Finset.univ : Finset V))
    (π' : Finpartition (Finset.univ : Finset W))
    (hπ : π'.parts = π.parts.image (Finset.image e)) :
    (H.crossingEdgeFinset π').card = (G.crossingEdgeFinset π).card := by
  symm
  refine Finset.card_bij (fun x _ ↦ x.map e) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) ?_
  · intro x hx
    induction x using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨huv, hcross⟩ := mem_crossingEdgeFinset_iff.mp hx
      rw [mem_crossingEdgeFinset_iff, Sym2.map_mk]
      refine ⟨e.map_adj_iff.mpr huv, fun Q hQ hsub ↦ ?_⟩
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (hπ ▸ hQ)
      refine hcross P hP fun w hw ↦ ?_
      have hmem : e w ∈ P.image e := (Sym2.mem_iff.mp hw).elim
        (fun h ↦ h ▸ hsub (e _) (Sym2.mem_mk_left _ _))
        (fun h ↦ h ▸ hsub (e _) (Sym2.mem_mk_right _ _))
      obtain ⟨z, hzP, hze⟩ := Finset.mem_image.mp hmem
      exact e.injective hze ▸ hzP
  · intro y hy
    induction y using Sym2.inductionOn with
    | _ u' v' =>
      obtain ⟨huv', hcross'⟩ := mem_crossingEdgeFinset_iff.mp hy
      refine ⟨s(e.symm u', e.symm v'), ?_, by simp⟩
      rw [mem_crossingEdgeFinset_iff]
      refine ⟨e.symm.map_adj_iff.mpr huv', fun P hP hsub ↦ ?_⟩
      refine hcross' (P.image e) (hπ ▸ Finset.mem_image_of_mem _ hP) fun w hw ↦ ?_
      have hmem : e.symm w ∈ P := hsub (e.symm w) ((Sym2.mem_iff.mp hw).elim
        (fun h ↦ h ▸ Sym2.mem_mk_left _ _) (fun h ↦ h ▸ Sym2.mem_mk_right _ _))
      exact Finset.mem_image.mpr ⟨e.symm w, hmem, e.apply_symm_apply w⟩

end CrossingEdges

/-! ### 3. Spanning-Tree Packings and the Spanning-Tree Packing Number -/

section SpanningTreePacking

variable {V W : Type*}

/-- A simple graph `G` admits a *`k`-spanning-tree packing* if there exist `k` pairwise
edge-disjoint spanning trees of `G`. -/
def HasSpanningTreePacking (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V,
    (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
      Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet

/-- Definitional expansion of `SimpleGraph.HasSpanningTreePacking`. -/
theorem hasSpanningTreePacking_def (G : SimpleGraph V) (k : ℕ) :
    G.HasSpanningTreePacking k =
      ∃ T : Fin k → SimpleGraph V,
        (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
          Pairwise fun i j ↦ Disjoint (T i).edgeSet (T j).edgeSet := rfl

/-- Every simple graph admits a `0`-spanning-tree packing. -/
@[simp]
theorem hasSpanningTreePacking_zero (G : SimpleGraph V) : G.HasSpanningTreePacking 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- A simple graph admits a `1`-spanning-tree packing if and only if it is connected. -/
theorem hasSpanningTreePacking_one_iff_connected (G : SimpleGraph V) :
    G.HasSpanningTreePacking 1 ↔ G.Connected := by
  constructor
  · rintro ⟨T, hT, -⟩
    exact (hT 0).2.connected.mono (hT 0).1
  · intro hG
    obtain ⟨B, hB⟩ := G.graphicMatroid.exists_isBase
    obtain ⟨hBG, hBtree⟩ := hG.graphicMatroid_isBase_iff.mp hB
    refine ⟨fun _ ↦ fromEdgeSet B,
      fun _ ↦ ⟨G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hBG), hBtree⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim⟩

/-- Spanning-tree packing existence is monotone in the graph. -/
@[gcongr]
theorem HasSpanningTreePacking.mono {G H : SimpleGraph V} {k : ℕ} (hGH : G ≤ H)
    (h : G.HasSpanningTreePacking k) : H.HasSpanningTreePacking k := by
  obtain ⟨T, hT, hdisj⟩ := h
  exact ⟨T, fun i ↦ ⟨(hT i).1.trans hGH, (hT i).2⟩, hdisj⟩

/-- Spanning-tree packing existence is antitone in the packing size `k`. -/
@[gcongr]
theorem HasSpanningTreePacking.anti {G : SimpleGraph V} {k l : ℕ} (hkl : k ≤ l)
    (h : G.HasSpanningTreePacking l) : G.HasSpanningTreePacking k := by
  obtain ⟨T, hT, hdisj⟩ := h
  exact ⟨fun i ↦ T (Fin.castLE hkl i), fun i ↦ hT (Fin.castLE hkl i),
    fun _ _ hij ↦ hdisj fun hEq ↦ hij (Fin.castLE_injective hkl hEq)⟩

/-- Any graph packing at least one spanning tree is connected. -/
theorem HasSpanningTreePacking.connected {G : SimpleGraph V} {k : ℕ} (hk : 0 < k)
    (h : G.HasSpanningTreePacking k) : G.Connected :=
  (hasSpanningTreePacking_one_iff_connected G).mp (h.anti hk)

private lemma hasSpanningTreePacking_map_iso {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) (h : G.HasSpanningTreePacking k) : H.HasSpanningTreePacking k := by
  obtain ⟨T, hT, hdisj⟩ := h
  let T' : Fin k → SimpleGraph W := fun i ↦ (T i).comap e.symm
  have hiso : ∀ i, T i ≃g T' i := fun i ↦
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by simp [T'] }
  have hedge : ∀ i, (T' i).edgeSet = Sym2.map e '' (T i).edgeSet := fun i ↦ by
    ext x
    induction x using Sym2.inductionOn with
    | _ u v =>
      simp only [T', mem_edgeSet, comap_adj, Set.mem_image]
      refine ⟨fun huv ↦ ⟨s(e.symm u, e.symm v), huv, by simp⟩,
        fun ⟨y, hy, hyEq⟩ ↦ ?_⟩
      induction y using Sym2.inductionOn with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.eq_iff] at hyEq
        rcases hyEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa using hy
        · simpa using adj_symm _ hy
  refine ⟨T', fun i ↦ ⟨fun {u v} huv ↦ ?_, ?_⟩, fun i j hij ↦ ?_⟩
  · simpa using e.map_adj_iff.mpr ((hT i).1 huv)
  · exact ⟨(hT i).2.connected.map (hiso i).toHom (hiso i).surjective, fun u c hc ↦
      (hT i).2.isAcyclic (c.map (hiso i).symm.toHom) (hc.map (hiso i).symm.injective)⟩
  · dsimp only
    rw [hedge i, hedge j]
    exact Set.disjoint_image_of_injective (Sym2.map.injective e.injective) (hdisj hij)

/-- Graph isomorphisms preserve and reflect `k`-spanning-tree packings. -/
theorem Iso.hasSpanningTreePacking_iff {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (e : G ≃g H) : H.HasSpanningTreePacking k ↔ G.HasSpanningTreePacking k :=
  ⟨hasSpanningTreePacking_map_iso e.symm, hasSpanningTreePacking_map_iso e⟩

/-- Bridge between `HasSpanningTreePacking` (in terms of subgraphs `T i : SimpleGraph V`) and
pairwise disjoint families of edge sets satisfying `PaperLib.SimpleGraph.IsSpanningTree`. -/
theorem hasSpanningTreePacking_iff_exists_pairwiseDisjoint_isSpanningTree
    (G : SimpleGraph V) (k : ℕ) :
    G.HasSpanningTreePacking k ↔
      ∃ Ts : Fin k → Set (Sym2 V),
        (∀ i, IsSpanningTree G (Ts i)) ∧ Pairwise (Disjoint on Ts) := by
  constructor
  · rintro ⟨T, hT, hdisj⟩
    refine ⟨fun i ↦ (T i).edgeSet, fun i ↦ ⟨edgeSet_mono (hT i).1, ?_⟩, hdisj⟩
    simpa only [fromEdgeSet_edgeSet] using (hT i).2
  · rintro ⟨Ts, hTs, hdisj⟩
    refine ⟨fun i ↦ fromEdgeSet (Ts i), fun i ↦
        ⟨G.fromEdgeSet_le.mpr (Set.sdiff_subset.trans (hTs i).1), (hTs i).2⟩,
      fun i j hij ↦ ?_⟩
    dsimp only
    rw [edgeSet_fromEdgeSet_of_subset (hTs i).1, edgeSet_fromEdgeSet_of_subset (hTs j).1]
    exact hdisj hij

/-- Every `k`-spanning-tree packing in a finite graph uses at least `k * (|V| - 1)` edges. -/
theorem HasSpanningTreePacking.mul_pred_card_le_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (h : G.HasSpanningTreePacking k) :
    k * (Fintype.card V - 1) ≤ G.edgeFinset.card := by
  classical
  obtain ⟨Ts, hTs, hdisj⟩ :=
    (hasSpanningTreePacking_iff_exists_pairwiseDisjoint_isSpanningTree G k).mp h
  let F : Fin k → Finset (Sym2 V) := fun i ↦ (Ts i).toFinset
  have hF_coe : ∀ i, (F i : Set (Sym2 V)) = Ts i := fun i ↦ Set.coe_toFinset _
  have hF_sub : ∀ i, F i ⊆ G.edgeFinset := fun i e he ↦
    mem_edgeFinset.mpr ((hTs i).1 ((hF_coe i) ▸ Finset.mem_coe.mp he))
  have hF_card : ∀ i, (F i).card = Fintype.card V - 1 := fun i ↦
    IsSpanningTree.card_eq (hF_coe i ▸ hTs i)
  have hF_pw : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F :=
    fun i _ j _ hij ↦ by
      rw [Function.onFun, ← Finset.disjoint_coe, hF_coe i, hF_coe j]
      exact hdisj hij
  calc
    k * (Fintype.card V - 1) = ∑ _i : Fin k, (Fintype.card V - 1) := by simp
    _ = ∑ i : Fin k, (F i).card := Finset.sum_congr rfl fun i _ ↦ (hF_card i).symm
    _ = (Finset.univ.biUnion F).card := (Finset.card_biUnion hF_pw).symm
    _ ≤ G.edgeFinset.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hF_sub i)

/-- The *spanning-tree packing number* `τ(G) : ℕ∞` of a simple graph `G`: the supremum of all
natural `k` such that `G` admits `k` pairwise edge-disjoint spanning trees. -/
noncomputable def spanningTreePackingNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : G.HasSpanningTreePacking k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.spanningTreePackingNumber`. -/
theorem spanningTreePackingNumber_def (G : SimpleGraph V) :
    G.spanningTreePackingNumber =
      ⨆ (k : ℕ) (_ : G.HasSpanningTreePacking k), (k : ℕ∞) := rfl

/-- Natural threshold characterization of `SimpleGraph.spanningTreePackingNumber`. -/
theorem hasSpanningTreePacking_iff_le_spanningTreePackingNumber (G : SimpleGraph V) {k : ℕ} :
    G.HasSpanningTreePacking k ↔ (k : ℕ∞) ≤ G.spanningTreePackingNumber :=
  (Antitone.natCast_le_iSup_iff (fun _ _ hmn h ↦ h.anti hmn) (hasSpanningTreePacking_zero G)).symm

/-- The spanning-tree packing number is monotone under graph inclusion. -/
@[gcongr]
theorem spanningTreePackingNumber_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.spanningTreePackingNumber ≤ H.spanningTreePackingNumber :=
  iSup_mono fun _ ↦ iSup_mono' fun hk ↦ ⟨hk.mono hGH, le_rfl⟩

/-- Graph isomorphisms preserve the spanning-tree packing number. -/
theorem Iso.spanningTreePackingNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.spanningTreePackingNumber = G.spanningTreePackingNumber :=
  ENat.eq_of_forall_natCast_le_iff fun _ ↦ by
    rw [← hasSpanningTreePacking_iff_le_spanningTreePackingNumber,
      ← hasSpanningTreePacking_iff_le_spanningTreePackingNumber, e.hasSpanningTreePacking_iff]

/-- Every simple graph on a one-element vertex type has spanning-tree packing number `⊤` (every
copy of `⊥` is an edge-empty spanning tree). -/
@[simp]
theorem spanningTreePackingNumber_eq_top_of_subsingleton [Subsingleton V] [Nonempty V]
    (G : SimpleGraph V) : G.spanningTreePackingNumber = ⊤ := by
  refine ENat.eq_top_iff_forall_ge.mpr fun k ↦
    (hasSpanningTreePacking_iff_le_spanningTreePackingNumber G).mp ?_
  have htree : (⊥ : SimpleGraph V).IsTree :=
    ⟨⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩, fun _ c hc ↦
      (hc.ne_nil (by
        have hlen := hc.three_le_length
        cases c with
        | nil => simp at hlen
        | cons h _ => exact absurd (Subsingleton.elim _ _) h.ne))⟩
  exact ⟨fun _ ↦ ⊥, fun _ ↦ ⟨bot_le, htree⟩, fun _ _ _ ↦ by simp⟩

/-- Every simple graph on an empty vertex type has spanning-tree packing number `0`. -/
@[simp]
theorem spanningTreePackingNumber_eq_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.spanningTreePackingNumber = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun k hk ↦ ?_
  cases k with
  | zero => simp
  | succ m => exact (IsEmpty.false (hk.connected (Nat.succ_pos m)).nonempty.some).elim

/-- On a finite nontrivial vertex type, the spanning-tree packing number is at most `|E(G)|`. -/
theorem spanningTreePackingNumber_le_card_edgeFinset [Finite V] [Nontrivial V]
    (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.spanningTreePackingNumber ≤ G.edgeFinset.card := by
  let _ : Fintype V := Fintype.ofFinite V
  refine iSup₂_le fun k hk ↦ ?_
  have hpos : 1 ≤ Fintype.card V - 1 := by
    have h2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
    omega
  have hle : k ≤ G.edgeFinset.card :=
    (Nat.le_mul_of_pos_right k hpos).trans hk.mul_pred_card_le_card_edgeFinset
  exact_mod_cast hle

/-- Any non-connected simple graph has spanning-tree packing number `0`. -/
theorem spanningTreePackingNumber_eq_zero_of_not_connected {G : SimpleGraph V}
    (hG : ¬ G.Connected) : G.spanningTreePackingNumber = 0 := by
  refine le_antisymm ?_ bot_le
  refine iSup₂_le fun k hk ↦ ?_
  cases k with
  | zero => simp
  | succ m => exact (hG (hk.connected (Nat.succ_pos m))).elim

end SpanningTreePacking

/-! ### 4. The Nash-Williams--Tutte Theorem (1961) -/

section NashWilliamsTutte

variable {V : Type*}

private lemma pred_card_parts_le_card_crossingEdgeFinset_of_isTree [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (π : Finpartition (Finset.univ : Finset V)) :
    π.parts.card - 1 ≤ (T.crossingEdgeFinset π).card := by
  classical
  let F : Finset (Sym2 V) := T.edgeFinset \ T.crossingEdgeFinset π
  have hFsub : (F : Set (Sym2 V)) ⊆ T.edgeSet := fun e he ↦
    mem_edgeFinset.mp (Finset.sdiff_subset (Finset.mem_coe.mp he))
  let H : SimpleGraph V := fromEdgeSet (F : Set (Sym2 V))
  have hHT : H ≤ T := T.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hFsub)
  have hFcard : F.card + Nat.card H.ConnectedComponent = Fintype.card V :=
    card_add_card_connectedComponent_of_subset_edgeSet_fintype hFsub (hT.isAcyclic.anti hHT)
  have hTcard : T.edgeFinset.card + 1 = Fintype.card V :=
    IsSpanningTree.card_add_one (G := T)
      ⟨by simp, by simpa only [coe_edgeFinset, fromEdgeSet_edgeSet]⟩
  have hsplit : F.card + (T.crossingEdgeFinset π).card = T.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card (T.crossingEdgeFinset_subset_edgeFinset π)
  have hwalk_part : ∀ {u v : V}, H.Walk u v → π.part u = π.part v := by
    intro u v p
    induction p with
    | nil => rfl
    | @cons x y z hadj _ ih =>
      have heF : s(x, y) ∈ F := by
        have hm : s(x, y) ∈ H.edgeSet := hadj
        rwa [edgeSet_fromEdgeSet_of_subset hFsub, Finset.mem_coe] at hm
      have hmem := Finset.mem_sdiff.mp heF
      have hEq : π.part x = π.part y := by
        by_contra hne
        exact hmem.2 (sym2_mem_crossingEdgeFinset_iff.mpr ⟨mem_edgeFinset.mp hmem.1, hne⟩)
      exact hEq.trans ih
  let partFn : H.ConnectedComponent → π.parts :=
    ConnectedComponent.lift
      (fun v ↦ ⟨π.part v, π.part_mem.mpr (Finset.mem_univ v)⟩)
      (fun _ _ p _ ↦ Subtype.ext (hwalk_part p))
  have hsurj : Surjective partFn := by
    rintro ⟨P, hP⟩
    obtain ⟨v, hv⟩ := π.nonempty_of_mem_parts hP
    exact ⟨H.connectedComponentMk v, Subtype.ext ((π.part_eq_iff_mem hP).mpr hv)⟩
  have hparts_le : π.parts.card ≤ Nat.card H.ConnectedComponent := by
    have hle := Nat.card_le_card_of_surjective partFn hsurj
    rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  omega

/-- **Nash-Williams--Tutte Spanning-Tree Packing Theorem (1961)**: a finite connected simple graph
`G` admits `k` pairwise edge-disjoint spanning trees if and only if every vertex partition `π` of
`Finset.univ` has at least `k * (π.parts.card - 1)` crossing edges in `G`. -/
theorem Connected.hasSpanningTreePacking_iff_forall_finpartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) :
    G.HasSpanningTreePacking k ↔
      ∀ π : Finpartition (Finset.univ : Finset V),
        k * (π.parts.card - 1) ≤ (G.crossingEdgeFinset π).card := by
  classical
  constructor
  · rintro ⟨T, hT, hdisj⟩ π
    let C : Fin k → Finset (Sym2 V) := fun i ↦ (T i).crossingEdgeFinset π
    have hCsub : ∀ i, C i ⊆ G.crossingEdgeFinset π := fun i ↦
      crossingEdgeFinset_mono (hT i).1 π
    have hCpw : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint C :=
      fun i _ j _ hij ↦ by
        rw [Function.onFun, Finset.disjoint_left]
        intro e hei hej
        exact Set.disjoint_left.mp (hdisj hij)
          (mem_crossingEdgeFinset_iff.mp hei).1 (mem_crossingEdgeFinset_iff.mp hej).1
    calc
      k * (π.parts.card - 1) = ∑ _i : Fin k, (π.parts.card - 1) := by simp
      _ ≤ ∑ i : Fin k, (C i).card := Finset.sum_le_sum fun i _ ↦
          pred_card_parts_le_card_crossingEdgeFinset_of_isTree (hT i).2 π
      _ = (Finset.univ.biUnion C).card := (Finset.card_biUnion hCpw).symm
      _ ≤ (G.crossingEdgeFinset π).card :=
          Finset.card_le_card (Finset.biUnion_subset.mpr fun i _ ↦ hCsub i)
  · intro hcut
    cases k with
    | zero => exact hasSpanningTreePacking_zero G
    | succ m =>
      let M : Fin (m + 1) → Matroid (Sym2 V) := fun _ ↦ G.graphicMatroid
      have : ∀ i : Fin (m + 1), (M i).Finite := fun _ ↦ ⟨Set.toFinite _⟩
      rw [hasSpanningTreePacking_iff_exists_pairwiseDisjoint_isSpanningTree]
      have hisBase : ∀ i : Fin (m + 1), ∀ B : Set (Sym2 V),
          (M i).IsBase B ↔ IsSpanningTree G B := fun _ _ ↦
        hG.graphicMatroid_isBase_iff_isSpanningTree
      have hiff : (∃ Ts : Fin (m + 1) → Set (Sym2 V),
          (∀ i, IsSpanningTree G (Ts i)) ∧ Pairwise (Disjoint on Ts)) ↔
            (Matroid.finUnion M).rank = ∑ i : Fin (m + 1), (M i).rank := by
        rw [Matroid.finUnion_rank_eq_sum_iff M]
        exact ⟨fun ⟨Ts, hTs, hd⟩ ↦ ⟨Ts, fun i ↦ (hisBase i _).mpr (hTs i), hd⟩,
          fun ⟨Bs, hBs, hd⟩ ↦ ⟨Bs, fun i ↦ (hisBase i _).mp (hBs i), hd⟩⟩
      rw [hiff]
      refine le_antisymm (Matroid.finUnion_rank_le_sum M) ?_
      have hrankG : G.graphicMatroid.rank = Fintype.card V - 1 := by
        change G.graphicMatroid.eRank.toNat = Fintype.card V - 1
        rw [Matroid.eRank_def, graphicMatroid_ground, ← coe_edgeFinset]
        exact hG.finsetRk_graphicMatroid_edgeFinset
      have hground : (⋃ i : Fin (m + 1), (M i).E) = G.edgeSet := by ext e; simp [M]
      obtain ⟨A, hAsub, hAeq⟩ := Matroid.exists_finUnion_rk_eq M G.edgeSet
      rw [hground, Set.inter_self] at hAsub hAeq
      have hUrank : (Matroid.finUnion M).rank = (Matroid.finUnion M).rk G.edgeSet := by
        change (Matroid.finUnion M).eRank.toNat = ((Matroid.finUnion M).eRk G.edgeSet).toNat
        rw [Matroid.eRank_def, Matroid.finUnion_ground, hground]
      rw [show ∑ i : Fin (m + 1), (M i).rank = (m + 1) * (Fintype.card V - 1) by simp [M, hrankG],
        hUrank, hAeq]
      let Af : Finset (Sym2 V) := A.toFinset
      have hAf_coe : (Af : Set (Sym2 V)) = A := Set.coe_toFinset A
      let H : SimpleGraph V := fromEdgeSet A
      have hrkA : G.graphicMatroid.rk A + Nat.card H.ConnectedComponent = Fintype.card V := by
        have h := finsetRk_graphicMatroid_add_card_connectedComponent_of_subset_fintype (G := G)
          (hAf_coe.symm ▸ hAsub)
        rwa [Matroid.finsetRk_def, hAf_coe] at h
      let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
      let partOf : H.ConnectedComponent → Finset V :=
        fun C ↦ Finset.univ.filter fun v ↦ H.connectedComponentMk v = C
      have hout_eq : ∀ C : H.ConnectedComponent, H.connectedComponentMk C.out = C := Quot.out_eq
      have hpartOf_ne : ∀ C, (partOf C).Nonempty :=
        fun C ↦ ⟨C.out, by simp [partOf, hout_eq]⟩
      have hpartOf_inj : Injective partOf := fun C₁ C₂ hEq ↦ by
        have hmem : C₁.out ∈ partOf C₂ :=
          hEq ▸ (by simp [partOf, hout_eq] : C₁.out ∈ partOf C₁)
        simpa only [partOf, Finset.mem_filter, Finset.mem_univ, true_and, hout_eq] using hmem
      let parts : Finset (Finset V) := Finset.univ.image partOf
      let π : Finpartition (Finset.univ : Finset V) :=
        Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
          (fun v _ ↦ ⟨partOf (H.connectedComponentMk v),
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by simp [partOf]⟩,
            fun P ⟨hP, hvP⟩ ↦ by
              obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hP
              simp only [partOf, Finset.mem_filter, Finset.mem_univ, true_and] at hvP
              rw [hvP]⟩)
          (fun hmem ↦ by
            obtain ⟨C, -, hC⟩ := Finset.mem_image.mp hmem
            exact (hpartOf_ne C).ne_empty hC)
      have hπ_card : π.parts.card = Nat.card H.ConnectedComponent := by
        change parts.card = _
        rw [Finset.card_image_of_injective _ hpartOf_inj, Finset.card_univ,
          Nat.card_eq_fintype_card]
      have hcross_sub : (G.crossingEdgeFinset π : Set (Sym2 V)) ⊆ G.edgeSet \ A := by
        intro e he
        induction e using Sym2.inductionOn with
        | _ u v =>
          obtain ⟨heG, hcross⟩ := mem_crossingEdgeFinset_iff.mp (Finset.mem_coe.mp he)
          refine ⟨heG, fun heA ↦ ?_⟩
          have hadjH : H.Adj u v := by
            rw [← mem_edgeSet, edgeSet_fromEdgeSet_of_subset hAsub]; exact heA
          have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
            ConnectedComponent.eq.mpr hadjH.reachable
          refine hcross (partOf (H.connectedComponentMk u))
            (Finset.mem_image_of_mem _ (Finset.mem_univ _)) fun x hx ↦ ?_
          rcases Sym2.mem_iff.mp hx with rfl | rfl
          · simp [partOf]
          · simp [partOf, hcomp]
      have hcut_π : (m + 1) * (Nat.card H.ConnectedComponent - 1) ≤ (G.edgeSet \ A).ncard := by
        rw [← hπ_card]
        exact (hcut π).trans
          (Set.ncard_coe_finset (G.crossingEdgeFinset π) ▸
            Set.ncard_le_ncard hcross_sub (Set.toFinite _))
      have hCpos : 1 ≤ Nat.card H.ConnectedComponent := by
        have : Nonempty H.ConnectedComponent := ⟨H.connectedComponentMk hG.nonempty.some⟩
        exact Nat.card_pos
      have hadd : G.graphicMatroid.rk A + (Nat.card H.ConnectedComponent - 1) =
          Fintype.card V - 1 := by omega
      rw [show ∑ i : Fin (m + 1), (M i).rk A = (m + 1) * G.graphicMatroid.rk A by simp [M]]
      calc
        (m + 1) * (Fintype.card V - 1)
          = (m + 1) * G.graphicMatroid.rk A + (m + 1) * (Nat.card H.ConnectedComponent - 1) := by
              rw [← mul_add, hadd]
        _ ≤ (m + 1) * G.graphicMatroid.rk A + (G.edgeSet \ A).ncard :=
              Nat.add_le_add_left hcut_π _

/-- `ℕ∞`-threshold formulation of the Nash-Williams--Tutte Theorem: for a finite connected
graph `G`, `k ≤ τ(G)` iff `k * (|π| - 1) ≤ e_G(π)` for every vertex partition `π`. -/
theorem Connected.le_spanningTreePackingNumber_iff_forall_finpartition [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (k : ℕ) :
    (k : ℕ∞) ≤ G.spanningTreePackingNumber ↔
      ∀ π : Finpartition (Finset.univ : Finset V),
        k * (π.parts.card - 1) ≤ (G.crossingEdgeFinset π).card := by
  rw [← hasSpanningTreePacking_iff_le_spanningTreePackingNumber,
    hG.hasSpanningTreePacking_iff_forall_finpartition]

/-- Complete graph spanning-tree packing: whenever `2 * k ≤ Fintype.card V`, the complete graph
`⊤ : SimpleGraph V` admits `k` pairwise edge-disjoint spanning trees. -/
theorem hasSpanningTreePacking_top_of_two_mul_le [Fintype V] {k : ℕ}
    (hk : 2 * k ≤ Fintype.card V) : (⊤ : SimpleGraph V).HasSpanningTreePacking k := by
  classical
  cases k with
  | zero => exact hasSpanningTreePacking_zero ⊤
  | succ m =>
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have htop : (⊤ : SimpleGraph V).Connected := connected_top
    rw [htop.hasSpanningTreePacking_iff_forall_finpartition]
    intro π
    have hbd : ∀ P ∈ π.parts,
        ((⊤ : SimpleGraph V).edgeBoundaryFinset P).card = P.card * (Fintype.card V - P.card) := by
      intro P _
      rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
      have hterm : ∀ v ∈ P,
          ((⊤ : SimpleGraph V).neighborFinset v \ P).card = Fintype.card V - P.card := by
        intro v hv
        have hEq : (⊤ : SimpleGraph V).neighborFinset v \ P = Pᶜ := by
          ext w
          simp only [Finset.mem_sdiff, mem_neighborFinset, top_adj, Finset.mem_compl]
          exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨fun hvw ↦ hw (hvw ▸ hv), hw⟩⟩
        rw [hEq, Finset.card_compl]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hsum_parts : ∑ P ∈ π.parts, P.card = Fintype.card V := by
      rw [← Finset.card_univ]
      conv_rhs => rw [← π.biUnion_parts]
      rw [Finset.card_biUnion π.supIndep.pairwiseDisjoint]
      rfl
    have hsum_compl :
        ∑ P ∈ π.parts, (Fintype.card V - P.card) = (π.parts.card - 1) * Fintype.card V := by
      have hadd : (∑ P ∈ π.parts, (Fintype.card V - P.card)) + ∑ P ∈ π.parts, P.card =
          π.parts.card * Fintype.card V := by
        rw [← Finset.sum_add_distrib]
        calc
          ∑ P ∈ π.parts, (Fintype.card V - P.card + P.card)
            = ∑ _P ∈ π.parts, Fintype.card V :=
                Finset.sum_congr rfl fun P _ ↦ Nat.sub_add_cancel (Finset.card_le_univ P)
          _ = π.parts.card * Fintype.card V := by simp
      have hne : 1 ≤ π.parts.card :=
        Finset.one_le_card.mpr (π.parts_nonempty Finset.univ_nonempty.ne_empty)
      rw [hsum_parts] at hadd
      have hmul : (π.parts.card - 1) * Fintype.card V + Fintype.card V =
          π.parts.card * Fintype.card V := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hne)]
      omega
    have hle_sum : (π.parts.card - 1) * Fintype.card V ≤
        2 * ((⊤ : SimpleGraph V).crossingEdgeFinset π).card := by
      rw [two_mul_card_crossingEdgeFinset_eq_sum_card_edgeBoundaryFinset, ← hsum_compl]
      refine Finset.sum_le_sum fun P hP ↦ ?_
      rw [hbd P hP]
      exact Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr (π.nonempty_of_mem_parts hP))
    have h2 : 2 * ((m + 1) * (π.parts.card - 1)) ≤ (π.parts.card - 1) * Fintype.card V := by
      calc
        2 * ((m + 1) * (π.parts.card - 1)) = (π.parts.card - 1) * (2 * (m + 1)) := by ring
        _ ≤ (π.parts.card - 1) * Fintype.card V := Nat.mul_le_mul_left _ hk
    omega

/-- For any finite nontrivial vertex type `V`, the spanning-tree packing number of the complete
graph `⊤ : SimpleGraph V` is `⌊|V| / 2⌋`. -/
theorem spanningTreePackingNumber_top [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).spanningTreePackingNumber = ↑(Fintype.card V / 2) := by
  classical
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun k hk ↦ ?_
    have hcard := hk.mul_pred_card_le_card_edgeFinset
    rw [card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right] at hcard
    have h2 : (2 * k) * (Fintype.card V - 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left 2 hcard).trans (Nat.mul_div_le _ 2)
    have hpos : 0 < Fintype.card V - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    have h2k : 2 * k ≤ Fintype.card V := Nat.le_of_mul_le_mul_right h2 hpos
    exact_mod_cast (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr (by omega)
  · exact (hasSpanningTreePacking_iff_le_spanningTreePackingNumber _).mp
      (hasSpanningTreePacking_top_of_two_mul_le (Nat.mul_div_le (Fintype.card V) 2))

end NashWilliamsTutte

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `K_4` admits `2` pairwise edge-disjoint spanning trees. -/
theorem hasSpanningTreePacking_top_fin_four_two :
    (⊤ : SimpleGraph (Fin 4)).HasSpanningTreePacking 2 :=
  hasSpanningTreePacking_top_of_two_mul_le (by simp)

/-- `K_4` does not admit `3` pairwise edge-disjoint spanning trees (as `3 * 3 > 6`). -/
theorem not_hasSpanningTreePacking_top_fin_four_three :
    ¬ (⊤ : SimpleGraph (Fin 4)).HasSpanningTreePacking 3 := fun h ↦ by
  have hle := h.mul_pred_card_le_card_edgeFinset
  rw [card_edgeFinset_top_eq_card_choose_two] at hle
  simp [Nat.choose] at hle

/-- The spanning-tree packing number of `K_4` equals `2`. -/
theorem spanningTreePackingNumber_top_fin_four :
    (⊤ : SimpleGraph (Fin 4)).spanningTreePackingNumber = 2 := by
  rw [spanningTreePackingNumber_top]; norm_num

/-- The spanning-tree packing number of `K_3` equals `1`. -/
theorem spanningTreePackingNumber_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).spanningTreePackingNumber = 1 := by
  rw [spanningTreePackingNumber_top]; norm_num

/-- The empty graph on `Fin 2` admits no spanning tree. -/
theorem not_hasSpanningTreePacking_one_bot_fin_two :
    ¬ (⊥ : SimpleGraph (Fin 2)).HasSpanningTreePacking 1 := by
  rw [hasSpanningTreePacking_one_iff_connected]
  intro h
  obtain ⟨p⟩ := h.preconnected 0 1
  cases p with | cons hadj _ => exact hadj

/-- The spanning-tree packing number of the empty graph on `Fin 2` equals `0`. -/
theorem spanningTreePackingNumber_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).spanningTreePackingNumber = 0 :=
  spanningTreePackingNumber_eq_zero_of_not_connected fun h ↦
    not_hasSpanningTreePacking_one_bot_fin_two ((hasSpanningTreePacking_one_iff_connected _).mpr h)

end Witnesses

end SimpleGraph
