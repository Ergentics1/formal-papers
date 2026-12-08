module

public import PaperLib.Combinatorics.SimpleGraph.ChromaticPolynomial.Basic
public import PaperLib.Optimization.Combinatorial.SpanningTree

import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Spanning-Tree Majorants and Sign Alternation for Connected Subgraph Activities

This module establishes the deletion-contraction sign alternation and spanning-tree majorant for the
connected spanning-subgraph alternating sum of a finite simple graph, proved under standard Lean
axioms:

1. **Connected spanning-subgraph alternating sum and spanning-tree finset**: We define the finite
   set `SimpleGraph.spanningTreeEdgeFinset` of spanning trees (identifying membership with
   `PaperLib.SimpleGraph.IsSpanningTree`) and the connected spanning-subgraph alternating sum
   `SimpleGraph.connectedSpanningAlternatingSum` ($\mu(G) = \sum_{F \subseteq E(G),\, c(V, F) = 1}
   (-1)^{|F|} = [X^1] P_G(X)$), both without decidability typeclasses in their signatures.
2. **Deletion-contraction sign alternation and spanning-tree majorant**: By edge
   deletion-contraction onto `{w : V // w ≠ v₀}`, we prove that on every nonempty finite vertex
   type `V`, $(-1)^{|V| - 1} \mu(G) \ge 0$ and $(-1)^{|V| - 1} \mu(G) \le |\mathcal{T}(G)|$, whence
   $|\mu(G)| \le |\mathcal{T}(G)|$ unconditionally.
3. **Concrete separation witnesses on `Fin 3`**: On $K_3$, $|\mu(K_3)| = 2 < 3 = |\mathcal{T}(K_3)|$
   witnesses strict inequality due to cycle cancellation, while on $P_3$,
   $|\mu(P_3)| = 1 = |\mathcal{T}(P_3)|$ witnesses tightness on trees.

## Main declarations

- **Spanning-tree finset and connected alternating sum**: `SimpleGraph.spanningTreeEdgeFinset`,
  `SimpleGraph.spanningTreeEdgeFinset_def`, `SimpleGraph.spanningTreeEdgeFinset_eq_filter`,
  `SimpleGraph.mem_spanningTreeEdgeFinset`,
  `SimpleGraph.mem_spanningTreeEdgeFinset_iff_isSpanningTree`,
  `SimpleGraph.spanningTreeEdgeFinset_of_isEmpty`, `SimpleGraph.spanningTreeEdgeFinset_of_unique`,
  `SimpleGraph.card_spanningTreeEdgeFinset_of_unique`,
  `SimpleGraph.Iso.card_spanningTreeEdgeFinset_eq`,
  `SimpleGraph.connectedSpanningAlternatingSum`, `SimpleGraph.connectedSpanningAlternatingSum_def`,
  `SimpleGraph.connectedSpanningAlternatingSum_eq_sum_filter`,
  `SimpleGraph.connectedSpanningAlternatingSum_eq_coeff_one`,
  `SimpleGraph.connectedSpanningAlternatingSum_of_isEmpty`,
  `SimpleGraph.connectedSpanningAlternatingSum_of_unique`,
  `SimpleGraph.Iso.connectedSpanningAlternatingSum_eq`.
- **Deletion-contraction sign alternation and tree bound**:
  `SimpleGraph.neg_one_pow_mul_connectedSpanningAlternatingSum_nonneg`,
  `SimpleGraph.neg_one_pow_mul_connectedSpanningAlternatingSum_le`,
  `SimpleGraph.abs_connectedSpanningAlternatingSum_le_card_spanningTreeEdgeFinset`.
- **Three-vertex witnesses**: `SimpleGraph.connectedSpanningAlternatingSum_top_fin_three`,
  `SimpleGraph.card_spanningTreeEdgeFinset_top_fin_three`,
  `SimpleGraph.connectedSpanningAlternatingSum_lt_card_spanningTreeEdgeFinset_top_fin_three`,
  `SimpleGraph.connectedSpanningAlternatingSum_pathGraph_three`,
  `SimpleGraph.card_spanningTreeEdgeFinset_pathGraph_three`.
-/

public section

namespace SimpleGraph

/-! ### 1. Finite Spanning-Tree Finset and Connected Spanning Alternating Sum -/

section Definitions

variable {V W : Type*}

/-- The finite set $\mathcal{T}(G)$ of spanning trees of a finite simple graph `G`, represented as
edge subsets `T : Finset (Sym2 V)` of `G` with one spanning connected component and
`|T| + 1 = |V|`. Defined without decidability typeclasses in its signature. -/
noncomputable def spanningTreeEdgeFinset [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) := by
  classical
  exact {T ∈ G.edgeFinset.powerset |
    spanningComponentCount T = 1 ∧ T.card + 1 = Fintype.card V}

/-- Definitional unfolding of `SimpleGraph.spanningTreeEdgeFinset` via `G.edgeSet.toFinite`. -/
theorem spanningTreeEdgeFinset_def [Fintype V] (G : SimpleGraph V) :
    G.spanningTreeEdgeFinset = {T ∈ G.edgeSet.toFinite.toFinset.powerset |
      spanningComponentCount T = 1 ∧ T.card + 1 = Fintype.card V} := by
  classical
  unfold spanningTreeEdgeFinset
  have h : G.edgeFinset = G.edgeSet.toFinite.toFinset := by ext e; simp
  rw [h]

/-- Representation of `SimpleGraph.spanningTreeEdgeFinset` as a filter over `G.edgeFinset.powerset`
for any `[Fintype G.edgeSet]` instance. -/
theorem spanningTreeEdgeFinset_eq_filter [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.spanningTreeEdgeFinset = {T ∈ G.edgeFinset.powerset |
      spanningComponentCount T = 1 ∧ T.card + 1 = Fintype.card V} := by
  rw [spanningTreeEdgeFinset_def]
  have h : G.edgeSet.toFinite.toFinset = G.edgeFinset := by ext e; simp
  rw [h]

@[simp, grind =]
theorem mem_spanningTreeEdgeFinset [Fintype V] {G : SimpleGraph V} {T : Finset (Sym2 V)} :
    T ∈ G.spanningTreeEdgeFinset ↔
      (T : Set (Sym2 V)) ⊆ G.edgeSet ∧ spanningComponentCount T = 1 ∧
        T.card + 1 = Fintype.card V := by
  rw [spanningTreeEdgeFinset_def, Finset.mem_filter, Finset.mem_powerset,
    ← Finset.coe_subset, Set.Finite.coe_toFinset]

private lemma isAcyclic_fromEdgeSet_of_card_eq [Fintype V] {F : Finset (Sym2 V)}
    (hcard : spanningComponentCount F + F.card = Fintype.card V) :
    (fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := by
  classical
  intro v c hc
  cases c with
  | nil => exact hc.not_nil Walk.Nil.nil
  | @cons v w _ hadj p =>
    have hmem : s(v, w) ∈ F := ((fromEdgeSet_adj _).mp hadj).1
    have hnodup : (s(v, w) :: p.edges).Nodup := hc.edges_nodup
    have hnot_mem : s(v, w) ∉ p.edges := (List.nodup_cons.mp hnodup).1
    have hp_sub : ∀ e ∈ p.edges,
        e ∈ (fromEdgeSet ((F.erase s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))).edgeSet := by
      intro e he
      have he_edge := p.edges_subset_edgeSet he
      rw [edgeSet_fromEdgeSet] at he_edge ⊢
      refine ⟨Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨?_, he_edge.1⟩), he_edge.2⟩
      exact fun heq ↦ hnot_mem (heq ▸ he)
    have hreach :
        (fromEdgeSet ((F.erase s(v, w) : Finset (Sym2 V)) : Set (Sym2 V))).Reachable v w :=
      (p.transfer _ hp_sub).reachable.symm
    have hcomp : spanningComponentCount F = spanningComponentCount (F.erase s(v, w)) := by
      conv_lhs => rw [← Finset.insert_erase hmem]
      exact spanningComponentCount_insert_of_reachable (F.erase s(v, w)) hreach
    have hle := card_le_spanningComponentCount_add_card (F.erase s(v, w))
    have herase := Finset.card_erase_add_one hmem
    omega

/-- Membership of `T` in `G.spanningTreeEdgeFinset` is equivalent to
`PaperLib.SimpleGraph.IsSpanningTree G (T : Set _)`. -/
theorem mem_spanningTreeEdgeFinset_iff_isSpanningTree [Fintype V] {G : SimpleGraph V}
    {T : Finset (Sym2 V)} :
    T ∈ G.spanningTreeEdgeFinset ↔ PaperLib.SimpleGraph.IsSpanningTree G (T : Set (Sym2 V)) := by
  rw [mem_spanningTreeEdgeFinset, isSpanningTree_iff]
  refine ⟨fun ⟨hTG, hcomp, hcard⟩ ↦ ⟨hTG, ?_⟩, fun ⟨hTG, htree⟩ ↦ ⟨hTG, ?_, ?_⟩⟩
  · have hpos : 0 < Fintype.card V := by omega
    have : Nonempty V := Fintype.card_pos_iff.mp hpos
    have hconn : (fromEdgeSet (T : Set (Sym2 V))).Connected := by
      rw [← card_connectedComponent_eq_one_iff, ← spanningComponentCount_def]
      exact hcomp
    exact ⟨hconn, isAcyclic_fromEdgeSet_of_card_eq (by omega)⟩
  · rw [spanningComponentCount_def]
    exact card_connectedComponent_eq_one_iff.mpr htree.connected
  · have h := card_add_card_connectedComponent_of_subset_edgeSet_fintype hTG htree.isAcyclic
    rw [card_connectedComponent_eq_one_iff.mpr htree.connected] at h
    exact h

@[simp, grind =]
theorem spanningTreeEdgeFinset_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.spanningTreeEdgeFinset = ∅ := by
  ext T; simp [Fintype.card_eq_zero]

@[simp, grind =]
theorem spanningTreeEdgeFinset_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    G.spanningTreeEdgeFinset = {∅} := by
  ext T
  simp only [mem_spanningTreeEdgeFinset, Fintype.card_unique, Finset.mem_singleton]
  refine ⟨fun ⟨_, _, hcard⟩ ↦ Finset.card_eq_zero.mp (by omega), fun hT ↦ ?_⟩
  subst hT; simp

/-- On a singleton vertex type, every simple graph has a unique spanning tree (`∅`). -/
@[grind =]
theorem card_spanningTreeEdgeFinset_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    G.spanningTreeEdgeFinset.card = 1 := by
  rw [spanningTreeEdgeFinset_of_unique]; rfl

/-- Graph isomorphisms preserve the number of spanning trees. -/
theorem Iso.card_spanningTreeEdgeFinset_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.spanningTreeEdgeFinset.card = H.spanningTreeEdgeFinset.card := by
  classical
  let fEdge : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  let gEdge : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  refine Finset.card_bij (fun T _ ↦ T.map fEdge) ?_ ?_ ?_
  · intro T hT
    rw [mem_spanningTreeEdgeFinset_iff_isSpanningTree] at hT ⊢
    have hmap_sub : ((T.map fEdge : Finset (Sym2 W)) : Set (Sym2 W)) ⊆ H.edgeSet := by
      intro x hx
      rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
      induction y using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := by simpa [mem_edgeSet] using hT.1 (Finset.mem_coe.mpr hy)
      change s(e a, e b) ∈ H.edgeSet
      rw [mem_edgeSet]
      exact e.map_adj_iff.mpr hab
    have hiso : fromEdgeSet (T : Set (Sym2 V)) ≃g
        fromEdgeSet ((T.map fEdge : Finset (Sym2 W)) : Set (Sym2 W)) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := fun {a b} ↦ by
          simp only [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map, fEdge,
            Function.Embedding.coeFn_mk, ne_eq, EmbeddingLike.apply_eq_iff_eq]
          refine ⟨fun ⟨⟨y, hy, hy_eq⟩, hab⟩ ↦ ⟨?_, hab⟩,
            fun ⟨habT, hab⟩ ↦ ⟨⟨s(a, b), habT, rfl⟩, hab⟩⟩
          have hyeq : y = s(a, b) := Sym2.map.injective e.injective hy_eq
          exact hyeq ▸ hy }
    exact ⟨hmap_sub, ⟨hiso.connected_iff.mp hT.2.connected,
      fun _ c hc ↦ hT.2.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩⟩
  · intro T₁ _ T₂ _ heq
    exact Finset.map_injective fEdge heq
  · intro T' hT'
    rw [mem_spanningTreeEdgeFinset_iff_isSpanningTree] at hT'
    refine ⟨T'.map gEdge, ?_, ?_⟩
    · rw [mem_spanningTreeEdgeFinset_iff_isSpanningTree]
      have hmap_sub : ((T'.map gEdge : Finset (Sym2 V)) : Set (Sym2 V)) ⊆ G.edgeSet := by
        intro x hx
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨y, hy, rfl⟩
        induction y using Sym2.ind with | _ a b =>
        have hab : H.Adj a b := by simpa [mem_edgeSet] using hT'.1 (Finset.mem_coe.mpr hy)
        change s(e.symm a, e.symm b) ∈ G.edgeSet
        rw [mem_edgeSet]
        exact e.symm.map_adj_iff.mpr hab
      have hiso : fromEdgeSet (T' : Set (Sym2 W)) ≃g
          fromEdgeSet ((T'.map gEdge : Finset (Sym2 V)) : Set (Sym2 V)) :=
        { toEquiv := e.symm.toEquiv
          map_rel_iff' := fun {a b} ↦ by
            simp only [fromEdgeSet_adj, Finset.mem_coe, Finset.mem_map, gEdge,
              Function.Embedding.coeFn_mk, ne_eq, EmbeddingLike.apply_eq_iff_eq]
            refine ⟨fun ⟨⟨y, hy, hy_eq⟩, hab⟩ ↦ ⟨?_, hab⟩,
              fun ⟨habT, hab⟩ ↦ ⟨⟨s(a, b), habT, rfl⟩, hab⟩⟩
            have hyeq : y = s(a, b) := Sym2.map.injective e.symm.injective hy_eq
            exact hyeq ▸ hy }
      exact ⟨hmap_sub, ⟨hiso.connected_iff.mp hT'.2.connected,
        fun _ c hc ↦ hT'.2.isAcyclic (c.map hiso.symm.toHom) (hc.map hiso.symm.injective)⟩⟩
    · ext x
      simp only [Finset.mem_map, fEdge, gEdge, Function.Embedding.coeFn_mk]
      refine ⟨?_, fun hx ↦ ⟨Sym2.map e.symm x, ⟨x, hx, rfl⟩, ?_⟩⟩
      · rintro ⟨y, ⟨z, hz, hy⟩, hx⟩
        subst hy hx
        convert hz
        ext w; simp
      · induction x using Sym2.ind with | _ a b => simp

/-- The **connected spanning-subgraph alternating sum**
$\mu(G) := \sum_{F \subseteq E(G),\, c(V, F) = 1} (-1)^{|F|} \in \mathbb{Z}$ of a finite simple
graph `G`, defined without decidability typeclasses in its signature. -/
noncomputable def connectedSpanningAlternatingSum [Fintype V] (G : SimpleGraph V) : ℤ := by
  classical
  exact ∑ F ∈ G.edgeFinset.powerset with spanningComponentCount F = 1, (-1 : ℤ) ^ F.card

/-- Definitional unfolding of `SimpleGraph.connectedSpanningAlternatingSum` via
`G.edgeSet.toFinite`. -/
theorem connectedSpanningAlternatingSum_def [Fintype V] (G : SimpleGraph V) :
    G.connectedSpanningAlternatingSum =
      ∑ F ∈ G.edgeSet.toFinite.toFinset.powerset with spanningComponentCount F = 1,
        (-1 : ℤ) ^ F.card := by
  classical
  unfold connectedSpanningAlternatingSum
  have h : G.edgeFinset = G.edgeSet.toFinite.toFinset := by ext e; simp
  rw [h]

/-- Representation of `SimpleGraph.connectedSpanningAlternatingSum` as a filtered sum over
`G.edgeFinset.powerset` for any `[Fintype G.edgeSet]` instance. -/
theorem connectedSpanningAlternatingSum_eq_sum_filter [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.connectedSpanningAlternatingSum =
      ∑ F ∈ G.edgeFinset.powerset with spanningComponentCount F = 1, (-1 : ℤ) ^ F.card := by
  rw [connectedSpanningAlternatingSum_def]
  have h : G.edgeSet.toFinite.toFinset = G.edgeFinset := by ext e; simp
  rw [h]

/-- `G.connectedSpanningAlternatingSum` equals the linear coefficient `[X^1] P_G(X)` of the
chromatic polynomial `G.chromaticPolynomial`. -/
theorem connectedSpanningAlternatingSum_eq_coeff_one [Fintype V] (G : SimpleGraph V) :
    G.connectedSpanningAlternatingSum = G.chromaticPolynomial.coeff 1 := by
  classical
  rw [connectedSpanningAlternatingSum_eq_sum_filter, chromaticPolynomial_eq_sum_powerset,
    ← Polynomial.lcoeff_apply, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hC : (-1 : Polynomial ℤ) ^ F.card = Polynomial.C ((-1 : ℤ) ^ F.card) := by simp
  rw [Polynomial.lcoeff_apply, hC, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h1 h2 h3
  · ring
  · exact absurd h1.symm h2
  · exact absurd h3.symm h1
  · ring

@[simp, grind =]
theorem connectedSpanningAlternatingSum_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    G.connectedSpanningAlternatingSum = 0 := by
  rw [connectedSpanningAlternatingSum_eq_coeff_one]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    (by rw [natDegree_chromaticPolynomial, Fintype.card_eq_zero]; exact Nat.one_pos)

@[simp, grind =]
theorem connectedSpanningAlternatingSum_of_unique [Fintype V] [Unique V] (G : SimpleGraph V) :
    G.connectedSpanningAlternatingSum = 1 := by
  rw [connectedSpanningAlternatingSum_eq_coeff_one]
  simpa [Fintype.card_unique] using coeff_chromaticPolynomial_card_sub_zero G

/-- Graph isomorphisms preserve `connectedSpanningAlternatingSum`. -/
theorem Iso.connectedSpanningAlternatingSum_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.connectedSpanningAlternatingSum = H.connectedSpanningAlternatingSum := by
  rw [connectedSpanningAlternatingSum_eq_coeff_one, connectedSpanningAlternatingSum_eq_coeff_one,
    e.chromaticPolynomial_eq]

end Definitions

/-! ### 2. Deletion-Contraction Positivity and Spanning-Tree Majorant -/

section DeletionContraction

universe u

private def contractVert {V : Type u} [DecidableEq V] {u v₀ : V} (huv : u ≠ v₀) (x : V) :
    {w : V // w ≠ v₀} :=
  if hx : x = v₀ then ⟨u, huv⟩ else ⟨x, hx⟩

private lemma contractVert_coe {V : Type u} [DecidableEq V] {u v₀ : V} (huv : u ≠ v₀)
    (x : {w : V // w ≠ v₀}) :
    contractVert huv x.1 = x := by
  simp [contractVert, x.2]

private lemma contractVert_right {V : Type u} [DecidableEq V] {u v₀ : V} (huv : u ≠ v₀) :
    contractVert huv v₀ = ⟨u, huv⟩ := by
  simp [contractVert]

private lemma contractVert_left {V : Type u} [DecidableEq V] {u v₀ : V} (huv : u ≠ v₀) :
    contractVert huv u = ⟨u, huv⟩ := by
  simp [contractVert, huv]

private lemma not_isDiag_map_contractVert {V : Type u} [DecidableEq V] {u v₀ : V} (huv : u ≠ v₀)
    {d : Sym2 V} (hd_diag : ¬ d.IsDiag) (hd_ne : d ≠ s(u, v₀)) :
    ¬ (Sym2.map (contractVert huv) d).IsDiag := by
  induction d using Sym2.ind with | _ a b =>
  rw [Sym2.mk_isDiag_iff] at hd_diag
  change ¬ (s(contractVert huv a, contractVert huv b)).IsDiag
  rw [Sym2.mk_isDiag_iff]
  intro heq
  by_cases ha : a = v₀ <;> by_cases hb : b = v₀
  · exact hd_diag (ha.trans hb.symm)
  · simp only [contractVert, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact hd_ne (by rw [ha, ← heq, Sym2.eq_swap])
  · simp only [contractVert, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact hd_ne (by rw [hb, heq])
  · simp only [contractVert, ha, hb, ↓reduceDIte, Subtype.mk.injEq] at heq
    exact hd_diag heq

private lemma spanningComponentCount_insert_eq_image_contractVert {V : Type u} [Fintype V]
    [DecidableEq V] {u v₀ : V} (huv : u ≠ v₀) {F₀ : Finset (Sym2 V)}
    (hF₀_diag : ∀ d ∈ F₀, ¬ d.IsDiag) (hF₀_ne : s(u, v₀) ∉ F₀) :
    spanningComponentCount (insert s(u, v₀) F₀) =
      spanningComponentCount (F₀.image (Sym2.map (contractVert huv))) := by
  let V' := {w : V // w ≠ v₀}
  let π : V → V' := contractVert huv
  let H₁ := fromEdgeSet ((insert s(u, v₀) F₀ : Finset (Sym2 V)) : Set (Sym2 V))
  let H₂ := fromEdgeSet ((F₀.image (Sym2.map π) : Finset (Sym2 V')) : Set (Sym2 V'))
  rw [spanningComponentCount_eq_card, spanningComponentCount_eq_card]
  have hadj_uv₀ : H₁.Adj u v₀ :=
    (fromEdgeSet_adj _).mpr ⟨Finset.mem_coe.mpr (Finset.mem_insert_self _ _), huv⟩
  have hreach_pi : ∀ a : V, H₁.Reachable a (π a).1 := fun a ↦ by
    by_cases ha : a = v₀
    · subst ha; simp only [π, contractVert_right]; exact hadj_uv₀.symm.reachable
    · simp [π, contractVert, ha]
  have hwalk₁ : ∀ a b : V, H₁.Reachable a b → H₂.Reachable (π a) (π b) := by
    rintro a b ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons x y z hadj _ ih =>
      rcases (fromEdgeSet_adj _).mp hadj with ⟨hmem, hxy⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hmem) with heq | hxF₀
      · have hpxy : π x = π y := by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [π, contractVert_left, contractVert_right]
        exact hpxy ▸ ih
      · have hne' : π x ≠ π y := by
          have hnd := not_isDiag_map_contractVert huv (hF₀_diag s(x, y) hxF₀)
            (fun h ↦ hF₀_ne (h ▸ hxF₀))
          change ¬ (s(π x, π y)).IsDiag at hnd
          rwa [Sym2.mk_isDiag_iff] at hnd
        have hadj₂ : H₂.Adj (π x) (π y) := (fromEdgeSet_adj _).mpr
          ⟨Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s(x, y), hxF₀, rfl⟩), hne'⟩
        exact hadj₂.reachable.trans ih
  have hwalk₂ : ∀ x y : V', H₂.Reachable x y → H₁.Reachable x.1 y.1 := by
    rintro x y ⟨p⟩
    induction p with
    | nil => exact .rfl
    | @cons x y z hadj _ ih =>
      rcases (fromEdgeSet_adj _).mp hadj with ⟨hmem, _⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hmem) with ⟨d, hdF₀, hd_eq⟩
      induction d using Sym2.ind with | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hF₀_diag s(a, b) hdF₀
      have hadj₁ : H₁.Adj a b := (fromEdgeSet_adj _).mpr
        ⟨Finset.mem_coe.mpr (Finset.mem_insert_of_mem hdF₀), hab⟩
      have hab₁ : H₁.Reachable (π a).1 (π b).1 :=
        (hreach_pi a).symm.trans (hadj₁.reachable.trans (hreach_pi b))
      change s(π a, π b) = s(x, y) at hd_eq
      rcases Sym2.eq_iff.mp hd_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hab₁.trans ih
      · exact hab₁.symm.trans ih
  refine Fintype.card_congr
    { toFun := ConnectedComponent.lift (fun a ↦ H₂.connectedComponentMk (π a))
        fun a b p _ ↦ ConnectedComponent.sound (hwalk₁ a b p.reachable)
      invFun := ConnectedComponent.lift (fun x ↦ H₁.connectedComponentMk x.1)
        fun x y p _ ↦ ConnectedComponent.sound (hwalk₂ x y p.reachable)
      left_inv := fun C ↦ C.ind fun a ↦ ConnectedComponent.sound (hreach_pi a).symm
      right_inv := fun C ↦ C.ind fun x ↦ by
        change H₂.connectedComponentMk (contractVert huv x.1) = H₂.connectedComponentMk x
        rw [contractVert_coe] }

private lemma sum_powerset_erase_empty_neg_one_pow {α : Type*} [DecidableEq α] {A : Finset α}
    (hA : A.Nonempty) :
    ∑ B ∈ A.powerset.erase ∅, (-1 : ℤ) ^ B.card = -1 := by
  have htot : ∑ B ∈ A.powerset, (-1 : ℤ) ^ B.card = 0 := by
    induction A using Finset.induction with
    | empty => exact absurd hA Finset.not_nonempty_empty
    | insert a s ha _ =>
      rw [Finset.powerset_insert,
        Finset.sum_union (Finset.disjoint_iff_ne.mpr fun t₁ ht₁ t₂ ht₂ h ↦ by
          rcases Finset.mem_image.mp ht₂ with ⟨w, _, rfl⟩
          exact ha (Finset.mem_powerset.mp ht₁ (h ▸ Finset.mem_insert_self a w))),
        Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ by
          have ha₁ : a ∉ t₁ := fun hm ↦ ha (Finset.mem_powerset.mp ht₁ hm)
          have ha₂ : a ∉ t₂ := fun hm ↦ ha (Finset.mem_powerset.mp ht₂ hm)
          simpa [ha₁, ha₂] using congrArg (Finset.erase · a) h)]
      have hneg : ∑ x ∈ s.powerset, (-1 : ℤ) ^ (insert a x).card =
          - ∑ x ∈ s.powerset, (-1 : ℤ) ^ x.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hat : a ∉ t := fun hm ↦ ha (Finset.mem_powerset.mp ht hm)
        rw [Finset.card_insert_of_notMem hat, pow_succ]; ring
      rw [hneg]; ring
  have hempty : (∅ : Finset α) ∈ A.powerset := Finset.empty_mem_powerset A
  have hadd := Finset.add_sum_erase A.powerset (fun B : Finset α ↦ (-1 : ℤ) ^ B.card) hempty
  simp only [Finset.card_empty, pow_zero] at hadd
  omega

private lemma sum_fiber_image_neg_one_pow {α β : Type*} [DecidableEq β]
    (E : Finset α) (φ : α → β) {S : Finset β} (hS : S ⊆ E.image φ) :
    ∑ F₀ ∈ E.powerset with F₀.image φ = S, (-1 : ℤ) ^ F₀.card = (-1 : ℤ) ^ S.card := by
  classical
  let fib (b : β) : Finset α := {a ∈ E | φ a = b}
  have hfib_nonempty : ∀ b ∈ E.image φ, (fib b).Nonempty := fun b hb ↦ by
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hsub_biUnion : ∀ {T : Finset β} {F₀ : Finset α}, F₀ ⊆ E → F₀.image φ = T →
      F₀ ⊆ T.biUnion fib := fun {T F₀} hFE hEq a ha ↦ by
    refine Finset.mem_biUnion.mpr ⟨φ a, ?_, Finset.mem_filter.mpr ⟨hFE ha, rfl⟩⟩
    rw [← hEq]; exact Finset.mem_image_of_mem φ ha
  have hrewrite : ∀ T : Finset β, T ⊆ E.image φ →
      (∑ F₀ ∈ E.powerset with F₀.image φ = T, (-1 : ℤ) ^ F₀.card) =
        ∑ F₀ ∈ (T.biUnion fib).powerset with F₀.image φ = T, (-1 : ℤ) ^ F₀.card := by
    intro T hTE
    refine (Finset.sum_subset (fun F₀ hF₀ ↦ ?_) (fun F₀ hF₀ hnot ↦ ?_)).symm
    · rcases Finset.mem_filter.mp hF₀ with ⟨hsub, hEq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha ↦ ?_, hEq⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_powerset.mp hsub ha) with ⟨_, _, hfib⟩
      exact (Finset.mem_filter.mp hfib).1
    · rcases Finset.mem_filter.mp hF₀ with ⟨hsub, hEq⟩
      exact absurd (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (hsub_biUnion (Finset.mem_powerset.mp hsub) hEq), hEq⟩) hnot
  rw [hrewrite S hS]
  induction S using Finset.induction with
  | empty =>
    have hf : {F₀ ∈ (∅ : Finset β).biUnion fib |>.powerset | F₀.image φ = ∅} = {∅} := by
      ext F₀; simp
    rw [hf]; simp
  | insert b T hb ih =>
    have hbE : b ∈ E.image φ := hS (Finset.mem_insert_self b T)
    have hTE : T ⊆ E.image φ := (Finset.subset_insert b T).trans hS
    have hdisj : Disjoint (fib b) (T.biUnion fib) := by
      refine Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦ ?_
      rcases Finset.mem_biUnion.mp ha₂ with ⟨c, hcT, hac⟩
      have h1 : φ a = b := (Finset.mem_filter.mp ha₁).2
      have h2 : φ a = c := (Finset.mem_filter.mp hac).2
      exact hb (h1.symm.trans h2 ▸ hcT)
    let P₁ := (fib b).powerset.erase ∅
    let P₂ := {F₁ ∈ (T.biUnion fib).powerset | F₁.image φ = T}
    have hbij : ∑ F₀ ∈ ((insert b T).biUnion fib).powerset with F₀.image φ = insert b T,
        (-1 : ℤ) ^ F₀.card =
        ∑ p ∈ P₁ ×ˢ P₂, (-1 : ℤ) ^ (p.1.card + p.2.card) := by
      symm
      refine Finset.sum_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · rintro ⟨B, F₁⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hB, hF₁⟩
        rcases Finset.mem_erase.mp hB with ⟨hB_ne, hB_sub⟩
        rcases Finset.mem_filter.mp hF₁ with ⟨hF₁_sub, hF₁_eq⟩
        rw [Finset.mem_powerset] at hB_sub hF₁_sub
        rw [Finset.biUnion_insert]
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (hB_sub.trans Finset.subset_union_left)
            (hF₁_sub.trans Finset.subset_union_right)), ?_⟩
        rw [Finset.image_union, hF₁_eq]
        obtain ⟨x, hxB⟩ := Finset.nonempty_iff_ne_empty.mpr hB_ne
        have hB_img : B.image φ = {b} := by
          ext y
          simp only [Finset.mem_image, Finset.mem_singleton]
          exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ (Finset.mem_filter.mp (hB_sub hz)).2,
            fun hy ↦ ⟨x, hxB, hy ▸ (Finset.mem_filter.mp (hB_sub hxB)).2⟩⟩
        rw [hB_img, Finset.singleton_union]
      · rintro ⟨B₁, F₁⟩ hp₁ ⟨B₂, F₂⟩ hp₂ heq
        rcases Finset.mem_product.mp hp₁ with ⟨hB₁, hF₁⟩
        rcases Finset.mem_product.mp hp₂ with ⟨hB₂, hF₂⟩
        have hB₁_sub : B₁ ⊆ fib b := Finset.mem_powerset.mp (Finset.mem_erase.mp hB₁).2
        have hB₂_sub : B₂ ⊆ fib b := Finset.mem_powerset.mp (Finset.mem_erase.mp hB₂).2
        have hF₁_sub : F₁ ⊆ T.biUnion fib := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₁).1
        have hF₂_sub : F₂ ⊆ T.biUnion fib := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₂).1
        have h1 : (B₁ ∪ F₁) ∩ fib b = B₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB₁_sub,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hF₁_sub),
            Finset.union_empty]
        have h2 : (B₂ ∪ F₂) ∩ fib b = B₂ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB₂_sub,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_left hF₂_sub),
            Finset.union_empty]
        have h3 : (B₁ ∪ F₁) ∩ T.biUnion fib = F₁ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hF₁_sub,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB₁_sub), Finset.empty_union]
        have h4 : (B₂ ∪ F₂) ∩ T.biUnion fib = F₂ := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hF₂_sub,
            Finset.disjoint_iff_inter_eq_empty.mp (hdisj.mono_left hB₂_sub), Finset.empty_union]
        exact Prod.ext (h1.symm.trans (by rw [heq, h2])) (h3.symm.trans (by rw [heq, h4]))
      · intro F₀ hF₀
        rw [Finset.biUnion_insert] at hF₀
        rcases Finset.mem_filter.mp hF₀ with ⟨hF₀_sub, hF₀_eq⟩
        rw [Finset.mem_powerset] at hF₀_sub
        let B := F₀ ∩ fib b
        let F₁ := F₀ ∩ T.biUnion fib
        have hunion : B ∪ F₁ = F₀ := by
          rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hF₀_sub]
        have hB_img_sub : B.image φ ⊆ {b} := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
          exact Finset.mem_singleton.mpr (hzy ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hz).2).2)
        have hF₁_img_sub : F₁.image φ ⊆ T := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨z, hz, hzy⟩
          rcases Finset.mem_biUnion.mp (Finset.mem_inter.mp hz).2 with ⟨c, hcT, hzc⟩
          exact hzy ▸ ((Finset.mem_filter.mp hzc).2 ▸ hcT)
        have hb_mem : b ∈ B.image φ ∪ F₁.image φ := by
          rw [← Finset.image_union, hunion, hF₀_eq]; exact Finset.mem_insert_self b T
        have hb_in_B : b ∈ B.image φ := by
          rcases Finset.mem_union.mp hb_mem with h | h
          · exact h
          · exact absurd (hF₁_img_sub h) hb
        have hB_ne : B ≠ ∅ := by
          intro h0; simp [h0] at hb_in_B
        have hF₁_eq : F₁.image φ = T := by
          refine Finset.Subset.antisymm hF₁_img_sub fun c hcT ↦ ?_
          have hc_mem : c ∈ B.image φ ∪ F₁.image φ := by
            rw [← Finset.image_union, hunion, hF₀_eq]; exact Finset.mem_insert_of_mem hcT
          rcases Finset.mem_union.mp hc_mem with hcB | hcF₁
          · exact absurd (Finset.mem_singleton.mp (hB_img_sub hcB) ▸ hcT) hb
          · exact hcF₁
        refine ⟨(B, F₁), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr
          ⟨hB_ne, Finset.mem_powerset.mpr Finset.inter_subset_right⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hF₁_eq⟩⟩,
          hunion⟩
      · rintro ⟨B, F₁⟩ hp
        rcases Finset.mem_product.mp hp with ⟨hB, hF₁⟩
        have hB_sub : B ⊆ fib b := Finset.mem_powerset.mp (Finset.mem_erase.mp hB).2
        have hF₁_sub : F₁ ⊆ T.biUnion fib := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₁).1
        rw [Finset.card_union_of_disjoint (hdisj.mono hB_sub hF₁_sub)]
    rw [hbij]
    have hprod : ∑ p ∈ P₁ ×ˢ P₂, (-1 : ℤ) ^ (p.1.card + p.2.card) =
        (∑ B ∈ P₁, (-1 : ℤ) ^ B.card) * (∑ F₁ ∈ P₂, (-1 : ℤ) ^ F₁.card) := by
      simp_rw [pow_add]
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    rw [hprod, sum_powerset_erase_empty_neg_one_pow (hfib_nonempty b hbE), ih hTE,
      Finset.card_insert_of_notMem hb, pow_succ]
    ring

private lemma deletion_contraction_step {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v₀ : V} (hadj : G.Adj u v₀) :
    ∃ (H : SimpleGraph {w : V // w ≠ v₀}),
      H.edgeSet.toFinite.toFinset.card < G.edgeFinset.card ∧
      G.connectedSpanningAlternatingSum =
        (G.deleteEdges {s(u, v₀)}).connectedSpanningAlternatingSum -
          H.connectedSpanningAlternatingSum ∧
      (G.deleteEdges {s(u, v₀)}).spanningTreeEdgeFinset.card + H.spanningTreeEdgeFinset.card ≤
        G.spanningTreeEdgeFinset.card := by
  classical
  have huv : u ≠ v₀ := hadj.ne
  let e : Sym2 V := s(u, v₀)
  have heG : e ∈ G.edgeFinset := mem_edgeFinset.mpr hadj
  let G_del : SimpleGraph V := G.deleteEdges {e}
  have hG_del_edges : G_del.edgeFinset = G.edgeFinset.erase e := by
    ext d; simp [G_del, mem_edgeFinset, and_comm]
  let V' := {w : V // w ≠ v₀}
  let π : V → V' := contractVert huv
  let φ : Sym2 V → Sym2 V' := Sym2.map π
  let E_con : Finset (Sym2 V') := G_del.edgeFinset.image φ
  let H : SimpleGraph V' := fromEdgeSet (E_con : Set (Sym2 V'))
  have hE_con_not_diag : ∀ e' ∈ E_con, ¬ e'.IsDiag := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨d, hd, rfl⟩
    rw [hG_del_edges, Finset.mem_erase] at hd
    exact not_isDiag_map_contractVert huv (G.not_isDiag_of_mem_edgeFinset hd.2) hd.1
  have hHe : H.edgeSet = (E_con : Set (Sym2 V')) := by
    rw [edgeSet_fromEdgeSet]
    exact sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e' he' ↦ hE_con_not_diag e' he')
  have hH_edges : H.edgeSet.toFinite.toFinset = E_con := by
    ext e'; simp [hHe]
  refine ⟨H, ?_, ?_, ?_⟩
  · rw [hH_edges]
    have hle : E_con.card ≤ G_del.edgeFinset.card := Finset.card_image_le
    have hlt : G_del.edgeFinset.card < G.edgeFinset.card := by
      rw [hG_del_edges]; exact Finset.card_erase_lt_of_mem heG
    omega
  · rw [connectedSpanningAlternatingSum_eq_sum_filter G,
      connectedSpanningAlternatingSum_eq_sum_filter G_del,
      connectedSpanningAlternatingSum_def H, hH_edges]
    have hG_ins : G.edgeFinset = insert e G_del.edgeFinset := by
      rw [hG_del_edges, Finset.insert_erase heG]
    have he_not_del : e ∉ G_del.edgeFinset := by rw [hG_del_edges]; exact Finset.notMem_erase e _
    rw [hG_ins, Finset.powerset_insert, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter
        (Finset.disjoint_iff_ne.mpr fun t₁ ht₁ t₂ ht₂ h ↦ by
          rcases Finset.mem_image.mp ht₂ with ⟨w, _, rfl⟩
          exact he_not_del (Finset.mem_powerset.mp ht₁ (h ▸ Finset.mem_insert_self e w))))]
    rw [sub_eq_add_neg]; congr 1
    rw [Finset.filter_image, Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h1 : e ∉ t₁ := fun hm ↦ he_not_del
        (Finset.mem_powerset.mp (Finset.mem_filter.mp ht₁).1 hm)
      have h2 : e ∉ t₂ := fun hm ↦ he_not_del
        (Finset.mem_powerset.mp (Finset.mem_filter.mp ht₂).1 hm)
      simpa [h1, h2] using congrArg (Finset.erase · e) h)]
    have hstep1 : (∑ F₀ ∈ G_del.edgeFinset.powerset with spanningComponentCount (insert e F₀) = 1,
        (-1 : ℤ) ^ (insert e F₀).card) =
        - ∑ F₀ ∈ G_del.edgeFinset.powerset with spanningComponentCount (F₀.image φ) = 1,
          (-1 : ℤ) ^ F₀.card := by
      have hflt : {F₀ ∈ G_del.edgeFinset.powerset | spanningComponentCount (insert e F₀) = 1} =
          {F₀ ∈ G_del.edgeFinset.powerset | spanningComponentCount (F₀.image φ) = 1} := by
        ext F₀
        simp only [Finset.mem_filter, Finset.mem_powerset]
        refine and_congr_right fun hsub ↦ ?_
        rw [spanningComponentCount_insert_eq_image_contractVert huv
          (fun d hd ↦ G_del.not_isDiag_of_mem_edgeFinset (hsub hd))
          (fun hm ↦ he_not_del (hsub hm))]
      rw [hflt, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun F₀ hF₀ ↦ ?_
      have heF₀ : e ∉ F₀ := fun hm ↦ he_not_del
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hF₀).1 hm)
      rw [Finset.card_insert_of_notMem heF₀, pow_succ]; ring
    rw [hstep1]; congr 1
    have hpart : {F₀ ∈ G_del.edgeFinset.powerset | spanningComponentCount (F₀.image φ) = 1} =
        ({F' ∈ E_con.powerset | spanningComponentCount F' = 1}).biUnion
          (fun F' ↦ {F₀ ∈ G_del.edgeFinset.powerset | F₀.image φ = F'}) := by
      ext F₀
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion]
      refine ⟨fun ⟨hsub, hc⟩ ↦ ⟨F₀.image φ, ⟨Finset.image_subset_image hsub, hc⟩, hsub, rfl⟩,
        fun ⟨F', ⟨_, hc⟩, hsub, hEq⟩ ↦ ⟨hsub, hEq ▸ hc⟩⟩
    rw [hpart, Finset.sum_biUnion (fun F₁ _ F₂ _ hne ↦
      Finset.disjoint_left.mpr fun F₀ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
    refine Finset.sum_congr rfl fun F' hF' ↦ ?_
    exact sum_fiber_image_neg_one_pow G_del.edgeFinset φ
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hF').1)
  · have hcardV' : Fintype.card V' + 1 = Fintype.card V := by
      have herase := Finset.card_erase_add_one (Finset.mem_univ v₀)
      rw [Finset.card_univ] at herase
      rw [← herase, Fintype.card_subtype]; congr 2; ext x; simp
    let hexists : ∀ e' ∈ E_con, ∃ d ∈ G_del.edgeFinset, φ d = e' := fun e' he' ↦
      Finset.mem_image.mp he'
    let liftEdge (e' : Sym2 V') : Sym2 V :=
      if he' : e' ∈ E_con then Classical.choose (hexists e' he') else e
    have hlift_spec : ∀ e' ∈ E_con, liftEdge e' ∈ G_del.edgeFinset ∧ φ (liftEdge e') = e' := by
      intro e' he'
      simp only [liftEdge, he', ↓reduceDIte]
      exact Classical.choose_spec (hexists e' he')
    have hdel_sub : G_del.spanningTreeEdgeFinset ⊆ G.spanningTreeEdgeFinset.filter (e ∉ ·) := by
      intro T hT
      rw [mem_spanningTreeEdgeFinset] at hT
      refine Finset.mem_filter.mpr ⟨mem_spanningTreeEdgeFinset.mpr ⟨?_, hT.2.1, hT.2.2⟩, ?_⟩
      · exact hT.1.trans (edgeSet_mono (deleteEdges_le _))
      · intro heT
        have hmem := hT.1 (Finset.mem_coe.mpr heT)
        simp [G_del] at hmem
    let liftTree (T' : Finset (Sym2 V')) : Finset (Sym2 V) := insert e (T'.image liftEdge)
    have hcon_img :
        H.spanningTreeEdgeFinset.image liftTree ⊆ G.spanningTreeEdgeFinset.filter (e ∈ ·) := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨T', hT', rfl⟩
      rw [spanningTreeEdgeFinset_def, hH_edges, Finset.mem_filter, Finset.mem_powerset] at hT'
      rcases hT' with ⟨hT'_sub, hT'_comp, hT'_card⟩
      have hF₀_sub : T'.image liftEdge ⊆ G_del.edgeFinset := fun d hd ↦ by
        rcases Finset.mem_image.mp hd with ⟨e', he', rfl⟩
        exact (hlift_spec e' (hT'_sub he')).1
      have he_not_F₀ : e ∉ T'.image liftEdge := fun hm ↦ by
        have h := hF₀_sub hm; rw [hG_del_edges] at h; exact (Finset.mem_erase.mp h).1 rfl
      have hinj_on : Set.InjOn liftEdge (T' : Set (Sym2 V')) := fun e₁ he₁ e₂ he₂ heq ↦ by
        have h1 := (hlift_spec e₁ (hT'_sub he₁)).2
        have h2 := (hlift_spec e₂ (hT'_sub he₂)).2
        exact h1.symm.trans (by rw [heq, h2])
      have hF₀_img : (T'.image liftEdge).image φ = T' := by
        ext e'
        simp only [Finset.mem_image]
        refine ⟨?_, fun he' ↦ ⟨liftEdge e', ⟨e', he', rfl⟩, (hlift_spec e' (hT'_sub he')).2⟩⟩
        rintro ⟨d, ⟨e₁, he₁, hd⟩, he'⟩
        subst hd he'
        rw [(hlift_spec e₁ (hT'_sub he₁)).2]
        exact he₁
      refine Finset.mem_filter.mpr ⟨mem_spanningTreeEdgeFinset.mpr ⟨?_, ?_, ?_⟩,
        Finset.mem_insert_self e _⟩
      · intro d hd
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hd) with rfl | hd'
        · exact mem_edgeFinset.mp heG
        · have h := hF₀_sub hd'; rw [hG_del_edges] at h
          exact mem_edgeFinset.mp (Finset.mem_erase.mp h).2
      · rw [spanningComponentCount_insert_eq_image_contractVert huv
          (fun d hd ↦ G_del.not_isDiag_of_mem_edgeFinset (hF₀_sub hd)) he_not_F₀, hF₀_img]
        exact hT'_comp
      · rw [Finset.card_insert_of_notMem he_not_F₀, Finset.card_image_of_injOn hinj_on]
        omega
    have hliftTree_inj : Set.InjOn liftTree (H.spanningTreeEdgeFinset : Set (Finset (Sym2 V')))
      := by
      intro T₁ hT₁ T₂ hT₂ heq
      rw [Finset.mem_coe, spanningTreeEdgeFinset_def, hH_edges, Finset.mem_filter,
        Finset.mem_powerset] at hT₁ hT₂
      have he_not₁ : e ∉ T₁.image liftEdge := fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨e', he', hed⟩
        have h := (hlift_spec e' (hT₁.1 he')).1; rw [hG_del_edges] at h
        exact (Finset.mem_erase.mp h).1 hed
      have he_not₂ : e ∉ T₂.image liftEdge := fun hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨e', he', hed⟩
        have h := (hlift_spec e' (hT₂.1 he')).1; rw [hG_del_edges] at h
        exact (Finset.mem_erase.mp h).1 hed
      have himg_eq : T₁.image liftEdge = T₂.image liftEdge := by
        simpa [liftTree, he_not₁, he_not₂] using congrArg (Finset.erase · e) heq
      have hφ₁ : (T₁.image liftEdge).image φ = T₁ := by
        ext e'; simp only [Finset.mem_image]
        refine ⟨?_, fun he' ↦ ⟨liftEdge e', ⟨e', he', rfl⟩, (hlift_spec e' (hT₁.1 he')).2⟩⟩
        rintro ⟨d, ⟨e₁, he₁, hd⟩, he'⟩; subst hd he'
        rw [(hlift_spec e₁ (hT₁.1 he₁)).2]; exact he₁
      have hφ₂ : (T₂.image liftEdge).image φ = T₂ := by
        ext e'; simp only [Finset.mem_image]
        refine ⟨?_, fun he' ↦ ⟨liftEdge e', ⟨e', he', rfl⟩, (hlift_spec e' (hT₂.1 he')).2⟩⟩
        rintro ⟨d, ⟨e₁, he₁, hd⟩, he'⟩; subst hd he'
        rw [(hlift_spec e₁ (hT₂.1 he₁)).2]; exact he₁
      exact hφ₁.symm.trans (by rw [himg_eq, hφ₂])
    have hsplit : (G.spanningTreeEdgeFinset.filter (e ∉ ·)).card +
        (G.spanningTreeEdgeFinset.filter (e ∈ ·)).card = G.spanningTreeEdgeFinset.card := by
      have hunion :
          G.spanningTreeEdgeFinset.filter (e ∉ ·) ∪ G.spanningTreeEdgeFinset.filter (e ∈ ·) =
          G.spanningTreeEdgeFinset := by
        ext T; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ hnot hin ↦ hnot hin), hunion]
    have hc₁ := Finset.card_le_card hdel_sub
    have hc₂ := Finset.card_le_card hcon_img
    rw [Finset.card_image_of_injOn hliftTree_inj] at hc₂
    dsimp only [G_del, e] at hc₁ hc₂ hsplit
    omega

private lemma alternatingSum_bounds_aux :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.edgeSet.toFinite.toFinset.card ≤ n →
      0 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) * G.connectedSpanningAlternatingSum ∧
        (-1 : ℤ) ^ (Fintype.card V - 1) * G.connectedSpanningAlternatingSum ≤
          (G.spanningTreeEdgeFinset.card : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G hcard_le
    classical
    have hE_eq : G.edgeSet.toFinite.toFinset = G.edgeFinset := by ext; simp
    rw [hE_eq] at hcard_le
    by_cases hV1 : Fintype.card V ≤ 1
    · have hpos : 0 < Fintype.card V := Fintype.card_pos
      have hcard1 : Fintype.card V = 1 := by omega
      have : Unique V := Fintype.card_eq_one_iff_nonempty_unique.mp hcard1 |>.some
      rw [hcard1, connectedSpanningAlternatingSum_of_unique, card_spanningTreeEdgeFinset_of_unique]
      norm_num
    · by_cases hempty : G.edgeFinset = ∅
      · have hμ : G.connectedSpanningAlternatingSum = 0 := by
          rw [connectedSpanningAlternatingSum_eq_sum_filter, hempty]
          simp only [Finset.powerset_empty]
          refine Finset.sum_eq_zero fun F hF ↦ ?_
          rcases Finset.mem_filter.mp hF with ⟨hF0, hc1⟩
          rw [Finset.mem_singleton.mp hF0, spanningComponentCount_empty] at hc1
          omega
        rw [hμ]; simp
      · obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        induction e using Sym2.ind with | _ u v₀ =>
        have hadj : G.Adj u v₀ := mem_edgeFinset.mp he
        obtain ⟨H, hH_lt, hμ_eq, hτ_le⟩ := deletion_contraction_step G hadj
        let G_del := G.deleteEdges {s(u, v₀)}
        have hdel_lt : G_del.edgeSet.toFinite.toFinset.card < G.edgeFinset.card := by
          have hd : G_del.edgeSet.toFinite.toFinset = G.edgeFinset.erase s(u, v₀) := by
            ext d; simp [G_del, mem_edgeFinset, and_comm]
          rw [hd]; exact Finset.card_erase_lt_of_mem he
        have : Nonempty {w : V // w ≠ v₀} := ⟨⟨u, hadj.ne⟩⟩
        have hcardV' : Fintype.card {w : V // w ≠ v₀} + 1 = Fintype.card V := by
          have herase := Finset.card_erase_add_one (Finset.mem_univ v₀)
          rw [Finset.card_univ] at herase
          rw [← herase, Fintype.card_subtype]; congr 2; ext x; simp
        obtain ⟨hdel_nn, hdel_le⟩ := ih G_del.edgeSet.toFinite.toFinset.card
          (by omega) G_del le_rfl
        obtain ⟨hH_nn, hH_le⟩ := ih H.edgeSet.toFinite.toFinset.card (by omega) H le_rfl
        have hsign : (-1 : ℤ) ^ (Fintype.card V - 1) =
            - (-1 : ℤ) ^ (Fintype.card {w : V // w ≠ v₀} - 1) := by
          have hsub : Fintype.card V - 1 = (Fintype.card {w : V // w ≠ v₀} - 1) + 1 := by omega
          rw [hsub, pow_succ]; ring
        have hcomb : (-1 : ℤ) ^ (Fintype.card V - 1) * G.connectedSpanningAlternatingSum =
            (-1 : ℤ) ^ (Fintype.card V - 1) * G_del.connectedSpanningAlternatingSum +
              (-1 : ℤ) ^ (Fintype.card {w : V // w ≠ v₀} - 1) *
                H.connectedSpanningAlternatingSum := by
          rw [hμ_eq, mul_sub, hsign]; ring
        rw [hcomb]
        refine ⟨by omega, ?_⟩
        have hτ_cast : (G_del.spanningTreeEdgeFinset.card : ℤ) +
          (H.spanningTreeEdgeFinset.card : ℤ) ≤
            (G.spanningTreeEdgeFinset.card : ℤ) := by exact_mod_cast hτ_le
        omega

/-- On a nonempty finite vertex set `V`, the connected spanning-subgraph alternating sum of `G` has
sign $(-1)^{|V| - 1}$, i.e. $(-1)^{|V| - 1} \mu(G) \ge 0$. -/
theorem neg_one_pow_mul_connectedSpanningAlternatingSum_nonneg {V : Type u} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) :
    0 ≤ (-1 : ℤ) ^ (Fintype.card V - 1) * G.connectedSpanningAlternatingSum :=
  (alternatingSum_bounds_aux _ G le_rfl).1

/-- On a nonempty finite vertex set `V`, $(-1)^{|V| - 1} \mu(G)$ is bounded above by the spanning
tree count $|\mathcal{T}(G)|$. -/
theorem neg_one_pow_mul_connectedSpanningAlternatingSum_le {V : Type u} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    (-1 : ℤ) ^ (Fintype.card V - 1) * G.connectedSpanningAlternatingSum ≤
      (G.spanningTreeEdgeFinset.card : ℤ) :=
  (alternatingSum_bounds_aux _ G le_rfl).2

/-- For every finite simple graph `G`, the absolute value of the connected spanning-subgraph
alternating sum $\mu(G)$ is at most the number $|\mathcal{T}(G)|$ of spanning trees of `G`. -/
theorem abs_connectedSpanningAlternatingSum_le_card_spanningTreeEdgeFinset {V : Type u} [Fintype V]
    (G : SimpleGraph V) :
    |G.connectedSpanningAlternatingSum| ≤ (G.spanningTreeEdgeFinset.card : ℤ) := by
  cases isEmpty_or_nonempty V
  · simp
  · have hnn := neg_one_pow_mul_connectedSpanningAlternatingSum_nonneg G
    have hle := neg_one_pow_mul_connectedSpanningAlternatingSum_le G
    have habs : |(-1 : ℤ) ^ (Fintype.card V - 1) * G.connectedSpanningAlternatingSum| =
        |G.connectedSpanningAlternatingSum| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs, abs_of_nonneg hnn]
    exact hle

end DeletionContraction

/-! ### 3. Three-Vertex Witnesses on `Fin 3` -/

section Witnesses

private lemma spanningTreeEdgeFinset_eq_powersetCard_two_fin_three (G : SimpleGraph (Fin 3))
    [Fintype G.edgeSet] :
    G.spanningTreeEdgeFinset = G.edgeFinset.powersetCard 2 := by
  ext T
  rw [spanningTreeEdgeFinset_eq_filter, Finset.mem_filter, Finset.mem_powerset,
    Finset.mem_powersetCard, Fintype.card_fin]
  refine ⟨fun ⟨hTG, _, hcard⟩ ↦ ⟨hTG, by omega⟩, fun ⟨hTG, hcard⟩ ↦ ⟨hTG, ?_, by omega⟩⟩
  obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
  induction e₁ using Sym2.ind with | _ a b =>
  induction e₂ using Sym2.ind with | _ x y =>
  have hab : a ≠ b := Sym2.mk_isDiag_iff.not.mp
    (G.not_isDiag_of_mem_edgeFinset (hTG (Finset.mem_insert_self s(a, b) _)))
  have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp (G.not_isDiag_of_mem_edgeFinset
    (hTG (Finset.mem_insert_of_mem (Finset.mem_singleton_self s(x, y)))))
  have hnr0 :
      ¬ (fromEdgeSet ((∅ : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable x y := by
    rintro ⟨p⟩
    cases p with
    | nil => exact hxy rfl
    | cons h _ => simp at h
  have hc1 := spanningComponentCount_insert_of_not_reachable (∅ : Finset (Sym2 (Fin 3))) hnr0
  rw [spanningComponentCount_empty, Fintype.card_fin] at hc1
  have hstay : ∀ {u v : Fin 3},
      (fromEdgeSet (({s(x, y)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Walk u v →
        u = v ∨ ((u = x ∨ u = y) ∧ (v = x ∨ v = y)) := by
    intro u v p
    induction p with
    | nil => exact Or.inl rfl
    | @cons u w v hadj _ ih =>
      have huw : s(u, w) = s(x, y) := by simpa using ((fromEdgeSet_adj _).mp hadj).1
      have hw : (u = x ∨ u = y) ∧ (w = x ∨ w = y) := by
        rcases Sym2.eq_iff.mp huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
      rcases ih with rfl | ⟨_, hv⟩
      · exact Or.inr hw
      · exact Or.inr ⟨hw.1, hv⟩
  have hnr1 :
      ¬ (fromEdgeSet (({s(x, y)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3)))).Reachable a b := by
    rintro ⟨p⟩
    rcases hstay p with rfl | ⟨ha, hb⟩
    · exact hab rfl
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hab rfl
      · exact hne rfl
      · exact hne Sym2.eq_swap
      · exact hab rfl
  have hc2 := spanningComponentCount_insert_of_not_reachable
    ({s(x, y)} : Finset (Sym2 (Fin 3))) hnr1
  change spanningComponentCount {s(a, b), s(x, y)} + 1 = spanningComponentCount {s(x, y)} at hc2
  change spanningComponentCount {s(x, y)} + 1 = 3 at hc1
  omega

/-- On the complete graph $K_3$ on `Fin 3`, the connected spanning-subgraph alternating sum equals
$2$. -/
theorem connectedSpanningAlternatingSum_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).connectedSpanningAlternatingSum = 2 := by
  rw [connectedSpanningAlternatingSum_eq_coeff_one, chromaticPolynomial_top_fin_three]
  have h : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) : Polynomial ℤ) =
      Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 2 * Polynomial.X := by ring
  rw [h]; simp [Polynomial.coeff_X]

/-- The complete graph $K_3$ on `Fin 3` has $3$ spanning trees. -/
theorem card_spanningTreeEdgeFinset_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).spanningTreeEdgeFinset.card = 3 := by
  rw [spanningTreeEdgeFinset_eq_powersetCard_two_fin_three, Finset.card_powersetCard]
  have hedges : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  rw [hedges]; rfl

/-- On $K_3$, cycle cancellation produces strict inequality
$|\mu(K_3)| = 2 < 3 = |\mathcal{T}(K_3)|$ in
`abs_connectedSpanningAlternatingSum_le_card_spanningTreeEdgeFinset`. -/
theorem connectedSpanningAlternatingSum_lt_card_spanningTreeEdgeFinset_top_fin_three :
    |(⊤ : SimpleGraph (Fin 3)).connectedSpanningAlternatingSum| <
      ((⊤ : SimpleGraph (Fin 3)).spanningTreeEdgeFinset.card : ℤ) := by
  rw [connectedSpanningAlternatingSum_top_fin_three, card_spanningTreeEdgeFinset_top_fin_three]
  norm_num

/-- On the $3$-vertex path graph $P_3$ (`pathGraph 3`), the connected spanning-subgraph alternating
sum equals $1$. -/
theorem connectedSpanningAlternatingSum_pathGraph_three :
    (pathGraph 3).connectedSpanningAlternatingSum = 1 := by
  rw [connectedSpanningAlternatingSum_eq_coeff_one, chromaticPolynomial_pathGraph_three]
  have h : (Polynomial.X * (Polynomial.X - 1 : Polynomial ℤ) ^ 2) =
      Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + Polynomial.X := by ring
  rw [h]; simp [Polynomial.coeff_X]

/-- The $3$-vertex path graph $P_3$ (`pathGraph 3`) has a unique spanning tree. -/
theorem card_spanningTreeEdgeFinset_pathGraph_three :
    (pathGraph 3).spanningTreeEdgeFinset.card = 1 := by
  rw [spanningTreeEdgeFinset_eq_powersetCard_two_fin_three, Finset.card_powersetCard]
  have hedges : (pathGraph 3).edgeFinset.card = 2 := by decide
  rw [hedges]; rfl

end Witnesses

end SimpleGraph
