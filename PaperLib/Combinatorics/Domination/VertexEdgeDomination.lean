module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.Domination.Product
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Vertex-Edge Dominating Sets and the Vertex-Edge Domination Number

Reusable foundations for vertex-edge domination (`SimpleGraph.VertexEdgeDominates`,
`SimpleGraph.IsVertexEdgeDominatingSet`), the vertex-edge domination number $\gamma_{ve}(G)$
(also known as the isolation number $\iota(G)$, `SimpleGraph.vertexEdgeDominationNumber`), the
characterization via edgelessness of $G - N[S]$, the collection of minimum $ve$-dominating sets
(`SimpleGraph.minVertexEdgeDominatingSets`), additivity over disjoint unions and connected
components, invariance under isolated-vertex deletion, and exact evaluation on star graphs.

## Main declarations

- **Vertex-edge domination relation and sets**: `SimpleGraph.VertexEdgeDominates`,
  `SimpleGraph.vertexEdgeDominates_iff`, `SimpleGraph.VertexEdgeDominates.symm`,
  `SimpleGraph.VertexEdgeDominates.of_le`, `SimpleGraph.VertexEdgeDominatesEdge`,
  `SimpleGraph.vertexEdgeDominatesEdge_mk`, `SimpleGraph.IsVertexEdgeDominatingSet`,
  `SimpleGraph.isVertexEdgeDominatingSet_iff`,
  `SimpleGraph.isVertexEdgeDominatingSet_iff_edgeSet`,
  `SimpleGraph.isVertexEdgeDominatingSet_iff_deleteClosedNeighborhood_eq_bot`,
  `SimpleGraph.isVertexEdgeDominatingSet_univ`, `SimpleGraph.isVertexEdgeDominatingSet_bot`,
  `SimpleGraph.IsVertexEdgeDominatingSet.mono`,
  `SimpleGraph.IsDominatingSet.isVertexEdgeDominatingSet`,
  `SimpleGraph.Iso.isVertexEdgeDominatingSet_image_iff`,
  `SimpleGraph.decidableIsVertexEdgeDominatingSetCoe`.
- **Vertex-edge domination number**: `SimpleGraph.vertexEdgeDominationNumber`,
  `SimpleGraph.vertexEdgeDominationNumber_def`,
  `SimpleGraph.exists_isVertexEdgeDominatingSet_card_eq`,
  `SimpleGraph.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet`,
  `SimpleGraph.vertexEdgeDominationNumber_le_card`,
  `SimpleGraph.vertexEdgeDominationNumber_le_dominationNumber`,
  `SimpleGraph.vertexEdgeDominationNumber_eq_zero_iff`,
  `SimpleGraph.one_le_vertexEdgeDominationNumber_iff`,
  `SimpleGraph.Iso.vertexEdgeDominationNumber_eq`.
- **Minimum $ve$-dominating sets**: `SimpleGraph.minVertexEdgeDominatingSets`,
  `SimpleGraph.mem_minVertexEdgeDominatingSets`,
  `SimpleGraph.minVertexEdgeDominatingSets_nonempty`,
  `SimpleGraph.Iso.minVertexEdgeDominatingSetsEquiv`.
- **Disjoint unions, components, and star graphs**:
  `SimpleGraph.isVertexEdgeDominatingSet_sum_iff`, `SimpleGraph.vertexEdgeDominationNumber_sum`,
  `SimpleGraph.isVertexEdgeDominatingSet_sigmaGraph_iff`,
  `SimpleGraph.vertexEdgeDominationNumber_sigmaGraph`,
  `SimpleGraph.isoSigmaConnectedComponents`,
  `SimpleGraph.vertexEdgeDominationNumber_eq_sum_connectedComponents`,
  `SimpleGraph.vertexEdgeDominationNumber_deleteVertex_of_isIsolated`,
  `SimpleGraph.vertexEdgeDominationNumber_starGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex-Edge Domination Relation and Sets -/

section VertexEdgeDomination

variable {V W : Type*}

/-- A vertex `v` **$ve$-dominates** an edge with endpoints `x` and `y` in `G` if at least one of
`x` or `y` lies in the closed neighborhood `N_G[v]`. -/
@[expose]
def VertexEdgeDominates (G : SimpleGraph V) (v x y : V) : Prop :=
  x ∈ G.closedNeighborSet v ∨ y ∈ G.closedNeighborSet v

@[grind =]
lemma vertexEdgeDominates_iff (G : SimpleGraph V) (v x y : V) :
    G.VertexEdgeDominates v x y ↔ x ∈ G.closedNeighborSet v ∨ y ∈ G.closedNeighborSet v :=
  Iff.rfl

lemma VertexEdgeDominates.symm {G : SimpleGraph V} {v x y : V}
    (h : G.VertexEdgeDominates v x y) : G.VertexEdgeDominates v y x :=
  Or.symm h

lemma VertexEdgeDominates.of_le {G H : SimpleGraph V} (hGH : G ≤ H) {v x y : V}
    (h : G.VertexEdgeDominates v x y) : H.VertexEdgeDominates v x y :=
  h.imp (fun hx ↦ G.closedNeighborSet_mono hGH v hx) fun hy ↦ G.closedNeighborSet_mono hGH v hy

lemma vertexEdgeDominates_self_left (G : SimpleGraph V) (x y : V) :
    G.VertexEdgeDominates x x y :=
  Or.inl (G.self_mem_closedNeighborSet x)

lemma vertexEdgeDominates_self_right (G : SimpleGraph V) (x y : V) :
    G.VertexEdgeDominates y x y :=
  Or.inr (G.self_mem_closedNeighborSet y)

lemma vertexEdgeDominates_of_adj_left {G : SimpleGraph V} {v x y : V} (h : G.Adj v x) :
    G.VertexEdgeDominates v x y :=
  Or.inl ((G.mem_closedNeighborSet v x).mpr (Or.inr h))

lemma vertexEdgeDominates_of_adj_right {G : SimpleGraph V} {v x y : V} (h : G.Adj v y) :
    G.VertexEdgeDominates v x y :=
  Or.inr ((G.mem_closedNeighborSet v y).mpr (Or.inr h))

/-- A vertex `v` **$ve$-dominates** an unordered edge `e : Sym2 V` in `G` if `v` $ve$-dominates
its endpoints. -/
@[expose]
def VertexEdgeDominatesEdge (G : SimpleGraph V) (v : V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun x y ↦ G.VertexEdgeDominates v x y, fun _ _ ↦ propext ⟨Or.symm, Or.symm⟩⟩ e

@[simp, grind =]
lemma vertexEdgeDominatesEdge_mk (G : SimpleGraph V) (v x y : V) :
    G.VertexEdgeDominatesEdge v s(x, y) ↔ G.VertexEdgeDominates v x y :=
  Iff.rfl

/-- A vertex set `S` is a **vertex-edge dominating set** ($ve$-dominating set) of `G` if every
edge of `G` is $ve$-dominated by at least one vertex in `S`. -/
@[expose]
def IsVertexEdgeDominatingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y : V⦄, G.Adj x y → ∃ v ∈ S, G.VertexEdgeDominates v x y

@[grind =]
lemma isVertexEdgeDominatingSet_iff (G : SimpleGraph V) (S : Set V) :
    G.IsVertexEdgeDominatingSet S ↔ ∀ ⦃x y : V⦄, G.Adj x y → ∃ v ∈ S, G.VertexEdgeDominates v x y :=
  Iff.rfl

/-- Equivalence between the endpoint formulation and the `Sym2 V` edge-set formulation of
vertex-edge domination. -/
theorem isVertexEdgeDominatingSet_iff_edgeSet (G : SimpleGraph V) (S : Set V) :
    G.IsVertexEdgeDominatingSet S ↔ ∀ e ∈ G.edgeSet, ∃ v ∈ S, G.VertexEdgeDominatesEdge v e := by
  refine ⟨fun h e he ↦ ?_, fun h x y hadj ↦ h s(x, y) hadj⟩
  induction e using Sym2.ind with
  | _ x y => exact h he

/-- Characterization of Caro and Hansberg: `S` is a $ve$-dominating set of `G` if and only if
the subgraph `G - N[S]` obtained by deleting the closed neighborhood of `S` is edgeless. -/
theorem isVertexEdgeDominatingSet_iff_deleteClosedNeighborhood_eq_bot
    (G : SimpleGraph V) (S : Set V) :
    G.IsVertexEdgeDominatingSet S ↔ G.induce (G.setClosedNeighborSet S)ᶜ = ⊥ := by
  rw [SimpleGraph.ext_iff]
  simp only [funext_iff, comap_adj, Function.Embedding.coe_subtype, bot_adj, eq_iff_iff, iff_false]
  refine ⟨fun h x y hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · obtain ⟨v, hv, hdom⟩ := h hadj
    rcases hdom with hx | hy
    · exact x.2 ((G.mem_setClosedNeighborSet S x.1).mpr
        (hx.imp (fun (hxv : x.1 = v) ↦ hxv ▸ hv) fun hadjv ↦ ⟨v, hv, hadjv⟩))
    · exact y.2 ((G.mem_setClosedNeighborSet S y.1).mpr
        (hy.imp (fun (hyv : y.1 = v) ↦ hyv ▸ hv) fun hadjv ↦ ⟨v, hv, hadjv⟩))
  · by_contra! hno
    have hx : x ∈ (G.setClosedNeighborSet S)ᶜ := by
      rw [Set.mem_compl_iff, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
      rintro ⟨v, hv, hxv⟩
      exact hno v hv (Or.inl hxv)
    have hy : y ∈ (G.setClosedNeighborSet S)ᶜ := by
      rw [Set.mem_compl_iff, G.setClosedNeighborSet_eq_biUnion_closedNeighborSet, Set.mem_iUnion₂]
      rintro ⟨v, hv, hyv⟩
      exact hno v hv (Or.inr hyv)
    exact h ⟨x, hx⟩ ⟨y, hy⟩ hadj

@[simp]
lemma isVertexEdgeDominatingSet_univ (G : SimpleGraph V) :
    G.IsVertexEdgeDominatingSet Set.univ := fun x _ _ ↦
  ⟨x, Set.mem_univ x, G.vertexEdgeDominates_self_left x _⟩

@[simp]
lemma isVertexEdgeDominatingSet_bot (S : Set V) :
    (⊥ : SimpleGraph V).IsVertexEdgeDominatingSet S := fun _ _ h ↦ False.elim h

@[simp]
lemma isVertexEdgeDominatingSet_empty_iff (G : SimpleGraph V) :
    G.IsVertexEdgeDominatingSet ∅ ↔ G = ⊥ := by
  refine ⟨fun h ↦ SimpleGraph.ext <| funext₂ fun x y ↦ propext (iff_of_false (fun hadj ↦ ?_)
    (by simp)), fun h ↦ h ▸ isVertexEdgeDominatingSet_bot ∅⟩
  obtain ⟨_, hv, _⟩ := h hadj
  exact Set.notMem_empty _ hv

lemma IsVertexEdgeDominatingSet.mono {G : SimpleGraph V} {S T : Set V}
    (hS : G.IsVertexEdgeDominatingSet S) (hST : S ⊆ T) : G.IsVertexEdgeDominatingSet T :=
  fun _ _ hadj ↦ let ⟨v, hv, hdom⟩ := hS hadj; ⟨v, hST hv, hdom⟩

/-- Every dominating set of `G` is also a $ve$-dominating set of `G`. -/
lemma IsDominatingSet.isVertexEdgeDominatingSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsDominatingSet S) : G.IsVertexEdgeDominatingSet S := by
  intro x y _
  rcases isDominatingSet_iff.mp hS x with hx | ⟨v, hv, hadj⟩
  · exact ⟨x, hx, G.vertexEdgeDominates_self_left x y⟩
  · exact ⟨v, hv, G.vertexEdgeDominates_of_adj_left hadj.symm⟩

/-- Graph isomorphisms preserve $ve$-dominating sets. -/
lemma Iso.isVertexEdgeDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (S : Set V) :
    H.IsVertexEdgeDominatingSet (e '' S) ↔ G.IsVertexEdgeDominatingSet S := by
  refine ⟨fun h x y hadj ↦ ?_, fun h a b hadj ↦ ?_⟩
  · obtain ⟨_, ⟨v, hv, rfl⟩, hdom⟩ := h (e.map_adj_iff.mpr hadj)
    refine ⟨v, hv, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
    · have hx' : e x ∈ e '' G.closedNeighborSet v := by rwa [e.image_closedNeighborSet v]
      obtain ⟨x₀, hx₀, hxx⟩ := hx'
      exact e.injective hxx ▸ hx₀
    · have hy' : e y ∈ e '' G.closedNeighborSet v := by rwa [e.image_closedNeighborSet v]
      obtain ⟨y₀, hy₀, hyy⟩ := hy'
      exact e.injective hyy ▸ hy₀
  · have hadj' : G.Adj (e.symm a) (e.symm b) := by
      rw [← e.map_adj_iff, e.apply_symm_apply, e.apply_symm_apply]
      exact hadj
    obtain ⟨v, hv, hdom⟩ := h hadj'
    refine ⟨e v, ⟨v, hv, rfl⟩, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
    · rw [← e.image_closedNeighborSet v]
      exact ⟨e.symm a, hx, e.apply_symm_apply a⟩
    · rw [← e.image_closedNeighborSet v]
      exact ⟨e.symm b, hy, e.apply_symm_apply b⟩

/-- Decidability of vertex-edge domination for a finset in a finite decidable graph. -/
instance decidableIsVertexEdgeDominatingSetCoe [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) : Decidable (G.IsVertexEdgeDominatingSet (S : Set V)) :=
  decidable_of_iff'
    (∀ x y : V, G.Adj x y → ∃ v ∈ S, (x = v ∨ G.Adj v x) ∨ (y = v ∨ G.Adj v y))
    ⟨fun h _ _ hadj ↦ h hadj, fun h _ _ hadj ↦ h _ _ hadj⟩

/-- Positive witness for `SimpleGraph.IsVertexEdgeDominatingSet`: `Set.univ` is nontrivial and
$ve$-dominates every graph on a nontrivial vertex type. -/
theorem exists_isVertexEdgeDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) :
    ∃ S : Set V, S.Nontrivial ∧ G.IsVertexEdgeDominatingSet S :=
  ⟨Set.univ, let ⟨x, y, hxy⟩ := exists_pair_ne V; ⟨x, trivial, y, trivial, hxy⟩,
    G.isVertexEdgeDominatingSet_univ⟩

/-- Negative witness for `SimpleGraph.IsVertexEdgeDominatingSet`: `∅` fails to $ve$-dominate
the complete graph on a nontrivial vertex type. -/
theorem exists_not_isVertexEdgeDominatingSet_top [Nontrivial V] :
    ∃ S : Set V, ¬ (⊤ : SimpleGraph V).IsVertexEdgeDominatingSet S :=
  ⟨∅, by simp⟩

end VertexEdgeDomination

/-! ### 2. Vertex-Edge Domination Number and Minimum $ve$-Dominating Sets -/

section VertexEdgeDominationNumber

variable {V W : Type*}

/-- The **vertex-edge domination number** $\gamma_{ve}(G)$ (also called the isolation number
$\iota(G)$) of a finite simple graph `G`: the minimum cardinality of a $ve$-dominating set of `G`.
Because `Finset.univ` is always $ve$-dominating, the infimum is taken over a nonempty set. -/
noncomputable def vertexEdgeDominationNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {k | k ≤ Fintype.card V ∧
    ∃ S : Finset V, G.IsVertexEdgeDominatingSet (S : Set V) ∧ S.card = k}

lemma vertexEdgeDominationNumber_def [Fintype V] (G : SimpleGraph V) :
    G.vertexEdgeDominationNumber =
      sInf {k | ∃ S : Finset V, G.IsVertexEdgeDominatingSet (S : Set V) ∧ S.card = k} := by
  rw [vertexEdgeDominationNumber]; congr 1; ext k
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨S, hS, hc⟩ ↦ ⟨hc ▸ S.card_le_univ, S, hS, hc⟩⟩

/-- Every finite graph admits a $ve$-dominating finset attaining $\gamma_{ve}(G)$. -/
theorem exists_isVertexEdgeDominatingSet_card_eq [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, G.IsVertexEdgeDominatingSet (S : Set V) ∧
      S.card = G.vertexEdgeDominationNumber := by
  rw [vertexEdgeDominationNumber_def]
  exact Nat.sInf_mem
    (s := {k | ∃ S : Finset V, G.IsVertexEdgeDominatingSet (S : Set V) ∧ S.card = k})
    ⟨Fintype.card V, Finset.univ, by simp, Finset.card_univ⟩

lemma vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet [Fintype V]
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsVertexEdgeDominatingSet (S : Set V)) :
    G.vertexEdgeDominationNumber ≤ S.card := by
  rw [vertexEdgeDominationNumber_def]; exact Nat.sInf_le ⟨S, hS, rfl⟩

lemma vertexEdgeDominationNumber_le_card [Fintype V] (G : SimpleGraph V) :
    G.vertexEdgeDominationNumber ≤ Fintype.card V :=
  (G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet (S := Finset.univ)
    (by simp)).trans_eq Finset.card_univ

/-- The vertex-edge domination number never exceeds the standard domination number:
$\gamma_{ve}(G) \le \gamma(G)$. -/
theorem vertexEdgeDominationNumber_le_dominationNumber [Fintype V] (G : SimpleGraph V) :
    G.vertexEdgeDominationNumber ≤ G.dominationNumber := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact (G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
    hS.isVertexEdgeDominatingSet).trans_eq hcard

@[simp]
lemma vertexEdgeDominationNumber_bot [Fintype V] :
    (⊥ : SimpleGraph V).vertexEdgeDominationNumber = 0 :=
  Nat.eq_zero_of_le_zero
    ((⊥ : SimpleGraph V).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet
      (S := ∅) (by simp))

@[grind =]
lemma vertexEdgeDominationNumber_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    G.vertexEdgeDominationNumber = 0 ↔ G = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ vertexEdgeDominationNumber_bot⟩
  obtain ⟨S, hS, hcard⟩ := G.exists_isVertexEdgeDominatingSet_card_eq
  rw [h, Finset.card_eq_zero] at hcard
  rw [hcard, Finset.coe_empty, isVertexEdgeDominatingSet_empty_iff] at hS
  exact hS

lemma one_le_vertexEdgeDominationNumber_iff [Fintype V] (G : SimpleGraph V) :
    1 ≤ G.vertexEdgeDominationNumber ↔ G ≠ ⊥ := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, vertexEdgeDominationNumber_eq_zero_iff]

/-- Graph isomorphisms preserve the vertex-edge domination number. -/
lemma Iso.vertexEdgeDominationNumber_eq [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.vertexEdgeDominationNumber = H.vertexEdgeDominationNumber := by
  rw [vertexEdgeDominationNumber_def, vertexEdgeDominationNumber_def]; congr 1; ext k
  refine ⟨fun ⟨S, hS, hc⟩ ↦ ⟨S.map e.toEquiv.toEmbedding, ?_, by simpa using hc⟩,
    fun ⟨T, hT, hc⟩ ↦ ⟨T.map e.symm.toEquiv.toEmbedding, ?_, by simpa using hc⟩⟩
  · simpa [Finset.coe_map] using (e.isVertexEdgeDominatingSet_image_iff (S : Set V)).mpr hS
  · simpa [Finset.coe_map] using (e.symm.isVertexEdgeDominatingSet_image_iff (T : Set W)).mpr hT

/-- The finite family $\mathcal{S}(G)$ of all minimum $ve$-dominating sets ($\gamma_{ve}(G)$-sets)
of a finite simple graph `G`. -/
noncomputable def minVertexEdgeDominatingSets [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S : Finset V ↦
    G.IsVertexEdgeDominatingSet (S : Set V) ∧ S.card = G.vertexEdgeDominationNumber

@[simp, grind =]
lemma mem_minVertexEdgeDominatingSets [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    S ∈ G.minVertexEdgeDominatingSets ↔
      G.IsVertexEdgeDominatingSet (S : Set V) ∧ S.card = G.vertexEdgeDominationNumber := by
  classical simp [minVertexEdgeDominatingSets]

lemma minVertexEdgeDominatingSets_nonempty [Fintype V] (G : SimpleGraph V) :
    G.minVertexEdgeDominatingSets.Nonempty := by
  obtain ⟨S, hS, hcard⟩ := G.exists_isVertexEdgeDominatingSet_card_eq
  exact ⟨S, (G.mem_minVertexEdgeDominatingSets S).mpr ⟨hS, hcard⟩⟩

/-- A graph isomorphism induces a bijection between the families of minimum $ve$-dominating
sets. -/
noncomputable def Iso.minVertexEdgeDominatingSetsEquiv [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.minVertexEdgeDominatingSets ≃ H.minVertexEdgeDominatingSets where
  toFun S := ⟨S.1.map e.toEquiv.toEmbedding, by
    obtain ⟨hS, hcard⟩ := (G.mem_minVertexEdgeDominatingSets S.1).mp S.2
    rw [H.mem_minVertexEdgeDominatingSets, Finset.coe_map, Finset.card_map]
    exact ⟨(e.isVertexEdgeDominatingSet_image_iff (S.1 : Set V)).mpr hS,
      hcard.trans e.vertexEdgeDominationNumber_eq⟩⟩
  invFun T := ⟨T.1.map e.symm.toEquiv.toEmbedding, by
    obtain ⟨hT, hcard⟩ := (H.mem_minVertexEdgeDominatingSets T.1).mp T.2
    rw [G.mem_minVertexEdgeDominatingSets, Finset.coe_map, Finset.card_map]
    exact ⟨(e.symm.isVertexEdgeDominatingSet_image_iff (T.1 : Set W)).mpr hT,
      hcard.trans e.vertexEdgeDominationNumber_eq.symm⟩⟩
  left_inv S := Subtype.ext <| by
    ext x
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
      exists_exists_and_eq_and, RelIso.symm_apply_apply, exists_eq_right]
  right_inv T := Subtype.ext <| by
    ext y
    simp only [Finset.mem_map, RelIso.coe_fn_toEquiv, Function.Embedding.coeFn_mk,
      exists_exists_and_eq_and, RelIso.apply_symm_apply, exists_eq_right]

end VertexEdgeDominationNumber

/-! ### 3. Disjoint Unions, Connected Components, Isolated Vertices, and Stars -/

section SumComponentsAndStars

variable {V W : Type*}

/-- A vertex set `S` is $ve$-dominating in the disjoint union `G ⊕g H` iff its left and right
preimages are $ve$-dominating in `G` and `H`. -/
@[simp]
theorem isVertexEdgeDominatingSet_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (S : Set (V ⊕ W)) :
    (G ⊕g H).IsVertexEdgeDominatingSet S ↔
      G.IsVertexEdgeDominatingSet (Sum.inl ⁻¹' S) ∧
        H.IsVertexEdgeDominatingSet (Sum.inr ⁻¹' S) := by
  refine ⟨fun h ↦ ⟨fun x y hadj ↦ ?_, fun x y hadj ↦ ?_⟩, fun ⟨hG, hH⟩ a b hadj ↦ ?_⟩
  · obtain ⟨v, hv, hdom⟩ := h (sum_adj_inl.mpr hadj)
    rcases v with u | w
    · refine ⟨u, hv, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
      · simpa [mem_closedNeighborSet] using hx
      · simpa [mem_closedNeighborSet] using hy
    · exfalso
      rcases hdom with h1 | h2
      · simp [mem_closedNeighborSet] at h1
      · simp [mem_closedNeighborSet] at h2
  · obtain ⟨v, hv, hdom⟩ := h (sum_adj_inr.mpr hadj)
    rcases v with u | w
    · exfalso
      rcases hdom with h1 | h2
      · simp [mem_closedNeighborSet] at h1
      · simp [mem_closedNeighborSet] at h2
    · refine ⟨w, hv, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
      · simpa [mem_closedNeighborSet] using hx
      · simpa [mem_closedNeighborSet] using hy
  · rcases a with x | x <;> rcases b with y | y
    · obtain ⟨u, hu, hdom⟩ := hG (sum_adj_inl.mp hadj)
      refine ⟨.inl u, hu, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
      · simpa [mem_closedNeighborSet] using hx
      · simpa [mem_closedNeighborSet] using hy
    · simp at hadj
    · simp at hadj
    · obtain ⟨w, hw, hdom⟩ := hH (sum_adj_inr.mp hadj)
      refine ⟨.inr w, hw, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
      · simpa [mem_closedNeighborSet] using hx
      · simpa [mem_closedNeighborSet] using hy

/-- The vertex-edge domination number is additive over disjoint unions:
$\gamma_{ve}(G \oplus H) = \gamma_{ve}(G) + \gamma_{ve}(H)$. -/
theorem vertexEdgeDominationNumber_sum [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).vertexEdgeDominationNumber =
      G.vertexEdgeDominationNumber + H.vertexEdgeDominationNumber := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S₁, hS₁, hcard₁⟩ := G.exists_isVertexEdgeDominatingSet_card_eq
    obtain ⟨S₂, hS₂, hcard₂⟩ := H.exists_isVertexEdgeDominatingSet_card_eq
    have hdom : (G ⊕g H).IsVertexEdgeDominatingSet
        ((S₁.disjSum S₂ : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      rw [isVertexEdgeDominatingSet_sum_iff]
      refine ⟨?_, ?_⟩
      · convert hS₁ using 1; ext; simp
      · convert hS₂ using 1; ext; simp
    exact ((G ⊕g H).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hdom).trans_eq
      (by rw [Finset.card_disjSum, hcard₁, hcard₂])
  · obtain ⟨S, hS, hcard⟩ := (G ⊕g H).exists_isVertexEdgeDominatingSet_card_eq
    have hLR := (isVertexEdgeDominatingSet_sum_iff G H (S : Set (V ⊕ W))).mp hS
    have hL : G.IsVertexEdgeDominatingSet (S.toLeft : Set V) := by
      convert hLR.1 using 1; ext; simp
    have hR : H.IsVertexEdgeDominatingSet (S.toRight : Set W) := by
      convert hLR.2 using 1; ext; simp
    rw [← hcard, ← Finset.card_toLeft_add_card_toRight (u := S)]
    exact Nat.add_le_add (G.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hL)
      (H.vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hR)

/-- A vertex set `S` is $ve$-dominating in the indexed disjoint union `sigmaGraph G` iff each
fiber `Sigma.mk i ⁻¹' S` is $ve$-dominating in `G i`. -/
@[simp]
theorem isVertexEdgeDominatingSet_sigmaGraph_iff {ι : Type*} {U : ι → Type*}
    (G : ∀ i, SimpleGraph (U i)) (S : Set (Σ i, U i)) :
    (sigmaGraph G).IsVertexEdgeDominatingSet S ↔
      ∀ i, (G i).IsVertexEdgeDominatingSet (Sigma.mk i ⁻¹' S) := by
  refine ⟨fun h i x y hadj ↦ ?_, fun h a b hadj ↦ ?_⟩
  · obtain ⟨⟨j, v⟩, hv, hdom⟩ := h (x := ⟨i, x⟩) (y := ⟨i, y⟩) ⟨rfl, hadj⟩
    rcases hdom with hx | hy
    · rw [mem_closedNeighborSet] at hx
      rcases hx with h | hadjv
      · cases h
        exact ⟨x, hv, (G i).vertexEdgeDominates_self_left x y⟩
      · obtain ⟨rfl, hadjv'⟩ := (sigmaGraph_adj_mk G v x).mp hadjv
        exact ⟨v, hv, (G j).vertexEdgeDominates_of_adj_left hadjv'⟩
    · rw [mem_closedNeighborSet] at hy
      rcases hy with h | hadjv
      · cases h
        exact ⟨y, hv, (G i).vertexEdgeDominates_self_right x y⟩
      · obtain ⟨rfl, hadjv'⟩ := (sigmaGraph_adj_mk G v y).mp hadjv
        exact ⟨v, hv, (G j).vertexEdgeDominates_of_adj_right hadjv'⟩
  · rcases a with ⟨i, x⟩; rcases b with ⟨j, y⟩
    obtain ⟨rfl, hadj'⟩ := (sigmaGraph_adj_mk G x y).mp hadj
    obtain ⟨v, hv, hdom⟩ := h i hadj'
    refine ⟨⟨i, v⟩, hv, hdom.elim (fun hx ↦ Or.inl ?_) (fun hy ↦ Or.inr ?_)⟩
    · rw [mem_closedNeighborSet] at hx ⊢
      exact hx.elim (fun h1 ↦ Or.inl (congrArg _ h1)) (fun h2 ↦ Or.inr ⟨rfl, h2⟩)
    · rw [mem_closedNeighborSet] at hy ⊢
      exact hy.elim (fun h1 ↦ Or.inl (congrArg _ h1)) (fun h2 ↦ Or.inr ⟨rfl, h2⟩)

/-- The vertex-edge domination number is additive over finite indexed disjoint unions:
$\gamma_{ve}(\bigsqcup_i G_i) = \sum_i \gamma_{ve}(G_i)$. -/
theorem vertexEdgeDominationNumber_sigmaGraph {ι : Type*} [Fintype ι] {U : ι → Type*}
    [∀ i, Fintype (U i)] (G : ∀ i, SimpleGraph (U i)) :
    (sigmaGraph G).vertexEdgeDominationNumber = ∑ i : ι, (G i).vertexEdgeDominationNumber := by
  classical
  refine le_antisymm ?_ ?_
  · choose f hf hcard using fun i ↦ (G i).exists_isVertexEdgeDominatingSet_card_eq
    have hdom : (sigmaGraph G).IsVertexEdgeDominatingSet
        ((Finset.univ.sigma f : Finset (Σ i, U i)) : Set (Σ i, U i)) := by
      rw [isVertexEdgeDominatingSet_sigmaGraph_iff]
      intro i
      convert hf i using 1; ext; simp
    exact ((sigmaGraph G).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hdom).trans_eq
      (by simp [Finset.card_sigma, hcard])
  · obtain ⟨S, hS, hcard⟩ := (sigmaGraph G).exists_isVertexEdgeDominatingSet_card_eq
    have hfib := (isVertexEdgeDominatingSet_sigmaGraph_iff G (S : Set (Σ i, U i))).mp hS
    have hle : ∀ i, (G i).vertexEdgeDominationNumber ≤
        (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := fun i ↦ by
      have hi : (G i).IsVertexEdgeDominatingSet
          ((S.preimage (Sigma.mk i) sigma_mk_injective.injOn : Finset (U i)) : Set (U i)) := by
        convert hfib i using 1; ext; simp
      exact (G i).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hi
    have hsum : (Finset.univ.sigma fun i ↦
        S.preimage (Sigma.mk i) sigma_mk_injective.injOn) = S := Finset.coe_injective <| by
      rw [Finset.coe_sigma]; ext ⟨i, u⟩; simp
    calc
      ∑ i : ι, (G i).vertexEdgeDominationNumber
          ≤ ∑ i : ι, (S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card :=
        Finset.sum_le_sum fun i _ ↦ hle i
      _ = (Finset.univ.sigma fun i ↦
            S.preimage (Sigma.mk i) sigma_mk_injective.injOn).card := (Finset.card_sigma _ _).symm
      _ = S.card := by rw [hsum]
      _ = (sigmaGraph G).vertexEdgeDominationNumber := hcard

/-- Every simple graph is isomorphic to the indexed disjoint union of its connected components. -/
def isoSigmaConnectedComponents (G : SimpleGraph V) :
    G ≃g sigmaGraph (fun C : ConnectedComponent G ↦ C.toSimpleGraph) :=
  let toComp (v : V) : Σ C : ConnectedComponent G, C :=
    ⟨G.connectedComponentMk v, ⟨v, ConnectedComponent.connectedComponentMk_mem⟩⟩
  { toFun := toComp
    invFun := fun p ↦ p.2.1
    left_inv := fun _ ↦ rfl
    right_inv := by
      rintro ⟨C, ⟨v, hv⟩⟩
      have hC : G.connectedComponentMk v = C := (C.mem_supp_iff v).mp hv
      subst hC
      rfl
    map_rel_iff' := by
      intro u v
      have hval : ∀ {C₁ C₂ : ConnectedComponent G} (h : C₁ = C₂) (a : C₁), (h ▸ a).1 = a.1 := by
        rintro _ _ rfl _; rfl
      refine ⟨fun ⟨hC, hadj⟩ ↦ ?_, fun hadj ↦ ?_⟩
      · change G.Adj u (hC ▸ (toComp v).2).1 at hadj
        rwa [hval] at hadj
      · have hC : (toComp u).1 = (toComp v).1 := ConnectedComponent.eq.mpr hadj.reachable
        refine ⟨hC, ?_⟩
        change G.Adj u (hC ▸ (toComp v).2).1
        rw [hval]
        exact hadj }

/-- The vertex-edge domination number of a finite simple graph equals the sum of the
vertex-edge domination numbers of its connected components. -/
theorem vertexEdgeDominationNumber_eq_sum_connectedComponents [Fintype V] (G : SimpleGraph V)
    [Fintype (ConnectedComponent G)] [∀ C : ConnectedComponent G, Fintype C] :
    G.vertexEdgeDominationNumber =
      ∑ C : ConnectedComponent G, C.toSimpleGraph.vertexEdgeDominationNumber :=
  (G.isoSigmaConnectedComponents.vertexEdgeDominationNumber_eq).trans
    (vertexEdgeDominationNumber_sigmaGraph (fun C : ConnectedComponent G ↦ C.toSimpleGraph))

/-- Deleting an isolated vertex does not change the vertex-edge domination number. -/
theorem vertexEdgeDominationNumber_deleteVertex_of_isIsolated [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} (hv : G.IsIsolated v) :
    (G.deleteVertex v).vertexEdgeDominationNumber = G.vertexEdgeDominationNumber := by
  let e : G ≃g (⊥ : SimpleGraph Unit) ⊕g G.deleteVertex v :=
    { toFun := fun x ↦ if hx : x = v then .inl () else .inr ⟨x, hx⟩
      invFun := fun y ↦ y.elim (fun _ ↦ v) Subtype.val
      left_inv := fun x ↦ by by_cases hx : x = v <;> simp [hx]
      right_inv := fun y ↦ by
        rcases y with ⟨⟩ | ⟨x, hx⟩
        · simp
        · simp [hx]
      map_rel_iff' := by
        intro x y
        by_cases hx : x = v <;> by_cases hy : y = v
        · simp [hx, hy]
        · subst hx; simp [hy, hv y]
        · subst hy
          have hxy : ¬ G.Adj x y := fun h ↦ hv x (G.adj_symm h)
          simp [hx, hxy]
        · simp [hx, hy] }
  rw [e.vertexEdgeDominationNumber_eq, vertexEdgeDominationNumber_sum,
    vertexEdgeDominationNumber_bot, zero_add]

/-- The vertex-edge domination number of any nontrivial star graph $K_{1,t}$ ($t \ge 1$) is `1`. -/
theorem vertexEdgeDominationNumber_starGraph [Fintype V] [Nontrivial V] (r : V) :
    (starGraph r).vertexEdgeDominationNumber = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · have hS : (starGraph r).IsVertexEdgeDominatingSet (({r} : Finset V) : Set V) := by
      intro x y hadj
      rw [starGraph_adj] at hadj
      rcases hadj with ⟨_, h1 | h2⟩
      · rw [h1]
        exact ⟨r, Finset.mem_singleton_self r, (starGraph r).vertexEdgeDominates_self_left r y⟩
      · rw [h2]
        exact ⟨r, Finset.mem_singleton_self r, (starGraph r).vertexEdgeDominates_self_right x r⟩
    exact ((starGraph r).vertexEdgeDominationNumber_le_of_isVertexEdgeDominatingSet hS).trans_eq
      (Finset.card_singleton r)
  · rw [one_le_vertexEdgeDominationNumber_iff]
    obtain ⟨u, hur⟩ := exists_ne r
    intro hbot
    have hadj : (starGraph r).Adj r u := (starGraph_center_adj' (r := r) hur.symm).symm
    rw [hbot] at hadj
    exact hadj

end SumComponentsAndStars

end SimpleGraph
