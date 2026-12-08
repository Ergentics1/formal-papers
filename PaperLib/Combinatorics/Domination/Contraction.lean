module

public import PaperLib.Combinatorics.Domination.Basic
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Vertex Deletion, Contraction, and Appending for Domination Polynomials

Reusable Layer-3 combinatorics for vertex deletion ($G - u$), closed-neighborhood deletion
($G - N[u]$), Walsh vertex contraction ($G / u$), the auxiliary polynomial $p_u(G, x)$
counting dominating sets of $G - u$ avoiding $N_G(u)$, clique-neighborhood and false-twin
simplifications, and vertex appending ($G + e$).

## Main declarations

- **Vertex deletion and contraction**: `SimpleGraph.deleteVertex`,
  `SimpleGraph.deleteVertex_def`, `SimpleGraph.deleteVertex_adj`,
  `SimpleGraph.deleteClosedNeighborhood`, `SimpleGraph.deleteClosedNeighborhood_def`,
  `SimpleGraph.deleteClosedNeighborhood_adj`, `SimpleGraph.contractVertex`,
  `SimpleGraph.contractVertex_adj`, `SimpleGraph.deleteVertex_le_contractVertex`,
  `SimpleGraph.Iso.deleteVertex`, `SimpleGraph.Iso.deleteClosedNeighborhood`,
  `SimpleGraph.Iso.contractVertex`, `SimpleGraph.dominationPolynomial_deleteVertex_congr`,
  `SimpleGraph.dominationPolynomial_deleteClosedNeighborhood_congr`,
  `SimpleGraph.dominationPolynomial_contractVertex_congr`.
- **$p_u$-dominating sets and polynomial**: `SimpleGraph.IsPVertexDominatingSet`,
  `SimpleGraph.isPVertexDominatingSet_iff`, `SimpleGraph.Iso.isPVertexDominatingSet_image_iff`,
  `SimpleGraph.exists_isPVertexDominatingSet_nontrivial`,
  `SimpleGraph.exists_not_isPVertexDominatingSet_nontrivial`,
  `SimpleGraph.pVertexDominatingFinsets`, `SimpleGraph.mem_pVertexDominatingFinsets`,
  `SimpleGraph.pVertexPolynomial`, `SimpleGraph.pVertexPolynomial_def`,
  `SimpleGraph.Iso.pVertexPolynomial_eq`.
- **Simplifications**: `SimpleGraph.contractVertex_eq_deleteVertex_of_isClique_neighborSet`,
  `SimpleGraph.dominationPolynomial_contractVertex_eq_deleteVertex_of_isClique_neighborSet`,
  `SimpleGraph.not_isPVertexDominatingSet_of_closedNeighborSet_subset`,
  `SimpleGraph.pVertexDominatingFinsets_eq_empty_of_exists_closedNeighborSet_subset`,
  `SimpleGraph.pVertexPolynomial_eq_zero_of_exists_closedNeighborSet_subset`,
  `SimpleGraph.isDominatingSet_deleteVertex_iff_of_neighborSet_eq`,
  `SimpleGraph.pVertexPolynomial_eq_deleteClosedNeighborhood_of_neighborSet_eq`.
- **Vertex appending**: `SimpleGraph.appendVertex`, `SimpleGraph.Iso.appendVertex`,
  `SimpleGraph.pVertexPolynomial_appendVertex_some_eq_zero`,
  `SimpleGraph.appendVertexDeleteNoneIso`,
  `SimpleGraph.appendVertexDeleteClosedNeighborhoodNoneIso`,
  `SimpleGraph.appendVertexDeleteClosedNeighborhoodSomeIso`,
  `SimpleGraph.appendVertexDeleteSomeIso`,
  `SimpleGraph.appendVertexContractSomeIsoOfIsClique`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Vertex Deletion, Closed-Neighborhood Deletion, and Contraction -/

section VertexOperations

variable {V W : Type*}

/-- Deleting vertex `u` from `G` yields the induced subgraph $G - u$ on `{v : V // v ≠ u}`. -/
def deleteVertex (G : SimpleGraph V) (u : V) : SimpleGraph {v : V // v ≠ u} :=
  G.induce {v : V | v ≠ u}

lemma deleteVertex_def (G : SimpleGraph V) (u : V) :
    G.deleteVertex u = G.induce {v : V | v ≠ u} := rfl

@[simp]
lemma deleteVertex_adj (G : SimpleGraph V) (u : V) (x y : {v : V // v ≠ u}) :
    (G.deleteVertex u).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Decidability of adjacency in `G.deleteVertex u`. -/
instance instDecidableRelDeleteVertexAdj (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    DecidableRel (G.deleteVertex u).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- Deleting the closed neighborhood $N[u]$ from `G` yields the induced subgraph $G - N[u]$ on
`{v : V // v ∉ G.closedNeighborSet u}`. -/
def deleteClosedNeighborhood (G : SimpleGraph V) (u : V) :
    SimpleGraph {v : V // v ∉ G.closedNeighborSet u} :=
  G.induce (G.closedNeighborSet u)ᶜ

lemma deleteClosedNeighborhood_def (G : SimpleGraph V) (u : V) :
    G.deleteClosedNeighborhood u = G.induce (G.closedNeighborSet u)ᶜ := rfl

@[simp]
lemma deleteClosedNeighborhood_adj (G : SimpleGraph V) (u : V)
    (x y : {v : V // v ∉ G.closedNeighborSet u}) :
    (G.deleteClosedNeighborhood u).Adj x y ↔ G.Adj x.1 y.1 := Iff.rfl

/-- Decidability of adjacency in `G.deleteClosedNeighborhood u`. -/
instance instDecidableRelDeleteClosedNeighborhoodAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) : DecidableRel (G.deleteClosedNeighborhood u).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (G.Adj x.1 y.1))

/-- Walsh vertex contraction $G / u$: deletes `u` and joins all pairs of distinct neighbors of `u`
into a clique. -/
def contractVertex (G : SimpleGraph V) (u : V) : SimpleGraph {v : V // v ≠ u} where
  Adj x y := x ≠ y ∧ (G.Adj x.1 y.1 ∨ (G.Adj u x.1 ∧ G.Adj u y.1))
  symm.symm _ _ h :=
    ⟨h.1.symm, h.2.elim (fun hadj ↦ Or.inl hadj.symm) fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩⟩
  loopless.irrefl _ h := h.1 rfl

@[simp]
lemma contractVertex_adj (G : SimpleGraph V) (u : V) (x y : {v : V // v ≠ u}) :
    (G.contractVertex u).Adj x y ↔ x ≠ y ∧ (G.Adj x.1 y.1 ∨ (G.Adj u x.1 ∧ G.Adj u y.1)) :=
  Iff.rfl

/-- Decidability of adjacency in `G.contractVertex u`. -/
instance instDecidableRelContractVertexAdj (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (u : V) : DecidableRel (G.contractVertex u).Adj :=
  fun x y ↦ inferInstanceAs
    (Decidable (x ≠ y ∧ (G.Adj x.1 y.1 ∨ (G.Adj u x.1 ∧ G.Adj u y.1))))

/-- Vertex deletion $G - u$ is a spanning subgraph of the vertex contraction $G / u$. -/
theorem deleteVertex_le_contractVertex (G : SimpleGraph V) (u : V) :
    G.deleteVertex u ≤ G.contractVertex u := fun _ _ h ↦
  ⟨Subtype.ext_iff.not.mpr (G.ne_of_adj h), Or.inl h⟩

/-- A graph isomorphism restricts to an isomorphism between vertex-deleted graphs. -/
@[simps!]
def Iso.deleteVertex {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    G.deleteVertex u ≃g H.deleteVertex (e u) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (e.symm_apply_eq.mp h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := by simp [e.map_adj_iff]

/-- A graph isomorphism restricts to an isomorphism between closed-neighborhood-deleted graphs. -/
@[simps!]
def Iso.deleteClosedNeighborhood {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    G.deleteClosedNeighborhood u ≃g H.deleteClosedNeighborhood (e u) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 <| by
        rw [mem_closedNeighborSet] at h ⊢
        exact h.elim (fun heq ↦ Or.inl (e.injective heq)) fun hadj ↦ Or.inr (e.map_adj_iff.mp hadj)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 <| by
        rw [mem_closedNeighborSet] at h ⊢
        exact h.elim (fun heq ↦ Or.inl (e.symm_apply_eq.mp heq))
          fun hadj ↦ Or.inr (by simpa using e.map_adj_iff.mpr hadj)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' := by simp [e.map_adj_iff]

/-- A graph isomorphism induces an isomorphism between vertex-contracted graphs. -/
@[simps!]
def Iso.contractVertex {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    G.contractVertex u ≃g H.contractVertex (e u) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, fun h ↦ x.2 (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.1, fun h ↦ y.2 (e.symm_apply_eq.mp h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  map_rel_iff' {x y} := by
    simp [Subtype.ext_iff, e.injective.eq_iff, e.map_adj_iff]

/-- Isomorphic graphs have equal domination polynomials after deleting corresponding vertices. -/
theorem dominationPolynomial_deleteVertex_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) [Fintype {v : V // v ≠ u}] [Fintype {w : W // w ≠ e u}] :
    (G.deleteVertex u).dominationPolynomial = (H.deleteVertex (e u)).dominationPolynomial :=
  (e.deleteVertex u).dominationPolynomial_eq

/-- Isomorphic graphs have equal domination polynomials after deleting closed neighborhoods of
corresponding vertices. -/
theorem dominationPolynomial_deleteClosedNeighborhood_congr {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V)
    [Fintype {v : V // v ∉ G.closedNeighborSet u}]
    [Fintype {w : W // w ∉ H.closedNeighborSet (e u)}] :
    (G.deleteClosedNeighborhood u).dominationPolynomial =
      (H.deleteClosedNeighborhood (e u)).dominationPolynomial :=
  (e.deleteClosedNeighborhood u).dominationPolynomial_eq

/-- Isomorphic graphs have equal domination polynomials after contracting corresponding vertices. -/
theorem dominationPolynomial_contractVertex_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) [Fintype {v : V // v ≠ u}] [Fintype {w : W // w ≠ e u}] :
    (G.contractVertex u).dominationPolynomial = (H.contractVertex (e u)).dominationPolynomial :=
  (e.contractVertex u).dominationPolynomial_eq

end VertexOperations

/-! ### 2. $p_u$-Dominating Sets and Polynomial $p_u(G, x)$ -/

section PVertexPolynomial

variable {V W : Type*}

/-- A vertex set `S` in $G - u$ is a **$p_u$-dominating set** of `G` if `S` dominates $G - u$
and contains no neighbor of `u` in `G`. -/
def IsPVertexDominatingSet (G : SimpleGraph V) (u : V) (S : Set {v : V // v ≠ u}) : Prop :=
  (G.deleteVertex u).IsDominatingSet S ∧ ∀ x ∈ S, ¬ G.Adj u x.1

@[simp, grind =]
lemma isPVertexDominatingSet_iff (G : SimpleGraph V) (u : V) (S : Set {v : V // v ≠ u}) :
    G.IsPVertexDominatingSet u S ↔ (G.deleteVertex u).IsDominatingSet S ∧ ∀ x ∈ S, ¬ G.Adj u x.1 :=
  Iff.rfl

/-- Decidability of the $p_u$-dominating set predicate for a finset. -/
instance decidableIsPVertexDominatingSet [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (S : Finset {v : V // v ≠ u}) :
    Decidable (G.IsPVertexDominatingSet u (S : Set {v : V // v ≠ u})) :=
  decidable_of_iff'
    ((G.deleteVertex u).IsDominatingSet (S : Set {v : V // v ≠ u}) ∧ ∀ x ∈ S, ¬ G.Adj u x.1)
    (G.isPVertexDominatingSet_iff u (S : Set {v : V // v ≠ u}))

/-- Graph isomorphism preserves $p_u$-dominating sets. -/
theorem Iso.isPVertexDominatingSet_image_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) (S : Set {v : V // v ≠ u}) :
    H.IsPVertexDominatingSet (e u) (e.deleteVertex u '' S) ↔ G.IsPVertexDominatingSet u S := by
  rw [isPVertexDominatingSet_iff, isPVertexDominatingSet_iff,
    (e.deleteVertex u).isDominatingSet_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
  · simpa [e.map_adj_iff] using h ((e.deleteVertex u) x) ⟨x, hx, rfl⟩
  · rcases hy with ⟨x, hx, rfl⟩
    simpa [e.map_adj_iff] using h x hx

/-- Positive witness for `SimpleGraph.IsPVertexDominatingSet`: on any nontrivial vertex type,
`Set.univ` is a nonempty $p_u$-dominating set in the edgeless graph `⊥`. -/
theorem exists_isPVertexDominatingSet_nontrivial [Nontrivial V] (u : V) :
    ∃ S : Set {v : V // v ≠ u}, S.Nonempty ∧ (⊥ : SimpleGraph V).IsPVertexDominatingSet u S := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact ⟨Set.univ, ⟨⟨v, hv⟩, Set.mem_univ _⟩, by simp⟩

/-- Negative witness for `SimpleGraph.IsPVertexDominatingSet`: `∅` never $p_u$-dominates on a
nontrivial vertex type. -/
theorem exists_not_isPVertexDominatingSet_nontrivial [Nontrivial V] (G : SimpleGraph V) (u : V) :
    ∃ S : Set {v : V // v ≠ u}, ¬ G.IsPVertexDominatingSet u S := by
  obtain ⟨v, hv⟩ := exists_ne u
  have : Nonempty {x : V // x ≠ u} := ⟨⟨v, hv⟩⟩
  exact ⟨∅, by simp [not_isEmpty_of_nonempty]⟩

/-- The finset of all $p_u$-dominating subsets of `G`. -/
noncomputable def pVertexDominatingFinsets [Fintype V] (G : SimpleGraph V) (u : V) :
    Finset (Finset {v : V // v ≠ u}) := by
  classical
  exact Finset.univ.filter fun S : Finset {v : V // v ≠ u} ↦
    G.IsPVertexDominatingSet u (S : Set {v : V // v ≠ u})

@[simp, grind =]
lemma mem_pVertexDominatingFinsets [Fintype V] (G : SimpleGraph V) (u : V)
    (S : Finset {v : V // v ≠ u}) :
    S ∈ G.pVertexDominatingFinsets u ↔ G.IsPVertexDominatingSet u (S : Set {v : V // v ≠ u}) := by
  classical simp [pVertexDominatingFinsets]

/-- The auxiliary polynomial $p_u(G, x) = \sum_S x^{|S|}$ over all $p_u$-dominating sets `S`
of `G`. -/
noncomputable def pVertexPolynomial [Fintype V] (G : SimpleGraph V) (u : V) : Polynomial ℤ :=
  ∑ S ∈ G.pVertexDominatingFinsets u, Polynomial.X ^ S.card

lemma pVertexPolynomial_def [Fintype V] (G : SimpleGraph V) (u : V) :
    G.pVertexPolynomial u = ∑ S ∈ G.pVertexDominatingFinsets u, Polynomial.X ^ S.card := rfl

/-- Graph isomorphism induces an equivalence of $p_u$-dominating finsets. -/
@[simps!]
def Iso.pVertexDominatingFinsetsEquiv [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    G.pVertexDominatingFinsets u ≃ H.pVertexDominatingFinsets (e u) where
  toFun S := ⟨S.1.map (e.deleteVertex u).toEquiv.toEmbedding, by
    simpa [Finset.coe_map] using
      (e.isPVertexDominatingSet_image_iff u (S.1 : Set {v : V // v ≠ u})).mpr
        ((G.mem_pVertexDominatingFinsets u S.1).mp S.2)⟩
  invFun T := ⟨T.1.map (e.deleteVertex u).symm.toEquiv.toEmbedding, by
    rw [mem_pVertexDominatingFinsets, ← e.isPVertexDominatingSet_image_iff u]
    have himg : (e.deleteVertex u) ''
        ((T.1.map (e.deleteVertex u).symm.toEquiv.toEmbedding : Finset {v : V // v ≠ u}) :
          Set {v : V // v ≠ u}) = (T.1 : Set {w : W // w ≠ e u}) := by
      ext w
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding,
        RelIso.coe_fn_toEquiv]
      exact ⟨fun ⟨x, ⟨y, hy, hyx⟩, hxw⟩ ↦ by
          have : w = y := by simpa [← hyx] using hxw.symm
          exact this ▸ hy,
        fun hw ↦ ⟨(e.deleteVertex u).symm w, ⟨w, hw, rfl⟩, by simp⟩⟩
    rw [himg]
    exact (H.mem_pVertexDominatingFinsets (e u) T.1).mp T.2⟩
  left_inv S := Subtype.ext <| by
    dsimp only; rw [Finset.map_map]; ext x; simp
  right_inv T := Subtype.ext <| by
    dsimp only; rw [Finset.map_map]; ext y; simp

/-- Graph isomorphism preserves the polynomial $p_u(G, x)$. -/
theorem Iso.pVertexPolynomial_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (u : V) :
    G.pVertexPolynomial u = H.pVertexPolynomial (e u) := by
  rw [pVertexPolynomial_def, pVertexPolynomial_def,
    ← Finset.sum_coe_sort (G.pVertexDominatingFinsets u),
    ← Finset.sum_coe_sort (H.pVertexDominatingFinsets (e u))]
  exact Fintype.sum_equiv (e.pVertexDominatingFinsetsEquiv u) _ _ fun S ↦ by
    dsimp [Iso.pVertexDominatingFinsetsEquiv]; rw [Finset.card_map]

end PVertexPolynomial

/-! ### 3. Clique-Neighborhood and False-Twin Simplifications -/

section Simplifications

variable {V : Type*}

/-- If $N_G(u)$ is a clique in `G`, then contracting `u` coincides with deleting `u`. -/
theorem contractVertex_eq_deleteVertex_of_isClique_neighborSet (G : SimpleGraph V) (u : V)
    (h : G.IsClique (G.neighborSet u)) : G.contractVertex u = G.deleteVertex u := by
  ext x y
  simp only [contractVertex_adj, deleteVertex_adj]
  refine ⟨fun ⟨hne, hadj⟩ ↦ hadj.elim id fun ⟨hx, hy⟩ ↦ ?_,
    fun hadj ↦ ⟨Subtype.ext_iff.not.mpr (G.ne_of_adj hadj), Or.inl hadj⟩⟩
  exact h hx hy (Subtype.coe_ne_coe.mpr hne)

/-- If $N_G(u)$ is a clique in `G`, then $D(G/u, x) = D(G - u, x)$. -/
theorem dominationPolynomial_contractVertex_eq_deleteVertex_of_isClique_neighborSet
    (G : SimpleGraph V) (u : V) [Fintype {v : V // v ≠ u}]
    (h : G.IsClique (G.neighborSet u)) :
    (G.contractVertex u).dominationPolynomial = (G.deleteVertex u).dominationPolynomial := by
  rw [G.contractVertex_eq_deleteVertex_of_isClique_neighborSet u h]

/-- If `u` has a neighbor `w` satisfying $N[w] \subseteq N[u]$, then no $p_u$-dominating set
exists. -/
theorem not_isPVertexDominatingSet_of_closedNeighborSet_subset {G : SimpleGraph V} {u w : V}
    (hw : w ∈ G.neighborSet u) (hsub : G.closedNeighborSet w ⊆ G.closedNeighborSet u)
    (S : Set {v : V // v ≠ u}) : ¬ G.IsPVertexDominatingSet u S := by
  rintro ⟨hdom, hno⟩
  let w' : {v : V // v ≠ u} := ⟨w, (G.ne_of_adj hw).symm⟩
  have hw_notMem : w' ∉ S := fun hmem ↦ hno w' hmem hw
  obtain ⟨x, hxS, hadj⟩ := (isDominatingSet_iff.mp hdom w').resolve_left hw_notMem
  have hx_mem : x.1 ∈ G.closedNeighborSet u := hsub (Or.inr hadj)
  rw [mem_closedNeighborSet] at hx_mem
  exact hx_mem.elim (fun heq ↦ x.2 heq) (hno x hxS)

/-- If `u` has a neighbor `w` with $N[w] \subseteq N[u]$, the finset of $p_u$-dominating sets is
empty. -/
theorem pVertexDominatingFinsets_eq_empty_of_exists_closedNeighborSet_subset [Fintype V]
    (G : SimpleGraph V) (u : V)
    (h : ∃ w ∈ G.neighborSet u, G.closedNeighborSet w ⊆ G.closedNeighborSet u) :
    G.pVertexDominatingFinsets u = ∅ := by
  obtain ⟨w, hw, hsub⟩ := h
  rw [Finset.eq_empty_iff_forall_notMem]
  intro S hS
  rw [mem_pVertexDominatingFinsets] at hS
  exact not_isPVertexDominatingSet_of_closedNeighborSet_subset hw hsub (S : Set _) hS

/-- If `u` has a neighbor `w` with $N[w] \subseteq N[u]$, then $p_u(G, x) = 0$. -/
theorem pVertexPolynomial_eq_zero_of_exists_closedNeighborSet_subset [Fintype V]
    (G : SimpleGraph V) (u : V)
    (h : ∃ w ∈ G.neighborSet u, G.closedNeighborSet w ⊆ G.closedNeighborSet u) :
    G.pVertexPolynomial u = 0 := by
  rw [pVertexPolynomial_def, G.pVertexDominatingFinsets_eq_empty_of_exists_closedNeighborSet_subset
    u h, Finset.sum_empty]

private lemma notMem_closedNeighborSet_of_ne_of_not_adj {G : SimpleGraph V} {u x : V}
    (hxu : x ≠ u) (hnadj : ¬ G.Adj u x) : x ∉ G.closedNeighborSet u := by
  rw [mem_closedNeighborSet]
  exact not_or.mpr ⟨hxu, hnadj⟩

/-- For a false twin `w ≠ u` ($N(w) = N(u)$), a subset `S` of $V \setminus \{u\}$ containing no
neighbor of `u` dominates $G - u$ iff its restriction to $V \setminus N[u]$ dominates $G - N[u]$. -/
theorem isDominatingSet_deleteVertex_iff_of_neighborSet_eq {G : SimpleGraph V} {u w : V}
    (hwu : w ≠ u) (hN : G.neighborSet w = G.neighborSet u)
    {S : Set {v : V // v ≠ u}} (hS : ∀ x ∈ S, ¬ G.Adj u x.1) :
    (G.deleteVertex u).IsDominatingSet S ↔
      (G.deleteClosedNeighborhood u).IsDominatingSet
        {y : {v : V // v ∉ G.closedNeighborSet u} |
          (⟨y.1, fun h ↦ y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inl h))⟩ :
            {v : V // v ≠ u}) ∈ S} := by
  let ι : {v : V // v ∉ G.closedNeighborSet u} → {v : V // v ≠ u} :=
    fun y ↦ ⟨y.1, fun h ↦ y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inl h))⟩
  have hnotadj_uw : ¬ G.Adj u w := fun hadj ↦
    G.loopless.irrefl w ((Set.ext_iff.mp hN w).mpr hadj)
  let w₀ : {v : V // v ∉ G.closedNeighborSet u} :=
    ⟨w, notMem_closedNeighborSet_of_ne_of_not_adj hwu hnotadj_uw⟩
  simp only [isDominatingSet_iff]
  refine ⟨fun hdom y ↦ ?_, fun hdom x ↦ ?_⟩
  · exact (hdom (ι y)).imp id fun ⟨x, hxS, hadj⟩ ↦
      ⟨⟨x.1, notMem_closedNeighborSet_of_ne_of_not_adj x.2 (hS x hxS)⟩, hxS, hadj⟩
  · by_cases hx : x ∈ S
    · exact Or.inl hx
    · refine Or.inr ?_
      by_cases hxClosed : x.1 ∈ G.closedNeighborSet u
      · rw [mem_closedNeighborSet] at hxClosed
        have hwx : G.Adj w x.1 := (Set.ext_iff.mp hN x.1).mpr (hxClosed.resolve_left x.2)
        have hw₀_mem : ι w₀ ∈ S := by
          rcases hdom w₀ with hw₀ | ⟨y, _, hadj⟩
          · exact hw₀
          · have hy_adj_u : G.Adj u y.1 := (Set.ext_iff.mp hN y.1).mp hadj
            exact False.elim (y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inr hy_adj_u)))
        exact ⟨ι w₀, hw₀_mem, hwx.symm⟩
      · let x₀ : {v : V // v ∉ G.closedNeighborSet u} := ⟨x.1, hxClosed⟩
        have hx₀_notMem : x₀ ∉ {y : {v : V // v ∉ G.closedNeighborSet u} | ι y ∈ S} :=
          fun hmem ↦ hx (by simpa [x₀, ι] using hmem)
        obtain ⟨y, hyS, hadj⟩ := (hdom x₀).resolve_left hx₀_notMem
        exact ⟨ι y, hyS, hadj⟩

/-- If `u` has a false twin `w ≠ u` ($N(w) = N(u)$), then $p_u(G, x) = D(G - N[u], x)$. -/
theorem pVertexPolynomial_eq_deleteClosedNeighborhood_of_neighborSet_eq [Fintype V]
    (G : SimpleGraph V) {u w : V} [Fintype {v : V // v ∉ G.closedNeighborSet u}]
    (hwu : w ≠ u) (hN : G.neighborSet w = G.neighborSet u) :
    G.pVertexPolynomial u = (G.deleteClosedNeighborhood u).dominationPolynomial := by
  classical
  rw [pVertexPolynomial_def, dominationPolynomial_eq_sum_dominatingFinsets]
  let ι : {v : V // v ∉ G.closedNeighborSet u} → {v : V // v ≠ u} :=
    fun y ↦ ⟨y.1, fun h ↦ y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inl h))⟩
  let f : {v : V // v ∉ G.closedNeighborSet u} ↪ {v : V // v ≠ u} :=
    ⟨ι, fun y₁ y₂ h ↦ by cases y₁; cases y₂; simp_all [ι]⟩
  refine Finset.sum_bij
    (fun S _ ↦ S.preimage f f.injective.injOn)
    (fun S hS ↦ ?_)
    (fun S₁ hS₁ S₂ hS₂ hpre ↦ ?_)
    (fun T hT ↦ ?_)
    (fun S hS ↦ ?_)
  · obtain ⟨hdom, hno⟩ := (G.mem_pVertexDominatingFinsets u S).mp hS
    rw [mem_dominatingFinsets]
    have hiff := (isDominatingSet_deleteVertex_iff_of_neighborSet_eq hwu hN hno).mp hdom
    convert hiff using 1
    ext y
    simp only [Finset.mem_coe, Finset.mem_preimage, Set.mem_ofPred_eq]
    rfl
  · obtain ⟨_, hno₁⟩ := (G.mem_pVertexDominatingFinsets u S₁).mp hS₁
    obtain ⟨_, hno₂⟩ := (G.mem_pVertexDominatingFinsets u S₂).mp hS₂
    ext x
    constructor <;> intro hx
    · have hmem : (⟨x.1, notMem_closedNeighborSet_of_ne_of_not_adj x.2 (hno₁ x hx)⟩ :
          {v : V // v ∉ G.closedNeighborSet u}) ∈ S₁.preimage f f.injective.injOn :=
        Finset.mem_preimage.mpr hx
      rw [hpre, Finset.mem_preimage] at hmem
      exact hmem
    · have hmem : (⟨x.1, notMem_closedNeighborSet_of_ne_of_not_adj x.2 (hno₂ x hx)⟩ :
          {v : V // v ∉ G.closedNeighborSet u}) ∈ S₂.preimage f f.injective.injOn :=
        Finset.mem_preimage.mpr hx
      rw [← hpre, Finset.mem_preimage] at hmem
      exact hmem
  · refine ⟨T.map f, ?_, ?_⟩
    · rw [mem_pVertexDominatingFinsets, isPVertexDominatingSet_iff]
      have hno : ∀ x ∈ (T.map f : Set {v : V // v ≠ u}), ¬ G.Adj u x.1 := by
        rintro x hx hadj
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
        exact y.2 ((G.mem_closedNeighborSet u y.1).mpr (Or.inr hadj))
      refine ⟨(isDominatingSet_deleteVertex_iff_of_neighborSet_eq hwu hN hno).mpr ?_, hno⟩
      have hdomT : (G.deleteClosedNeighborhood u).IsDominatingSet
          (T : Set {v : V // v ∉ G.closedNeighborSet u}) := (mem_dominatingFinsets _ T).mp hT
      convert hdomT using 1
      ext y
      simp only [Set.mem_ofPred_eq, Finset.mem_coe]
      exact ⟨fun hmem ↦ by
        obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hmem
        exact (f.injective hzy) ▸ hz, fun hy ↦ Finset.mem_map.mpr ⟨y, hy, rfl⟩⟩
    · ext y
      simp
  · obtain ⟨_, hno⟩ := (G.mem_pVertexDominatingFinsets u S).mp hS
    rw [← Finset.card_map f]
    refine congrArg (fun (A : Finset {v : V // v ≠ u}) ↦ (Polynomial.X : Polynomial ℤ) ^ A.card) ?_
    ext x
    simp only [Finset.mem_map, Finset.mem_preimage]
    refine ⟨fun hx ↦ ⟨⟨x.1, notMem_closedNeighborSet_of_ne_of_not_adj x.2 (hno x hx)⟩, hx, rfl⟩,
      fun ⟨_, hy, hxy⟩ ↦ hxy ▸ hy⟩

end Simplifications

/-! ### 4. Vertex Appending $G + e$ -/

section AppendVertex

variable {V W : Type*}

/-- Vertex appending $G + e$: adjoins a pendant vertex `none : Option V` adjacent solely to
`some v`. -/
def appendVertex (G : SimpleGraph V) (v : V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | some a, none => a = v
    | none, some b => b = v
    | none, none => False
  symm.symm
    | some _, some _, h => h.symm
    | some _, none, h => h
    | none, some _, h => h
    | none, none, h => h
  loopless.irrefl
    | some _, h => G.loopless.irrefl _ h
    | none, h => h

@[simp]
lemma appendVertex_adj_some_some (G : SimpleGraph V) (v a b : V) :
    (G.appendVertex v).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

@[simp]
lemma appendVertex_adj_some_none (G : SimpleGraph V) (v a : V) :
    (G.appendVertex v).Adj (some a) none ↔ a = v := Iff.rfl

@[simp]
lemma appendVertex_adj_none_some (G : SimpleGraph V) (v b : V) :
    (G.appendVertex v).Adj none (some b) ↔ b = v := Iff.rfl

lemma not_appendVertex_adj_none_none (G : SimpleGraph V) (v : V) :
    ¬ (G.appendVertex v).Adj none none := id

/-- Decidability of adjacency in `G.appendVertex v`. -/
instance instDecidableRelAppendVertexAdj (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : DecidableRel (G.appendVertex v).Adj
  | some a, some b => ‹DecidableRel G.Adj› a b
  | some a, none => inferInstanceAs (Decidable (a = v))
  | none, some b => inferInstanceAs (Decidable (b = v))
  | none, none => isFalse id

/-- A graph isomorphism extends to an isomorphism between vertex-appended graphs. -/
@[simps!]
def Iso.appendVertex {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    G.appendVertex v ≃g H.appendVertex (e v) where
  toEquiv := e.toEquiv.optionCongr
  map_rel_iff' {x y} := by
    rcases x with _ | a <;> rcases y with _ | b <;>
      simp [e.map_adj_iff, e.injective.eq_iff]

/-- Appending a pendant vertex to `v` forces $p_{v}(G + e, x) = 0$. -/
theorem pVertexPolynomial_appendVertex_some_eq_zero [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.appendVertex v).pVertexPolynomial (some v) = 0 := by
  refine (G.appendVertex v).pVertexPolynomial_eq_zero_of_exists_closedNeighborSet_subset
    (some v) ⟨none, by simp, fun x hx ↦ ?_⟩
  rcases x with _ | a
  · exact Or.inr (by simp)
  · simp only [mem_closedNeighborSet, appendVertex_adj_none_some, reduceCtorEq, false_or] at hx
    subst hx
    exact Or.inl rfl

/-- Deleting the pendant vertex `none` from `G.appendVertex v` recovers `G`. -/
@[simps!]
def appendVertexDeleteNoneIso (G : SimpleGraph V) (v : V) :
    (G.appendVertex v).deleteVertex none ≃g G where
  toEquiv :=
    { toFun := fun x ↦ x.1.get (Option.isSome_iff_ne_none.mpr x.2)
      invFun := fun a ↦ ⟨some a, Option.some_ne_none a⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | a <;> simp at hx ⊢
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, ha⟩
    · exact absurd rfl ha
    · rcases y with ⟨_ | b, hb⟩
      · exact absurd rfl hb
      · simp

/-- Deleting $N[\text{none}]$ from `G.appendVertex v` recovers `G.deleteVertex v`. -/
@[simps!]
def appendVertexDeleteClosedNeighborhoodNoneIso (G : SimpleGraph V) (v : V) :
    (G.appendVertex v).deleteClosedNeighborhood none ≃g G.deleteVertex v where
  toEquiv :=
    { toFun := fun x ↦
        ⟨x.1.get (Option.isSome_iff_ne_none.mpr fun h ↦
            x.2 (((G.appendVertex v).mem_closedNeighborSet none x.1).mpr (Or.inl h))),
          fun heq ↦ x.2 <| by
            have hne : x.1 ≠ none := fun h ↦
              x.2 (((G.appendVertex v).mem_closedNeighborSet none x.1).mpr (Or.inl h))
            have hget : some (x.1.get (Option.isSome_iff_ne_none.mpr hne)) = x.1 :=
              Option.some_get _
            rw [← hget, heq]
            exact ((G.appendVertex v).mem_closedNeighborSet none (some v)).mpr (Or.inr rfl)⟩
      invFun := fun a ↦ ⟨some a.1, fun h ↦ by
        rw [mem_closedNeighborSet] at h
        rcases h with h | h
        · cases h
        · exact a.2 (by simpa using h)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with _ | a
        · exact absurd (Or.inl rfl) hx
        · rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, ha⟩
    · exact absurd (Or.inl rfl) ha
    · rcases y with ⟨_ | b, hb⟩
      · exact absurd (Or.inl rfl) hb
      · simp

/-- Deleting $N[\text{some } v]$ from `G.appendVertex v` recovers `G.deleteClosedNeighborhood v`. -/
@[simps!]
def appendVertexDeleteClosedNeighborhoodSomeIso (G : SimpleGraph V) (v : V) :
    (G.appendVertex v).deleteClosedNeighborhood (some v) ≃g G.deleteClosedNeighborhood v where
  toEquiv :=
    { toFun := fun x ↦
        ⟨x.1.get (Option.isSome_iff_ne_none.mpr fun h ↦
            x.2 (Or.inr (by simp [h]))),
          fun h ↦ x.2 <| by
            have hne : x.1 ≠ none := fun hn ↦ x.2 (Or.inr (by simp [hn]))
            have hget : some (x.1.get (Option.isSome_iff_ne_none.mpr hne)) = x.1 :=
              Option.some_get _
            rw [← hget]
            rw [mem_closedNeighborSet] at h ⊢
            exact h.elim (fun heq ↦ Or.inl (congrArg some heq)) fun hadj ↦ Or.inr hadj⟩
      invFun := fun a ↦ ⟨some a.1, fun h ↦ by
        rw [mem_closedNeighborSet] at h
        exact a.2 <| h.elim (fun heq ↦ Or.inl (Option.some.inj heq)) fun hadj ↦ Or.inr hadj⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases x with _ | a
        · exact absurd (Or.inr (by simp)) hx
        · rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, ha⟩
    · exact absurd (Or.inr (by simp)) ha
    · rcases y with ⟨_ | b, hb⟩
      · exact absurd (Or.inr (by simp)) hb
      · simp

/-- Deleting `some v` from `G.appendVertex v` splits into an isolated vertex and
`G.deleteVertex v`. -/
@[simps!]
def appendVertexDeleteSomeIso (G : SimpleGraph V) (v : V) :
    (G.appendVertex v).deleteVertex (some v) ≃g (⊥ : SimpleGraph Unit) ⊕g G.deleteVertex v where
  toEquiv :=
    { toFun := fun x ↦ match h : x.1 with
        | none => Sum.inl ()
        | some a => Sum.inr ⟨a, fun ha ↦ x.2 (h.trans (congrArg some ha))⟩
      invFun
        | Sum.inl () => ⟨none, by simp⟩
        | Sum.inr a => ⟨some a.1, fun h ↦ a.2 (Option.some.inj h)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases x with _ | a <;> rfl
      right_inv
        | Sum.inl () => rfl
        | Sum.inr _ => rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, ha⟩ <;> rcases y with ⟨_ | b, hb⟩
    · simp
    · simpa using hb
    · simpa using ha
    · simp

/-- When $N_G(v)$ is a clique, contracting `some v` in `G.appendVertex v` recovers `G`. -/
@[simps!]
noncomputable def appendVertexContractSomeIsoOfIsClique (G : SimpleGraph V) {v : V}
    (h : G.IsClique (G.neighborSet v)) :
    (G.appendVertex v).contractVertex (some v) ≃g G where
  toEquiv := by
    classical
    exact
      { toFun := fun x ↦ x.1.getD v
        invFun := fun a ↦ if ha : a = v then ⟨none, by simp⟩ else ⟨some a, by simpa using ha⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases x with _ | a
          · simp
          · have hav : a ≠ v := fun heq ↦ hx (congrArg some heq)
            simp [hav]
        right_inv := fun a ↦ by
          by_cases ha : a = v <;> simp [ha] }
  map_rel_iff' {x y} := by
    rcases x with ⟨_ | a, ha⟩ <;> rcases y with ⟨_ | b, hb⟩
    · simp
    · have hbv : b ≠ v := fun heq ↦ hb (congrArg some heq)
      simp [hbv]
    · have hav : a ≠ v := fun heq ↦ ha (congrArg some heq)
      simp [hav, adj_comm]
    · simp only [Equiv.coe_fn_mk, Option.getD_some, contractVertex_adj, ne_eq, Subtype.mk.injEq,
        Option.some.injEq, appendVertex_adj_some_some]
      exact ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inl hadj⟩,
        fun ⟨hne, hadj⟩ ↦ hadj.elim id fun ⟨hva, hvb⟩ ↦ h hva hvb hne⟩

end AppendVertex

end SimpleGraph
