module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.PairStability.BoxProductRefinement
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Vertex Spans of Simple Graphs: Traversal Pairs, Product Subgraphs, and Basic Bounds

Reusable Layer-3 foundations for the Banič–Taranenko vertex spans of simple graphs:
strong vertex span $\sigma_{\boxtimes}(G)$, direct (tensor) vertex span $\sigma_{\times}(G)$,
and Cartesian (box) vertex span $\sigma_{\square}(G)$, formulated equivalently via
connected-domain traversal pairs, finite strict path traversals, and connected spanning-projection
subgraphs of $G \boxtimes G$, $G \times G$, and $G \square G$.

## Main declarations

- **Adjacency-or-equality & products**: `AdjOrEq`, `adjOrEq_def`, `adjOrEq_iff`, `adjOrEq_refl`,
  `adjOrEq_symm`, `strongProd_adjOrEq_iff`.
- **Traversal pairs, product subgraphs & spans**: `pairDistMin`, `IsTraversalPair`,
  `IsStrictTraversalPair`, `Subgraph.SpansBothFactors`, `Subgraph.projDistMin`,
  `traversalSubgraph`, `Subgraph.Connected.exists_isStrictTraversalPair`, `traversalSpanSet`,
  `traversalVertexSpan`, `traversalSpanSet_eq_traversalPairDistSet`,
  `traversalSpanSet_eq_strictPathDistSet`, `strongVertexSpan`, `directVertexSpan`,
  `cartesianVertexSpan`, `traversalSpanSet_bddAbove`, `le_traversalVertexSpan_of_subgraph`,
  `traversalVertexSpan_le_iff_forall_subgraph`, `exists_connected_subgraph_strongProd_eq`,
  `exists_connected_subgraph_tensorProd_eq`, `exists_connected_subgraph_boxProd_eq`.
- **Structural bounds & invariance**: `Connected.traversalVertexSpan_mono`,
  `Connected.directVertexSpan_le_strongVertexSpan`,
  `Connected.cartesianVertexSpan_le_strongVertexSpan`, `Iso.strongVertexSpan_eq`,
  `Iso.directVertexSpan_eq`, `Iso.cartesianVertexSpan_eq`, `*_eq_zero_of_subsingleton`,
  `*_of_isEmpty`, `Connected.*VertexSpan_le_toNat_radius`, `Connected.coe_*VertexSpan_le_radius`,
  `Connected.one_le_directVertexSpan_of_nontrivial`,
  `Connected.cartesianVertexSpan_eq_zero_of_directVertexSpan_eq_zero`,
  `Connected.le_directVertexSpan_of_iso`, `Connected.le_strongVertexSpan_of_iso`,
  `Connected.cartesianVertexSpan_lt_of_isBipartite_of_forall_dist_ge`.
- **Off-diagonal box subgraph, universal vertices & paths**: `offDiagBoxSubgraph`, `offDiagVert`,
  `offDiagVert_reachable_left`, `offDiagVert_reachable_right`,
  `strongVertexSpan_le_one_of_isUniversal`, `strongVertexSpan_eq_one_of_isUniversal`,
  `directVertexSpan_eq_one_of_isUniversal`, `strongVertexSpan_pathGraph`,
  `directVertexSpan_pathGraph`, `cartesianVertexSpan_pathGraph`.
- **Witnesses**: `vertexSpan_pathGraph_two_witness`, `vertexSpan_pathGraph_three_witness`,
  `vertexSpan_top_fin_three_witness`, `vertexSpan_bot_fin_two_witness`.
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.GrundyDomination (strongProd_adj)

/-! ### 1. Adjacency-or-Equality and Graph Product Relations -/

section AdjOrEq

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Reflexive closure of graph adjacency: `u` and `v` are either adjacent in `G` or equal. -/
def AdjOrEq (G : SimpleGraph V) (u v : V) : Prop := G.Adj u v ∨ u = v

theorem adjOrEq_def (G : SimpleGraph V) (u v : V) : G.AdjOrEq u v = (G.Adj u v ∨ u = v) := rfl

@[simp, grind =] theorem adjOrEq_iff {u v : V} : G.AdjOrEq u v ↔ G.Adj u v ∨ u = v := Iff.rfl

/-- `AdjOrEq` is reflexive. -/
theorem adjOrEq_refl (G : SimpleGraph V) (u : V) : G.AdjOrEq u u := Or.inr rfl

/-- `AdjOrEq` is symmetric. -/
theorem adjOrEq_symm {u v : V} (h : G.AdjOrEq u v) : G.AdjOrEq v u := h.imp G.adj_symm Eq.symm

/-- Reflexive adjacency in `G ⊠ H` factors coordinatewise into `AdjOrEq` in `G` and `H`. -/
theorem strongProd_adjOrEq_iff {p q : V × W} :
    (G ⊠ H).AdjOrEq p q ↔ G.AdjOrEq p.1 q.1 ∧ H.AdjOrEq p.2 q.2 := by
  by_cases hpq : p = q
  · subst hpq; simp [adjOrEq_iff]
  · simp only [adjOrEq_iff, strongProd_adj, hpq, or_false, ne_eq, not_false_eq_true, true_and]
    tauto

end AdjOrEq

/-! ### 2. Banič–Taranenko Traversal Pairs, Product Subgraphs, and Vertex Spans -/

section TraversalPairs

universe u
variable {V W : Type*}

/-- Minimum graph distance in `G` achieved by a pair of vertex maps `f, g : W → V`. -/
noncomputable def pairDistMin (G : SimpleGraph V) {W : Type*} (f g : W → V) : ℕ :=
  sInf (Set.range fun w : W ↦ G.dist (f w) (g w))

theorem pairDistMin_def (G : SimpleGraph V) (f g : W → V) :
    G.pairDistMin f g = sInf (Set.range fun w : W ↦ G.dist (f w) (g w)) := rfl

/-- `G.pairDistMin f g` is at most `G.dist (f w) (g w)` for every `w : W`. -/
theorem pairDistMin_le (G : SimpleGraph V) (f g : W → V) (w : W) :
    G.pairDistMin f g ≤ G.dist (f w) (g w) := Nat.sInf_le ⟨w, rfl⟩

/-- Lower-bound characterization of `pairDistMin` on a nonempty index type `W`. -/
theorem le_pairDistMin_iff [Nonempty W] {G : SimpleGraph V} {f g : W → V} {d : ℕ} :
    d ≤ G.pairDistMin f g ↔ ∀ w : W, d ≤ G.dist (f w) (g w) :=
  ⟨fun h w ↦ h.trans (G.pairDistMin_le f g w),
    fun h ↦ le_csInf (Set.range_nonempty _) (by rintro _ ⟨w, rfl⟩; exact h w)⟩

/-- On a nonempty index type `W`, `pairDistMin` is attained at some `w : W`. -/
theorem exists_dist_eq_pairDistMin [Nonempty W] (G : SimpleGraph V) (f g : W → V) :
    ∃ w : W, G.dist (f w) (g w) = G.pairDistMin f g := Nat.sInf_mem (Set.range_nonempty _)

/-- Symmetry of `pairDistMin` in its two maps. -/
theorem pairDistMin_comm (G : SimpleGraph V) (f g : W → V) :
    G.pairDistMin f g = G.pairDistMin g f := by simp only [pairDistMin, G.dist_comm]

/-- A traversal pair `(f, g)` from a connected graph `K` into `V × V` relative to `P`: `f` and
`g` are surjective and every `K`-edge maps to a reflexive edge (`P.AdjOrEq`) in `P`. -/
def IsTraversalPair (P : SimpleGraph (V × V)) {W : Type*} (K : SimpleGraph W)
    (f g : W → V) : Prop :=
  K.Connected ∧ Function.Surjective f ∧ Function.Surjective g ∧
    ∀ ⦃x y : W⦄, K.Adj x y → P.AdjOrEq (f x, g x) (f y, g y)

theorem isTraversalPair_def (P : SimpleGraph (V × V)) (K : SimpleGraph W) (f g : W → V) :
    IsTraversalPair P K f g = (K.Connected ∧ Function.Surjective f ∧ Function.Surjective g ∧
      ∀ ⦃x y : W⦄, K.Adj x y → P.AdjOrEq (f x, g x) (f y, g y)) := rfl

@[simp, grind =] theorem isTraversalPair_iff {P : SimpleGraph (V × V)} {K : SimpleGraph W}
    {f g : W → V} : IsTraversalPair P K f g ↔ K.Connected ∧ Function.Surjective f ∧
      Function.Surjective g ∧ ∀ ⦃x y : W⦄, K.Adj x y → P.AdjOrEq (f x, g x) (f y, g y) := Iff.rfl

theorem IsTraversalPair.connected {P : SimpleGraph (V × V)} {K : SimpleGraph W} {f g : W → V}
    (h : IsTraversalPair P K f g) : K.Connected := h.1

theorem IsTraversalPair.surjective_fst {P : SimpleGraph (V × V)} {K : SimpleGraph W} {f g : W → V}
    (h : IsTraversalPair P K f g) : Function.Surjective f := h.2.1

theorem IsTraversalPair.surjective_snd {P : SimpleGraph (V × V)} {K : SimpleGraph W} {f g : W → V}
    (h : IsTraversalPair P K f g) : Function.Surjective g := h.2.2.1

theorem IsTraversalPair.map_adj {P : SimpleGraph (V × V)} {K : SimpleGraph W} {f g : W → V}
    (h : IsTraversalPair P K f g) {x y : W} (hxy : K.Adj x y) :
    P.AdjOrEq (f x, g x) (f y, g y) := h.2.2.2 hxy

/-- A strict traversal pair `(f, g)` from a connected graph `K` into `V × V` relative to `P`: `f`
and `g` are surjective and every `K`-edge maps to an edge of `P`. -/
def IsStrictTraversalPair (P : SimpleGraph (V × V)) {W : Type*} (K : SimpleGraph W)
    (f g : W → V) : Prop :=
  K.Connected ∧ Function.Surjective f ∧ Function.Surjective g ∧
    ∀ ⦃x y : W⦄, K.Adj x y → P.Adj (f x, g x) (f y, g y)

theorem isStrictTraversalPair_def (P : SimpleGraph (V × V)) (K : SimpleGraph W) (f g : W → V) :
    IsStrictTraversalPair P K f g = (K.Connected ∧ Function.Surjective f ∧ Function.Surjective g ∧
      ∀ ⦃x y : W⦄, K.Adj x y → P.Adj (f x, g x) (f y, g y)) := rfl

@[simp, grind =] theorem isStrictTraversalPair_iff {P : SimpleGraph (V × V)} {K : SimpleGraph W}
    {f g : W → V} : IsStrictTraversalPair P K f g ↔ K.Connected ∧ Function.Surjective f ∧
      Function.Surjective g ∧ ∀ ⦃x y : W⦄, K.Adj x y → P.Adj (f x, g x) (f y, g y) := Iff.rfl

/-- Every strict traversal pair is a traversal pair. -/
theorem IsStrictTraversalPair.isTraversalPair {P : SimpleGraph (V × V)} {K : SimpleGraph W}
    {f g : W → V} (h : IsStrictTraversalPair P K f g) : IsTraversalPair P K f g :=
  ⟨h.1, h.2.1, h.2.2.1, fun _ _ hxy ↦ Or.inl (h.2.2.2 hxy)⟩

/-- A subgraph `H` of `P : SimpleGraph (V × V)` spans both factors when both coordinate
projections of `H.verts` are surjective onto `V`. -/
def Subgraph.SpansBothFactors {P : SimpleGraph (V × V)} (H : P.Subgraph) : Prop :=
  Prod.fst '' H.verts = Set.univ ∧ Prod.snd '' H.verts = Set.univ

theorem Subgraph.spansBothFactors_def {P : SimpleGraph (V × V)} (H : P.Subgraph) :
    H.SpansBothFactors = (Prod.fst '' H.verts = Set.univ ∧ Prod.snd '' H.verts = Set.univ) := rfl

@[simp, grind =] theorem Subgraph.spansBothFactors_iff {P : SimpleGraph (V × V)} {H : P.Subgraph} :
    H.SpansBothFactors ↔ ∀ v : V, (∃ w, (v, w) ∈ H.verts) ∧ (∃ u, (u, v) ∈ H.verts) := by
  simp only [Subgraph.SpansBothFactors, Set.eq_univ_iff_forall, Set.mem_image, Prod.exists]
  refine ⟨fun ⟨h1, h2⟩ v ↦ ?_, fun h ↦ ⟨fun v ↦ ?_, fun v ↦ ?_⟩⟩
  · obtain ⟨a, b, hab, rfl⟩ := h1 v; obtain ⟨c, d, hcd, rfl⟩ := h2 a; exact ⟨⟨b, hab⟩, ⟨c, hcd⟩⟩
  · obtain ⟨w, hw⟩ := (h v).1; exact ⟨v, w, hw, rfl⟩
  · obtain ⟨u, hu⟩ := (h v).2; exact ⟨u, v, hu, rfl⟩

/-- Minimum `G`-distance between the two coordinates over all vertices of a product subgraph `H`. -/
noncomputable def Subgraph.projDistMin {P : SimpleGraph (V × V)} (H : P.Subgraph)
    (G : SimpleGraph V) : ℕ :=
  sInf ((fun p : V × V ↦ G.dist p.1 p.2) '' H.verts)

theorem Subgraph.projDistMin_def {P : SimpleGraph (V × V)} (H : P.Subgraph) (G : SimpleGraph V) :
    H.projDistMin G = sInf ((fun p : V × V ↦ G.dist p.1 p.2) '' H.verts) := rfl

/-- `H.projDistMin G` is at most `G.dist p.1 p.2` for every vertex `p ∈ H.verts`. -/
theorem Subgraph.projDistMin_le {P : SimpleGraph (V × V)} {H : P.Subgraph} (G : SimpleGraph V)
    {p : V × V} (hp : p ∈ H.verts) : H.projDistMin G ≤ G.dist p.1 p.2 := Nat.sInf_le ⟨p, hp, rfl⟩

/-- Lower-bound characterization of `Subgraph.projDistMin` on a nonempty subgraph `H`. -/
theorem Subgraph.le_projDistMin_iff {P : SimpleGraph (V × V)} {H : P.Subgraph}
    {G : SimpleGraph V} (hne : H.verts.Nonempty) {d : ℕ} :
    d ≤ H.projDistMin G ↔ ∀ p ∈ H.verts, d ≤ G.dist p.1 p.2 :=
  ⟨fun h p hp ↦ h.trans (H.projDistMin_le G hp),
    fun h ↦ le_csInf (hne.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)⟩

/-- On a nonempty subgraph `H`, `H.projDistMin G` is attained at some vertex `p ∈ H.verts`. -/
theorem Subgraph.exists_mem_verts_dist_eq_projDistMin {P : SimpleGraph (V × V)} {H : P.Subgraph}
    (G : SimpleGraph V) (hne : H.verts.Nonempty) :
    ∃ p ∈ H.verts, G.dist p.1 p.2 = H.projDistMin G := Nat.sInf_mem (hne.image _)

/-- The image subgraph of `P : SimpleGraph (V × V)` induced by `f, g : W → V` from `K`. -/
def traversalSubgraph (P : SimpleGraph (V × V)) {W : Type*} (K : SimpleGraph W)
    (f g : W → V) : P.Subgraph where
  verts := Set.range fun w : W ↦ (f w, g w)
  Adj p q := P.Adj p q ∧ ∃ x y : W, K.Adj x y ∧ (f x, g x) = p ∧ (f y, g y) = q
  adj_sub h := h.1
  edge_vert := fun ⟨_, x, _, _, hx, _⟩ ↦ ⟨x, hx⟩
  symm.symm _ _ := fun ⟨hadj, x, y, hk, hx, hy⟩ ↦ ⟨hadj.symm, y, x, hk.symm, hy, hx⟩

@[simp, grind =] theorem traversalSubgraph_verts (P : SimpleGraph (V × V)) (K : SimpleGraph W)
    (f g : W → V) : (traversalSubgraph P K f g).verts = Set.range fun w : W ↦ (f w, g w) := rfl

@[simp, grind =] theorem traversalSubgraph_adj (P : SimpleGraph (V × V)) (K : SimpleGraph W)
    (f g : W → V) {p q : V × V} :
    (traversalSubgraph P K f g).Adj p q ↔
      P.Adj p q ∧ ∃ x y : W, K.Adj x y ∧ (f x, g x) = p ∧ (f y, g y) = q := Iff.rfl

/-- The image subgraph of a traversal pair is connected. -/
theorem IsTraversalPair.connected_traversalSubgraph {P : SimpleGraph (V × V)} {K : SimpleGraph W}
    {f g : W → V} (h : IsTraversalPair P K f g) : (traversalSubgraph P K f g).Connected := by
  obtain ⟨w₀⟩ := h.connected.nonempty
  have : Nonempty (traversalSubgraph P K f g).verts := ⟨⟨(f w₀, g w₀), w₀, rfl⟩⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
  obtain ⟨w⟩ := h.connected x y
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab _ ih =>
    rcases h.map_adj hab with hadj | heq
    · have hstep : (traversalSubgraph P K f g).coe.Adj
          ⟨(f a, g a), ⟨a, rfl⟩⟩ ⟨(f b, g b), ⟨b, rfl⟩⟩ := ⟨hadj, a, b, hab, rfl, rfl⟩
      exact hstep.reachable.trans ih
    · exact (Subtype.ext heq : (⟨(f a, g a), ⟨a, rfl⟩⟩ : (traversalSubgraph P K f g).verts) =
        ⟨(f b, g b), ⟨b, rfl⟩⟩) ▸ ih

/-- The image subgraph of a traversal pair spans both factors of `V × V`. -/
theorem IsTraversalPair.spansBothFactors_traversalSubgraph {P : SimpleGraph (V × V)}
    {K : SimpleGraph W} {f g : W → V} (h : IsTraversalPair P K f g) :
    (traversalSubgraph P K f g).SpansBothFactors :=
  Subgraph.spansBothFactors_iff.mpr fun v ↦
    let ⟨x, hx⟩ := h.surjective_fst v; let ⟨y, hy⟩ := h.surjective_snd v
    ⟨⟨g x, x, Prod.ext hx rfl⟩, ⟨f y, y, Prod.ext rfl hy⟩⟩

/-- The projected distance minimum of `traversalSubgraph P K f g` equals `G.pairDistMin f g`. -/
theorem projDistMin_traversalSubgraph_eq (G : SimpleGraph V) (P : SimpleGraph (V × V))
    (K : SimpleGraph W) (f g : W → V) :
    (traversalSubgraph P K f g).projDistMin G = G.pairDistMin f g := by
  rw [Subgraph.projDistMin_def, pairDistMin_def, traversalSubgraph_verts, ← Set.range_comp]; rfl

private lemma exists_walk_covering_list {α : Type*} {C : SimpleGraph α} (hC : C.Connected)
    (u₀ : α) (L : List α) : ∃ (v : α) (w : C.Walk u₀ v), ∀ x ∈ L, x ∈ w.support := by
  induction L with
  | nil => exact ⟨u₀, .nil, by simp⟩
  | cons a L' ih =>
    obtain ⟨v, w, hw⟩ := ih; obtain ⟨p⟩ := hC v a
    refine ⟨a, w.append p, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact Walk.end_mem_support (w.append p)
    · rw [Walk.support_append]; exact List.mem_append_left _ (hw x hx')

/-- Every connected subgraph `H` of `P` on a finite vertex type `V` that spans both factors admits
a strict path traversal on `pathGraph l` with the exact same minimum `G`-distance. -/
theorem Subgraph.Connected.exists_isStrictTraversalPair [Finite V]
    {G : SimpleGraph V} {P : SimpleGraph (V × V)} {H : P.Subgraph}
    (hconn : H.Connected) (hspan : H.SpansBothFactors) :
    ∃ (l : ℕ) (f g : Fin l → V),
      IsStrictTraversalPair P (pathGraph l) f g ∧ G.pairDistMin f g = H.projDistMin G := by
  classical
  have : Fintype H.verts := Fintype.ofFinite H.verts
  obtain ⟨p₀, hp₀⟩ := hconn.nonempty
  obtain ⟨v, w, hw⟩ :=
    exists_walk_covering_list hconn.coe ⟨p₀, hp₀⟩ (Finset.univ : Finset H.verts).toList
  have hrange : Set.range (fun i : Fin (w.length + 1) ↦
      ((w.getVert i.1).1.1, (w.getVert i.1).1.2)) = H.verts := by
    ext p; simp only [Set.mem_range, Prod.mk.eta]
    refine ⟨by rintro ⟨i, rfl⟩; exact (w.getVert i.1).2, fun hp ↦ ?_⟩
    obtain ⟨k, hget, hk⟩ := Walk.mem_support_iff_exists_getVert.mp (hw ⟨p, hp⟩ (by simp))
    exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, congrArg Subtype.val hget⟩
  refine ⟨w.length + 1, fun i ↦ (w.getVert i.1).1.1, fun i ↦ (w.getVert i.1).1.2,
    ⟨connected_pathGraph_add_one w.length, ?_, ?_, ?_⟩, ?_⟩
  · intro a; obtain ⟨b, hab⟩ := (Subgraph.spansBothFactors_iff.mp hspan a).1
    rw [← hrange] at hab; obtain ⟨i, hi⟩ := hab; exact ⟨i, congrArg Prod.fst hi⟩
  · intro b; obtain ⟨a, hab⟩ := (Subgraph.spansBothFactors_iff.mp hspan b).2
    rw [← hrange] at hab; obtain ⟨i, hi⟩ := hab; exact ⟨i, congrArg Prod.snd hi⟩
  · intro i j hij
    rcases pathGraph_adj.mp hij with h1 | h2
    · have hadj := w.adj_getVert_succ (by omega : i.1 < w.length); rw [h1] at hadj
      exact H.adj_sub hadj
    · have hadj := w.adj_getVert_succ (by omega : j.1 < w.length); rw [h2] at hadj
      exact (H.adj_sub hadj).symm
  · have hset : (Set.range fun i : Fin (w.length + 1) ↦
        G.dist (w.getVert i.1).1.1 (w.getVert i.1).1.2) =
        (fun p : V × V ↦ G.dist p.1 p.2) '' H.verts :=
      (Set.range_comp (fun p : V × V ↦ G.dist p.1 p.2)
        (fun i : Fin (w.length + 1) ↦ ((w.getVert i.1).1.1, (w.getVert i.1).1.2))).trans
        (congrArg _ hrange)
    rw [pairDistMin_def, Subgraph.projDistMin_def, hset]

/-- Set of achievable minimum `G`-distances over connected spanning-projection subgraphs of `P`. -/
noncomputable def traversalSpanSet (G : SimpleGraph V) (P : SimpleGraph (V × V)) : Set ℕ :=
  (fun H : P.Subgraph ↦ H.projDistMin G) '' {H : P.Subgraph | H.Connected ∧ H.SpansBothFactors}

theorem traversalSpanSet_def (G : SimpleGraph V) (P : SimpleGraph (V × V)) :
    G.traversalSpanSet P = (fun H : P.Subgraph ↦ H.projDistMin G) ''
      {H : P.Subgraph | H.Connected ∧ H.SpansBothFactors} := rfl

/-- Generic vertex span of `G` relative to `P : SimpleGraph (V × V)`. -/
noncomputable def traversalVertexSpan (G : SimpleGraph V) (P : SimpleGraph (V × V)) : ℕ :=
  sSup (G.traversalSpanSet P)

theorem traversalVertexSpan_def (G : SimpleGraph V) (P : SimpleGraph (V × V)) :
    G.traversalVertexSpan P = sSup (G.traversalSpanSet P) := rfl

/-- Any traversal pair `(f, g)` contributes `G.pairDistMin f g` to `G.traversalSpanSet P`. -/
theorem IsTraversalPair.pairDistMin_mem_traversalSpanSet (G : SimpleGraph V)
    {P : SimpleGraph (V × V)} {K : SimpleGraph W} {f g : W → V}
    (h : IsTraversalPair P K f g) : G.pairDistMin f g ∈ G.traversalSpanSet P :=
  ⟨traversalSubgraph P K f g,
    ⟨h.connected_traversalSubgraph, h.spansBothFactors_traversalSubgraph⟩,
    projDistMin_traversalSubgraph_eq G P K f g⟩

/-- Equivalence between `G.traversalSpanSet P` and the set of minimum `G`-distances realized by
connected-domain traversal pairs. -/
theorem traversalSpanSet_eq_traversalPairDistSet {V : Type u} (G : SimpleGraph V)
    (P : SimpleGraph (V × V)) :
    G.traversalSpanSet P =
      {d : ℕ | ∃ (W : Type u) (K : SimpleGraph W) (f g : W → V),
        IsTraversalPair P K f g ∧ G.pairDistMin f g = d} := by
  ext d; refine ⟨?_, fun ⟨W, K, f, g, hp, hd⟩ ↦ hd ▸ hp.pairDistMin_mem_traversalSpanSet G⟩
  rintro ⟨H, ⟨hconn, hspan⟩, rfl⟩
  refine ⟨H.verts, H.coe, fun p ↦ p.1.1, fun p ↦ p.1.2,
    ⟨hconn.coe, ?_, ?_, fun _ _ hxy ↦ Or.inl (H.adj_sub hxy)⟩, ?_⟩
  · intro a; obtain ⟨b, hab⟩ := (Subgraph.spansBothFactors_iff.mp hspan a).1
    exact ⟨⟨(a, b), hab⟩, rfl⟩
  · intro b; obtain ⟨a, hab⟩ := (Subgraph.spansBothFactors_iff.mp hspan b).2
    exact ⟨⟨(a, b), hab⟩, rfl⟩
  · dsimp only; rw [pairDistMin_def, Subgraph.projDistMin_def]; congr 1; ext n; simp

/-- On a finite vertex type `V`, `G.traversalSpanSet P` coincides with the set of minimum
`G`-distances realized by finite strict path traversals on `pathGraph l`. -/
theorem traversalSpanSet_eq_strictPathDistSet [Finite V] (G : SimpleGraph V)
    (P : SimpleGraph (V × V)) :
    G.traversalSpanSet P =
      {d : ℕ | ∃ (l : ℕ) (f g : Fin l → V),
        IsStrictTraversalPair P (pathGraph l) f g ∧ G.pairDistMin f g = d} := by
  ext d
  exact ⟨by rintro ⟨H, ⟨hconn, hspan⟩, rfl⟩; exact hconn.exists_isStrictTraversalPair hspan,
    by rintro ⟨l, f, g, hpair, rfl⟩; exact hpair.isTraversalPair.pairDistMin_mem_traversalSpanSet G⟩

/-- The strong vertex span $\sigma_{\boxtimes}(G)$ of a simple graph `G`. -/
noncomputable def strongVertexSpan (G : SimpleGraph V) : ℕ := G.traversalVertexSpan (G ⊠ G)

theorem strongVertexSpan_def (G : SimpleGraph V) :
    G.strongVertexSpan = G.traversalVertexSpan (G ⊠ G) := rfl

/-- Subgraph supremum characterization of `SimpleGraph.strongVertexSpan`. -/
theorem strongVertexSpan_eq_sSup_subgraph (G : SimpleGraph V) :
    G.strongVertexSpan = sSup ((fun H : (G ⊠ G).Subgraph ↦ H.projDistMin G) ''
      {H : (G ⊠ G).Subgraph | H.Connected ∧ H.SpansBothFactors}) := rfl

/-- The direct (tensor) vertex span $\sigma_{\times}(G)$ of a simple graph `G`. -/
noncomputable def directVertexSpan (G : SimpleGraph V) : ℕ :=
  G.traversalVertexSpan (G.tensorProd G)

theorem directVertexSpan_def (G : SimpleGraph V) :
    G.directVertexSpan = G.traversalVertexSpan (G.tensorProd G) := rfl

/-- Subgraph supremum characterization of `SimpleGraph.directVertexSpan`. -/
theorem directVertexSpan_eq_sSup_subgraph (G : SimpleGraph V) :
    G.directVertexSpan = sSup ((fun H : (G.tensorProd G).Subgraph ↦ H.projDistMin G) ''
      {H : (G.tensorProd G).Subgraph | H.Connected ∧ H.SpansBothFactors}) := rfl

/-- The Cartesian (box) vertex span $\sigma_{\square}(G)$ of a simple graph `G`. -/
noncomputable def cartesianVertexSpan (G : SimpleGraph V) : ℕ := G.traversalVertexSpan (G □ G)

theorem cartesianVertexSpan_def (G : SimpleGraph V) :
    G.cartesianVertexSpan = G.traversalVertexSpan (G □ G) := rfl

/-- Subgraph supremum characterization of `SimpleGraph.cartesianVertexSpan`. -/
theorem cartesianVertexSpan_eq_sSup_subgraph (G : SimpleGraph V) :
    G.cartesianVertexSpan = sSup ((fun H : (G □ G).Subgraph ↦ H.projDistMin G) ''
      {H : (G □ G).Subgraph | H.Connected ∧ H.SpansBothFactors}) := rfl

private lemma projDistMin_le_toNat_radius_of_radius_ne_top {G : SimpleGraph V}
    (hconn : G.Connected) (hr : G.radius ≠ ⊤) {P : SimpleGraph (V × V)} {H : P.Subgraph}
    (hspan : H.SpansBothFactors) : H.projDistMin G ≤ G.radius.toNat := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  obtain ⟨w, hw⟩ := (Subgraph.spansBothFactors_iff.mp hspan c).1
  have hdist : G.dist c w ≤ G.radius.toNat := by
    rw [← ENat.natCast_le_natCast, (hconn c w).coe_dist_eq_edist, ENat.natCast_toNat hr]
    exact hc ▸ G.edist_le_eccent
  exact (H.projDistMin_le G hw).trans hdist

private lemma traversalSpanSet_bddAbove_of_radius_ne_top {G : SimpleGraph V} (hconn : G.Connected)
    (hr : G.radius ≠ ⊤) (P : SimpleGraph (V × V)) : BddAbove (G.traversalSpanSet P) :=
  ⟨G.radius.toNat, by
    rintro _ ⟨H, ⟨_, hspan⟩, rfl⟩
    exact projDistMin_le_toNat_radius_of_radius_ne_top hconn hr hspan⟩

/-- For any finite connected graph `G`, `G.traversalSpanSet P` is bounded above by
`G.radius.toNat`. -/
theorem traversalSpanSet_bddAbove [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (P : SimpleGraph (V × V)) : BddAbove (G.traversalSpanSet P) := by
  have : Nonempty V := hconn.nonempty
  exact traversalSpanSet_bddAbove_of_radius_ne_top hconn (G.radius_ne_top_iff.mpr hconn) P

/-- Any connected spanning-projection subgraph `H` of `P` yields a lower bound on
`G.traversalVertexSpan P` for a finite connected graph `G`. -/
theorem le_traversalVertexSpan_of_subgraph [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    {P : SimpleGraph (V × V)} {H : P.Subgraph} (hH : H.Connected) (hspan : H.SpansBothFactors) :
    H.projDistMin G ≤ G.traversalVertexSpan P :=
  le_csSup (traversalSpanSet_bddAbove hconn P) ⟨H, ⟨hH, hspan⟩, rfl⟩

/-- Upper-bound characterization of `G.traversalVertexSpan P` via connected spanning-projection
subgraphs for a finite connected graph `G`. -/
theorem traversalVertexSpan_le_iff_forall_subgraph [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) {P : SimpleGraph (V × V)} {d : ℕ} :
    G.traversalVertexSpan P ≤ d ↔
      ∀ H : P.Subgraph, H.Connected → H.SpansBothFactors → H.projDistMin G ≤ d :=
  ⟨fun h H hH hspan ↦ (le_traversalVertexSpan_of_subgraph hconn hH hspan).trans h,
    fun h ↦ csSup_le' (by rintro _ ⟨H, ⟨hH, hspan⟩, rfl⟩; exact h H hH hspan)⟩

private lemma traversalSpanSet_nonempty_of_diag {G : SimpleGraph V} (hconn : G.Connected)
    {P : SimpleGraph (V × V)} (hdiag : ∀ ⦃u v : V⦄, G.Adj u v → P.Adj (u, u) (v, v)) :
    (G.traversalSpanSet P).Nonempty := by
  have hpair : IsStrictTraversalPair P G id id :=
    ⟨hconn, Function.surjective_id, Function.surjective_id, fun _ _ huv ↦ hdiag huv⟩
  exact ⟨G.pairDistMin id id, hpair.isTraversalPair.pairDistMin_mem_traversalSpanSet G⟩

private lemma boxProd_top_connected {G : SimpleGraph V} (hconn : G.Connected) :
    (⊤ : (G □ G).Subgraph).Connected := by
  obtain ⟨v₀⟩ := hconn.nonempty
  have : Nonempty (⊤ : (G □ G).Subgraph).verts := ⟨⟨(v₀, v₀), trivial⟩⟩
  let φ : G □ G →g (⊤ : (G □ G).Subgraph).coe := ⟨fun p ↦ ⟨p, trivial⟩, fun h ↦ h⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩
  obtain ⟨w₁⟩ := hconn a₁ a₂; obtain ⟨w₂⟩ := hconn b₁ b₂
  exact Reachable.map φ ⟨(w₁.boxProdLeft G b₁).append (w₂.boxProdRight G a₂)⟩

/-- Every finite connected graph attains its strong vertex span on a connected spanning-projection
subgraph of `G ⊠ G`. -/
theorem exists_connected_subgraph_strongProd_eq [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ H : (G ⊠ G).Subgraph, H.Connected ∧ H.SpansBothFactors ∧
      H.projDistMin G = G.strongVertexSpan := by
  obtain ⟨H, ⟨h1, h2⟩, h3⟩ := Nat.sSup_mem
    (traversalSpanSet_nonempty_of_diag hconn fun _ _ huv ↦
      tensorProd_le_strongProd G G (tensorProd_adj.mpr ⟨huv, huv⟩))
    (traversalSpanSet_bddAbove hconn (G ⊠ G))
  exact ⟨H, h1, h2, h3⟩

/-- Every finite connected graph attains its direct vertex span on a connected spanning-projection
subgraph of `G.tensorProd G`. -/
theorem exists_connected_subgraph_tensorProd_eq [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ H : (G.tensorProd G).Subgraph, H.Connected ∧ H.SpansBothFactors ∧
      H.projDistMin G = G.directVertexSpan := by
  obtain ⟨H, ⟨h1, h2⟩, h3⟩ := Nat.sSup_mem
    (traversalSpanSet_nonempty_of_diag hconn fun _ _ huv ↦ tensorProd_adj.mpr ⟨huv, huv⟩)
    (traversalSpanSet_bddAbove hconn (G.tensorProd G))
  exact ⟨H, h1, h2, h3⟩

/-- Every finite connected graph attains its Cartesian vertex span on a connected
spanning-projection subgraph of `G □ G`. -/
theorem exists_connected_subgraph_boxProd_eq [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ H : (G □ G).Subgraph, H.Connected ∧ H.SpansBothFactors ∧
      H.projDistMin G = G.cartesianVertexSpan := by
  have hne : (G.traversalSpanSet (G □ G)).Nonempty :=
    ⟨(⊤ : (G □ G).Subgraph).projDistMin G, ⊤,
      ⟨boxProd_top_connected hconn,
        Subgraph.spansBothFactors_iff.mpr fun v ↦ ⟨⟨v, trivial⟩, ⟨v, trivial⟩⟩⟩, rfl⟩
  obtain ⟨H, ⟨h1, h2⟩, h3⟩ := Nat.sSup_mem hne (traversalSpanSet_bddAbove hconn (G □ G))
  exact ⟨H, h1, h2, h3⟩

end TraversalPairs

/-! ### 3. Monotonicity, Isomorphism Invariance, Radius, Antipodal, and Bipartite Bounds -/

section StructuralBounds

variable {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}

private lemma subgraph_map_connected {α β : Type*} {P₁ : SimpleGraph α} {P₂ : SimpleGraph β}
    (f : P₁ →g P₂) {H : P₁.Subgraph} (hH : H.Connected) : (H.map f).Connected := by
  obtain ⟨p₀, hp₀⟩ := hH.nonempty
  have : Nonempty (H.map f).verts := ⟨⟨f p₀, p₀, hp₀, rfl⟩⟩
  let φ : H.coe →g (H.map f).coe :=
    ⟨fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩, fun hadj ↦ ⟨_, _, hadj, rfl, rfl⟩⟩
  refine ⟨⟨?_⟩⟩
  rintro ⟨_, p, hp, rfl⟩ ⟨_, q, hq, rfl⟩
  exact (hH.coe ⟨p, hp⟩ ⟨q, hq⟩).map φ

private lemma traversalSpanSet_mono_of_le {P₁ P₂ : SimpleGraph (V × V)} (hle : P₁ ≤ P₂) :
    G.traversalSpanSet P₁ ⊆ G.traversalSpanSet P₂ := by
  rintro _ ⟨H, ⟨hH, hspan⟩, rfl⟩
  have hverts : (H.map (Hom.ofLE hle)).verts = H.verts := by ext p; simp [Subgraph.map_verts]
  refine ⟨H.map (Hom.ofLE hle), ⟨subgraph_map_connected (Hom.ofLE hle) hH, ?_⟩, ?_⟩
  · simpa [Subgraph.SpansBothFactors, hverts] using hspan
  · simp [Subgraph.projDistMin, Subgraph.map_verts]

/-- Monotonicity of `traversalVertexSpan` in the product graph `P` for finite connected `G`. -/
theorem Connected.traversalVertexSpan_mono [Finite V] (hconn : G.Connected)
    {P₁ P₂ : SimpleGraph (V × V)} (hle : P₁ ≤ P₂) :
    G.traversalVertexSpan P₁ ≤ G.traversalVertexSpan P₂ :=
  csSup_le' fun _ hd ↦
    le_csSup (traversalSpanSet_bddAbove hconn P₂) (traversalSpanSet_mono_of_le hle hd)

/-- For every finite connected graph `G`, `G.directVertexSpan ≤ G.strongVertexSpan`. -/
theorem Connected.directVertexSpan_le_strongVertexSpan [Finite V] (hconn : G.Connected) :
    G.directVertexSpan ≤ G.strongVertexSpan :=
  hconn.traversalVertexSpan_mono (tensorProd_le_strongProd G G)

/-- For every finite connected graph `G`, `G.cartesianVertexSpan ≤ G.strongVertexSpan`. -/
theorem Connected.cartesianVertexSpan_le_strongVertexSpan [Finite V] (hconn : G.Connected) :
    G.cartesianVertexSpan ≤ G.strongVertexSpan :=
  hconn.traversalVertexSpan_mono (boxProd_le_strongProd G G)

private lemma traversalSpanSet_subset_of_iso {P : SimpleGraph (V × V)} {P' : SimpleGraph (V' × V')}
    (e : G ≃g G') (eP : P ≃g P') (hmap : ∀ p : V × V, eP p = (e p.1, e p.2)) :
    G.traversalSpanSet P ⊆ G'.traversalSpanSet P' := by
  rintro _ ⟨H, ⟨hH, hspan⟩, rfl⟩
  refine ⟨H.map eP.toHom, ⟨subgraph_map_connected eP.toHom hH, ?_⟩, ?_⟩
  · rw [Subgraph.spansBothFactors_iff] at hspan ⊢
    intro v'
    obtain ⟨w, hw⟩ := (hspan (e.symm v')).1; obtain ⟨u, hu⟩ := (hspan (e.symm v')).2
    exact ⟨⟨e w, (e.symm v', w), hw, by change eP _ = _; simp [hmap]⟩,
      ⟨e u, (u, e.symm v'), hu, by change eP _ = _; simp [hmap]⟩⟩
  · simp only [Subgraph.projDistMin_def, Subgraph.map_verts]; congr 1; ext d
    simp only [Set.mem_image]
    refine ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp,
        by change G.dist p.1 p.2 = G'.dist (eP p).1 (eP p).2; rw [hmap p, e.dist_eq]⟩,
      by rintro ⟨p, hp, rfl⟩; exact ⟨eP.toHom p, ⟨p, hp, rfl⟩,
        by change G'.dist (eP p).1 (eP p).2 = G.dist p.1 p.2; rw [hmap p, e.dist_eq]⟩⟩

private lemma traversalVertexSpan_congr {P : SimpleGraph (V × V)} {P' : SimpleGraph (V' × V')}
    (e : G ≃g G') (eP : P ≃g P') (hmap : ∀ p : V × V, eP p = (e p.1, e p.2)) :
    G.traversalVertexSpan P = G'.traversalVertexSpan P' := by
  have hmap_symm : ∀ q : V' × V', eP.symm q = (e.symm q.1, e.symm q.2) := fun q ↦ by
    apply eP.injective; rw [eP.apply_symm_apply, hmap]; simp
  rw [traversalVertexSpan_def, traversalVertexSpan_def,
    Set.Subset.antisymm (traversalSpanSet_subset_of_iso e eP hmap)
      (traversalSpanSet_subset_of_iso e.symm eP.symm hmap_symm)]

/-- Strong vertex span is invariant under graph isomorphism. -/
theorem Iso.strongVertexSpan_eq (e : G ≃g G') : G.strongVertexSpan = G'.strongVertexSpan :=
  traversalVertexSpan_congr e (e.strongProdCongr e) fun _ ↦ rfl

/-- Direct vertex span is invariant under graph isomorphism. -/
theorem Iso.directVertexSpan_eq (e : G ≃g G') : G.directVertexSpan = G'.directVertexSpan :=
  traversalVertexSpan_congr e (e.tensorProdCongr e) fun _ ↦ rfl

/-- Cartesian vertex span is invariant under graph isomorphism. -/
theorem Iso.cartesianVertexSpan_eq (e : G ≃g G') :
    G.cartesianVertexSpan = G'.cartesianVertexSpan :=
  traversalVertexSpan_congr e (e.boxProdCongr e) fun _ ↦ rfl

private lemma traversalVertexSpan_eq_zero_of_subsingleton [Subsingleton V]
    (G : SimpleGraph V) (P : SimpleGraph (V × V)) : G.traversalVertexSpan P = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine csSup_le' ?_
  rintro _ ⟨H, ⟨hH, _⟩, rfl⟩
  obtain ⟨p, hp⟩ := hH.nonempty
  exact (H.projDistMin_le G hp).trans (by simp [Subsingleton.elim p.1 p.2])

/-- Strong vertex span vanishes on subsingleton vertex types. -/
theorem strongVertexSpan_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.strongVertexSpan = 0 := traversalVertexSpan_eq_zero_of_subsingleton G (G ⊠ G)

/-- Direct vertex span vanishes on subsingleton vertex types. -/
theorem directVertexSpan_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.directVertexSpan = 0 := traversalVertexSpan_eq_zero_of_subsingleton G (G.tensorProd G)

/-- Cartesian vertex span vanishes on subsingleton vertex types. -/
theorem cartesianVertexSpan_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.cartesianVertexSpan = 0 := traversalVertexSpan_eq_zero_of_subsingleton G (G □ G)

/-- Strong vertex span vanishes on empty vertex types. -/
theorem strongVertexSpan_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.strongVertexSpan = 0 := strongVertexSpan_eq_zero_of_subsingleton G

/-- Direct vertex span vanishes on empty vertex types. -/
theorem directVertexSpan_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.directVertexSpan = 0 := directVertexSpan_eq_zero_of_subsingleton G

/-- Cartesian vertex span vanishes on empty vertex types. -/
theorem cartesianVertexSpan_of_isEmpty [IsEmpty V] (G : SimpleGraph V) :
    G.cartesianVertexSpan = 0 := cartesianVertexSpan_eq_zero_of_subsingleton G

private lemma traversalVertexSpan_le_toNat_radius [Finite V] (hconn : G.Connected)
    (P : SimpleGraph (V × V)) : G.traversalVertexSpan P ≤ G.radius.toNat := by
  have : Nonempty V := hconn.nonempty
  exact csSup_le' (by
    rintro _ ⟨H, ⟨_, hspan⟩, rfl⟩
    exact projDistMin_le_toNat_radius_of_radius_ne_top hconn (G.radius_ne_top_iff.mpr hconn) hspan)

/-- Radius upper bound for `strongVertexSpan` on a finite connected graph. -/
theorem Connected.strongVertexSpan_le_toNat_radius [Finite V] (hconn : G.Connected) :
    G.strongVertexSpan ≤ G.radius.toNat := traversalVertexSpan_le_toNat_radius hconn (G ⊠ G)

/-- Radius upper bound for `directVertexSpan` on a finite connected graph. -/
theorem Connected.directVertexSpan_le_toNat_radius [Finite V] (hconn : G.Connected) :
    G.directVertexSpan ≤ G.radius.toNat :=
  traversalVertexSpan_le_toNat_radius hconn (G.tensorProd G)

/-- Radius upper bound for `cartesianVertexSpan` on a finite connected graph. -/
theorem Connected.cartesianVertexSpan_le_toNat_radius [Finite V] (hconn : G.Connected) :
    G.cartesianVertexSpan ≤ G.radius.toNat := traversalVertexSpan_le_toNat_radius hconn (G □ G)

private lemma coe_traversalVertexSpan_le_radius (hconn : G.Connected)
    (P : SimpleGraph (V × V)) : (G.traversalVertexSpan P : ℕ∞) ≤ G.radius := by
  by_cases hr : G.radius = ⊤
  · simp [hr]
  · rw [← ENat.natCast_toNat hr, Nat.cast_le]
    exact csSup_le' (by
      rintro _ ⟨H, ⟨_, hspan⟩, rfl⟩
      exact projDistMin_le_toNat_radius_of_radius_ne_top hconn hr hspan)

/-- Extended-natural (`ℕ∞`) radius upper bound for `strongVertexSpan`. -/
theorem Connected.coe_strongVertexSpan_le_radius (hconn : G.Connected) :
    (G.strongVertexSpan : ℕ∞) ≤ G.radius := coe_traversalVertexSpan_le_radius hconn (G ⊠ G)

/-- Extended-natural (`ℕ∞`) radius upper bound for `directVertexSpan`. -/
theorem Connected.coe_directVertexSpan_le_radius (hconn : G.Connected) :
    (G.directVertexSpan : ℕ∞) ≤ G.radius :=
  coe_traversalVertexSpan_le_radius hconn (G.tensorProd G)

/-- Extended-natural (`ℕ∞`) radius upper bound for `cartesianVertexSpan`. -/
theorem Connected.coe_cartesianVertexSpan_le_radius (hconn : G.Connected) :
    (G.cartesianVertexSpan : ℕ∞) ≤ G.radius := coe_traversalVertexSpan_le_radius hconn (G □ G)

private lemma exists_adj_of_connected_nontrivial [Nontrivial V] {T : SimpleGraph V}
    (hT : T.Connected) (u : V) : ∃ v : V, T.Adj u v := by
  obtain ⟨w, hne⟩ := exists_ne u; obtain ⟨p⟩ := hT u w
  cases p with
  | nil => exact absurd rfl hne.symm
  | cons hadj _ => exact ⟨_, hadj⟩

private lemma fin2_eq_of_ne_of_ne {a b c : Fin 2} (hab : a ≠ c) (hbc : b ≠ c) : a = b := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private lemma oppositeColor_walk_fst {T : SimpleGraph V} (c : T.Coloring (Fin 2))
    {H : (T.tensorProd T).Subgraph} (hH_verts : H.verts = {p : V × V | c p.1 ≠ c p.2})
    (hH_adj : ∀ p q : V × V, H.Adj p q ↔ (T.tensorProd T).Adj p q ∧ c p.1 ≠ c p.2)
    {u₁ u₂ v v' : V} (w : T.Walk u₁ u₂) (hv : T.Adj v v') (hc : c u₁ ≠ c v) :
    ∃ hmem : (u₂, if Even w.length then v else v') ∈ H.verts,
      H.coe.Reachable ⟨(u₁, v), by simpa [hH_verts] using hc⟩
        ⟨(u₂, if Even w.length then v else v'), hmem⟩ := by
  induction w generalizing v v' with
  | nil => exact ⟨by simpa [hH_verts] using hc, Reachable.refl _⟩
  | @cons a b d hab w' ih =>
    have hc' : c b ≠ c v' := fun heq ↦
      hc (fin2_eq_of_ne_of_ne (c.valid hab) (heq ▸ c.valid hv))
    have hstep : H.coe.Adj ⟨(a, v), by simpa [hH_verts] using hc⟩
        ⟨(b, v'), by simpa [hH_verts] using hc'⟩ :=
      (hH_adj (a, v) (b, v')).mpr ⟨⟨hab, hv⟩, hc⟩
    obtain ⟨hmem, hreach⟩ := ih hv.symm hc'
    have hpar : (if Even (Walk.cons hab w').length then v else v') =
        if Even w'.length then v' else v := by
      by_cases he : Even w'.length <;> simp [Walk.length_cons, Nat.even_add_one, he]
    refine ⟨hpar.symm ▸ hmem, hstep.reachable.trans ?_⟩
    exact (Subtype.ext (Prod.ext rfl hpar.symm) :
      (⟨(d, if Even w'.length then v' else v), hmem⟩ : H.verts) =
      ⟨(d, if Even (Walk.cons hab w').length then v else v'), hpar.symm ▸ hmem⟩) ▸ hreach

private lemma exists_oppositeColor_tensorSubgraph [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    ∃ H : (G.tensorProd G).Subgraph, H.Connected ∧ H.SpansBothFactors ∧ 1 ≤ H.projDistMin G := by
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  let c : T.Coloring (Fin 2) := hT.coloringTwo
  let HT : (T.tensorProd T).Subgraph :=
    { verts := {p : V × V | c p.1 ≠ c p.2}
      Adj := fun p q ↦ (T.tensorProd T).Adj p q ∧ c p.1 ≠ c p.2
      adj_sub := fun h ↦ h.1
      edge_vert := fun h ↦ h.2
      symm.symm := fun _ _ ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨h1.symm, h2.symm⟩, fun heq ↦
        hne (fin2_eq_of_ne_of_ne (c.valid h1) (heq ▸ c.valid h2))⟩ }
  have hHT_conn : HT.Connected := by
    obtain ⟨u₀⟩ := hT.connected.nonempty
    obtain ⟨v₀, hv₀⟩ := exists_adj_of_connected_nontrivial hT.connected u₀
    have : Nonempty HT.verts := ⟨⟨(u₀, v₀), c.valid hv₀⟩⟩
    let swapHom : HT.coe →g HT.coe :=
      ⟨fun p ↦ ⟨(p.1.2, p.1.1), p.2.symm⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨⟨h2, h1⟩, hne.symm⟩⟩
    refine ⟨⟨?_⟩⟩
    rintro ⟨⟨u₁, v₁⟩, h1⟩ ⟨⟨u₂, v₂⟩, h2⟩
    obtain ⟨v₁', hv₁'⟩ := exists_adj_of_connected_nontrivial hT.connected v₁
    obtain ⟨w₁⟩ := hT.connected u₁ u₂
    obtain ⟨hmem₁, hreach₁⟩ :=
      oppositeColor_walk_fst c (H := HT) rfl (fun _ _ ↦ Iff.rfl) w₁ hv₁' h1
    let vstar : V := if Even w₁.length then v₁ else v₁'
    have hvstar : c u₂ ≠ c vstar := hmem₁
    obtain ⟨u₂', hu₂'⟩ := exists_adj_of_connected_nontrivial hT.connected u₂
    obtain ⟨w₂⟩ := hT.connected vstar v₂
    obtain ⟨hmem₂, hreach₂_swap⟩ :=
      oppositeColor_walk_fst c (H := HT) rfl (fun _ _ ↦ Iff.rfl) w₂ hu₂' hvstar.symm
    have hpar_eq : (if Even w₂.length then u₂ else u₂') = u₂ := by
      split_ifs with hev
      · rfl
      · exfalso
        have hcu : c v₂ ≠ c u₂' := by simpa [HT, hev] using hmem₂
        exact c.valid hu₂' (fin2_eq_of_ne_of_ne h2 hcu.symm)
    have hend : swapHom ⟨(v₂, if Even w₂.length then u₂ else u₂'), hmem₂⟩ =
        ⟨(u₂, v₂), h2⟩ := Subtype.ext (Prod.ext hpar_eq rfl)
    exact hreach₁.trans (hend ▸ hreach₂_swap.map swapHom)
  have hle : T.tensorProd T ≤ G.tensorProd G := fun _ _ ⟨h1, h2⟩ ↦ ⟨hTle h1, hTle h2⟩
  refine ⟨HT.map (Hom.ofLE hle), subgraph_map_connected (Hom.ofLE hle) hHT_conn, ?_, ?_⟩
  · rw [Subgraph.spansBothFactors_iff]
    intro v; obtain ⟨w, hvw⟩ := exists_adj_of_connected_nontrivial hT.connected v
    exact ⟨⟨w, (v, w), c.valid hvw, rfl⟩, ⟨w, (w, v), (c.valid hvw).symm, rfl⟩⟩
  · rw [Subgraph.le_projDistMin_iff (subgraph_map_connected (Hom.ofLE hle) hHT_conn).nonempty]
    rintro p ⟨q, hq, rfl⟩
    exact (hconn q.1 q.2).pos_dist_of_ne fun heq ↦ hq (by rw [heq])

private lemma one_le_directVertexSpan_of_radius_ne_top [Nontrivial V] {G : SimpleGraph V}
    (hconn : G.Connected) (hr : G.radius ≠ ⊤) : 1 ≤ G.directVertexSpan := by
  obtain ⟨H, hH, hspan, hmin⟩ := exists_oppositeColor_tensorSubgraph hconn
  exact hmin.trans (le_csSup (traversalSpanSet_bddAbove_of_radius_ne_top hconn hr _)
    ⟨H, ⟨hH, hspan⟩, rfl⟩)

/-- Every finite connected nontrivial graph has direct vertex span at least `1`. -/
theorem Connected.one_le_directVertexSpan_of_nontrivial [Finite V] [Nontrivial V]
    (hconn : G.Connected) : 1 ≤ G.directVertexSpan := by
  have : Nonempty V := hconn.nonempty
  exact one_le_directVertexSpan_of_radius_ne_top hconn (G.radius_ne_top_iff.mpr hconn)

/-- If a finite connected graph has direct vertex span `0`, then its Cartesian vertex span is
also `0`. -/
theorem Connected.cartesianVertexSpan_eq_zero_of_directVertexSpan_eq_zero [Finite V]
    (hconn : G.Connected) (h : G.directVertexSpan = 0) : G.cartesianVertexSpan = 0 := by
  rcases subsingleton_or_nontrivial V with _ | _
  · exact cartesianVertexSpan_eq_zero_of_subsingleton G
  · have h1 := hconn.one_le_directVertexSpan_of_nontrivial; omega

/-- Antipodal automorphism lower bound for direct vertex span: if `σ : G ≃g G` moves every vertex
by distance at least `d`, then `d ≤ G.directVertexSpan`. -/
theorem Connected.le_directVertexSpan_of_iso [Finite V] (hconn : G.Connected) (σ : G ≃g G)
    {d : ℕ} (hσ : ∀ v : V, d ≤ G.dist v (σ v)) : d ≤ G.directVertexSpan := by
  have : Nonempty V := hconn.nonempty
  have hpair : IsStrictTraversalPair (G.tensorProd G) G id σ :=
    ⟨hconn, Function.surjective_id, σ.surjective, fun _ _ huv ↦ ⟨huv, σ.map_rel_iff.mpr huv⟩⟩
  exact (le_pairDistMin_iff.mpr hσ).trans
    (le_csSup (traversalSpanSet_bddAbove hconn (G.tensorProd G))
      (hpair.isTraversalPair.pairDistMin_mem_traversalSpanSet G))

/-- Antipodal automorphism lower bound for strong vertex span. -/
theorem Connected.le_strongVertexSpan_of_iso [Finite V] (hconn : G.Connected) (σ : G ≃g G)
    {d : ℕ} (hσ : ∀ v : V, d ≤ G.dist v (σ v)) : d ≤ G.strongVertexSpan :=
  (hconn.le_directVertexSpan_of_iso σ hσ).trans hconn.directVertexSpan_le_strongVertexSpan

/-- Bipartite parity obstruction for Cartesian vertex span: if `G` is finite, connected,
nontrivial, and 2-colored by `col : G.Coloring Bool` so that all pairs at distance `≥ d` share
a color (or all have opposite colors), then `G.cartesianVertexSpan < d`. -/
theorem Connected.cartesianVertexSpan_lt_of_isBipartite_of_forall_dist_ge
    [Finite V] [Nontrivial V] (hconn : G.Connected) (col : G.Coloring Bool) {d : ℕ}
    (hcol : (∀ u v : V, d ≤ G.dist u v → col u = col v) ∨
      (∀ u v : V, d ≤ G.dist u v → col u ≠ col v)) : G.cartesianVertexSpan < d := by
  by_contra hlt
  obtain ⟨H, hH, hspan, hmin⟩ := exists_connected_subgraph_boxProd_eq hconn
  have hdist : ∀ p ∈ H.verts, d ≤ G.dist p.1 p.2 := fun p hp ↦
    (Nat.le_of_not_lt hlt).trans (hmin ▸ H.projDistMin_le G hp)
  have hno_adj : ∀ p q : V × V, ¬ H.Adj p q := fun p q hadj ↦ by
    have hp := hdist p hadj.fst_mem; have hq := hdist q hadj.snd_mem
    rcases hcol with hsame | hdiff
    · have hp' := hsame p.1 p.2 hp; have hq' := hsame q.1 q.2 hq
      rcases H.adj_sub hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · exact col.valid h1 (by rw [hp', h2, ← hq'])
      · exact col.valid h2 (by rw [← hp', h1, hq'])
    · have hp' := hdiff p.1 p.2 hp; have hq' := hdiff q.1 q.2 hq
      rcases H.adj_sub hadj with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · have := col.valid h1; rw [h2] at hp'
        cases h1' : col p.1 <;> cases h2' : col q.1 <;> cases h3' : col q.2 <;> simp_all
      · have := col.valid h2; rw [h1] at hp'
        cases h1' : col q.1 <;> cases h2' : col p.2 <;> cases h3' : col q.2 <;> simp_all
  obtain ⟨v₁, v₂, hne⟩ := exists_pair_ne V
  obtain ⟨w₁, hw₁⟩ := (Subgraph.spansBothFactors_iff.mp hspan v₁).1
  obtain ⟨w₂, hw₂⟩ := (Subgraph.spansBothFactors_iff.mp hspan v₂).1
  obtain ⟨walk⟩ := hH.coe ⟨(v₁, w₁), hw₁⟩ ⟨(v₂, w₂), hw₂⟩
  cases walk with
  | nil => exact hne rfl
  | cons hadj _ => exact hno_adj _ _ hadj

end StructuralBounds

/-! ### 4. Off-Diagonal Box Subgraph, Universal Vertices, and Path Graphs -/

section OffDiagUniversalPath

variable {V : Type*}

/-- The off-diagonal induced subgraph of `G □ G` obtained by removing the diagonal `{(v, v)}`. -/
def offDiagBoxSubgraph (G : SimpleGraph V) : (G □ G).Subgraph :=
  (⊤ : (G □ G).Subgraph).induce {p : V × V | p.1 ≠ p.2}

theorem offDiagBoxSubgraph_def (G : SimpleGraph V) :
    G.offDiagBoxSubgraph = (⊤ : (G □ G).Subgraph).induce {p : V × V | p.1 ≠ p.2} := rfl

@[simp, grind =] theorem mem_offDiagBoxSubgraph_verts (G : SimpleGraph V) {p : V × V} :
    p ∈ G.offDiagBoxSubgraph.verts ↔ p.1 ≠ p.2 := Iff.rfl

@[simp, grind =] theorem offDiagBoxSubgraph_adj (G : SimpleGraph V) {p q : V × V} :
    G.offDiagBoxSubgraph.Adj p q ↔ p.1 ≠ p.2 ∧ q.1 ≠ q.2 ∧ (G □ G).Adj p q := by
  simp [offDiagBoxSubgraph, Subgraph.induce_adj]

/-- Construct a vertex of `G.offDiagBoxSubgraph` from distinct vertices `u ≠ v`. -/
def offDiagVert (G : SimpleGraph V) {u v : V} (h : u ≠ v) : G.offDiagBoxSubgraph.verts :=
  ⟨(u, v), h⟩

theorem offDiagVert_def (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    G.offDiagVert h = ⟨(u, v), h⟩ := rfl

@[simp, grind =] theorem offDiagVert_val (G : SimpleGraph V) {u v : V} (h : u ≠ v) :
    (G.offDiagVert h).1 = (u, v) := rfl

/-- Any walk `w : G.Walk a₁ a₂` avoiding `b` lifts to reachability in `G.offDiagBoxSubgraph.coe`
along the first coordinate. -/
theorem offDiagVert_reachable_left {G : SimpleGraph V} {a₁ a₂ b : V}
    (w : G.Walk a₁ a₂) (hb : b ∉ w.support) :
    G.offDiagBoxSubgraph.coe.Reachable
      (G.offDiagVert (show a₁ ≠ b from fun h ↦ hb (h ▸ w.start_mem_support)))
      (G.offDiagVert (show a₂ ≠ b from fun h ↦ hb (h ▸ w.end_mem_support))) := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hb' : b ∉ w'.support := fun h ↦ hb (List.mem_cons_of_mem x h)
    have hxb : x ≠ b := fun h ↦ hb (h ▸ List.mem_cons_self)
    have hyb : y ≠ b := fun h ↦ hb' (h ▸ w'.start_mem_support)
    have hstep : G.offDiagBoxSubgraph.coe.Adj (G.offDiagVert hxb) (G.offDiagVert hyb) :=
      (offDiagBoxSubgraph_adj G).mpr ⟨hxb, hyb, boxProd_adj_left.mpr hxy⟩
    exact hstep.reachable.trans (ih hb')

/-- Any walk `w : G.Walk b₁ b₂` avoiding `a` lifts to reachability in `G.offDiagBoxSubgraph.coe`
along the second coordinate. -/
theorem offDiagVert_reachable_right {G : SimpleGraph V} {a b₁ b₂ : V}
    (w : G.Walk b₁ b₂) (ha : a ∉ w.support) :
    G.offDiagBoxSubgraph.coe.Reachable
      (G.offDiagVert (show a ≠ b₁ from fun h ↦ ha (h.symm ▸ w.start_mem_support)))
      (G.offDiagVert (show a ≠ b₂ from fun h ↦ ha (h.symm ▸ w.end_mem_support))) := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons x y z hxy w' ih =>
    have ha' : a ∉ w'.support := fun h ↦ ha (List.mem_cons_of_mem x h)
    have hax : a ≠ x := fun h ↦ ha (h.symm ▸ List.mem_cons_self)
    have hay : a ≠ y := fun h ↦ ha' (h.symm ▸ w'.start_mem_support)
    have hstep : G.offDiagBoxSubgraph.coe.Adj (G.offDiagVert hax) (G.offDiagVert hay) :=
      (offDiagBoxSubgraph_adj G).mpr ⟨hax, hay, boxProd_adj_right.mpr hxy⟩
    exact hstep.reachable.trans (ih ha')

private lemma radius_le_one_of_isUniversal {G : SimpleGraph V} {v : V} (hv : G.IsUniversal v) :
    G.radius ≤ 1 := G.radius_le_eccent.trans ((G.eccent_le_one_iff v).mpr hv)

private lemma traversalVertexSpan_le_one_of_isUniversal {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) (P : SimpleGraph (V × V)) : G.traversalVertexSpan P ≤ 1 := by
  have hconn := Connected.of_isUniversal hv
  have hrad := radius_le_one_of_isUniversal hv
  have hne : G.radius ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top hrad
  have htoNat : G.radius.toNat ≤ 1 := by
    rw [← Nat.cast_le (α := ℕ∞), ENat.natCast_toNat hne, Nat.cast_one]; exact hrad
  exact (csSup_le' (by
    rintro _ ⟨H, ⟨_, hspan⟩, rfl⟩
    exact projDistMin_le_toNat_radius_of_radius_ne_top hconn hne hspan)).trans htoNat

/-- Every graph with a universal vertex has strong vertex span at most `1`. -/
theorem strongVertexSpan_le_one_of_isUniversal {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : G.strongVertexSpan ≤ 1 :=
  traversalVertexSpan_le_one_of_isUniversal hv (G ⊠ G)

/-- Every nontrivial graph with a universal vertex has direct vertex span equal to `1`. -/
theorem directVertexSpan_eq_one_of_isUniversal [Nontrivial V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : G.directVertexSpan = 1 :=
  le_antisymm (traversalVertexSpan_le_one_of_isUniversal hv (G.tensorProd G))
    (one_le_directVertexSpan_of_radius_ne_top (Connected.of_isUniversal hv)
      (ne_top_of_le_ne_top ENat.one_ne_top (radius_le_one_of_isUniversal hv)))

/-- Every nontrivial graph with a universal vertex has strong vertex span equal to `1`. -/
theorem strongVertexSpan_eq_one_of_isUniversal [Nontrivial V] {G : SimpleGraph V} {v : V}
    (hv : G.IsUniversal v) : G.strongVertexSpan = 1 := by
  have hconn := Connected.of_isUniversal hv
  have hne : G.radius ≠ ⊤ := ne_top_of_le_ne_top ENat.one_ne_top (radius_le_one_of_isUniversal hv)
  obtain ⟨H, hH, hspan, hmin⟩ := exists_oppositeColor_tensorSubgraph hconn
  exact le_antisymm (strongVertexSpan_le_one_of_isUniversal hv)
    (hmin.trans (le_csSup (traversalSpanSet_bddAbove_of_radius_ne_top hconn hne _)
      (traversalSpanSet_mono_of_le (tensorProd_le_strongProd G G) ⟨H, ⟨hH, hspan⟩, rfl⟩)))

private lemma exists_mem_support_abs_le_of_step_le {α : Type*} {C : SimpleGraph α}
    (φ : α → ℤ) (k : ℕ) (hstep : ∀ ⦃a b : α⦄, C.Adj a b → |φ a - φ b| ≤ k + 1)
    {u v : α} (w : C.Walk u v) (hu : φ u ≤ 0) (hv : 0 ≤ φ v) :
    ∃ x ∈ w.support, |φ x| ≤ k := by
  induction w with
  | nil => exact ⟨_, List.mem_cons_self, by rw [abs_le]; omega⟩
  | @cons a b c hab w' ih =>
    by_cases hb : φ b ≤ 0
    · obtain ⟨x, hx, hφx⟩ := ih hb hv; exact ⟨x, List.mem_cons_of_mem a hx, hφx⟩
    · have hs := hstep hab; rw [abs_le] at hs
      exact ⟨a, List.mem_cons_self, by rw [abs_le]; omega⟩

private lemma pathGraph_projDistMin_le_of_step {n : ℕ} (hn : n ≠ 0)
    {P : SimpleGraph (Fin n × Fin n)} (k : ℕ)
    (hstep : ∀ ⦃p q : Fin n × Fin n⦄, P.Adj p q →
      |((p.1.val : ℤ) - p.2.val) - ((q.1.val : ℤ) - q.2.val)| ≤ k + 1)
    {H : P.Subgraph} (hH : H.Connected) (hspan : H.SpansBothFactors) :
    ∃ p ∈ H.verts, |(p.1.val : ℤ) - p.2.val| ≤ k := by
  let v0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
  let v1 : Fin n := ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.zero_lt_one⟩
  obtain ⟨y0, hy0⟩ := (Subgraph.spansBothFactors_iff.mp hspan v0).1
  obtain ⟨y1, hy1⟩ := (Subgraph.spansBothFactors_iff.mp hspan v1).1
  obtain ⟨w⟩ := hH.coe ⟨(v0, y0), hy0⟩ ⟨(v1, y1), hy1⟩
  have h1 : 0 ≤ ((v1.val : ℤ) - y1.val) := by have := y1.isLt; simp only [v1]; omega
  obtain ⟨x, _, hφx⟩ := exists_mem_support_abs_le_of_step_le
    (fun x : H.verts ↦ (x.1.1.val : ℤ) - x.1.2.val) k
    (fun a b hab ↦ hstep (H.adj_sub hab)) w (by simp [v0]) h1
  exact ⟨x.1, x.2, hφx⟩

/-- Every path graph `pathGraph n` has strong vertex span at most `1`. -/
theorem strongVertexSpan_pathGraph_le_one (n : ℕ) : (pathGraph n).strongVertexSpan ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp [strongVertexSpan_of_isEmpty]
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn
    rw [strongVertexSpan_def, traversalVertexSpan_le_iff_forall_subgraph hconn]
    intro H hH hspan
    obtain ⟨p, hp, hdiff⟩ := pathGraph_projDistMin_le_of_step hn 1 (by
      intro a b hab
      rcases strongProd_adj.mp hab with ⟨_, h1, h2⟩
      have ha : |(a.1.val : ℤ) - b.1.val| ≤ 1 := by
        rcases h1 with h1 | h1
        · simp [h1]
        · rw [pathGraph_adj] at h1; rw [abs_le]; omega
      have hb : |(a.2.val : ℤ) - b.2.val| ≤ 1 := by
        rcases h2 with h2 | h2
        · simp [h2]
        · rw [pathGraph_adj] at h2; rw [abs_le]; omega
      rw [abs_le] at ha hb ⊢; omega) hH hspan
    rw [abs_le] at hdiff
    have hdist : (pathGraph n).dist p.1 p.2 ≤ 1 := by
      by_cases heq : p.1 = p.2
      · simp [heq]
      · have hne : p.1.val ≠ p.2.val := fun h ↦ heq (Fin.ext h)
        rw [dist_eq_one_iff_adj.mpr (pathGraph_adj.mpr (by omega))]
    exact (H.projDistMin_le (pathGraph n) hp).trans hdist

/-- For every `n ≥ 2`, the strong vertex span of `pathGraph n` is `1`. -/
theorem strongVertexSpan_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).strongVertexSpan = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  exact le_antisymm (strongVertexSpan_pathGraph_le_one n)
    (hconn.one_le_directVertexSpan_of_nontrivial.trans hconn.directVertexSpan_le_strongVertexSpan)

/-- For every `n ≥ 2`, the direct vertex span of `pathGraph n` is `1`. -/
theorem directVertexSpan_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).directVertexSpan = 1 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hconn : (pathGraph n).Connected := connected_pathGraph.mpr (by omega)
  exact le_antisymm
    (hconn.directVertexSpan_le_strongVertexSpan.trans (strongVertexSpan_pathGraph_le_one n))
    hconn.one_le_directVertexSpan_of_nontrivial

/-- For every `n : ℕ`, the Cartesian vertex span of `pathGraph n` is `0`. -/
theorem cartesianVertexSpan_pathGraph (n : ℕ) : (pathGraph n).cartesianVertexSpan = 0 := by
  by_cases hn : n = 0
  · subst hn; exact cartesianVertexSpan_of_isEmpty _
  · have hconn : (pathGraph n).Connected := connected_pathGraph.mpr hn
    apply Nat.eq_zero_of_le_zero
    rw [cartesianVertexSpan_def, traversalVertexSpan_le_iff_forall_subgraph hconn]
    intro H hH hspan
    obtain ⟨p, hp, hdiff⟩ := pathGraph_projDistMin_le_of_step hn 0 (by
      intro a b hab
      rcases boxProd_adj.mp hab with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · rw [pathGraph_adj] at h1; rw [h2, abs_le]; omega
      · rw [pathGraph_adj] at h2; rw [h1, abs_le]; omega) hH hspan
    rw [abs_le] at hdiff
    have heq : p.1 = p.2 := Fin.ext (by omega)
    exact (H.projDistMin_le (pathGraph n) hp).trans (by simp [heq])

end OffDiagUniversalPath

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `pathGraph 2`: strong and direct vertex spans equal `1`
while Cartesian vertex span equals `0`, and `(id, Equiv.swap 0 1)` is a strict traversal pair
whereas constant maps are not. -/
theorem vertexSpan_pathGraph_two_witness :
    (pathGraph 2).strongVertexSpan = 1 ∧ (pathGraph 2).directVertexSpan = 1 ∧
      (pathGraph 2).cartesianVertexSpan = 0 ∧
      IsStrictTraversalPair ((pathGraph 2).tensorProd (pathGraph 2)) (pathGraph 2)
        id (Equiv.swap 0 1) ∧
      ¬ IsTraversalPair ((pathGraph 2) ⊠ (pathGraph 2)) (pathGraph 2)
        (fun _ ↦ (0 : Fin 2)) (fun _ ↦ (0 : Fin 2)) :=
  ⟨strongVertexSpan_pathGraph (by decide), directVertexSpan_pathGraph (by decide),
    cartesianVertexSpan_pathGraph 2,
    ⟨connected_pathGraph.mpr (by decide), Function.surjective_id, (Equiv.swap 0 1).surjective,
      fun x y hxy ↦ ⟨hxy, by fin_cases x <;> fin_cases y <;> simp_all [pathGraph_adj]⟩⟩,
    fun h ↦ by obtain ⟨_, hx⟩ := h.surjective_fst 1; simp at hx⟩

/-- Concrete `[Nontrivial]` witness on `pathGraph 3`: `1 : Fin 3` is universal, `AdjOrEq` holds
for `(0, 1)` and fails for `(0, 2)`, strong/direct spans equal `1`, and Cartesian span is `0`. -/
theorem vertexSpan_pathGraph_three_witness :
    (pathGraph 3).IsUniversal 1 ∧ (pathGraph 3).AdjOrEq 0 1 ∧ ¬ (pathGraph 3).AdjOrEq 0 2 ∧
      (pathGraph 3).strongVertexSpan = 1 ∧ (pathGraph 3).directVertexSpan = 1 ∧
      (pathGraph 3).cartesianVertexSpan = 0 := by
  have huniv : (pathGraph 3).IsUniversal 1 := fun w hw ↦ by
    fin_cases w <;> first | exact absurd rfl hw | decide
  exact ⟨huniv, Or.inl (by decide), by simp [adjOrEq_iff, pathGraph_adj],
    strongVertexSpan_eq_one_of_isUniversal huniv, directVertexSpan_eq_one_of_isUniversal huniv,
    cartesianVertexSpan_pathGraph 3⟩

/-- Concrete `[Nontrivial]` witness on `⊤ : SimpleGraph (Fin 3)`: all three vertex spans equal
`1` and `offDiagBoxSubgraph.SpansBothFactors` holds while `(⊥ : (⊤ □ ⊤).Subgraph)` does not span
both factors, showing non-bipartite graphs achieve nonzero Cartesian vertex span. -/
theorem vertexSpan_top_fin_three_witness :
    (⊤ : SimpleGraph (Fin 3)).strongVertexSpan = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).directVertexSpan = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).cartesianVertexSpan = 1 ∧
      (⊤ : SimpleGraph (Fin 3)).offDiagBoxSubgraph.SpansBothFactors ∧
      ¬ (⊥ : ((⊤ : SimpleGraph (Fin 3)) □ (⊤ : SimpleGraph (Fin 3))).Subgraph).SpansBothFactors :=
  by
  let K3 : SimpleGraph (Fin 3) := ⊤
  have huniv : K3.IsUniversal 0 := fun _ h ↦ h
  have hconn := Connected.of_isUniversal huniv
  have hstrong := strongVertexSpan_eq_one_of_isUniversal huniv
  have hdir := directVertexSpan_eq_one_of_isUniversal huniv
  have hspan : K3.offDiagBoxSubgraph.SpansBothFactors :=
    Subgraph.spansBothFactors_iff.mpr fun v ↦ by
      fin_cases v <;> simp only [mem_offDiagBoxSubgraph_verts]
      · exact ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩
      · exact ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩
      · exact ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩
  have hcart : K3.cartesianVertexSpan = 1 := by
    refine le_antisymm (hconn.cartesianVertexSpan_le_strongVertexSpan.trans hstrong.le) ?_
    have hreach : K3.offDiagBoxSubgraph.Connected := by
      have : Nonempty K3.offDiagBoxSubgraph.verts := ⟨K3.offDiagVert (by decide : (0 : Fin 3) ≠ 1)⟩
      have rR : ∀ {a b₁ b₂ : Fin 3}, b₁ ≠ b₂ → (ha1 : a ≠ b₁) → (ha2 : a ≠ b₂) →
          K3.offDiagBoxSubgraph.coe.Reachable (K3.offDiagVert ha1) (K3.offDiagVert ha2) :=
        fun h12 ha1 ha2 ↦ offDiagVert_reachable_right (Walk.cons h12 Walk.nil) (by simp [ha1, ha2])
      have rL : ∀ {a₁ a₂ b : Fin 3}, a₁ ≠ a₂ → (h1b : a₁ ≠ b) → (h2b : a₂ ≠ b) →
          K3.offDiagBoxSubgraph.coe.Reachable (K3.offDiagVert h1b) (K3.offDiagVert h2b) :=
        fun h12 h1b h2b ↦ offDiagVert_reachable_left (Walk.cons h12 Walk.nil)
          (by simp [Ne.symm h1b, Ne.symm h2b])
      have h02 := rR (a := 0) (b₁ := 1) (b₂ := 2) (by decide) (by decide) (by decide)
      have h12 := h02.trans (rL (a₁ := 0) (a₂ := 1) (b := 2) (by decide) (by decide) (by decide))
      have h10 := h12.trans (rR (a := 1) (b₁ := 2) (b₂ := 0) (by decide) (by decide) (by decide))
      have h20 := h10.trans (rL (a₁ := 1) (a₂ := 2) (b := 0) (by decide) (by decide) (by decide))
      have h21 := h20.trans (rR (a := 2) (b₁ := 0) (b₂ := 1) (by decide) (by decide) (by decide))
      have hall : ∀ p : K3.offDiagBoxSubgraph.verts,
          K3.offDiagBoxSubgraph.coe.Reachable (K3.offDiagVert (by decide : (0 : Fin 3) ≠ 1)) p := by
        rintro ⟨⟨a, b⟩, hab⟩
        fin_cases a <;> fin_cases b <;>
          first
          | exact absurd rfl hab | exact Reachable.refl _ | exact h02
          | exact h10 | exact h12 | exact h20 | exact h21
      exact ⟨⟨fun p q ↦ (hall p).symm.trans (hall q)⟩⟩
    have hmin : 1 ≤ K3.offDiagBoxSubgraph.projDistMin K3 :=
      (Subgraph.le_projDistMin_iff hreach.nonempty).mpr fun p hp ↦ (hconn p.1 p.2).pos_dist_of_ne hp
    exact hmin.trans (le_traversalVertexSpan_of_subgraph hconn hreach hspan)
  exact ⟨hstrong, hdir, hcart, hspan, fun h ↦ by
    obtain ⟨_, hw⟩ := (Subgraph.spansBothFactors_iff.mp h 0).1; exact hw⟩

/-- Negative sharpness witness on `⊥ : SimpleGraph (Fin 2)`: disconnectedness forces all three
vertex spans to vanish even on a finite nontrivial graph, showing that connectedness is essential
in `Connected.one_le_directVertexSpan_of_nontrivial`. -/
theorem vertexSpan_bot_fin_two_witness :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧ (⊥ : SimpleGraph (Fin 2)).strongVertexSpan = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).directVertexSpan = 0 ∧
      (⊥ : SimpleGraph (Fin 2)).cartesianVertexSpan = 0 := by
  have hbot : ∀ {P : SimpleGraph (Fin 2 × Fin 2)}, P = ⊥ →
      (⊥ : SimpleGraph (Fin 2)).traversalVertexSpan P = 0 := by
    intro P hP; subst hP; apply Nat.eq_zero_of_le_zero
    refine csSup_le' ?_
    rintro _ ⟨H, ⟨hH, hspan⟩, rfl⟩; exfalso
    obtain ⟨w0, hw0⟩ := (Subgraph.spansBothFactors_iff.mp hspan 0).1
    obtain ⟨w1, hw1⟩ := (Subgraph.spansBothFactors_iff.mp hspan 1).1
    obtain ⟨walk⟩ := hH.coe ⟨(0, w0), hw0⟩ ⟨(1, w1), hw1⟩
    cases walk with | cons hadj _ => exact H.adj_sub hadj
  have hstrong_bot : (⊥ : SimpleGraph (Fin 2)) ⊠ (⊥ : SimpleGraph (Fin 2)) = ⊥ := by
    ext p q; simp only [strongProd_adj, bot_adj, or_false, iff_false]
    rintro ⟨hne, h1, h2⟩; exact hne (Prod.ext h1 h2)
  have hbox_bot : (⊥ : SimpleGraph (Fin 2)) □ (⊥ : SimpleGraph (Fin 2)) = ⊥ := by
    ext p q; simp [boxProd_adj]
  exact ⟨not_connected_bot, hbot hstrong_bot, hbot (bot_tensorProd _), hbot hbox_bot⟩

end Witnesses

end SimpleGraph
