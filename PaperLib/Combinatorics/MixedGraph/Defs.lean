module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Mixed Graphs: Carriers, Converse Involution, Underlying Simple Graphs, and Degrees

This module develops the foundational carrier, algebraic operations, induced restrictions, and
finite degree and edge-count identities for *mixed graphs* (`MixedGraph V`) on arbitrary and finite
vertex types `V`. A mixed graph `G : MixedGraph V` simultaneously records a symmetric irreflexive
undirected adjacency relation (`G.undir : SimpleGraph V`) and an asymmetric irreflexive directed
arc relation (`G.dir : Digraph V`, satisfying `G.dir.IsOriented`) subject to the exclusivity law
that no unordered pair of vertices carries both an undirected edge and a directed arc:

1. **Carrier, exclusivity, and canonical embeddings**:
   the structure `MixedGraph V` with extensionality (`MixedGraph.ext`, `MixedGraph.ext_adj`),
   irreflexivity and pairwise mutual exclusivity of `G.undir.Adj u v`, `G.dir.Adj u v`, and
   `G.dir.Adj v u` (`MixedGraph.adj_trichotomy_exclusive`), edge-disjointness of `G.undir` and
   `G.dir.toSimpleGraphInclusive` (`MixedGraph.disjoint_undir_toSimpleGraphInclusive`), and
   canonical embeddings `MixedGraph.empty`, `MixedGraph.ofSimpleGraph`, and `MixedGraph.ofDigraph`.
2. **Converse involution, underlying simple graph, coloring, induced subgraphs, and heads/tails**:
   arc reversal `MixedGraph.reverse`, orientation-forgetting underlying simple graph
   `MixedGraph.underlying` and symmetric adjacency `MixedGraph.Adj`, chromatic number
   `MixedGraph.chromaticNumber`, vertex-subset restriction `MixedGraph.induce` commuting with both
   `MixedGraph.reverse` and `MixedGraph.underlying`, and head/tail vertex predicates
   `MixedGraph.IsHead` and `MixedGraph.IsTail`.
3. **Boundary regimes and non-vacuity**:
   uniqueness `Unique (MixedGraph V)` on subsingleton vertex types
   (`MixedGraph.eq_empty_of_subsingleton`), `Nontrivial (MixedGraph V)` on nontrivial vertex types,
   and explicit pairwise-distinct witnesses (`MixedGraph.exists_three_pairwise_ne`,
   `MixedGraph.exists_fin_two_witnesses`).
4. **Finite edge counts, vertex degrees, and mixed handshaking**:
   decidability-free `[Fintype V]` invariants `MixedGraph.undirEdgeCount`,
   `MixedGraph.dirEdgeCount`, `MixedGraph.edgeCount`, `MixedGraph.undirDegree`,
   `MixedGraph.outDegree`, `MixedGraph.inDegree`, and `MixedGraph.dirDegree`; underlying edge and
   degree decompositions (`MixedGraph.card_edgeFinset_underlying`,
   `MixedGraph.edgeCount_le_choose_two`, `MixedGraph.degree_underlying`); undirected, directed, and
   total handshaking identities (`MixedGraph.sum_undirDegree`, `MixedGraph.sum_outDegree`,
   `MixedGraph.sum_inDegree`, `MixedGraph.sum_dirDegree`,
   `MixedGraph.sum_undirDegree_add_dirDegree`); and converse invariance/duality laws.

### Boundary regimes (`\label{rem:mixed_graph_defs_boundary}`)
Irreflexivity of `G.undir` and asymmetry of `G.dir` rule out both undirected and directed
self-loops (`MixedGraph.undir_loopless`, `MixedGraph.dir_loopless`), and for every `u, v : V` at
most one of `G.undir.Adj u v`, `G.dir.Adj u v`, and `G.dir.Adj v u` holds. When `Subsingleton V`
holds (`V` empty or a singleton), `MixedGraph.empty V` is the unique mixed graph on `V`; when
`Nontrivial V` holds, any pair of distinct vertices supports at least three pairwise distinct mixed
graphs (empty, a single undirected edge, and a single directed arc).

## Main declarations

- `Combinatorics.MixedGraph`, `Combinatorics.MixedGraph.ext_adj`,
  `Combinatorics.MixedGraph.adj_trichotomy_exclusive`,
  `Combinatorics.MixedGraph.disjoint_undir_toSimpleGraphInclusive`,
  `Combinatorics.MixedGraph.isOrientationOf_dir`
- `Combinatorics.MixedGraph.empty`, `Combinatorics.MixedGraph.ofSimpleGraph`,
  `Combinatorics.MixedGraph.ofDigraph`
- `Combinatorics.MixedGraph.reverse`, `Combinatorics.MixedGraph.underlying`,
  `Combinatorics.MixedGraph.Adj`, `Combinatorics.MixedGraph.chromaticNumber`,
  `Combinatorics.MixedGraph.induce`, `Combinatorics.MixedGraph.IsHead`,
  `Combinatorics.MixedGraph.IsTail`
- `Combinatorics.MixedGraph.eq_empty_of_subsingleton`,
  `Combinatorics.MixedGraph.exists_three_pairwise_ne`,
  `Combinatorics.MixedGraph.exists_fin_two_witnesses`
- `Combinatorics.MixedGraph.undirEdgeCount`, `Combinatorics.MixedGraph.dirEdgeCount`,
  `Combinatorics.MixedGraph.edgeCount`, `Combinatorics.MixedGraph.undirDegree`,
  `Combinatorics.MixedGraph.outDegree`, `Combinatorics.MixedGraph.inDegree`,
  `Combinatorics.MixedGraph.dirDegree`
- `Combinatorics.MixedGraph.card_edgeFinset_underlying`,
  `Combinatorics.MixedGraph.edgeCount_le_choose_two`,
  `Combinatorics.MixedGraph.degree_underlying`, `Combinatorics.MixedGraph.sum_undirDegree`,
  `Combinatorics.MixedGraph.sum_outDegree`, `Combinatorics.MixedGraph.sum_inDegree`,
  `Combinatorics.MixedGraph.sum_dirDegree`,
  `Combinatorics.MixedGraph.sum_undirDegree_add_dirDegree`
-/

@[expose] public section

open Finset Function

namespace Combinatorics

/-- A mixed graph on a vertex type `V`, consisting of an undirected simple graph `undir` and an
asymmetric (oriented) directed graph `dir` whose edges and arcs are pairwise disjoint. -/
@[ext]
structure MixedGraph (V : Type*) where
  /-- The undirected simple graph of `G`. -/
  undir : SimpleGraph V
  /-- The oriented directed graph of `G`. -/
  dir : Digraph V
  /-- The directed relation is asymmetric (hence irreflexive, i.e., an oriented digraph). -/
  isOriented_dir : dir.IsOriented := by grind
  /-- No pair of vertices is joined by both an undirected edge and a directed arc. -/
  disjoint_undir_dir : ∀ ⦃u v : V⦄, undir.Adj u v → ¬ dir.Adj u v := by grind

namespace MixedGraph

section Carrier
variable {V : Type*}

/-- Two mixed graphs on `V` are equal if and only if they have the same undirected edges and the
same directed arcs. -/
theorem ext_adj {G₁ G₂ : MixedGraph V} :
    G₁ = G₂ ↔
      (∀ u v, G₁.undir.Adj u v ↔ G₂.undir.Adj u v) ∧
        (∀ u v, G₁.dir.Adj u v ↔ G₂.dir.Adj u v) := by
  refine ⟨by rintro rfl; simp, fun ⟨hu, hd⟩ ↦ ?_⟩
  ext u v
  · exact hu u v
  · exact hd u v

/-- A mixed graph has no undirected self-loops. -/
theorem undir_loopless (G : MixedGraph V) (v : V) : ¬ G.undir.Adj v v :=
  G.undir.loopless.irrefl v

/-- The directed part `G.dir` of any mixed graph `G` is loopless. -/
theorem isLoopless_dir (G : MixedGraph V) : G.dir.IsLoopless :=
  G.isOriented_dir.isLoopless

/-- A mixed graph has no directed self-loops. -/
@[simp] theorem dir_loopless (G : MixedGraph V) (v : V) : ¬ G.dir.Adj v v :=
  G.isLoopless_dir v

/-- Undirected adjacency in a mixed graph is symmetric. -/
theorem undir_symm (G : MixedGraph V) {u v : V} (h : G.undir.Adj u v) : G.undir.Adj v u :=
  h.symm

/-- Endpoints of an undirected edge in a mixed graph are distinct. -/
theorem ne_of_undir_adj (G : MixedGraph V) {u v : V} (h : G.undir.Adj u v) : u ≠ v :=
  G.undir.ne_of_adj h

/-- Directed adjacency in a mixed graph is asymmetric. -/
theorem dir_asymm (G : MixedGraph V) {u v : V} (h : G.dir.Adj u v) : ¬ G.dir.Adj v u :=
  G.isOriented_dir h

/-- Endpoints of a directed arc in a mixed graph are distinct. -/
theorem ne_of_dir_adj (G : MixedGraph V) {u v : V} (h : G.dir.Adj u v) : u ≠ v :=
  G.isLoopless_dir.ne_of_adj h

/-- An undirected edge `{u, v}` in `G` excludes the directed arc `(u, v)`. -/
theorem not_dir_adj_of_undir_adj (G : MixedGraph V) {u v : V} (h : G.undir.Adj u v) :
    ¬ G.dir.Adj u v :=
  G.disjoint_undir_dir h

/-- An undirected edge `{u, v}` in `G` excludes the reverse directed arc `(v, u)`. -/
theorem not_dir_adj_symm_of_undir_adj (G : MixedGraph V) {u v : V} (h : G.undir.Adj u v) :
    ¬ G.dir.Adj v u :=
  G.disjoint_undir_dir h.symm

/-- A directed arc `(u, v)` in `G` excludes the undirected edge `{u, v}`. -/
theorem not_undir_adj_of_dir_adj (G : MixedGraph V) {u v : V} (h : G.dir.Adj u v) :
    ¬ G.undir.Adj u v :=
  fun hu ↦ G.disjoint_undir_dir hu h

/-- A directed arc `(v, u)` in `G` excludes the undirected edge `{u, v}`. -/
theorem not_undir_adj_of_dir_adj_symm (G : MixedGraph V) {u v : V} (h : G.dir.Adj v u) :
    ¬ G.undir.Adj u v :=
  fun hu ↦ G.disjoint_undir_dir hu.symm h

/-- Pairwise mutual exclusivity of `G.undir.Adj u v`, `G.dir.Adj u v`, and `G.dir.Adj v u` on any
pair of vertices `u, v : V`. -/
theorem adj_trichotomy_exclusive (G : MixedGraph V) (u v : V) :
    ¬ (G.undir.Adj u v ∧ G.dir.Adj u v) ∧
      ¬ (G.undir.Adj u v ∧ G.dir.Adj v u) ∧
      ¬ (G.dir.Adj u v ∧ G.dir.Adj v u) :=
  ⟨fun ⟨h₁, h₂⟩ ↦ G.not_dir_adj_of_undir_adj h₁ h₂,
    fun ⟨h₁, h₂⟩ ↦ G.not_dir_adj_symm_of_undir_adj h₁ h₂,
    fun ⟨h₁, h₂⟩ ↦ G.dir_asymm h₁ h₂⟩

/-- The undirected simple graph `G.undir` and the orientation-forgotten directed graph
`G.dir.toSimpleGraphInclusive` are edge-disjoint. -/
theorem disjoint_undir_toSimpleGraphInclusive (G : MixedGraph V) :
    Disjoint G.undir G.dir.toSimpleGraphInclusive := by
  rw [SimpleGraph.disjoint_left]
  intro u v huv hdir
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hdir
  exact hdir.2.elim (G.not_dir_adj_of_undir_adj huv) (G.not_dir_adj_symm_of_undir_adj huv)

/-- The directed part `G.dir` of a mixed graph `G` is an orientation of its inclusive underlying
simple graph `G.dir.toSimpleGraphInclusive`. -/
theorem isOrientationOf_dir (G : MixedGraph V) :
    G.dir.IsOrientationOf G.dir.toSimpleGraphInclusive :=
  Digraph.isOrientationOf_iff.mpr ⟨G.isOriented_dir, rfl⟩

end Carrier

section Constructors
variable {V : Type*}

/-- The empty mixed graph on `V`, having neither undirected edges nor directed arcs. -/
def empty (V : Type*) : MixedGraph V where
  undir := ⊥
  dir := ⊥
  isOriented_dir := Digraph.isOriented_bot
  disjoint_undir_dir _ _ h := h.elim

/-- Definitional unfolding of `MixedGraph.empty`. -/
lemma empty_def (V : Type*) :
    empty V = ⟨⊥, ⊥, Digraph.isOriented_bot, fun _ _ h ↦ h.elim⟩ := rfl

/-- `MixedGraph V` is inhabited by `MixedGraph.empty V`. -/
instance instInhabited (V : Type*) : Inhabited (MixedGraph V) := ⟨empty V⟩

/-- The default mixed graph on `V` is `MixedGraph.empty V`. -/
@[simp] theorem default_eq_empty (V : Type*) : (default : MixedGraph V) = empty V := rfl

/-- The undirected part of `MixedGraph.empty V` is `⊥`. -/
@[simp, grind =] theorem empty_undir (V : Type*) : (empty V).undir = ⊥ := rfl

/-- The directed part of `MixedGraph.empty V` is `⊥`. -/
@[simp, grind =] theorem empty_dir (V : Type*) : (empty V).dir = ⊥ := rfl

/-- Canonical embedding of a simple graph `H` as a purely undirected mixed graph `(H, ⊥)`. -/
def ofSimpleGraph (H : SimpleGraph V) : MixedGraph V where
  undir := H
  dir := ⊥
  isOriented_dir := Digraph.isOriented_bot
  disjoint_undir_dir _ _ _ h := h

/-- Definitional unfolding of `MixedGraph.ofSimpleGraph`. -/
lemma ofSimpleGraph_def (H : SimpleGraph V) :
    ofSimpleGraph H = ⟨H, ⊥, Digraph.isOriented_bot, fun _ _ _ h ↦ h⟩ := rfl

/-- The undirected part of `MixedGraph.ofSimpleGraph H` is `H`. -/
@[simp, grind =] theorem ofSimpleGraph_undir (H : SimpleGraph V) :
    (ofSimpleGraph H).undir = H := rfl

/-- The directed part of `MixedGraph.ofSimpleGraph H` is `⊥`. -/
@[simp, grind =] theorem ofSimpleGraph_dir (H : SimpleGraph V) :
    (ofSimpleGraph H).dir = ⊥ := rfl

/-- Embedding the empty simple graph `⊥` yields `MixedGraph.empty V`. -/
@[simp] theorem ofSimpleGraph_bot : ofSimpleGraph (⊥ : SimpleGraph V) = empty V := rfl

/-- Embedding simple graphs as purely undirected mixed graphs is injective. -/
theorem ofSimpleGraph_injective : Injective (ofSimpleGraph (V := V)) :=
  fun _ _ h ↦ congrArg undir h

/-- Two simple graphs embed to equal mixed graphs if and only if they are equal. -/
@[simp] theorem ofSimpleGraph_inj {H₁ H₂ : SimpleGraph V} :
    ofSimpleGraph H₁ = ofSimpleGraph H₂ ↔ H₁ = H₂ :=
  ofSimpleGraph_injective.eq_iff

/-- Canonical embedding of an oriented digraph `(D, hD)` as a purely directed mixed graph
`(⊥, D)`. -/
def ofDigraph (D : Digraph V) (hD : D.IsOriented) : MixedGraph V where
  undir := ⊥
  dir := D
  isOriented_dir := hD
  disjoint_undir_dir _ _ h := h.elim

/-- Definitional unfolding of `MixedGraph.ofDigraph`. -/
lemma ofDigraph_def (D : Digraph V) (hD : D.IsOriented) :
    ofDigraph D hD = ⟨⊥, D, hD, fun _ _ h ↦ h.elim⟩ := rfl

/-- The undirected part of `MixedGraph.ofDigraph D hD` is `⊥`. -/
@[simp, grind =] theorem ofDigraph_undir (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).undir = ⊥ := rfl

/-- The directed part of `MixedGraph.ofDigraph D hD` is `D`. -/
@[simp, grind =] theorem ofDigraph_dir (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).dir = D := rfl

/-- Embedding the empty digraph `⊥` yields `MixedGraph.empty V`. -/
@[simp] theorem ofDigraph_bot (h : (⊥ : Digraph V).IsOriented) :
    ofDigraph (⊥ : Digraph V) h = empty V := rfl

/-- Embedding oriented digraphs as purely directed mixed graphs is injective in the digraph
argument. -/
theorem ofDigraph_injective {D₁ D₂ : Digraph V} {h₁ : D₁.IsOriented} {h₂ : D₂.IsOriented}
    (h : ofDigraph D₁ h₁ = ofDigraph D₂ h₂) : D₁ = D₂ :=
  congrArg dir h

/-- Two oriented digraphs embed to equal mixed graphs if and only if they are equal. -/
@[simp] theorem ofDigraph_inj {D₁ D₂ : Digraph V} {h₁ : D₁.IsOriented} {h₂ : D₂.IsOriented} :
    ofDigraph D₁ h₁ = ofDigraph D₂ h₂ ↔ D₁ = D₂ :=
  ⟨ofDigraph_injective, fun h ↦ by subst h; rfl⟩

end Constructors

section Operations
variable {V : Type*}

/-- The converse (or arc reversal) `G.reverse` of a mixed graph `G`, preserving undirected edges
and reversing the direction of every arc in `G.dir`. -/
def reverse (G : MixedGraph V) : MixedGraph V where
  undir := G.undir
  dir := G.dir.reverse
  isOriented_dir := Digraph.isOriented_reverse_iff.mpr G.isOriented_dir
  disjoint_undir_dir _ _ huv hrev :=
    G.disjoint_undir_dir huv.symm (Digraph.reverse_adj.mp hrev)

/-- Definitional unfolding of `MixedGraph.reverse`. -/
lemma reverse_def (G : MixedGraph V) :
    G.reverse =
      ⟨G.undir, G.dir.reverse, Digraph.isOriented_reverse_iff.mpr G.isOriented_dir,
        fun _ _ huv hrev ↦
          G.disjoint_undir_dir huv.symm (Digraph.reverse_adj.mp hrev)⟩ := rfl

/-- Arc reversal preserves the undirected simple graph of `G`. -/
@[simp, grind =] theorem reverse_undir (G : MixedGraph V) : G.reverse.undir = G.undir := rfl

/-- Arc reversal sends `G.dir` to `G.dir.reverse`. -/
@[simp, grind =] theorem reverse_dir (G : MixedGraph V) : G.reverse.dir = G.dir.reverse := rfl

/-- Arc reversal is an involution on `MixedGraph V`. -/
@[simp, grind =] theorem reverse_reverse (G : MixedGraph V) : G.reverse.reverse = G := rfl

/-- `MixedGraph.reverse` is involutive. -/
theorem reverse_involutive : Involutive (reverse (V := V)) := reverse_reverse

/-- `MixedGraph.reverse` is injective. -/
theorem reverse_injective : Injective (reverse (V := V)) := reverse_involutive.injective

/-- Two mixed graphs have equal converses if and only if they are equal. -/
@[simp] theorem reverse_inj {G₁ G₂ : MixedGraph V} :
    G₁.reverse = G₂.reverse ↔ G₁ = G₂ :=
  reverse_injective.eq_iff

/-- The converse of `MixedGraph.empty V` is `MixedGraph.empty V`. -/
@[simp] theorem reverse_empty (V : Type*) : (empty V).reverse = empty V := rfl

/-- Every purely undirected mixed graph `MixedGraph.ofSimpleGraph H` is fixed by arc reversal. -/
@[simp] theorem reverse_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).reverse = ofSimpleGraph H := rfl

/-- Arc reversal commutes with `MixedGraph.ofDigraph`. -/
@[simp] theorem reverse_ofDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).reverse =
      ofDigraph D.reverse (Digraph.isOriented_reverse_iff.mpr hD) := rfl

/-- The underlying simple graph of a mixed graph `G`, obtained by forgetting all arc orientations
while retaining every undirected edge and directed arc. -/
def underlying (G : MixedGraph V) : SimpleGraph V :=
  G.undir ⊔ G.dir.toSimpleGraphInclusive

/-- Definitional unfolding of `MixedGraph.underlying` as `G.undir ⊔ G.dir.toSimpleGraphInclusive`.
-/
lemma underlying_def (G : MixedGraph V) :
    G.underlying = G.undir ⊔ G.dir.toSimpleGraphInclusive := rfl

/-- Two vertices `u` and `v` are adjacent in `G.underlying` if and only if they are joined by an
undirected edge in `G.undir` or by a directed arc in either orientation in `G.dir`. -/
@[simp, grind =] theorem underlying_adj (G : MixedGraph V) (u v : V) :
    G.underlying.Adj u v ↔ G.undir.Adj u v ∨ G.dir.Adj u v ∨ G.dir.Adj v u := by
  rw [underlying_def, SimpleGraph.sup_adj, Digraph.toSimpleGraphInclusive,
    SimpleGraph.fromRel_adj]
  exact or_congr_right ⟨fun h ↦ h.2,
    fun h ↦ ⟨h.elim G.ne_of_dir_adj fun hvu ↦ (G.ne_of_dir_adj hvu).symm, h⟩⟩

/-- `G.undir` is a spanning subgraph of `G.underlying`. -/
theorem undir_le_underlying (G : MixedGraph V) : G.undir ≤ G.underlying := le_sup_left

/-- `G.dir.toSimpleGraphInclusive` is a spanning subgraph of `G.underlying`. -/
theorem toSimpleGraphInclusive_dir_le_underlying (G : MixedGraph V) :
    G.dir.toSimpleGraphInclusive ≤ G.underlying := le_sup_right

/-- The underlying simple graph of `MixedGraph.empty V` is `⊥`. -/
@[simp] theorem underlying_empty (V : Type*) : (empty V).underlying = ⊥ := by
  simp [underlying_def]

/-- The underlying simple graph of `MixedGraph.ofSimpleGraph H` is `H`. -/
@[simp] theorem underlying_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).underlying = H := by
  simp [underlying_def]

/-- The underlying simple graph of `MixedGraph.ofDigraph D hD` is `D.toSimpleGraphInclusive`. -/
@[simp] theorem underlying_ofDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).underlying = D.toSimpleGraphInclusive := by
  simp [underlying_def]

/-- Arc reversal preserves the underlying simple graph of a mixed graph. -/
@[simp] theorem underlying_reverse (G : MixedGraph V) :
    G.reverse.underlying = G.underlying := by
  simp [underlying_def]

/-- Two vertices `u` and `v` are adjacent in a mixed graph `G` if they are adjacent in its
underlying simple graph `G.underlying`. -/
def Adj (G : MixedGraph V) (u v : V) : Prop :=
  G.underlying.Adj u v

/-- Definitional unfolding of `MixedGraph.Adj`. -/
lemma adj_def (G : MixedGraph V) (u v : V) : G.Adj u v = G.underlying.Adj u v := rfl

/-- Adjacency in `G` unfolds to `G.undir.Adj u v ∨ G.dir.Adj u v ∨ G.dir.Adj v u`. -/
@[grind =] theorem adj_iff (G : MixedGraph V) (u v : V) :
    G.Adj u v ↔ G.undir.Adj u v ∨ G.dir.Adj u v ∨ G.dir.Adj v u :=
  G.underlying_adj u v

/-- Adjacency in `G` is equivalent to adjacency in `G.underlying`. -/
theorem adj_iff_underlying_adj (G : MixedGraph V) (u v : V) :
    G.Adj u v ↔ G.underlying.Adj u v := .rfl

/-- An undirected edge in `G` gives adjacency in `G`. -/
theorem Adj.of_undir {G : MixedGraph V} {u v : V} (h : G.undir.Adj u v) : G.Adj u v :=
  (G.adj_iff u v).mpr (.inl h)

/-- A directed arc `(u, v)` in `G` gives adjacency between `u` and `v` in `G`. -/
theorem Adj.of_dir {G : MixedGraph V} {u v : V} (h : G.dir.Adj u v) : G.Adj u v :=
  (G.adj_iff u v).mpr (.inr (.inl h))

/-- A reverse directed arc `(v, u)` in `G` gives adjacency between `u` and `v` in `G`. -/
theorem Adj.of_dir_symm {G : MixedGraph V} {u v : V} (h : G.dir.Adj v u) : G.Adj u v :=
  (G.adj_iff u v).mpr (.inr (.inr h))

/-- Adjacency in a mixed graph is symmetric. -/
theorem adj_symm (G : MixedGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  SimpleGraph.Adj.symm h

/-- Symmetry of mixed-graph adjacency as an equivalence. -/
theorem adj_comm (G : MixedGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  G.underlying.adj_comm u v

/-- Mixed-graph adjacency is irreflexive. -/
@[simp] theorem adj_loopless (G : MixedGraph V) (v : V) : ¬ G.Adj v v :=
  G.underlying.loopless.irrefl v

/-- Adjacent vertices in a mixed graph are distinct. -/
theorem ne_of_adj (G : MixedGraph V) {u v : V} (h : G.Adj u v) : u ≠ v :=
  G.underlying.ne_of_adj h

/-- No two vertices are adjacent in `MixedGraph.empty V`. -/
@[simp] theorem not_adj_empty (u v : V) : ¬ (empty V).Adj u v := by simp [adj_def]

/-- Adjacency in `MixedGraph.ofSimpleGraph H` coincides with adjacency in `H`. -/
@[simp] theorem adj_ofSimpleGraph (H : SimpleGraph V) (u v : V) :
    (ofSimpleGraph H).Adj u v ↔ H.Adj u v := by simp [adj_def]

/-- Adjacency in `MixedGraph.ofDigraph D hD` holds if and only if `D.Adj u v ∨ D.Adj v u`. -/
@[simp] theorem adj_ofDigraph (D : Digraph V) (hD : D.IsOriented) (u v : V) :
    (ofDigraph D hD).Adj u v ↔ D.Adj u v ∨ D.Adj v u := by simp [adj_iff]

/-- Arc reversal preserves mixed-graph adjacency. -/
@[simp] theorem adj_reverse (G : MixedGraph V) (u v : V) :
    G.reverse.Adj u v ↔ G.Adj u v := by simp [adj_def]

/-- The chromatic number of a mixed graph `G`, defined as the chromatic number of its underlying
simple graph `G.underlying` in `ℕ∞`. -/
noncomputable def chromaticNumber (G : MixedGraph V) : ℕ∞ :=
  G.underlying.chromaticNumber

/-- Definitional unfolding of `MixedGraph.chromaticNumber`. -/
lemma chromaticNumber_def (G : MixedGraph V) :
    G.chromaticNumber = G.underlying.chromaticNumber := rfl

/-- On a nonempty vertex type `V`, the empty mixed graph has chromatic number `1`. -/
@[simp] theorem chromaticNumber_empty [Nonempty V] : (empty V).chromaticNumber = 1 := by
  simp [chromaticNumber_def, SimpleGraph.chromaticNumber_bot]

/-- On an empty vertex type `V`, every mixed graph has chromatic number `0`. -/
@[simp] theorem chromaticNumber_eq_zero_of_isEmpty [IsEmpty V] (G : MixedGraph V) :
    G.chromaticNumber = 0 :=
  G.underlying.chromaticNumber_eq_zero_of_isEmpty

/-- A mixed graph has chromatic number `0` if and only if its vertex type is empty. -/
theorem chromaticNumber_eq_zero_iff (G : MixedGraph V) :
    G.chromaticNumber = 0 ↔ IsEmpty V :=
  G.underlying.chromaticNumber_eq_zero_iff

/-- `MixedGraph.ofSimpleGraph` preserves the chromatic number. -/
@[simp] theorem chromaticNumber_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).chromaticNumber = H.chromaticNumber := by simp [chromaticNumber_def]

/-- The chromatic number of `MixedGraph.ofDigraph D hD` equals that of `D.toSimpleGraphInclusive`.
-/
@[simp] theorem chromaticNumber_ofDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).chromaticNumber = D.toSimpleGraphInclusive.chromaticNumber := by
  simp [chromaticNumber_def]

/-- Arc reversal preserves the chromatic number of a mixed graph. -/
@[simp] theorem chromaticNumber_reverse (G : MixedGraph V) :
    G.reverse.chromaticNumber = G.chromaticNumber := by simp [chromaticNumber_def]

/-- The induced mixed subgraph `G.induce S` on a vertex subset `S : Set V`, obtained by restricting
both `G.undir` and `G.dir` to `S`. -/
def induce (G : MixedGraph V) (S : Set V) : MixedGraph S where
  undir := G.undir.induce S
  dir := G.dir.induce S
  isOriented_dir := G.isOriented_dir.induce S
  disjoint_undir_dir _ _ huv hdir := G.disjoint_undir_dir huv (Digraph.induce_adj.mp hdir)

/-- Definitional unfolding of `MixedGraph.induce`. -/
lemma induce_def (G : MixedGraph V) (S : Set V) :
    G.induce S =
      ⟨G.undir.induce S, G.dir.induce S, G.isOriented_dir.induce S,
        fun _ _ huv hdir ↦ G.disjoint_undir_dir huv (Digraph.induce_adj.mp hdir)⟩ := rfl

/-- The undirected part of `G.induce S` is `G.undir.induce S`. -/
@[simp, grind =] theorem induce_undir (G : MixedGraph V) (S : Set V) :
    (G.induce S).undir = G.undir.induce S := rfl

/-- The directed part of `G.induce S` is `G.dir.induce S`. -/
@[simp, grind =] theorem induce_dir (G : MixedGraph V) (S : Set V) :
    (G.induce S).dir = G.dir.induce S := rfl

/-- Undirected adjacency in `G.induce S` is undirected adjacency of the underlying vertices in `G`.
-/
theorem induce_undir_adj (G : MixedGraph V) (S : Set V) (u v : S) :
    (G.induce S).undir.Adj u v ↔ G.undir.Adj u v := .rfl

/-- Directed adjacency in `G.induce S` is directed adjacency of the underlying vertices in `G`. -/
theorem induce_dir_adj (G : MixedGraph V) (S : Set V) (u v : S) :
    (G.induce S).dir.Adj u v ↔ G.dir.Adj u v :=
  Digraph.induce_adj

/-- Mixed-graph adjacency in `G.induce S` coincides with mixed-graph adjacency in `G`. -/
@[simp] theorem induce_adj (G : MixedGraph V) (S : Set V) (u v : S) :
    (G.induce S).Adj u v ↔ G.Adj u v := by simp [adj_iff]

/-- Arc reversal commutes with inducing a mixed subgraph on `S`. -/
@[simp, grind =] theorem reverse_induce (G : MixedGraph V) (S : Set V) :
    (G.induce S).reverse = G.reverse.induce S := by ext <;> simp

/-- Taking the underlying simple graph commutes with inducing a mixed subgraph on `S`. -/
@[simp] theorem underlying_induce (G : MixedGraph V) (S : Set V) :
    (G.induce S).underlying = G.underlying.induce S := by
  ext u v; simp [underlying_adj]

/-- Inducing `MixedGraph.empty V` on `S` yields `MixedGraph.empty S`. -/
@[simp] theorem induce_empty (S : Set V) : (empty V).induce S = empty S := by ext <;> simp

/-- Inducing `MixedGraph.ofSimpleGraph H` on `S` commutes with `SimpleGraph.induce`. -/
@[simp] theorem induce_ofSimpleGraph (H : SimpleGraph V) (S : Set V) :
    (ofSimpleGraph H).induce S = ofSimpleGraph (H.induce S) := by ext <;> simp

/-- Inducing `MixedGraph.ofDigraph D hD` on `S` commutes with `Digraph.induce`. -/
@[simp] theorem induce_ofDigraph (D : Digraph V) (hD : D.IsOriented) (S : Set V) :
    (ofDigraph D hD).induce S = ofDigraph (D.induce S) (hD.induce S) := by ext <;> simp

/-- A vertex `v` is a head vertex of a mixed graph `G` if at least one directed arc enters `v`. -/
def IsHead (G : MixedGraph V) (v : V) : Prop :=
  ∃ u, G.dir.Adj u v

/-- Definitional unfolding of `MixedGraph.IsHead`. -/
lemma isHead_def (G : MixedGraph V) (v : V) : G.IsHead v = ∃ u, G.dir.Adj u v := rfl

/-- `v` is a head vertex of `G` if and only if there exists `u` with `G.dir.Adj u v`. -/
@[grind =] theorem isHead_iff {G : MixedGraph V} {v : V} :
    G.IsHead v ↔ ∃ u, G.dir.Adj u v := .rfl

/-- A vertex `v` is a tail vertex of a mixed graph `G` if at least one directed arc leaves `v`. -/
def IsTail (G : MixedGraph V) (v : V) : Prop :=
  ∃ w, G.dir.Adj v w

/-- Definitional unfolding of `MixedGraph.IsTail`. -/
lemma isTail_def (G : MixedGraph V) (v : V) : G.IsTail v = ∃ w, G.dir.Adj v w := rfl

/-- `v` is a tail vertex of `G` if and only if there exists `w` with `G.dir.Adj v w`. -/
@[grind =] theorem isTail_iff {G : MixedGraph V} {v : V} :
    G.IsTail v ↔ ∃ w, G.dir.Adj v w := .rfl

/-- Every directed arc `(u, v)` witnesses that `v` is a head vertex of `G`. -/
theorem IsHead.of_dir_adj {G : MixedGraph V} {u v : V} (h : G.dir.Adj u v) : G.IsHead v :=
  ⟨u, h⟩

/-- Every directed arc `(u, v)` witnesses that `u` is a tail vertex of `G`. -/
theorem IsTail.of_dir_adj {G : MixedGraph V} {u v : V} (h : G.dir.Adj u v) : G.IsTail u :=
  ⟨v, h⟩

/-- `MixedGraph.empty V` has no head vertices. -/
@[simp] theorem not_isHead_empty (v : V) : ¬ (empty V).IsHead v := by simp [isHead_iff]

/-- `MixedGraph.empty V` has no tail vertices. -/
@[simp] theorem not_isTail_empty (v : V) : ¬ (empty V).IsTail v := by simp [isTail_iff]

/-- A purely undirected mixed graph `MixedGraph.ofSimpleGraph H` has no head vertices. -/
@[simp] theorem not_isHead_ofSimpleGraph (H : SimpleGraph V) (v : V) :
    ¬ (ofSimpleGraph H).IsHead v := by simp [isHead_iff]

/-- A purely undirected mixed graph `MixedGraph.ofSimpleGraph H` has no tail vertices. -/
@[simp] theorem not_isTail_ofSimpleGraph (H : SimpleGraph V) (v : V) :
    ¬ (ofSimpleGraph H).IsTail v := by simp [isTail_iff]

/-- Head vertices of `MixedGraph.ofDigraph D hD` are vertices with an incoming arc in `D`. -/
@[simp] theorem isHead_ofDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofDigraph D hD).IsHead v ↔ ∃ u, D.Adj u v := .rfl

/-- Tail vertices of `MixedGraph.ofDigraph D hD` are vertices with an outgoing arc in `D`. -/
@[simp] theorem isTail_ofDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofDigraph D hD).IsTail v ↔ ∃ w, D.Adj v w := .rfl

/-- Arc reversal exchanges head vertices with tail vertices (`G.reverse.IsHead v ↔ G.IsTail v`). -/
@[simp] theorem isHead_reverse (G : MixedGraph V) (v : V) :
    G.reverse.IsHead v ↔ G.IsTail v := .rfl

/-- Arc reversal exchanges tail vertices with head vertices (`G.reverse.IsTail v ↔ G.IsHead v`). -/
@[simp] theorem isTail_reverse (G : MixedGraph V) (v : V) :
    G.reverse.IsTail v ↔ G.IsHead v := .rfl

end Operations

section BoundaryAndWitnesses
variable {V : Type*}

/-- On a subsingleton vertex type `V` (empty or a singleton), every mixed graph equals
`MixedGraph.empty V`. -/
theorem eq_empty_of_subsingleton [Subsingleton V] (G : MixedGraph V) : G = empty V := by
  ext u v
  · simp [Subsingleton.elim u v]
  · simp [Subsingleton.elim u v]

/-- `MixedGraph.empty V` is the unique mixed graph on any subsingleton vertex type `V`. -/
instance instUniqueOfSubsingleton [Subsingleton V] : Unique (MixedGraph V) where
  default := empty V
  uniq := eq_empty_of_subsingleton

/-- On any nontrivial vertex type `V`, there exist at least three pairwise distinct mixed graphs
(`empty V`, a single undirected edge, and a single directed arc) supported on a pair of distinct
vertices. -/
theorem exists_three_pairwise_ne [Nontrivial V] :
    ∃ (u v : V) (G₀ G₁ G₂ : MixedGraph V),
      u ≠ v ∧ G₀ ≠ G₁ ∧ G₀ ≠ G₂ ∧ G₁ ≠ G₂ ∧
        G₀ = empty V ∧
        (G₁.undir.Adj u v ∧ G₁.dir = ⊥) ∧
        (G₂.undir = ⊥ ∧ G₂.dir.Adj u v) := by
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  let G₁ : MixedGraph V := ofSimpleGraph (SimpleGraph.edge u v)
  have hor : (⟨fun x y ↦ x = u ∧ y = v⟩ : Digraph V).IsOriented := by
    rw [Digraph.isOriented_iff]
    rintro x y ⟨rfl, rfl⟩ ⟨hyu, _⟩
    exact hne hyu.symm
  let G₂ : MixedGraph V := ofDigraph ⟨fun x y ↦ x = u ∧ y = v⟩ hor
  have hu₁ : G₁.undir.Adj u v := by simp [G₁, SimpleGraph.edge_adj, hne]
  have hd₂ : G₂.dir.Adj u v := ⟨rfl, rfl⟩
  refine ⟨u, v, empty V, G₁, G₂, hne, ?_, ?_, ?_, rfl, ⟨hu₁, rfl⟩, ⟨rfl, hd₂⟩⟩
  · intro h; exact (h ▸ hu₁ : (empty V).undir.Adj u v)
  · intro h; exact (h ▸ hd₂ : (empty V).dir.Adj u v)
  · intro h; exact (h ▸ hd₂ : G₁.dir.Adj u v)

/-- `MixedGraph V` is nontrivial whenever `V` is nontrivial. -/
instance instNontrivial [Nontrivial V] : Nontrivial (MixedGraph V) := by
  obtain ⟨_, _, G₀, G₁, _, _, h01, _⟩ := exists_three_pairwise_ne (V := V)
  exact ⟨⟨G₀, G₁, h01⟩⟩

/-- Concrete non-vacuity and non-tautology witnesses on `Fin 2`: exhibits the empty mixed graph,
the single undirected edge, and the single directed arc `0 → 1` as pairwise distinct mixed graphs
on `Fin 2`, together with positive and negative witnesses for `MixedGraph.IsHead` and
`MixedGraph.IsTail`. -/
theorem exists_fin_two_witnesses :
    ∃ G₀ G₁ G₂ : MixedGraph (Fin 2),
      G₀ ≠ G₁ ∧ G₀ ≠ G₂ ∧ G₁ ≠ G₂ ∧
        G₁.undir.Adj 0 1 ∧ ¬ G₁.IsHead 0 ∧ ¬ G₁.IsTail 0 ∧
        G₂.dir.Adj 0 1 ∧ G₂.IsTail 0 ∧ ¬ G₂.IsHead 0 ∧ G₂.IsHead 1 ∧ ¬ G₂.IsTail 1 := by
  have hor : (⟨fun u v : Fin 2 ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).IsOriented := by
    rw [Digraph.isOriented_iff]
    rintro u v ⟨rfl, rfl⟩ ⟨h10, _⟩
    exact Fin.zero_ne_one h10.symm
  let G₁ : MixedGraph (Fin 2) := ofSimpleGraph ⊤
  let G₂ : MixedGraph (Fin 2) := ofDigraph ⟨fun u v ↦ u = 0 ∧ v = 1⟩ hor
  have hu₁ : G₁.undir.Adj 0 1 := Fin.zero_ne_one
  have hd₂ : G₂.dir.Adj 0 1 := ⟨rfl, rfl⟩
  refine ⟨empty (Fin 2), G₁, G₂, ?_, ?_, ?_, hu₁, by simp [G₁], by simp [G₁], hd₂, ⟨1, hd₂⟩,
    ?_, ⟨0, hd₂⟩, ?_⟩
  · intro h; exact (h ▸ hu₁ : (empty (Fin 2)).undir.Adj 0 1)
  · intro h; exact (h ▸ hd₂ : (empty (Fin 2)).dir.Adj 0 1)
  · intro h; exact (h ▸ hd₂ : G₁.dir.Adj 0 1)
  · rintro ⟨u, -, h01⟩; exact Fin.zero_ne_one h01
  · rintro ⟨w, h10, -⟩; exact Fin.zero_ne_one h10.symm

end BoundaryAndWitnesses

section DegreesAndCounts
variable {V : Type*} [Fintype V]

/-- The number of undirected edges of a mixed graph `G` on a finite vertex type `V`, defined
without a `[DecidableRel]` parameter via classical decidability. -/
noncomputable def undirEdgeCount (G : MixedGraph V) : ℕ := by
  classical exact #G.undir.edgeFinset

/-- `Set.ncard` characterization of `MixedGraph.undirEdgeCount`. -/
lemma undirEdgeCount_def (G : MixedGraph V) :
    G.undirEdgeCount = G.undir.edgeSet.ncard := by
  classical rw [undirEdgeCount, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- Under `[DecidableRel G.undir.Adj]`, `G.undirEdgeCount` agrees with `#G.undir.edgeFinset`. -/
theorem undirEdgeCount_eq_card_edgeFinset (G : MixedGraph V) [DecidableRel G.undir.Adj] :
    G.undirEdgeCount = #G.undir.edgeFinset := by
  rw [undirEdgeCount]; congr!

/-- The number of directed arcs of a mixed graph `G` on a finite vertex type `V`. -/
noncomputable def dirEdgeCount (G : MixedGraph V) : ℕ :=
  G.dir.arcCount

/-- Definitional unfolding of `MixedGraph.dirEdgeCount` as `G.dir.arcCount`. -/
lemma dirEdgeCount_def (G : MixedGraph V) : G.dirEdgeCount = G.dir.arcCount := rfl

/-- Under `[DecidableRel G.dir.Adj]`, `G.dirEdgeCount` equals `#{p : V × V | G.dir.Adj p.1 p.2}`. -/
theorem dirEdgeCount_eq_card_filter (G : MixedGraph V) [DecidableRel G.dir.Adj] :
    G.dirEdgeCount = #{p : V × V | G.dir.Adj p.1 p.2} :=
  G.dir.arcCount_eq_card_filter

/-- The total number of edges (undirected edges plus directed arcs) of a mixed graph `G` on a
finite vertex type `V`. -/
noncomputable def edgeCount (G : MixedGraph V) : ℕ :=
  G.undirEdgeCount + G.dirEdgeCount

/-- Definitional unfolding of `MixedGraph.edgeCount`. -/
lemma edgeCount_def (G : MixedGraph V) : G.edgeCount = G.undirEdgeCount + G.dirEdgeCount := rfl

/-- The undirected degree of a vertex `v` in a mixed graph `G` on a finite vertex type `V`, defined
without a `[DecidableRel]` parameter via classical decidability. -/
noncomputable def undirDegree (G : MixedGraph V) (v : V) : ℕ := by
  classical exact G.undir.degree v

/-- `Set.ncard` characterization of `MixedGraph.undirDegree`. -/
lemma undirDegree_def (G : MixedGraph V) (v : V) :
    G.undirDegree v = (G.undir.neighborSet v).ncard := by
  classical rw [undirDegree, ← SimpleGraph.ncard_neighborSet]

/-- Under `[DecidableRel G.undir.Adj]`, `G.undirDegree v` agrees with `G.undir.degree v`. -/
theorem undirDegree_eq_degree (G : MixedGraph V) [DecidableRel G.undir.Adj] (v : V) :
    G.undirDegree v = G.undir.degree v := by
  rw [undirDegree]; congr!

/-- The outdegree of a vertex `v` in a mixed graph `G` on a finite vertex type `V`. -/
noncomputable def outDegree (G : MixedGraph V) (v : V) : ℕ :=
  G.dir.outDegree v

/-- Definitional unfolding of `MixedGraph.outDegree` as `G.dir.outDegree v`. -/
lemma outDegree_def (G : MixedGraph V) (v : V) : G.outDegree v = G.dir.outDegree v := rfl

/-- Under `[DecidableRel G.dir.Adj]`, `G.outDegree v` equals `#{w : V | G.dir.Adj v w}`. -/
theorem outDegree_eq_card_filter (G : MixedGraph V) [DecidableRel G.dir.Adj] (v : V) :
    G.outDegree v = #{w : V | G.dir.Adj v w} :=
  G.dir.outDegree_eq_card_filter v

/-- The indegree of a vertex `v` in a mixed graph `G` on a finite vertex type `V`. -/
noncomputable def inDegree (G : MixedGraph V) (v : V) : ℕ :=
  G.dir.inDegree v

/-- Definitional unfolding of `MixedGraph.inDegree` as `G.dir.inDegree v`. -/
lemma inDegree_def (G : MixedGraph V) (v : V) : G.inDegree v = G.dir.inDegree v := rfl

/-- Under `[DecidableRel G.dir.Adj]`, `G.inDegree v` equals `#{u : V | G.dir.Adj u v}`. -/
theorem inDegree_eq_card_filter (G : MixedGraph V) [DecidableRel G.dir.Adj] (v : V) :
    G.inDegree v = #{u : V | G.dir.Adj u v} :=
  G.dir.inDegree_eq_card_filter v

/-- The directed degree `G.outDegree v + G.inDegree v` of a vertex `v` in a mixed graph `G` on a
finite vertex type `V`. -/
noncomputable def dirDegree (G : MixedGraph V) (v : V) : ℕ :=
  G.outDegree v + G.inDegree v

/-- Definitional unfolding of `MixedGraph.dirDegree`. -/
lemma dirDegree_def (G : MixedGraph V) (v : V) :
    G.dirDegree v = G.outDegree v + G.inDegree v := rfl

/-- `MixedGraph.empty V` has `0` undirected edges. -/
@[simp] theorem undirEdgeCount_empty : (empty V).undirEdgeCount = 0 := by
  simp [undirEdgeCount_def]

/-- `MixedGraph.empty V` has `0` directed arcs. -/
@[simp] theorem dirEdgeCount_empty : (empty V).dirEdgeCount = 0 := by
  simp [dirEdgeCount_def]

/-- `MixedGraph.empty V` has `0` total edges. -/
@[simp] theorem edgeCount_empty : (empty V).edgeCount = 0 := by
  simp [edgeCount_def]

/-- Every vertex has undirected degree `0` in `MixedGraph.empty V`. -/
@[simp] theorem undirDegree_empty (v : V) : (empty V).undirDegree v = 0 := by
  simp [undirDegree_def]

/-- Every vertex has outdegree `0` in `MixedGraph.empty V`. -/
@[simp] theorem outDegree_empty (v : V) : (empty V).outDegree v = 0 := by
  simp [outDegree_def]

/-- Every vertex has indegree `0` in `MixedGraph.empty V`. -/
@[simp] theorem inDegree_empty (v : V) : (empty V).inDegree v = 0 := by
  simp [inDegree_def]

/-- Every vertex has directed degree `0` in `MixedGraph.empty V`. -/
@[simp] theorem dirDegree_empty (v : V) : (empty V).dirDegree v = 0 := by
  simp [dirDegree_def]

/-- On a decidable simple graph `H`, `(ofSimpleGraph H).undirEdgeCount` equals `#H.edgeFinset`. -/
@[simp] theorem undirEdgeCount_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] :
    (ofSimpleGraph H).undirEdgeCount = #H.edgeFinset := by
  rw [undirEdgeCount_def, ofSimpleGraph_undir, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

/-- `MixedGraph.ofSimpleGraph H` has `0` directed arcs. -/
@[simp] theorem dirEdgeCount_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).dirEdgeCount = 0 := by
  simp [dirEdgeCount_def]

/-- The total edge count of `MixedGraph.ofSimpleGraph H` equals its undirected edge count. -/
@[simp] theorem edgeCount_ofSimpleGraph (H : SimpleGraph V) :
    (ofSimpleGraph H).edgeCount = (ofSimpleGraph H).undirEdgeCount := by
  simp [edgeCount_def]

/-- On a decidable simple graph `H`, `(ofSimpleGraph H).undirDegree v` equals `H.degree v`. -/
@[simp] theorem undirDegree_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (ofSimpleGraph H).undirDegree v = H.degree v := by
  rw [undirDegree_def, ofSimpleGraph_undir, SimpleGraph.ncard_neighborSet]

/-- Every vertex has outdegree `0` in `MixedGraph.ofSimpleGraph H`. -/
@[simp] theorem outDegree_ofSimpleGraph (H : SimpleGraph V) (v : V) :
    (ofSimpleGraph H).outDegree v = 0 := by
  simp [outDegree_def]

/-- Every vertex has indegree `0` in `MixedGraph.ofSimpleGraph H`. -/
@[simp] theorem inDegree_ofSimpleGraph (H : SimpleGraph V) (v : V) :
    (ofSimpleGraph H).inDegree v = 0 := by
  simp [inDegree_def]

/-- Every vertex has directed degree `0` in `MixedGraph.ofSimpleGraph H`. -/
@[simp] theorem dirDegree_ofSimpleGraph (H : SimpleGraph V) (v : V) :
    (ofSimpleGraph H).dirDegree v = 0 := by
  simp [dirDegree_def]

/-- `MixedGraph.ofDigraph D hD` has `0` undirected edges. -/
@[simp] theorem undirEdgeCount_ofDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).undirEdgeCount = 0 := by
  simp [undirEdgeCount_def]

/-- The directed arc count of `MixedGraph.ofDigraph D hD` is `D.arcCount`. -/
@[simp] theorem dirEdgeCount_ofDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).dirEdgeCount = D.arcCount := rfl

/-- The total edge count of `MixedGraph.ofDigraph D hD` is `D.arcCount`. -/
@[simp] theorem edgeCount_ofDigraph (D : Digraph V) (hD : D.IsOriented) :
    (ofDigraph D hD).edgeCount = D.arcCount := by
  simp [edgeCount_def]

/-- Every vertex has undirected degree `0` in `MixedGraph.ofDigraph D hD`. -/
@[simp] theorem undirDegree_ofDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofDigraph D hD).undirDegree v = 0 := by
  simp [undirDegree_def]

/-- The outdegree of `v` in `MixedGraph.ofDigraph D hD` is `D.outDegree v`. -/
@[simp] theorem outDegree_ofDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofDigraph D hD).outDegree v = D.outDegree v := rfl

/-- The indegree of `v` in `MixedGraph.ofDigraph D hD` is `D.inDegree v`. -/
@[simp] theorem inDegree_ofDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofDigraph D hD).inDegree v = D.inDegree v := rfl

/-- The directed degree of `v` in `MixedGraph.ofDigraph D hD` is `D.outDegree v + D.inDegree v`. -/
@[simp] theorem dirDegree_ofDigraph (D : Digraph V) (hD : D.IsOriented) (v : V) :
    (ofDigraph D hD).dirDegree v = D.outDegree v + D.inDegree v := rfl

/-- A finite mixed graph has `0` directed arcs if and only if its directed part is `⊥`. -/
theorem dirEdgeCount_eq_zero_iff {G : MixedGraph V} :
    G.dirEdgeCount = 0 ↔ G.dir = ⊥ :=
  Digraph.arcCount_eq_zero_iff

/-- A finite mixed graph has positive directed arc count if and only if it contains at least one
directed arc. -/
theorem dirEdgeCount_pos_iff {G : MixedGraph V} :
    0 < G.dirEdgeCount ↔ ∃ u v, G.dir.Adj u v :=
  Digraph.arcCount_pos_iff

/-- A finite mixed graph has `0` undirected edges if and only if its undirected part is `⊥`. -/
theorem undirEdgeCount_eq_zero_iff {G : MixedGraph V} :
    G.undirEdgeCount = 0 ↔ G.undir = ⊥ := by
  classical
  rw [undirEdgeCount_eq_card_edgeFinset, Finset.card_eq_zero, SimpleGraph.edgeFinset_eq_empty]

/-- A finite mixed graph has positive undirected edge count if and only if it contains at least one
undirected edge. -/
theorem undirEdgeCount_pos_iff {G : MixedGraph V} :
    0 < G.undirEdgeCount ↔ ∃ u v, G.undir.Adj u v := by
  classical
  rw [undirEdgeCount_eq_card_edgeFinset, Finset.card_pos, SimpleGraph.edgeFinset_nonempty,
    ne_eq, SimpleGraph.eq_bot_iff_forall_not_adj]
  push Not
  rfl

/-- A finite mixed graph has `0` total edges if and only if it equals `MixedGraph.empty V`. -/
theorem edgeCount_eq_zero_iff {G : MixedGraph V} :
    G.edgeCount = 0 ↔ G = empty V := by
  rw [edgeCount_def, Nat.add_eq_zero_iff, undirEdgeCount_eq_zero_iff, dirEdgeCount_eq_zero_iff]
  exact ⟨fun ⟨hu, hd⟩ ↦ by ext <;> simp [hu, hd], fun h ↦ by subst h; simp⟩

/-- A finite mixed graph has positive total edge count if and only if some pair of vertices is
adjacent. -/
theorem edgeCount_pos_iff {G : MixedGraph V} :
    0 < G.edgeCount ↔ ∃ u v, G.Adj u v := by
  have hpos : 0 < G.edgeCount ↔ 0 < G.undirEdgeCount ∨ 0 < G.dirEdgeCount := by
    rw [edgeCount_def]; omega
  rw [hpos, undirEdgeCount_pos_iff, dirEdgeCount_pos_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨u, v, huv⟩ ↦ ⟨u, v, .of_undir huv⟩)
      fun ⟨u, v, huv⟩ ↦ ⟨u, v, .of_dir huv⟩,
    fun ⟨u, v, h⟩ ↦ ((G.adj_iff u v).mp h).elim (fun huv ↦ .inl ⟨u, v, huv⟩)
      fun hd ↦ hd.elim (fun huv ↦ .inr ⟨u, v, huv⟩) fun hvu ↦ .inr ⟨v, u, hvu⟩⟩

/-- A vertex `v` in a finite mixed graph `G` has positive outdegree if and only if `G.IsTail v`. -/
theorem outDegree_pos_iff_isTail {G : MixedGraph V} {v : V} :
    0 < G.outDegree v ↔ G.IsTail v :=
  Digraph.outDegree_pos_iff

/-- A vertex `v` in a finite mixed graph `G` has outdegree `0` if and only if it is not a tail
vertex. -/
theorem outDegree_eq_zero_iff_not_isTail {G : MixedGraph V} {v : V} :
    G.outDegree v = 0 ↔ ¬ G.IsTail v := by
  rw [← outDegree_pos_iff_isTail]; omega

/-- A vertex `v` in a finite mixed graph `G` has positive indegree if and only if `G.IsHead v`. -/
theorem inDegree_pos_iff_isHead {G : MixedGraph V} {v : V} :
    0 < G.inDegree v ↔ G.IsHead v :=
  Digraph.inDegree_pos_iff

/-- A vertex `v` in a finite mixed graph `G` has indegree `0` if and only if it is not a head
vertex. -/
theorem inDegree_eq_zero_iff_not_isHead {G : MixedGraph V} {v : V} :
    G.inDegree v = 0 ↔ ¬ G.IsHead v := by
  rw [← inDegree_pos_iff_isHead]; omega

/-- A vertex `v` in a finite mixed graph `G` has positive undirected degree if and only if it has
at least one undirected neighbor. -/
theorem undirDegree_pos_iff {G : MixedGraph V} {v : V} :
    0 < G.undirDegree v ↔ ∃ w, G.undir.Adj v w := by
  classical rw [undirDegree_eq_degree, SimpleGraph.degree_pos_iff_exists_adj]

/-- A vertex `v` in a finite mixed graph `G` has undirected degree `0` if and only if it has no
undirected neighbors. -/
theorem undirDegree_eq_zero_iff {G : MixedGraph V} {v : V} :
    G.undirDegree v = 0 ↔ ∀ w, ¬ G.undir.Adj v w := by
  simpa [undirDegree_pos_iff] using (show G.undirDegree v = 0 ↔ ¬ 0 < G.undirDegree v by omega)

/-- **Underlying edge-count decomposition**: the number of edges of `G.underlying` equals
`G.undirEdgeCount + G.dirEdgeCount`. -/
theorem card_edgeFinset_underlying (G : MixedGraph V) [DecidableRel G.underlying.Adj] :
    #G.underlying.edgeFinset = G.undirEdgeCount + G.dirEdgeCount := by
  classical
  have hedge : G.underlying.edgeFinset =
      G.undir.edgeFinset ∪ G.dir.toSimpleGraphInclusive.edgeFinset := by
    ext e
    rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeFinset, underlying_def, SimpleGraph.edgeSet_sup, Set.mem_union]
  rw [hedge,
    Finset.card_union_of_disjoint
      (SimpleGraph.disjoint_edgeFinset.mpr G.disjoint_undir_toSimpleGraphInclusive),
    ← G.undirEdgeCount_eq_card_edgeFinset,
    ← G.isOrientationOf_dir.arcCount_eq_card_edgeFinset, dirEdgeCount_def]

/-- The number of edges of `G.underlying` equals the total edge count `G.edgeCount`. -/
theorem card_edgeFinset_underlying_eq_edgeCount (G : MixedGraph V)
    [DecidableRel G.underlying.Adj] :
    #G.underlying.edgeFinset = G.edgeCount :=
  G.card_edgeFinset_underlying

/-- Every mixed graph on a finite vertex type `V` has at most `(Fintype.card V).choose 2` total
edges. -/
theorem edgeCount_le_choose_two (G : MixedGraph V) :
    G.edgeCount ≤ (Fintype.card V).choose 2 := by
  classical
  rw [← G.card_edgeFinset_underlying_eq_edgeCount]
  exact G.underlying.card_edgeFinset_le_card_choose_two

/-- The sum of undirected and directed edge counts of `G` is at most `(Fintype.card V).choose 2`.
-/
theorem undirEdgeCount_add_dirEdgeCount_le_choose_two (G : MixedGraph V) :
    G.undirEdgeCount + G.dirEdgeCount ≤ (Fintype.card V).choose 2 :=
  G.edgeCount_le_choose_two

/-- **Underlying degree decomposition**: at every vertex `v`, the degree in `G.underlying`
decomposes as `G.undirDegree v + G.dirDegree v`. -/
theorem degree_underlying (G : MixedGraph V) [DecidableRel G.underlying.Adj] (v : V) :
    G.underlying.degree v = G.undirDegree v + G.dirDegree v := by
  classical
  have hnbhd : G.underlying.neighborFinset v =
      G.undir.neighborFinset v ∪ G.dir.toSimpleGraphInclusive.neighborFinset v := by
    ext w
    rw [Finset.mem_union, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset,
      SimpleGraph.mem_neighborFinset, underlying_def, SimpleGraph.sup_adj]
  have hdisj : Disjoint (G.undir.neighborFinset v)
      (G.dir.toSimpleGraphInclusive.neighborFinset v) :=
    SimpleGraph.disjoint_neighborFinset_of_disjoint _ _ v G.disjoint_undir_toSimpleGraphInclusive
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbhd, Finset.card_union_of_disjoint hdisj,
    SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
    ← G.undirDegree_eq_degree v, ← G.isOrientationOf_dir.outDegree_add_inDegree v,
    ← outDegree_def, ← inDegree_def, dirDegree_def]

/-- **Undirected handshaking in a mixed graph**: summing `G.undirDegree` over all vertices equals
`2 * G.undirEdgeCount`. -/
theorem sum_undirDegree (G : MixedGraph V) :
    ∑ v, G.undirDegree v = 2 * G.undirEdgeCount := by
  classical
  simp_rw [undirDegree_eq_degree, undirEdgeCount_eq_card_edgeFinset]
  exact G.undir.sum_degrees_eq_twice_card_edges

/-- **Directed outdegree handshaking in a mixed graph**: summing `G.outDegree` over all vertices
equals `G.dirEdgeCount`. -/
theorem sum_outDegree (G : MixedGraph V) :
    ∑ v, G.outDegree v = G.dirEdgeCount :=
  G.dir.sum_outDegree_eq_arcCount

/-- **Directed indegree handshaking in a mixed graph**: summing `G.inDegree` over all vertices
equals `G.dirEdgeCount`. -/
theorem sum_inDegree (G : MixedGraph V) :
    ∑ v, G.inDegree v = G.dirEdgeCount :=
  G.dir.sum_inDegree_eq_arcCount

/-- **Directed degree handshaking in a mixed graph**: summing `G.dirDegree` over all vertices
equals `2 * G.dirEdgeCount`. -/
theorem sum_dirDegree (G : MixedGraph V) :
    ∑ v, G.dirDegree v = 2 * G.dirEdgeCount := by
  simp_rw [dirDegree_def]
  rw [Finset.sum_add_distrib, sum_outDegree, sum_inDegree, two_mul]

/-- **Total mixed handshaking**: summing `G.undirDegree v + G.dirDegree v` over all vertices equals
`2 * G.edgeCount`. -/
theorem sum_undirDegree_add_dirDegree (G : MixedGraph V) :
    ∑ v, (G.undirDegree v + G.dirDegree v) = 2 * G.edgeCount := by
  rw [Finset.sum_add_distrib, sum_undirDegree, sum_dirDegree, edgeCount_def, mul_add]

/-- Arc reversal preserves `MixedGraph.undirEdgeCount`. -/
@[simp] theorem undirEdgeCount_reverse (G : MixedGraph V) :
    G.reverse.undirEdgeCount = G.undirEdgeCount := rfl

/-- Arc reversal preserves `MixedGraph.dirEdgeCount`. -/
@[simp] theorem dirEdgeCount_reverse (G : MixedGraph V) :
    G.reverse.dirEdgeCount = G.dirEdgeCount :=
  G.dir.arcCount_reverse

/-- Arc reversal preserves `MixedGraph.edgeCount`. -/
@[simp] theorem edgeCount_reverse (G : MixedGraph V) :
    G.reverse.edgeCount = G.edgeCount := by simp [edgeCount_def]

/-- Arc reversal preserves `MixedGraph.undirDegree`. -/
@[simp] theorem undirDegree_reverse (G : MixedGraph V) (v : V) :
    G.reverse.undirDegree v = G.undirDegree v := rfl

/-- Arc reversal sends `outDegree` to `inDegree`. -/
@[simp] theorem outDegree_reverse (G : MixedGraph V) (v : V) :
    G.reverse.outDegree v = G.inDegree v :=
  G.dir.outDegree_reverse v

/-- Arc reversal sends `inDegree` to `outDegree`. -/
@[simp] theorem inDegree_reverse (G : MixedGraph V) (v : V) :
    G.reverse.inDegree v = G.outDegree v :=
  G.dir.inDegree_reverse v

/-- Arc reversal preserves `MixedGraph.dirDegree`. -/
@[simp] theorem dirDegree_reverse (G : MixedGraph V) (v : V) :
    G.reverse.dirDegree v = G.dirDegree v := by simp [dirDegree_def, add_comm]

end DegreesAndCounts

end MixedGraph

end Combinatorics
