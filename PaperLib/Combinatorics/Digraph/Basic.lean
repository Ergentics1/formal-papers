module

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Graph.Orientation.OfSimpleGraph

import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# Digraph Algebra, Simple-Graph Galois Duality, Degrees, and Orientations

This module develops the foundational algebra and combinatorics of directed graphs (`Digraph V`,
permitting self-loops unless excluded explicitly) on arbitrary and finite vertex types, bridging
Mathlib's `Digraph` / `SimpleGraph` APIs with `TauCeti`'s arrow-walk (`Digraph.AdjHom`,
`TauCeti.ArrowWalk`) and multigraph orientation (`Graph.Orientation`, `Graph.ofSimpleGraph`)
theories:

1. **Converse, diagonal, loopless truncation, and symmetry classes**:
   order-theoretic and algebraic laws for upstream `Digraph.reverse` (from
   `CslibFrontier.Foundations.Combinatorics.Digraph.Branching`) and the order automorphism
   `Digraph.reverseOrderIso`; the diagonal `Digraph.diagDigraph` and loopless truncation
   `Digraph.loopless`; and Boolean characterizations of `Digraph.IsLoopless`,
   `Digraph.IsSymmetric`, and `Digraph.IsOriented`, with nontrivial witnesses on `Fin 2`.
2. **Simple-graph Galois duality and existence of orientations**:
   bidirected `SimpleGraph.toDigraph`, Galois coinsertion `Digraph.gciToDigraphStrict`,
   inclusive upper adjunction `Digraph.toSimpleGraphInclusive_le_iff` up to loopless truncation,
   order isomorphism `Digraph.simpleGraphOrderIso` onto loopless symmetric digraphs,
   `Digraph.IsOrientationOf` and its Boolean splitting law, universal existence
   `SimpleGraph.exists_isOrientationOf` on arbitrary types via well-ordering, and canonical
   equivalence `Digraph.orientationEquivGraphOrientation` with multigraph orientations.
3. **Neighborhoods, finite degrees, handshaking, morphisms, and Hakimi's theorem**:
   `Digraph.outNeighborSet`, `Digraph.inNeighborSet`, `Digraph.arcSet`; finite `[Fintype V]`
   cardinalities `Digraph.outDegree`, `Digraph.inDegree`, and `Digraph.arcCount`; directed
   handshaking (`Digraph.sum_outDegree_eq_arcCount`, `Digraph.sum_inDegree_eq_arcCount`,
   `Digraph.sum_outDegree_eq_sum_inDegree`); Hakimi's prescribed-degree theorems
   (`SimpleGraph.exists_isOrientationOf_inDegree_eq_iff`,
   `SimpleGraph.exists_isOrientationOf_outDegree_eq_iff`); and morphisms (`Digraph.Hom`,
   `Digraph.Embedding`, `Digraph.Iso`) with walk transport and degree invariance.

### Boundary regimes (`\label{rem:digraph_loops_and_empty_boundary}`)
Both `Digraph.toSimpleGraphInclusive` and `Digraph.toSimpleGraphStrict` annihilate
`Digraph.diagDigraph V`, so `D.toSimpleGraphInclusive ≤ G ↔ D.loopless ≤ G.toDigraph` bounds
`D.loopless`, whereas `G.toDigraph ≤ D ↔ G ≤ D.toSimpleGraphStrict` holds unconditionally on looped
digraphs. On empty vertex types, `⊥` is the unique digraph and unique orientation of `⊥`, and all
finite degree sums and arc counts vanish cleanly.

## Main declarations

- `Digraph.reverseOrderIso`, `Digraph.diagDigraph`, `Digraph.loopless`,
  `Digraph.IsLoopless`, `Digraph.IsSymmetric`, `Digraph.IsOriented`
- `SimpleGraph.toDigraph`, `Digraph.gciToDigraphStrict`, `Digraph.simpleGraphOrderIso`,
  `Digraph.IsOrientationOf`, `SimpleGraph.exists_isOrientationOf`,
  `Digraph.orientationEquivGraphOrientation`
- `Digraph.outNeighborSet`, `Digraph.inNeighborSet`, `Digraph.arcSet`, `Digraph.outDegree`,
  `Digraph.inDegree`, `Digraph.arcCount`, `Digraph.sum_outDegree_eq_arcCount`,
  `Digraph.sum_inDegree_eq_arcCount`, `Digraph.sum_outDegree_eq_sum_inDegree`
- `SimpleGraph.exists_isOrientationOf_inDegree_eq_iff`,
  `SimpleGraph.exists_isOrientationOf_outDegree_eq_iff`, `Digraph.Hom`, `Digraph.Embedding`,
  `Digraph.Iso`, `Digraph.Hom.toPrefunctor`, `Digraph.Hom.mapArrowWalk`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph
section ConverseAndSymmetry
variable {V : Type*}

/-- Definitional unfolding of `Digraph.reverse`. -/
lemma reverse_def (D : Digraph V) : D.reverse = ⟨fun u v ↦ D.Adj v u⟩ := rfl

/-- Reversing arcs twice recovers the original digraph. -/
theorem reverse_involutive : Involutive (reverse (V := V)) := reverse_reverse

/-- Arc reversal is injective on digraphs. -/
theorem reverse_injective : Injective (reverse (V := V)) := reverse_involutive.injective

/-- Two digraphs have equal converses if and only if they are equal. -/
@[simp] theorem reverse_inj {D₁ D₂ : Digraph V} : D₁.reverse = D₂.reverse ↔ D₁ = D₂ :=
  reverse_injective.eq_iff

/-- The converse of the empty digraph `⊥` is `⊥`. -/
@[simp, grind =] theorem reverse_bot : (⊥ : Digraph V).reverse = ⊥ := rfl

/-- The converse of the complete digraph `⊤` is `⊤`. -/
@[simp, grind =] theorem reverse_top : (⊤ : Digraph V).reverse = ⊤ := rfl

/-- Arc reversal distributes over binary suprema. -/
@[simp, grind =] theorem reverse_sup (D₁ D₂ : Digraph V) :
    (D₁ ⊔ D₂).reverse = D₁.reverse ⊔ D₂.reverse := rfl

/-- Arc reversal distributes over binary infima. -/
@[simp, grind =] theorem reverse_inf (D₁ D₂ : Digraph V) :
    (D₁ ⊓ D₂).reverse = D₁.reverse ⊓ D₂.reverse := rfl

/-- Arc reversal commutes with digraph complementation. -/
@[simp, grind =] theorem reverse_compl (D : Digraph V) : Dᶜ.reverse = D.reverseᶜ := rfl

/-- Arc reversal distributes over set difference of digraphs. -/
@[simp, grind =] theorem reverse_sdiff (D₁ D₂ : Digraph V) :
    (D₁ \ D₂).reverse = D₁.reverse \ D₂.reverse := rfl

/-- Arc reversal is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr, mono] theorem reverse_mono : Monotone (reverse (V := V)) := fun _ _ h _ _ hadj ↦ h hadj

/-- Arc reversal preserves and reflects spanning subdigraph inclusion. -/
@[simp] theorem reverse_le_reverse_iff {D₁ D₂ : Digraph V} : D₁.reverse ≤ D₂.reverse ↔ D₁ ≤ D₂ :=
  ⟨fun h _ _ hadj ↦ h hadj, fun h ↦ reverse_mono h⟩

/-- Arc reversal commutes with inducing a subdigraph on `S`. -/
@[simp, grind =] theorem reverse_induce (D : Digraph V) (S : Set V) :
    (D.induce S).reverse = D.reverse.induce S := by ext; simp

/-- Arc reversal as an involutive order automorphism of `Digraph V`. -/
def reverseOrderIso (V : Type*) : Digraph V ≃o Digraph V where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  map_rel_iff' := reverse_le_reverse_iff

/-- Evaluation of `reverseOrderIso V` on a digraph `D`. -/
@[simp] theorem reverseOrderIso_apply (D : Digraph V) : reverseOrderIso V D = D.reverse := rfl

/-- Evaluation of `(reverseOrderIso V).symm` on a digraph `D`. -/
@[simp] theorem reverseOrderIso_symm_apply (D : Digraph V) :
    (reverseOrderIso V).symm D = D.reverse := rfl

/-- Arc reversal preserves the inclusive underlying simple graph. -/
@[simp] theorem toSimpleGraphInclusive_reverse (D : Digraph V) :
    D.reverse.toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext; simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, or_comm]

/-- Arc reversal preserves the strict underlying simple graph. -/
@[simp] theorem toSimpleGraphStrict_reverse (D : Digraph V) :
    D.reverse.toSimpleGraphStrict = D.toSimpleGraphStrict := by
  ext; simp [toSimpleGraphStrict, and_comm]

/-- Reflexive-transitive reachability in `D.reverse` reverses endpoints in `D`. -/
theorem reflTransGen_reverse_iff {D : Digraph V} {u v : V} :
    ReflTransGen D.reverse.Adj u v ↔ ReflTransGen D.Adj v u := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl
  | tail _ hxy ih => exact .head hxy ih

/-- Positive-length transitive reachability in `D.reverse` reverses endpoints in `D`. -/
theorem transGen_reverse_iff {D : Digraph V} {u v : V} :
    TransGen D.reverse.Adj u v ↔ TransGen D.Adj v u := by
  constructor <;> intro h <;> induction h with
  | single hxy => exact .single hxy
  | tail _ hxy ih => exact .head hxy ih

/-- The diagonal digraph on `V`, whose arcs are precisely the self-loops `(v, v)`. -/
def diagDigraph (V : Type*) : Digraph V where Adj u v := u = v

/-- Definitional unfolding of `Digraph.diagDigraph`. -/
lemma diagDigraph_def (V : Type*) : diagDigraph V = ⟨Eq⟩ := rfl

/-- Adjacency in `diagDigraph V` is equality of vertices. -/
@[simp, grind =] theorem diagDigraph_adj {u v : V} : (diagDigraph V).Adj u v ↔ u = v := .rfl

/-- The diagonal digraph `diagDigraph V` is fixed by arc reversal. -/
@[simp] theorem reverse_diagDigraph : (diagDigraph V).reverse = diagDigraph V := by
  ext; simp [eq_comm]

/-- The loopless truncation of a digraph `D`, obtained by deleting all self-loops. -/
def loopless (D : Digraph V) : Digraph V := D \ diagDigraph V

/-- Definitional unfolding of `Digraph.loopless`. -/
lemma loopless_def (D : Digraph V) : D.loopless = D \ diagDigraph V := rfl

/-- Adjacency in `D.loopless` is adjacency in `D` between distinct vertices. -/
@[simp, grind =] theorem loopless_adj (D : Digraph V) (u v : V) :
    D.loopless.Adj u v ↔ D.Adj u v ∧ u ≠ v := .rfl

/-- The loopless truncation of `D` is a spanning subdigraph of `D`. -/
theorem loopless_le (D : Digraph V) : D.loopless ≤ D := sdiff_le

/-- Loopless truncation is monotone under spanning subdigraph inclusion. -/
@[gcongr, mono] theorem loopless_mono : Monotone (loopless (V := V)) :=
  fun _ _ h _ _ hadj ↦ ⟨h hadj.1, hadj.2⟩

/-- Loopless truncation is idempotent. -/
@[simp] theorem loopless_idem (D : Digraph V) : D.loopless.loopless = D.loopless := by ext; simp

/-- The loopless truncation of `⊥` is `⊥`. -/
@[simp] theorem loopless_bot : (⊥ : Digraph V).loopless = ⊥ := by ext; simp

/-- Arc reversal commutes with loopless truncation. -/
@[simp] theorem reverse_loopless (D : Digraph V) : D.loopless.reverse = D.reverse.loopless := by
  rw [loopless_def, reverse_sdiff, reverse_diagDigraph, loopless_def]

/-- Loopless truncation preserves the inclusive underlying simple graph. -/
@[simp] theorem toSimpleGraphInclusive_loopless (D : Digraph V) :
    D.loopless.toSimpleGraphInclusive = D.toSimpleGraphInclusive := by
  ext; simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, loopless_adj, ne_eq]; grind

/-- Loopless truncation preserves the strict underlying simple graph. -/
@[simp] theorem toSimpleGraphStrict_loopless (D : Digraph V) :
    D.loopless.toSimpleGraphStrict = D.toSimpleGraphStrict := by
  ext; simp only [toSimpleGraphStrict, loopless_adj, ne_eq]; grind

/-- A digraph is loopless (irreflexive) if no vertex has a self-loop. -/
def IsLoopless (D : Digraph V) : Prop := ∀ v : V, ¬ D.Adj v v

/-- Definitional unfolding of `Digraph.IsLoopless`. -/
lemma isLoopless_def (D : Digraph V) : D.IsLoopless = ∀ v : V, ¬ D.Adj v v := rfl

/-- A digraph is loopless if and only if no vertex is adjacent to itself. -/
@[grind =] theorem isLoopless_iff {D : Digraph V} : D.IsLoopless ↔ ∀ v : V, ¬ D.Adj v v := .rfl

/-- A loopless digraph has no self-loop at `v`. -/
theorem IsLoopless.not_adj_self {D : Digraph V} (h : D.IsLoopless) (v : V) : ¬ D.Adj v v := h v

/-- Adjacent vertices in a loopless digraph are distinct. -/
theorem IsLoopless.ne_of_adj {D : Digraph V} (h : D.IsLoopless) {u v : V} (huv : D.Adj u v) :
    u ≠ v := fun heq ↦ h u (heq ▸ huv)

/-- Looplessness is downward closed under spanning subdigraph inclusion. -/
theorem IsLoopless.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₂.IsLoopless) :
    D₁.IsLoopless := fun v hv ↦ h v (hle hv)

/-- The empty digraph `⊥` is loopless. -/
@[simp] theorem isLoopless_bot : (⊥ : Digraph V).IsLoopless := fun _ h ↦ h

/-- The loopless truncation `D.loopless` is always loopless. -/
@[simp] theorem isLoopless_loopless (D : Digraph V) : D.loopless.IsLoopless := fun _ h ↦ h.2 rfl

/-- Arc reversal preserves and reflects looplessness. -/
@[simp] theorem isLoopless_reverse_iff {D : Digraph V} : D.reverse.IsLoopless ↔ D.IsLoopless := .rfl

/-- A digraph is loopless if and only if it equals its loopless truncation. -/
theorem isLoopless_iff_loopless_eq {D : Digraph V} : D.IsLoopless ↔ D.loopless = D := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isLoopless_loopless D⟩
  ext u v; exact ⟨fun hadj ↦ hadj.1, fun hadj ↦ ⟨hadj, h.ne_of_adj hadj⟩⟩

/-- A digraph is loopless if and only if it is disjoint from `diagDigraph V`. -/
theorem isLoopless_iff_inf_diagDigraph_eq_bot {D : Digraph V} :
    D.IsLoopless ↔ D ⊓ diagDigraph V = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h v hv ↦ ?_⟩
  · ext u v; simp only [inf_adj, diagDigraph_adj, bot_adj, iff_false, not_and]
    rintro huv rfl; exact h u huv
  · have hv' : (D ⊓ diagDigraph V).Adj v v := ⟨hv, rfl⟩; rwa [h] at hv'

/-- Induced subdigraphs of a loopless digraph are loopless. -/
theorem IsLoopless.induce {D : Digraph V} (h : D.IsLoopless) (S : Set V) :
    (D.induce S).IsLoopless := fun v hv ↦ h v.1 (induce_adj.mp hv)

/-- A digraph is symmetric if reversing any arc yields an arc. -/
def IsSymmetric (D : Digraph V) : Prop := ∀ ⦃u v : V⦄, D.Adj u v → D.Adj v u

/-- Definitional unfolding of `Digraph.IsSymmetric`. -/
lemma isSymmetric_def (D : Digraph V) :
    D.IsSymmetric = ∀ ⦃u v : V⦄, D.Adj u v → D.Adj v u := rfl

/-- A digraph is symmetric if and only if every arc `(u, v)` has a reverse arc `(v, u)`. -/
@[grind =] theorem isSymmetric_iff {D : Digraph V} :
    D.IsSymmetric ↔ ∀ ⦃u v : V⦄, D.Adj u v → D.Adj v u := .rfl

/-- A digraph is symmetric if and only if it is fixed by arc reversal. -/
theorem isSymmetric_iff_reverse_eq {D : Digraph V} : D.IsSymmetric ↔ D.reverse = D := by
  refine ⟨fun h ↦ ?_, fun h u v huv ↦ ?_⟩
  · ext u v; exact ⟨fun huv ↦ h huv, fun huv ↦ h huv⟩
  · have huv' : D.reverse.Adj v u := huv; rwa [h] at huv'

/-- The empty digraph `⊥` is symmetric. -/
@[simp] theorem isSymmetric_bot : (⊥ : Digraph V).IsSymmetric := fun _ _ h ↦ h

/-- The complete digraph `⊤` is symmetric. -/
@[simp] theorem isSymmetric_top : (⊤ : Digraph V).IsSymmetric := fun _ _ _ ↦ trivial

/-- The diagonal digraph `diagDigraph V` is symmetric. -/
@[simp] theorem isSymmetric_diagDigraph : (diagDigraph V).IsSymmetric := fun _ _ h ↦ h.symm

/-- Binary suprema of symmetric digraphs are symmetric. -/
theorem IsSymmetric.sup {D₁ D₂ : Digraph V} (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) :
    (D₁ ⊔ D₂).IsSymmetric := fun _ _ h ↦ h.imp (@h₁ _ _) (@h₂ _ _)

/-- Binary infima of symmetric digraphs are symmetric. -/
theorem IsSymmetric.inf {D₁ D₂ : Digraph V} (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) :
    (D₁ ⊓ D₂).IsSymmetric := fun _ _ h ↦ ⟨h₁ h.1, h₂ h.2⟩

/-- The complement of a symmetric digraph is symmetric. -/
theorem IsSymmetric.compl {D : Digraph V} (h : D.IsSymmetric) : Dᶜ.IsSymmetric :=
  fun _ _ hn hadj ↦ hn (h hadj)

/-- The loopless truncation of a symmetric digraph is symmetric. -/
theorem IsSymmetric.loopless {D : Digraph V} (h : D.IsSymmetric) : D.loopless.IsSymmetric :=
  fun _ _ hadj ↦ ⟨h hadj.1, Ne.symm hadj.2⟩

/-- Induced subdigraphs of a symmetric digraph are symmetric. -/
theorem IsSymmetric.induce {D : Digraph V} (h : D.IsSymmetric) (S : Set V) :
    (D.induce S).IsSymmetric := fun _ _ hadj ↦ induce_adj.mpr (h (induce_adj.mp hadj))

/-- Arc reversal preserves and reflects symmetry. -/
@[simp] theorem isSymmetric_reverse_iff {D : Digraph V} : D.reverse.IsSymmetric ↔ D.IsSymmetric :=
  ⟨fun h _ _ huv ↦ h huv, fun h _ _ huv ↦ h huv⟩

/-- A digraph is oriented (asymmetric) if it never contains both `(u, v)` and `(v, u)`. -/
def IsOriented (D : Digraph V) : Prop := ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u

/-- Definitional unfolding of `Digraph.IsOriented`. -/
lemma isOriented_def (D : Digraph V) :
    D.IsOriented = ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u := rfl

/-- A digraph is oriented if and only if `D.Adj u v` implies `¬ D.Adj v u`. -/
@[grind =] theorem isOriented_iff {D : Digraph V} :
    D.IsOriented ↔ ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u := .rfl

/-- A digraph is oriented if and only if it is disjoint from its converse. -/
theorem isOriented_iff_inf_reverse_eq_bot {D : Digraph V} :
    D.IsOriented ↔ D ⊓ D.reverse = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h u v huv hvu ↦ ?_⟩
  · ext u v; exact ⟨fun ⟨huv, hvu⟩ ↦ h huv hvu, False.elim⟩
  · have hboth : (D ⊓ D.reverse).Adj u v := ⟨huv, hvu⟩; rwa [h] at hboth

/-- An arc in an oriented digraph excludes the reverse arc. -/
theorem IsOriented.not_adj_symm {D : Digraph V} (h : D.IsOriented) {u v : V} (huv : D.Adj u v) :
    ¬ D.Adj v u := h huv

/-- Every oriented (asymmetric) digraph is loopless. -/
theorem IsOriented.isLoopless {D : Digraph V} (h : D.IsOriented) : D.IsLoopless :=
  fun _ hv ↦ h hv hv

/-- Orientation (asymmetry) is downward closed under spanning subdigraph inclusion. -/
theorem IsOriented.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₂.IsOriented) :
    D₁.IsOriented := fun _ _ huv hvu ↦ h (hle huv) (hle hvu)

/-- The empty digraph `⊥` is oriented. -/
@[simp] theorem isOriented_bot : (⊥ : Digraph V).IsOriented := fun _ _ h ↦ h.elim

/-- Arc reversal preserves and reflects asymmetry (`IsOriented`). -/
@[simp] theorem isOriented_reverse_iff {D : Digraph V} : D.reverse.IsOriented ↔ D.IsOriented :=
  ⟨fun h _ _ huv hvu ↦ h hvu huv, fun h _ _ huv hvu ↦ h hvu huv⟩

/-- Induced subdigraphs of an oriented digraph are oriented. -/
theorem IsOriented.induce {D : Digraph V} (h : D.IsOriented) (S : Set V) :
    (D.induce S).IsOriented := fun _ _ huv hvu ↦ h (induce_adj.mp huv) (induce_adj.mp hvu)

/-- Nontrivial positive witness for `IsLoopless`, `IsOriented`, and non-symmetry on `Fin 2`. -/
theorem exists_fin_two_isOriented_and_not_isSymmetric :
    ∃ D : Digraph (Fin 2), D ≠ ⊥ ∧ D.IsLoopless ∧ D.IsOriented ∧ ¬ D.IsSymmetric := by
  refine ⟨⟨fun u v ↦ u = 0 ∧ v = 1⟩, ?_, fun _ ⟨h0, h1⟩ ↦ Fin.zero_ne_one (h0.symm.trans h1),
    fun _ _ ⟨_, h1⟩ ⟨h10, _⟩ ↦ Fin.zero_ne_one (h10.symm.trans h1),
    fun hsymm ↦ Fin.zero_ne_one (hsymm ⟨rfl, rfl⟩).1.symm⟩
  intro h; have hadj : (⟨fun u v ↦ u = 0 ∧ v = 1⟩ : Digraph (Fin 2)).Adj 0 1 := ⟨rfl, rfl⟩
  rw [h] at hadj; exact hadj

/-- Nontrivial witness on `Fin 2` of a symmetric loopless digraph that is not oriented, alongside
a non-loopless digraph. -/
theorem exists_fin_two_isSymmetric_and_not_isOriented_and_not_isLoopless :
    (∃ D : Digraph (Fin 2), D.IsLoopless ∧ D.IsSymmetric ∧ ¬ D.IsOriented) ∧
      ∃ E : Digraph (Fin 2), ¬ E.IsLoopless :=
  ⟨⟨(⊤ : Digraph (Fin 2)).loopless, isLoopless_loopless ⊤, isSymmetric_top.loopless,
    fun hor ↦ hor ⟨trivial, Fin.zero_ne_one⟩ ⟨trivial, Fin.zero_ne_one.symm⟩⟩,
    ⟨⊤, fun h ↦ h 0 trivial⟩⟩

end ConverseAndSymmetry
end Digraph

namespace SimpleGraph
section ToDigraph
variable {V : Type*}

/-- The bidirected digraph associated to a simple graph `G`, with an arc `(u, v)` whenever
`G.Adj u v`. -/
def toDigraph (G : SimpleGraph V) : Digraph V where Adj := G.Adj

/-- Definitional unfolding of `SimpleGraph.toDigraph`. -/
lemma toDigraph_def (G : SimpleGraph V) : G.toDigraph = ⟨G.Adj⟩ := rfl

/-- Adjacency in `G.toDigraph` coincides with adjacency in `G`. -/
@[simp, grind =] theorem toDigraph_adj (G : SimpleGraph V) (u v : V) :
    G.toDigraph.Adj u v ↔ G.Adj u v := .rfl

/-- Sending a simple graph to its bidirected digraph is injective. -/
theorem toDigraph_injective : Injective (toDigraph (V := V)) := by
  intro G₁ G₂ h; ext u v; exact (congrArg (fun D : Digraph V ↦ D.Adj u v) h).to_iff

/-- Two simple graphs have equal bidirected digraphs if and only if they are equal. -/
@[simp] theorem toDigraph_inj {G₁ G₂ : SimpleGraph V} : G₁.toDigraph = G₂.toDigraph ↔ G₁ = G₂ :=
  toDigraph_injective.eq_iff

/-- The bidirected-digraph map is monotone. -/
@[gcongr, mono] theorem toDigraph_mono : Monotone (toDigraph (V := V)) :=
  fun _ _ h _ _ hadj ↦ h hadj

/-- `SimpleGraph.toDigraph` preserves and reflects subgraph inclusion. -/
@[simp] theorem toDigraph_le_toDigraph_iff {G₁ G₂ : SimpleGraph V} :
    G₁.toDigraph ≤ G₂.toDigraph ↔ G₁ ≤ G₂ :=
  ⟨fun h _ _ hadj ↦ h hadj, fun h ↦ toDigraph_mono h⟩

/-- The bidirected digraph of the empty simple graph `⊥` is `⊥`. -/
@[simp] theorem toDigraph_bot : (⊥ : SimpleGraph V).toDigraph = ⊥ := rfl

/-- `SimpleGraph.toDigraph` distributes over binary suprema. -/
@[simp] theorem toDigraph_sup (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊔ G₂).toDigraph = G₁.toDigraph ⊔ G₂.toDigraph := rfl

/-- `SimpleGraph.toDigraph` distributes over binary infima. -/
@[simp] theorem toDigraph_inf (G₁ G₂ : SimpleGraph V) :
    (G₁ ⊓ G₂).toDigraph = G₁.toDigraph ⊓ G₂.toDigraph := rfl

/-- The bidirected digraph of the complete simple graph is the loopless complete digraph. -/
theorem toDigraph_top_eq_loopless_top :
    (⊤ : SimpleGraph V).toDigraph = (⊤ : Digraph V).loopless := by ext; simp

/-- The bidirected digraph of any simple graph is loopless. -/
theorem isLoopless_toDigraph (G : SimpleGraph V) : G.toDigraph.IsLoopless := G.loopless.irrefl

/-- The bidirected digraph of any simple graph is symmetric. -/
theorem isSymmetric_toDigraph (G : SimpleGraph V) : G.toDigraph.IsSymmetric := fun _ _ h ↦ h.symm

/-- The bidirected digraph of a simple graph is fixed by arc reversal. -/
@[simp] theorem reverse_toDigraph (G : SimpleGraph V) : G.toDigraph.reverse = G.toDigraph :=
  Digraph.isSymmetric_iff_reverse_eq.mp (isSymmetric_toDigraph G)

/-- The bidirected digraph of a simple graph is fixed by loopless truncation. -/
@[simp] theorem loopless_toDigraph (G : SimpleGraph V) : G.toDigraph.loopless = G.toDigraph :=
  Digraph.isLoopless_iff_loopless_eq.mp (isLoopless_toDigraph G)

/-- Taking the inclusive underlying simple graph of `G.toDigraph` recovers `G`. -/
@[simp] theorem toSimpleGraphInclusive_toDigraph (G : SimpleGraph V) :
    G.toDigraph.toSimpleGraphInclusive = G := by
  ext u v; simp only [Digraph.toSimpleGraphInclusive, fromRel_adj, toDigraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id fun hvu ↦ hvu.symm, fun h ↦ ⟨h.ne, .inl h⟩⟩

/-- Taking the strict underlying simple graph of `G.toDigraph` recovers `G`. -/
@[simp] theorem toSimpleGraphStrict_toDigraph (G : SimpleGraph V) :
    G.toDigraph.toSimpleGraphStrict = G := by
  ext u v; simp only [Digraph.toSimpleGraphStrict, toDigraph_adj]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨h.ne, h, h.symm⟩⟩

end ToDigraph
end SimpleGraph

namespace Digraph
section GaloisAndOrientation
variable {V : Type*}

/-- Galois connection law between `SimpleGraph.toDigraph` and `Digraph.toSimpleGraphStrict`. -/
theorem toDigraph_le_iff {G : SimpleGraph V} {D : Digraph V} :
    G.toDigraph ≤ D ↔ G ≤ D.toSimpleGraphStrict :=
  ⟨fun h _ _ huv ↦ ⟨huv.ne, h huv, h huv.symm⟩, fun h _ _ huv ↦ (h huv).2.1⟩

/-- Galois coinsertion (`u ∘ l = id`) embedding `SimpleGraph V` into `Digraph V` as left adjoint to
`Digraph.toSimpleGraphStrict`. -/
def gciToDigraphStrict (V : Type*) :
    GaloisCoinsertion (SimpleGraph.toDigraph (V := V)) (toSimpleGraphStrict (V := V)) where
  choice D _ := D.toSimpleGraphStrict
  gc _ _ := toDigraph_le_iff
  u_l_le G := (SimpleGraph.toSimpleGraphStrict_toDigraph G).le
  choice_eq _ _ := rfl

/-- Inclusive upper adjunction up to loopless truncation: `D.toSimpleGraphInclusive ≤ G` holds
if and only if `D.loopless ≤ G.toDigraph`. -/
theorem toSimpleGraphInclusive_le_iff {D : Digraph V} {G : SimpleGraph V} :
    D.toSimpleGraphInclusive ≤ G ↔ D.loopless ≤ G.toDigraph :=
  ⟨fun h _ _ ⟨huv, hne⟩ ↦ h ⟨hne, .inl huv⟩,
    fun h _ _ ⟨hne, hor⟩ ↦ hor.elim (fun huv ↦ h ⟨huv, hne⟩) fun hvu ↦ (h ⟨hvu, hne.symm⟩).symm⟩

/-- Order isomorphism between simple graphs on `V` and loopless symmetric digraphs on `V`. -/
def simpleGraphOrderIso (V : Type*) :
    SimpleGraph V ≃o {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric} where
  toFun G := ⟨G.toDigraph, G.isLoopless_toDigraph, G.isSymmetric_toDigraph⟩
  invFun D := D.1.toSimpleGraphInclusive
  left_inv G := G.toSimpleGraphInclusive_toDigraph
  right_inv := by
    rintro ⟨D, hloop, hsymm⟩; ext u v
    simp only [SimpleGraph.toDigraph_adj, toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id (@hsymm _ _), fun h ↦ ⟨hloop.ne_of_adj h, .inl h⟩⟩
  map_rel_iff' := SimpleGraph.toDigraph_le_toDigraph_iff

/-- The forward map of `simpleGraphOrderIso V` sends a simple graph `G` to `G.toDigraph`. -/
@[simp] theorem simpleGraphOrderIso_apply (G : SimpleGraph V) :
    (simpleGraphOrderIso V G : Digraph V) = G.toDigraph := rfl

/-- The inverse map of `simpleGraphOrderIso V` sends a loopless symmetric digraph `D` to
`D.1.toSimpleGraphInclusive`. -/
@[simp] theorem simpleGraphOrderIso_symm_apply
    (D : {D : Digraph V // D.IsLoopless ∧ D.IsSymmetric}) :
    (simpleGraphOrderIso V).symm D = D.1.toSimpleGraphInclusive := rfl

/-- A digraph `D` is an orientation of a simple graph `G` if `D` is asymmetric (`IsOriented`) and
its inclusive underlying simple graph equals `G`. -/
def IsOrientationOf (D : Digraph V) (G : SimpleGraph V) : Prop :=
  D.IsOriented ∧ D.toSimpleGraphInclusive = G

/-- Definitional unfolding of `Digraph.IsOrientationOf`. -/
lemma isOrientationOf_def (D : Digraph V) (G : SimpleGraph V) :
    D.IsOrientationOf G = (D.IsOriented ∧ D.toSimpleGraphInclusive = G) := rfl

/-- `D` is an orientation of `G` if and only if `D.IsOriented` and
`D.toSimpleGraphInclusive = G`. -/
@[grind =] theorem isOrientationOf_iff {D : Digraph V} {G : SimpleGraph V} :
    D.IsOrientationOf G ↔ D.IsOriented ∧ D.toSimpleGraphInclusive = G := .rfl

/-- An orientation of a simple graph is an oriented (asymmetric) digraph. -/
theorem IsOrientationOf.isOriented {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) : D.IsOriented := h.1

/-- An orientation of a simple graph is loopless. -/
theorem IsOrientationOf.isLoopless {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) : D.IsLoopless := h.1.isLoopless

/-- The inclusive underlying simple graph of an orientation of `G` is `G`. -/
theorem IsOrientationOf.toSimpleGraphInclusive_eq {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) : D.toSimpleGraphInclusive = G := h.2

/-- Every edge of `G` is oriented in at least one direction in `D`. -/
theorem IsOrientationOf.adj_or_adj_of_adj {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : G.Adj u v) : D.Adj u v ∨ D.Adj v u := by
  rw [← h.2] at huv; exact huv.2

/-- Every arc of an orientation of `G` lies over an undirected edge of `G`. -/
theorem IsOrientationOf.adj_of_adj {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) {u v : V} (huv : D.Adj u v) : G.Adj u v := by
  rw [← h.2]; exact ⟨h.isLoopless.ne_of_adj huv, .inl huv⟩

/-- Boolean characterization of simple-graph orientations: `D` is an orientation of `G` if and only
if `D` and `D.reverse` are disjoint and their supremum is `G.toDigraph`. -/
theorem isOrientationOf_iff_inf_reverse_and_sup_reverse {D : Digraph V} {G : SimpleGraph V} :
    D.IsOrientationOf G ↔ D ⊓ D.reverse = ⊥ ∧ D ⊔ D.reverse = G.toDigraph := by
  rw [isOrientationOf_iff, isOriented_iff_inf_reverse_eq_bot]
  refine and_congr_right fun hdisj ↦ ?_
  have hloop : D.IsLoopless := (isOriented_iff_inf_reverse_eq_bot.mpr hdisj).isLoopless
  constructor
  · rintro rfl; ext u v
    simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ ⟨h.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm, h⟩, fun h ↦ h.2⟩
  · intro hsup; ext u v
    have huv : (D ⊔ D.reverse).Adj u v ↔ G.toDigraph.Adj u v :=
      (congrArg (fun E : Digraph V ↦ E.Adj u v) hsup).to_iff
    simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj] at huv
    simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun h ↦ huv.mp h.2, fun h ↦ ⟨h.ne, huv.mpr h⟩⟩

/-- Arc reversal preserves and reflects being an orientation of `G`. -/
@[simp] theorem isOrientationOf_reverse_iff {D : Digraph V} {G : SimpleGraph V} :
    D.reverse.IsOrientationOf G ↔ D.IsOrientationOf G := by simp [isOrientationOf_iff]

/-- The unique orientation of the empty simple graph `⊥` is the empty digraph `⊥`. -/
@[simp] theorem isOrientationOf_bot_iff {D : Digraph V} : D.IsOrientationOf ⊥ ↔ D = ⊥ := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse, SimpleGraph.toDigraph_bot, sup_eq_bot_iff]
  exact ⟨fun h ↦ h.2.1, fun h ↦ by subst h; simp⟩

/-- Restricting an orientation `D` of `G` to a vertex subset `S` yields an orientation of
`G.induce S`. -/
theorem IsOrientationOf.induce {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) (S : Set V) : (D.induce S).IsOrientationOf (G.induce S) := by
  refine ⟨h.1.induce S, ?_⟩; ext u v
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, induce_adj, SimpleGraph.induce_adj]
  rw [← h.2]; simp [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, Subtype.ext_iff]

/-- Nontrivial positive and negative witnesses for `IsOrientationOf` on `Fin 2`. -/
theorem exists_fin_two_isOrientationOf_and_not_isOrientationOf :
    (∃ D : Digraph (Fin 2), D.IsOrientationOf (⊤ : SimpleGraph (Fin 2))) ∧
      ∃ E : Digraph (Fin 2), ¬ E.IsOrientationOf (⊤ : SimpleGraph (Fin 2)) := by
  refine ⟨⟨⟨fun u v ↦ u < v⟩, ?_⟩, ⟨⊥, fun h ↦ ?_⟩⟩
  · rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext; simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and]; exact lt_asymm
    · ext; simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, SimpleGraph.top_adj]
      exact ⟨fun h ↦ h.elim ne_of_lt (ne_of_gt ·), lt_or_gt_of_ne⟩
  · have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := Fin.zero_ne_one
    rw [← h.2] at hadj; exact hadj.2.elim id id

end GaloisAndOrientation
end Digraph

namespace SimpleGraph

/-- Every simple graph on an arbitrary (possibly infinite) vertex type admits an orientation,
obtained by directing each edge along a well-ordering of `V`. -/
theorem exists_isOrientationOf {V : Type*} (G : SimpleGraph V) :
    ∃ D : Digraph V, D.IsOrientationOf G := by
  refine ⟨⟨fun u v ↦ G.Adj u v ∧ WellOrderingRel u v⟩, ?_⟩
  rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨by ext; exact iff_of_false (fun ⟨⟨_, h₁⟩, ⟨_, h₂⟩⟩ ↦ asymm h₁ h₂) False.elim, ?_⟩
  ext u v; simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
  refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
  · rcases h with ⟨hadj, _⟩ | ⟨hadj, _⟩; exacts [hadj, hadj.symm]
  · rcases trichotomous_of WellOrderingRel u v with huv | rfl | hvu
    exacts [.inl ⟨hadj, huv⟩, (G.loopless.irrefl u hadj).elim, .inr ⟨hadj.symm, hvu⟩]

end SimpleGraph

namespace Digraph
section GraphOrientationBridge
variable {V : Type*}

/-- The digraph orientation associated to a multigraph orientation of `Graph.ofSimpleGraph G`. -/
def ofGraphOrientation {G : SimpleGraph V} (o : (Graph.ofSimpleGraph G).Orientation) :
    Digraph V where
  Adj u v := ∃ h : G.Adj u v,
    (o.tail ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = u ∧
      (o.head ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = v

/-- Definitional unfolding of `Digraph.ofGraphOrientation`. -/
lemma ofGraphOrientation_def {G : SimpleGraph V} (o : (Graph.ofSimpleGraph G).Orientation) :
    ofGraphOrientation o =
      ⟨fun u v ↦ ∃ h : G.Adj u v,
        (o.tail ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = u ∧
          (o.head ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = v⟩ := rfl

/-- Adjacency characterization for `Digraph.ofGraphOrientation`. -/
@[simp, grind =] theorem ofGraphOrientation_adj {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) (u v : V) :
    (ofGraphOrientation o).Adj u v ↔
      ∃ h : G.Adj u v,
        (o.tail ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = u ∧
          (o.head ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = v := .rfl

/-- Every multigraph orientation of `Graph.ofSimpleGraph G` defines a digraph orientation of `G`. -/
theorem isOrientationOf_ofGraphOrientation {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) : (ofGraphOrientation o).IsOrientationOf G := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v; simp only [inf_adj, reverse_adj, ofGraphOrientation_adj, bot_adj, iff_false, not_and]
    rintro ⟨huv, htu, _⟩ ⟨hvu, htv, _⟩
    have hedge : (⟨s(v, u), (G.mem_edgeSet).mpr hvu⟩ : (Graph.ofSimpleGraph G).edgeSet) =
        ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩ := Subtype.ext Sym2.eq_swap
    rw [hedge] at htv; exact huv.ne (htu.symm.trans htv)
  · ext u v; simp only [sup_adj, reverse_adj, ofGraphOrientation_adj, SimpleGraph.toDigraph_adj]
    refine ⟨fun h ↦ h.elim (fun ⟨huv, _⟩ ↦ huv) (fun ⟨hvu, _⟩ ↦ hvu.symm), fun huv ↦ ?_⟩
    let e : (Graph.ofSimpleGraph G).edgeSet := ⟨s(u, v), (G.mem_edgeSet).mpr huv⟩
    rcases Sym2.eq_iff.mp (o.isLink e).1.symm with ⟨htu, hhv⟩ | ⟨htv, hhu⟩
    · exact .inl ⟨huv, htu, hhv⟩
    · have hedge : (⟨s(v, u), (G.mem_edgeSet).mpr huv.symm⟩ : (Graph.ofSimpleGraph G).edgeSet) =
          e := Subtype.ext Sym2.eq_swap
      exact .inr ⟨huv.symm, hedge.symm ▸ htv, hedge.symm ▸ hhu⟩

/-- Canonical bijection between digraph orientations of a simple graph `G` and multigraph
orientations of `Graph.ofSimpleGraph G`. -/
noncomputable def orientationEquivGraphOrientation (G : SimpleGraph V) :
    {D : Digraph V // D.IsOrientationOf G} ≃ (Graph.ofSimpleGraph G).Orientation := by
  classical
  refine
    { toFun := fun D ↦
        { tail := fun e ↦
            ⟨if D.1.Adj (Quot.out e.1).1 (Quot.out e.1).2
              then (Quot.out e.1).1 else (Quot.out e.1).2, Set.mem_univ _⟩
          head := fun e ↦
            ⟨if D.1.Adj (Quot.out e.1).1 (Quot.out e.1).2
              then (Quot.out e.1).2 else (Quot.out e.1).1, Set.mem_univ _⟩
          isLink := fun e ↦ by
            have hmk : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
            split_ifs; exacts [⟨hmk.symm, e.2⟩, ⟨hmk.symm.trans Sym2.eq_swap, e.2⟩] }
      invFun := fun o ↦ ⟨ofGraphOrientation o, isOrientationOf_ofGraphOrientation o⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨D, hD⟩; ext u v; simp only [ofGraphOrientation_adj]
    set p : V × V := Quot.out s(u, v)
    have hp_eq : s(p.1, p.2) = s(u, v) := Quot.out_eq s(u, v)
    refine ⟨?_, fun huv ↦ ⟨hD.adj_of_adj huv, ?_⟩⟩
    · rintro ⟨huv, htail, hhead⟩
      change (if D.Adj p.1 p.2 then p.1 else p.2) = u at htail
      change (if D.Adj p.1 p.2 then p.2 else p.1) = v at hhead
      split_ifs at htail hhead with hout
      · exact htail ▸ hhead ▸ hout
      · have hadjG : G.Adj p.1 p.2 := (G.mem_edgeSet).mp (hp_eq.symm ▸ (G.mem_edgeSet).mpr huv)
        exact htail ▸ hhead ▸ (hD.adj_or_adj_of_adj hadjG).resolve_left hout
    · rcases Sym2.eq_iff.mp hp_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; simp [huv]
      · rw [h1, h2]; simp [hD.isOriented.not_adj_symm huv]
  · intro o; apply Graph.Orientation.ext; intro e; apply Subtype.ext
    dsimp only [ofGraphOrientation_adj]
    have hmk : s((Quot.out e.1).1, (Quot.out e.1).2) = e.1 := Quot.out_eq e.1
    have hadjG : G.Adj (Quot.out e.1).1 (Quot.out e.1).2 := (G.mem_edgeSet).mp (hmk.symm ▸ e.2)
    have hedge : (⟨s((Quot.out e.1).1, (Quot.out e.1).2), (G.mem_edgeSet).mpr hadjG⟩ :
        (Graph.ofSimpleGraph G).edgeSet) = e := Subtype.ext hmk
    split_ifs with hex
    · rcases hex with ⟨_, htail, _⟩; simpa [hedge] using htail.symm
    · rcases Sym2.eq_iff.mp ((o.isLink e).1.symm.trans hmk.symm) with ⟨ht, hh⟩ | ⟨ht, _⟩
      · exact (hex ⟨hadjG, by simpa [hedge] using ht, by simpa [hedge] using hh⟩).elim
      · exact ht.symm

/-- The inverse of `orientationEquivGraphOrientation G` sends a multigraph orientation `o` to
`ofGraphOrientation o`. -/
@[simp] theorem orientationEquivGraphOrientation_symm_apply {G : SimpleGraph V}
    (o : (Graph.ofSimpleGraph G).Orientation) :
    ((orientationEquivGraphOrientation G).symm o : Digraph V) = ofGraphOrientation o := rfl

/-- Under `orientationEquivGraphOrientation`, an arc `(u, v)` in `D` corresponds to `u` being the
chosen tail and `v` the chosen head of `s(u, v)`. -/
theorem adj_iff_orientationEquivGraphOrientation_tail_head {G : SimpleGraph V}
    (D : {D : Digraph V // D.IsOrientationOf G}) (u v : V) :
    D.1.Adj u v ↔
      ∃ h : G.Adj u v,
        ((orientationEquivGraphOrientation G D).tail ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = u ∧
          ((orientationEquivGraphOrientation G D).head ⟨s(u, v), (G.mem_edgeSet).mpr h⟩).1 = v := by
  conv_lhs => rw [← (orientationEquivGraphOrientation G).symm_apply_apply D]
  rfl

end GraphOrientationBridge

section NeighborhoodsAndDegrees
variable {V : Type*}

/-- The out-neighborhood `{w | D.Adj v w}` of a vertex `v` in a digraph `D`. -/
def outNeighborSet (D : Digraph V) (v : V) : Set V := {w | D.Adj v w}

/-- Definitional unfolding of `Digraph.outNeighborSet`. -/
lemma outNeighborSet_def (D : Digraph V) (v : V) : D.outNeighborSet v = {w | D.Adj v w} := rfl

/-- Membership characterization for `Digraph.outNeighborSet`. -/
@[simp, grind =] theorem mem_outNeighborSet_iff {D : Digraph V} {v w : V} :
    w ∈ D.outNeighborSet v ↔ D.Adj v w := .rfl

/-- Every vertex has empty out-neighborhood in the empty digraph `⊥`. -/
@[simp] theorem outNeighborSet_bot (v : V) : (⊥ : Digraph V).outNeighborSet v = ∅ := rfl

/-- The in-neighborhood `{u | D.Adj u v}` of a vertex `v` in a digraph `D`. -/
def inNeighborSet (D : Digraph V) (v : V) : Set V := {u | D.Adj u v}

/-- Definitional unfolding of `Digraph.inNeighborSet`. -/
lemma inNeighborSet_def (D : Digraph V) (v : V) : D.inNeighborSet v = {u | D.Adj u v} := rfl

/-- Membership characterization for `Digraph.inNeighborSet`. -/
@[simp, grind =] theorem mem_inNeighborSet_iff {D : Digraph V} {u v : V} :
    u ∈ D.inNeighborSet v ↔ D.Adj u v := .rfl

/-- Every vertex has empty in-neighborhood in the empty digraph `⊥`. -/
@[simp] theorem inNeighborSet_bot (v : V) : (⊥ : Digraph V).inNeighborSet v = ∅ := rfl

/-- The out-neighborhood of `v` in `D.reverse` equals its in-neighborhood in `D`. -/
@[simp] theorem outNeighborSet_reverse (D : Digraph V) (v : V) :
    D.reverse.outNeighborSet v = D.inNeighborSet v := rfl

/-- The in-neighborhood of `v` in `D.reverse` equals its out-neighborhood in `D`. -/
@[simp] theorem inNeighborSet_reverse (D : Digraph V) (v : V) :
    D.reverse.inNeighborSet v = D.outNeighborSet v := rfl

/-- The set of directed arcs `{(u, v) | D.Adj u v}` of a digraph `D`. -/
def arcSet (D : Digraph V) : Set (V × V) := {p | D.Adj p.1 p.2}

/-- Definitional unfolding of `Digraph.arcSet`. -/
lemma arcSet_def (D : Digraph V) : D.arcSet = {p | D.Adj p.1 p.2} := rfl

/-- Membership characterization for `Digraph.arcSet`. -/
@[simp, grind =] theorem mem_arcSet_iff {D : Digraph V} {p : V × V} :
    p ∈ D.arcSet ↔ D.Adj p.1 p.2 := .rfl

/-- The empty digraph `⊥` has empty arc set. -/
@[simp] theorem arcSet_bot : (⊥ : Digraph V).arcSet = ∅ := rfl

/-- Reversing a digraph swaps the coordinates of its arc set. -/
theorem arcSet_reverse (D : Digraph V) : D.reverse.arcSet = Prod.swap ⁻¹' D.arcSet := rfl

/-- The outdegree of a vertex `v` in a digraph `D` on a finite vertex type `V`, counting all
outgoing arcs `(v, w)` (including a self-loop `(v, v)` once when present). -/
noncomputable def outDegree [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical exact #{w : V | D.Adj v w}

/-- Definitional `Set.ncard` characterization of `Digraph.outDegree`. -/
lemma outDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v = (D.outNeighborSet v).ncard := by
  classical rw [outDegree, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- The outdegree of `v` equals the `Set.ncard` of `D.outNeighborSet v`. -/
theorem outDegree_eq_ncard [Fintype V] (D : Digraph V) (v : V) :
    D.outDegree v = (D.outNeighborSet v).ncard := outDegree_def D v

/-- On a decidable adjacency relation, `D.outDegree v` is the cardinality of `{w | D.Adj v w}`. -/
theorem outDegree_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.outDegree v = #{w : V | D.Adj v w} := by rw [outDegree]; congr

/-- The indegree of a vertex `v` in a digraph `D` on a finite vertex type `V`, counting all
incoming arcs `(u, v)` (including a self-loop `(v, v)` once when present). -/
noncomputable def inDegree [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical exact #{u : V | D.Adj u v}

/-- Definitional `Set.ncard` characterization of `Digraph.inDegree`. -/
lemma inDegree_def [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v = (D.inNeighborSet v).ncard := by
  classical rw [inDegree, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- The indegree of `v` equals the `Set.ncard` of `D.inNeighborSet v`. -/
theorem inDegree_eq_ncard [Fintype V] (D : Digraph V) (v : V) :
    D.inDegree v = (D.inNeighborSet v).ncard := inDegree_def D v

/-- On a decidable adjacency relation, `D.inDegree v` is the cardinality of `{u | D.Adj u v}`. -/
theorem inDegree_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.inDegree v = #{u : V | D.Adj u v} := by rw [inDegree]; congr

/-- Every vertex has outdegree `0` in the empty digraph `⊥`. -/
@[simp] theorem outDegree_bot [Fintype V] (v : V) : (⊥ : Digraph V).outDegree v = 0 := by
  simp [outDegree_def]

/-- Every vertex has outdegree `Fintype.card V` in the complete digraph `⊤`. -/
@[simp] theorem outDegree_top [Fintype V] (v : V) :
    (⊤ : Digraph V).outDegree v = Fintype.card V := by rw [outDegree_eq_card_filter]; simp

/-- The outdegree of `v` in `D.reverse` equals its indegree in `D`. -/
@[simp] theorem outDegree_reverse [Fintype V] (D : Digraph V) (v : V) :
    D.reverse.outDegree v = D.inDegree v := by
  rw [outDegree_def, inDegree_def, outNeighborSet_reverse]

/-- Outdegree is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem outDegree_mono [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    D₁.outDegree v ≤ D₂.outDegree v := by
  rw [outDegree_def, outDegree_def]; exact Set.ncard_le_ncard (fun _ hw ↦ h hw) (Set.toFinite _)

/-- A vertex has positive outdegree if and only if it has at least one outgoing arc. -/
theorem outDegree_pos_iff [Fintype V] {D : Digraph V} {v : V} :
    0 < D.outDegree v ↔ ∃ w, D.Adj v w := by rw [outDegree_def, Set.ncard_pos (Set.toFinite _)]; rfl

/-- A vertex has outdegree zero if and only if no arc leaves it. -/
theorem outDegree_eq_zero_iff [Fintype V] {D : Digraph V} {v : V} :
    D.outDegree v = 0 ↔ ∀ w, ¬ D.Adj v w := by
  rw [outDegree_def, Set.ncard_eq_zero (s := D.outNeighborSet v) (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]; rfl

/-- Every vertex has indegree `0` in the empty digraph `⊥`. -/
@[simp] theorem inDegree_bot [Fintype V] (v : V) : (⊥ : Digraph V).inDegree v = 0 := by
  simp [inDegree_def]

/-- Every vertex has indegree `Fintype.card V` in the complete digraph `⊤`. -/
@[simp] theorem inDegree_top [Fintype V] (v : V) :
    (⊤ : Digraph V).inDegree v = Fintype.card V := by rw [inDegree_eq_card_filter]; simp

/-- The indegree of `v` in `D.reverse` equals its outdegree in `D`. -/
@[simp] theorem inDegree_reverse [Fintype V] (D : Digraph V) (v : V) :
    D.reverse.inDegree v = D.outDegree v := by
  rw [inDegree_def, outDegree_def, inNeighborSet_reverse]

/-- Indegree is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem inDegree_mono [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) (v : V) :
    D₁.inDegree v ≤ D₂.inDegree v := by
  rw [inDegree_def, inDegree_def]; exact Set.ncard_le_ncard (fun _ hu ↦ h hu) (Set.toFinite _)

/-- A vertex has positive indegree if and only if it has at least one incoming arc. -/
theorem inDegree_pos_iff [Fintype V] {D : Digraph V} {v : V} :
    0 < D.inDegree v ↔ ∃ u, D.Adj u v := by rw [inDegree_def, Set.ncard_pos (Set.toFinite _)]; rfl

/-- A vertex has indegree zero if and only if no arc enters it. -/
theorem inDegree_eq_zero_iff [Fintype V] {D : Digraph V} {v : V} :
    D.inDegree v = 0 ↔ ∀ u, ¬ D.Adj u v := by
  rw [inDegree_def, Set.ncard_eq_zero (s := D.inNeighborSet v) (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]; rfl

/-- The total number of directed arcs of a digraph `D` on a finite vertex type `V` (loops
included). -/
noncomputable def arcCount [Fintype V] (D : Digraph V) : ℕ := by
  classical exact #{p : V × V | D.Adj p.1 p.2}

/-- Definitional `Set.ncard` characterization of `Digraph.arcCount`. -/
lemma arcCount_def [Fintype V] (D : Digraph V) : D.arcCount = D.arcSet.ncard := by
  classical rw [arcCount, ← Set.ncard_coe_finset]; congr 1; ext; simp

/-- `D.arcCount` equals the `Set.ncard` of `D.arcSet`. -/
theorem arcCount_eq_ncard [Fintype V] (D : Digraph V) : D.arcCount = D.arcSet.ncard :=
  arcCount_def D

/-- On a decidable adjacency relation, `D.arcCount` is `#{p : V × V | D.Adj p.1 p.2}`. -/
theorem arcCount_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    D.arcCount = #{p : V × V | D.Adj p.1 p.2} := by rw [arcCount]; congr

/-- `D.arcCount` agrees with the cardinality of `TauCeti`'s total arrow type `Σ u v, D.AdjHom u v`.
-/
theorem arcCount_eq_card_sigmaAdjHom [Fintype V] (D : Digraph V) :
    D.arcCount = Nat.card (Σ u v, D.AdjHom u v) := by
  rw [arcCount_def, ← Nat.card_coe_set_eq]; exact Nat.card_congr (sigmaAdjHomEquiv D).symm

/-- The empty digraph `⊥` has `0` arcs. -/
@[simp] theorem arcCount_bot [Fintype V] : (⊥ : Digraph V).arcCount = 0 := by simp [arcCount_def]

/-- The complete digraph `⊤` on `V` has `Fintype.card V * Fintype.card V` arcs (including loops).
-/
@[simp] theorem arcCount_top [Fintype V] :
    (⊤ : Digraph V).arcCount = Fintype.card V * Fintype.card V := by
  rw [arcCount_eq_card_filter]; simp [Fintype.card_prod]

/-- Reversing all arcs preserves the total arc count. -/
@[simp] theorem arcCount_reverse [Fintype V] (D : Digraph V) : D.reverse.arcCount = D.arcCount := by
  classical rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
  exact Finset.card_bij (fun p _ ↦ p.swap) (fun p hp ↦ by simpa using hp)
    (fun _ _ _ _ h ↦ Prod.swap_injective h) (fun p hp ↦ ⟨p.swap, by simpa using hp, by simp⟩)

/-- Arc count is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem arcCount_mono [Fintype V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.arcCount ≤ D₂.arcCount := by
  rw [arcCount_def, arcCount_def]; exact Set.ncard_le_ncard (fun _ hp ↦ h hp) (Set.toFinite _)

/-- Modularity of arc counts under union and intersection of digraphs. -/
theorem arcCount_sup_add_arcCount_inf [Fintype V] (D₁ D₂ : Digraph V) :
    (D₁ ⊔ D₂).arcCount + (D₁ ⊓ D₂).arcCount = D₁.arcCount + D₂.arcCount := by
  simp_rw [arcCount_def]
  exact Set.ncard_union_add_ncard_inter D₁.arcSet D₂.arcSet (Set.toFinite _) (Set.toFinite _)

/-- Additivity of arc counts on arc-disjoint digraphs. -/
theorem arcCount_sup_of_disjoint [Fintype V] {D₁ D₂ : Digraph V} (h : Disjoint D₁ D₂) :
    (D₁ ⊔ D₂).arcCount = D₁.arcCount + D₂.arcCount := by
  simpa [disjoint_iff.mp h] using arcCount_sup_add_arcCount_inf D₁ D₂

/-- A finite digraph has zero arcs if and only if it is the empty digraph `⊥`. -/
theorem arcCount_eq_zero_iff [Fintype V] {D : Digraph V} : D.arcCount = 0 ↔ D = ⊥ := by
  rw [arcCount_def, Set.ncard_eq_zero (s := D.arcSet) (Set.toFinite _),
    Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ Digraph.ext (funext₂ fun u v ↦ propext (iff_of_false (h (u, v)) id)),
    by rintro rfl _ hp; exact hp⟩

/-- A finite digraph has positive arc count if and only if it contains at least one arc. -/
theorem arcCount_pos_iff [Fintype V] {D : Digraph V} : 0 < D.arcCount ↔ ∃ u v, D.Adj u v := by
  rw [arcCount_def, Set.ncard_pos (Set.toFinite _)]
  exact ⟨fun ⟨⟨u, v⟩, h⟩ ↦ ⟨u, v, h⟩, fun ⟨u, v, h⟩ ↦ ⟨(u, v), h⟩⟩

/-- **Directed handshaking (outdegrees)**: summing `D.outDegree` over all vertices equals
`D.arcCount`. -/
theorem sum_outDegree_eq_arcCount [Fintype V] (D : Digraph V) :
    ∑ v, D.outDegree v = D.arcCount := by
  classical simp_rw [outDegree_eq_card_filter, arcCount_eq_card_filter]; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
    (fun p hp ↦ by simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp; simpa using hp)
    (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
    (fun p hp ↦ ⟨⟨p.1, p.2⟩, by simp only [mem_filter, mem_univ, true_and] at hp; simpa using hp,
      rfl⟩)

/-- **Directed handshaking (indegrees)**: summing `D.inDegree` over all vertices equals
`D.arcCount`. -/
theorem sum_inDegree_eq_arcCount [Fintype V] (D : Digraph V) :
    ∑ v, D.inDegree v = D.arcCount := by
  simpa [outDegree_reverse, arcCount_reverse] using sum_outDegree_eq_arcCount D.reverse

/-- **Directed handshaking balance**: total outdegree equals total indegree on any finite digraph.
-/
theorem sum_outDegree_eq_sum_inDegree [Fintype V] (D : Digraph V) :
    ∑ v, D.outDegree v = ∑ v, D.inDegree v := by
  rw [sum_outDegree_eq_arcCount, sum_inDegree_eq_arcCount]

/-- At every vertex of an orientation `D` of `G`, outdegree plus indegree equals `G.degree v`. -/
theorem IsOrientationOf.outDegree_add_inDegree [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) (v : V) :
    D.outDegree v + D.inDegree v = G.degree v := by
  classical
  rw [outDegree_eq_card_filter, inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (univ.filter fun w ↦ D.Adj v w) (univ.filter fun u ↦ D.Adj u v) :=
    Finset.disjoint_filter.mpr fun _ _ hvw hwv ↦ h.isOriented.not_adj_symm hvw hwv
  rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext w
  simp only [mem_union, mem_filter, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
  exact ⟨fun hw ↦ hw.elim h.adj_of_adj fun hwv ↦ (h.adj_of_adj hwv).symm, h.adj_or_adj_of_adj⟩

/-- Every orientation `D` of a finite simple graph `G` has `#G.edgeFinset` directed arcs. -/
theorem IsOrientationOf.arcCount_eq_card_edgeFinset [Fintype V] {D : Digraph V} {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : D.IsOrientationOf G) :
    D.arcCount = #G.edgeFinset := by
  have hsum : ∑ v, G.degree v = 2 * D.arcCount := by
    calc
      ∑ v, G.degree v = ∑ v, (D.outDegree v + D.inDegree v) :=
        Finset.sum_congr rfl fun v _ ↦ (h.outDegree_add_inDegree v).symm
      _ = ∑ v, D.outDegree v + ∑ v, D.inDegree v := Finset.sum_add_distrib
      _ = D.arcCount + D.arcCount := by rw [sum_outDegree_eq_arcCount, sum_inDegree_eq_arcCount]
      _ = 2 * D.arcCount := (two_mul D.arcCount).symm
  have handshake := G.sum_degrees_eq_twice_card_edges
  omega

/-- Under `ofGraphOrientation`, the digraph indegree of `v` agrees with `TauCeti`'s multigraph
orientation indegree. -/
theorem inDegree_ofGraphOrientation [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : (Graph.ofSimpleGraph G).Orientation) (v : V) :
    (ofGraphOrientation o).inDegree v =
      @Graph.Orientation.indegree V (Sym2 V) (Graph.ofSimpleGraph G)
        (inferInstanceAs (Fintype G.edgeSet)) o ⟨v, Set.mem_univ v⟩ := by
  classical
  let hE : Fintype (Graph.ofSimpleGraph G).edgeSet := inferInstanceAs (Fintype G.edgeSet)
  let v' : (Graph.ofSimpleGraph G).vertexSet := ⟨v, Set.mem_univ v⟩
  change (ofGraphOrientation o).inDegree v =
    @Graph.Orientation.indegree V (Sym2 V) (Graph.ofSimpleGraph G) hE o v'
  rw [inDegree_eq_card_filter,
    @Graph.Orientation.indegree_def V (Sym2 V) (Graph.ofSimpleGraph G) hE _ o v']
  refine Finset.card_bij
    (fun u hu ↦ ⟨s(u, v), (G.mem_edgeSet).mpr ((mem_filter.mp hu).2).1⟩)
    (fun u hu ↦ by
      rcases (mem_filter.mp hu).2 with ⟨_, _, hhead⟩
      simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff]; exact hhead)
    (fun u₁ hu₁ u₂ hu₂ heq ↦ by
      rcases (mem_filter.mp hu₁).2 with ⟨_, htail₁, _⟩
      rcases (mem_filter.mp hu₂).2 with ⟨_, htail₂, _⟩
      exact htail₁.symm.trans ((congrArg (fun e ↦ (o.tail e).1) heq).trans htail₂))
    (fun e he ↦ by
      have hhead : (o.head e).1 = v := Subtype.ext_iff.mp (mem_filter.mp he).2
      let u := (o.tail e).1
      have hlink := (Graph.ofSimpleGraph_isLink G e.1 u (o.head e).1).mp (o.isLink e)
      have he_eq : e.1 = s(u, v) := hlink.1.trans (by rw [hhead])
      have hadj : G.Adj u v := (G.mem_edgeSet).mp (he_eq ▸ e.2)
      have hedge : (⟨s(u, v), (G.mem_edgeSet).mpr hadj⟩ : (Graph.ofSimpleGraph G).edgeSet) = e :=
        Subtype.ext he_eq.symm
      exact ⟨u, mem_filter.mpr ⟨mem_univ u, hadj, by simp [hedge, u], by simp [hedge, hhead]⟩,
        hedge⟩)

/-- Under `ofGraphOrientation`, the digraph outdegree of `v` agrees with `TauCeti`'s multigraph
orientation outdegree. -/
theorem outDegree_ofGraphOrientation [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (o : (Graph.ofSimpleGraph G).Orientation) (v : V) :
    (ofGraphOrientation o).outDegree v =
      @Graph.Orientation.outdegree V (Sym2 V) (Graph.ofSimpleGraph G)
        (inferInstanceAs (Fintype G.edgeSet)) o ⟨v, Set.mem_univ v⟩ := by
  have hswap {x y : V} (h : G.Adj x y) :
      (⟨s(y, x), (G.mem_edgeSet).mpr h.symm⟩ : (Graph.ofSimpleGraph G).edgeSet) =
        ⟨s(x, y), (G.mem_edgeSet).mpr h⟩ := Subtype.ext Sym2.eq_swap
  have hrev : (ofGraphOrientation o).reverse = ofGraphOrientation o.reverse := by
    ext u w; simp only [reverse_adj, ofGraphOrientation_adj]
    exact ⟨fun ⟨h, ht, hh⟩ ↦ ⟨h.symm, by simpa [hswap h] using hh, by simpa [hswap h] using ht⟩,
      fun ⟨h, ht, hh⟩ ↦ ⟨h.symm, by simpa [hswap h] using hh, by simpa [hswap h] using ht⟩⟩
  let hE : Fintype (Graph.ofSimpleGraph G).edgeSet := inferInstanceAs (Fintype G.edgeSet)
  let v' : (Graph.ofSimpleGraph G).vertexSet := ⟨v, Set.mem_univ v⟩
  calc
    (ofGraphOrientation o).outDegree v = (ofGraphOrientation o).reverse.inDegree v := rfl
    _ = (ofGraphOrientation o.reverse).inDegree v := by rw [hrev]
    _ = @Graph.Orientation.indegree V (Sym2 V) (Graph.ofSimpleGraph G) hE o.reverse v' :=
      inDegree_ofGraphOrientation o.reverse v
    _ = @Graph.Orientation.outdegree V (Sym2 V) (Graph.ofSimpleGraph G) hE o v' :=
      @Graph.Orientation.indegree_reverse V (Sym2 V) (Graph.ofSimpleGraph G) hE o v'

end NeighborhoodsAndDegrees
end Digraph

namespace SimpleGraph
section Hakimi
variable {V : Type*} [Fintype V]

/-- **Hakimi's theorem (indegree form)**: a finite simple graph `G` admits a digraph orientation
`D` with prescribed indegrees `D.inDegree v = d v` if and only if `∑ v, d v = #G.edgeFinset` and
every vertex subset `S` satisfies `#(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, d v`. -/
theorem exists_isOrientationOf_inDegree_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.inDegree v = d v) ↔
      ∑ v, d v = #G.edgeFinset ∧
        ∀ S : Finset V, #(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, d v := by
  classical
  constructor
  · rintro ⟨D, hD, hd⟩
    refine ⟨?_, fun S ↦ ?_⟩
    · calc
        ∑ v, d v = ∑ v, D.inDegree v := Finset.sum_congr rfl fun v _ ↦ (hd v).symm
        _ = D.arcCount := D.sum_inDegree_eq_arcCount
        _ = #G.edgeFinset := hD.arcCount_eq_card_edgeFinset
    · have hDS := hD.induce (S : Set V)
      calc
        #(G.induce (S : Set V)).edgeFinset
            = (D.induce (S : Set V)).arcCount := hDS.arcCount_eq_card_edgeFinset.symm
        _ = ∑ v : (S : Set V), (D.induce (S : Set V)).inDegree v :=
          (D.induce (S : Set V)).sum_inDegree_eq_arcCount.symm
        _ ≤ ∑ v : (S : Set V), D.inDegree v.1 := Finset.sum_le_sum fun v _ ↦ by
          rw [Digraph.inDegree_def, Digraph.inDegree_def]
          refine (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le ?_
          exact Set.ncard_le_ncard (by rintro _ ⟨u, hu, rfl⟩; exact Digraph.induce_adj.mp hu)
            (Set.toFinite _)
        _ = ∑ v ∈ S, D.inDegree v := Finset.sum_coe_sort S (fun v ↦ D.inDegree v)
        _ = ∑ v ∈ S, d v := Finset.sum_congr rfl fun v _ ↦ hd v
  · rintro ⟨hd, hsub⟩
    let hE : Fintype (Graph.ofSimpleGraph G).edgeSet := inferInstanceAs (Fintype G.edgeSet)
    let hV : Fintype (Graph.ofSimpleGraph G).vertexSet :=
      inferInstanceAs (Fintype (Set.univ : Set V))
    have hiff := @Graph.exists_orientation_indegree_eq_iff V (Sym2 V) (Graph.ofSimpleGraph G)
      hE hV (fun x ↦ d x.1)
    have h1 : @Finset.sum _ ℕ _ (@Finset.univ _ hV) (fun x ↦ d x.1) = @Fintype.card _ hE :=
      ((Equiv.Set.univ V).sum_comp d).trans (hd.trans G.card_edgeSet.symm)
    have h2 : ∀ S' : Finset (Graph.ofSimpleGraph G).vertexSet,
        #(@Graph.internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S') ≤ ∑ x ∈ S', d x.1 := by
      intro S'
      let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hsumS : ∑ v ∈ S, d v = ∑ x ∈ S', d x.1 := by simp [S]
      rw [← hsumS]; refine le_trans ?_ (hsub S)
      rw [SimpleGraph.edgeFinset_card, ← @Finset.card_univ (G.induce (S : Set V)).edgeSet]
      refine (Finset.card_bij
        (fun (e : (G.induce (S : Set V)).edgeSet) _ ↦
          (⟨Sym2.map Subtype.val e.1, by
            rcases e with ⟨e, he⟩; induction e with | h u v =>
              exact (G.mem_edgeSet).mpr ((G.induce (S : Set V)).mem_edgeSet.mp he)⟩ :
            (Graph.ofSimpleGraph G).edgeSet))
        (fun ⟨e, he⟩ _ ↦ by
          rw [@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE]
          induction e with | h u v =>
            have huv : G.Adj u.1 v.1 := (G.induce (S : Set V)).mem_edgeSet.mp he
            obtain ⟨u', hu', hu_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u.2)
            obtain ⟨v', hv', hv_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.2)
            have hu_val : u'.1 = u.1 := hu_eq
            have hv_val : v'.1 = v.1 := hv_eq
            exact ⟨u', hu', v', hv', by
              change s(u.1, v.1) = s(u'.1, v'.1) ∧ _; rw [hu_val, hv_val]
              exact ⟨rfl, (G.mem_edgeSet).mpr huv⟩⟩)
        (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h ↦
          Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h)))
        (fun e he ↦ by
          obtain ⟨x, hx, y, hy, hlink⟩ :=
            (@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S' e).mp he
          rw [Graph.ofSimpleGraph_isLink] at hlink
          have hxS : x.1 ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx)
          have hyS : y.1 ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy)
          have huv : G.Adj x.1 y.1 := (G.mem_edgeSet).mp (hlink.1 ▸ hlink.2)
          exact ⟨⟨s(⟨x.1, hxS⟩, ⟨y.1, hyS⟩), (G.induce (S : Set V)).mem_edgeSet.mpr huv⟩,
            Finset.mem_univ _, Subtype.ext hlink.1.symm⟩)).symm.le
    obtain ⟨o, ho⟩ := hiff.2 ⟨h1, h2⟩
    refine ⟨Digraph.ofGraphOrientation o, Digraph.isOrientationOf_ofGraphOrientation o, fun v ↦ ?_⟩
    rw [Digraph.inDegree_ofGraphOrientation]; exact ho ⟨v, Set.mem_univ v⟩

/-- **Hakimi's theorem (outdegree form)**: a finite simple graph `G` admits a digraph orientation
`D` with prescribed outdegrees `D.outDegree v = d v` if and only if `∑ v, d v = #G.edgeFinset` and
every vertex subset `S` satisfies `#(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, d v`. -/
theorem exists_isOrientationOf_outDegree_eq_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : V → ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v = d v) ↔
      ∑ v, d v = #G.edgeFinset ∧
        ∀ S : Finset V, #(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, d v := by
  rw [← G.exists_isOrientationOf_inDegree_eq_iff d]
  exact ⟨fun ⟨D, hD, hd⟩ ↦ ⟨D.reverse, Digraph.isOrientationOf_reverse_iff.mpr hD, hd⟩,
    fun ⟨D, hD, hd⟩ ↦ ⟨D.reverse, Digraph.isOrientationOf_reverse_iff.mpr hD, hd⟩⟩

end Hakimi
end SimpleGraph

namespace Digraph
section Morphisms
variable {V W : Type*}

/-- A digraph homomorphism from `D` to `E` is an arc-preserving map `RelHom D.Adj E.Adj`. -/
abbrev Hom (D : Digraph V) (E : Digraph W) := RelHom D.Adj E.Adj

/-- A digraph embedding from `D` to `E` is an injective arc-preserving and arc-reflecting map
`RelEmbedding D.Adj E.Adj`. -/
abbrev Embedding (D : Digraph V) (E : Digraph W) := RelEmbedding D.Adj E.Adj

/-- A digraph isomorphism between `D` and `E` is a bijective arc-preserving and arc-reflecting
equivalence `RelIso D.Adj E.Adj`. -/
abbrev Iso (D : Digraph V) (E : Digraph W) := RelIso D.Adj E.Adj

/-- View a digraph homomorphism `φ : D.Hom E` as a quiver prefunctor between `TauCeti`'s adjacency
arrow families `D.AdjHom` and `E.AdjHom`. -/
def Hom.toPrefunctor {D : Digraph V} {E : Digraph W} (φ : D.Hom E) :
    @Prefunctor V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ :=
  @Prefunctor.mk V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ φ fun e ↦ ⟨φ.map_rel e.down⟩

/-- Definitional unfolding of `Digraph.Hom.toPrefunctor`. -/
lemma Hom.toPrefunctor_def {D : Digraph V} {E : Digraph W} (φ : D.Hom E) :
    φ.toPrefunctor = @Prefunctor.mk V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ φ fun e ↦ ⟨φ.map_rel e.down⟩ := rfl

/-- The object map of `φ.toPrefunctor` coincides with `φ`. -/
@[simp] theorem Hom.toPrefunctor_obj {D : Digraph V} {E : Digraph W} (φ : D.Hom E) (v : V) :
    @Prefunctor.obj V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ φ.toPrefunctor v = φ v := rfl

/-- Push a directed walk along a digraph homomorphism `φ : D.Hom E`. -/
def Hom.mapArrowWalk {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    TauCeti.ArrowWalk E.AdjHom (φ s) (φ t) :=
  @Prefunctor.mapPath V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ φ.toPrefunctor s t p

/-- Definitional unfolding of `Digraph.Hom.mapArrowWalk`. -/
lemma Hom.mapArrowWalk_def {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    φ.mapArrowWalk p = @Prefunctor.mapPath V ⟨D.AdjHom⟩ W ⟨E.AdjHom⟩ φ.toPrefunctor s t p := rfl

/-- Pushing a directed walk along a digraph homomorphism preserves its length. -/
@[simp] theorem Hom.length_mapArrowWalk {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (φ.mapArrowWalk p).length = p.length :=
  @Prefunctor.length_mapPath V W ⟨D.AdjHom⟩ ⟨E.AdjHom⟩ φ.toPrefunctor s t p

/-- Pushing a directed walk along a digraph homomorphism maps its vertex list by `φ`. -/
@[simp] theorem Hom.vertices_mapArrowWalk {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (φ.mapArrowWalk p).vertices = p.vertices.map φ :=
  @Prefunctor.vertices_mapPath V W ⟨D.AdjHom⟩ ⟨E.AdjHom⟩ φ.toPrefunctor s t p

/-- Digraph isomorphisms preserve and reflect looplessness. -/
theorem Iso.isLoopless_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsLoopless ↔ E.IsLoopless := by
  refine ⟨fun h w hw ↦ ?_, fun h v hv ↦ h (φ v) (φ.map_rel_iff.mpr hv)⟩
  obtain ⟨v, rfl⟩ := φ.surjective w; exact h v (φ.map_rel_iff.mp hw)

/-- Digraph isomorphisms preserve and reflect asymmetry (`IsOriented`). -/
theorem Iso.isOriented_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsOriented ↔ E.IsOriented := by
  refine ⟨fun h x y hxy hyx ↦ ?_,
    fun h u v huv hvu ↦ h (φ.map_rel_iff.mpr huv) (φ.map_rel_iff.mpr hvu)⟩
  obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
  exact h (φ.map_rel_iff.mp hxy) (φ.map_rel_iff.mp hyx)

/-- Digraph isomorphisms preserve vertex outdegrees on finite vertex types. -/
theorem Iso.outDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : E.outDegree (φ v) = D.outDegree v := by
  rw [outDegree_def, outDegree_def, ← Set.ncard_image_of_injective _ φ.injective]; congr 1; ext w
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- Digraph isomorphisms preserve vertex indegrees on finite vertex types. -/
theorem Iso.inDegree_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (v : V) : E.inDegree (φ v) = D.inDegree v := by
  rw [inDegree_def, inDegree_def, ← Set.ncard_image_of_injective _ φ.injective]; congr 1; ext w
  refine ⟨fun hw ↦ ?_, fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- Digraph isomorphisms preserve total arc counts on finite vertex types. -/
theorem Iso.arcCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.arcCount = D.arcCount := by
  rw [← sum_outDegree_eq_arcCount, ← sum_outDegree_eq_arcCount,
    ← φ.toEquiv.sum_comp (fun w ↦ E.outDegree w)]
  exact Finset.sum_congr rfl fun v _ ↦ φ.outDegree_eq v

end Morphisms
end Digraph
