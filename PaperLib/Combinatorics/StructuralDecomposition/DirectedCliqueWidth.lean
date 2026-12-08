module

public import Mathlib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.StructuralDecomposition.CliqueWidth

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
# Directed Clique-Width of Digraphs

This module develops Courcelle and Olariu's directed clique-width theory on `Digraph V` under
standard Lean axioms:

1. **Loopless digraphs, isomorphisms, and underlying simple graphs**: `PaperLib.Digraph.IsLoopless`,
   `PaperLib.Digraph.DigraphIso`, `PaperLib.Digraph.ofSimpleGraph`, and
   `PaperLib.Digraph.underlyingSimpleGraph`.
2. **Directed `k`-expressions and directed clique-width**: `PaperLib.Digraph.DirCwExpr`,
   `PaperLib.Digraph.HasDirectedCliqueWidth`, and `PaperLib.Digraph.directedCliqueWidth`, together
   with monotonicity, isomorphism invariance, finite upper bounds `directedCliqueWidth D ≤ card V`
   on loopless digraphs, bridges with undirected `SimpleGraph.cliqueWidth`, and positive/negative
   sharpness theorems.
3. **Courcelle–Olariu treewidth-to-clique-width bounds**: for every finite loopless digraph `D`
   whose underlying simple graph has treewidth at most `k`, `D` has directed clique-width at most
   `4 ^ (k + 1) + 1` (`PaperLib.Digraph.IsLoopless.hasDirectedCliqueWidth_of_hasTreewidthLe` and
   `PaperLib.Digraph.IsLoopless.directedCliqueWidth_le_four_pow_treewidth_add_one`), and for every
   finite simple graph `G`, `G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1`
   (`PaperLib.Digraph.cliqueWidth_le_two_pow_treewidth_add_one`).

## Main definitions

* `PaperLib.Digraph.IsLoopless`: looplessness predicate `∀ v, ¬ D.Adj v v` on `Digraph V`.
* `PaperLib.Digraph.DigraphIso`: bundled isomorphism of digraphs.
* `PaperLib.Digraph.ofSimpleGraph`, `PaperLib.Digraph.underlyingSimpleGraph`: canonical symmetric
  digraph of a simple graph and underlying simple graph of a digraph.
* `PaperLib.Digraph.DirCwExpr`: algebraic `k`-expressions for loopless directed graphs.
* `PaperLib.Digraph.HasDirectedCliqueWidth`, `PaperLib.Digraph.directedCliqueWidth`: directed
  clique-width predicates and invariant on `Digraph V`.
* `PaperLib.Digraph.singleArcDigraph`: canonical two-vertex single-arc digraph.

## Main results

* `PaperLib.Digraph.HasDirectedCliqueWidth.isLoopless`,
  `PaperLib.Digraph.not_hasDirectedCliqueWidth_of_not_isLoopless`: every constructible digraph is
  loopless, and any digraph with a self-loop admits no directed `k`-expression.
* `PaperLib.Digraph.IsLoopless.hasDirectedCliqueWidth_card`,
  `PaperLib.Digraph.IsLoopless.directedCliqueWidth_le_card`: every finite loopless digraph on `V`
  has directed clique-width at most `Nat.card V`.
* `PaperLib.Digraph.directedCliqueWidth_ofSimpleGraph`: the directed clique-width of the symmetric
  digraph of `G : SimpleGraph V` equals `G.cliqueWidth`.
* `PaperLib.Digraph.directedCliqueWidth_singleArcDigraph`: the single-arc digraph on `Fin 2` has
  directed clique-width `2`.
* `PaperLib.Digraph.IsLoopless.directedCliqueWidth_le_four_pow_treewidth_add_one`,
  `PaperLib.Digraph.cliqueWidth_le_two_pow_treewidth_add_one`: Courcelle and Olariu's upper bounds
  on directed and undirected clique-width in terms of treewidth.

## References

* B. Courcelle and S. Olariu, *Upper bounds to the clique width of graphs*, Discrete Applied
  Mathematics 101 (2000), no. 1–3, 77–114, `doi:10.1016/S0166-218X(99)00184-5`.
* B. Courcelle and J. Engelfriet, *Graph Structure and Monadic Second-Order Logic: A
  Language-Theoretical Approach*, Encyclopedia of Mathematics and its Applications, vol. 138,
  Cambridge University Press, 2012, ISBN `978-0-521-89833-1`.
-/

public section

open Function

namespace PaperLib.Digraph

section Basic

variable {V W U : Type*}

/-- A digraph `D` is *loopless* if no vertex has a self-loop `D.Adj v v`. -/
def IsLoopless (D : Digraph V) : Prop :=
  ∀ v : V, ¬ D.Adj v v

/-- Characterization of `PaperLib.Digraph.IsLoopless`. -/
theorem isLoopless_iff {D : Digraph V} :
    IsLoopless D ↔ ∀ v : V, ¬ D.Adj v v := by rfl

/-- The empty digraph `⊥` is loopless. -/
@[simp] theorem isLoopless_bot : IsLoopless (⊥ : Digraph V) := fun _ h ↦ h

/-- Distinctness of endpoints of any arc in a loopless digraph. -/
theorem IsLoopless.ne_of_adj {D : Digraph V} (hD : IsLoopless D) {u v : V} (h : D.Adj u v) :
    u ≠ v := fun huv ↦ hD u (huv ▸ h)

/-- Canonical symmetric digraph associated to a simple graph `G`. -/
def ofSimpleGraph (G : SimpleGraph V) : Digraph V where
  Adj := G.Adj

@[simp] theorem ofSimpleGraph_adj (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := by rfl

/-- The symmetric digraph of any simple graph is loopless. -/
theorem isLoopless_ofSimpleGraph (G : SimpleGraph V) : IsLoopless (ofSimpleGraph G) :=
  fun v ↦ G.loopless.irrefl v

/-- Underlying undirected simple graph of a digraph `D`, with an edge between distinct vertices
joined by an arc in either direction. -/
def underlyingSimpleGraph (D : Digraph V) : SimpleGraph V := SimpleGraph.fromRel D.Adj

/-- Adjacency in `underlyingSimpleGraph D`. -/
theorem underlyingSimpleGraph_adj {D : Digraph V} {u v : V} :
    (underlyingSimpleGraph D).Adj u v ↔ u ≠ v ∧ (D.Adj u v ∨ D.Adj v u) :=
  SimpleGraph.fromRel_adj _ _ _

/-- Recovering `G` as the underlying simple graph of `ofSimpleGraph G`. -/
@[simp] theorem underlyingSimpleGraph_ofSimpleGraph (G : SimpleGraph V) :
    underlyingSimpleGraph (ofSimpleGraph G) = G := by
  ext u v; simp only [underlyingSimpleGraph_adj, ofSimpleGraph_adj]
  exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun hvu ↦ G.adj_symm hvu), fun h ↦ ⟨G.ne_of_adj h, Or.inl h⟩⟩

/-- Bundled isomorphism between digraphs `D₁` and `D₂`. -/
@[ext]
structure DigraphIso (D₁ : Digraph V) (D₂ : Digraph W) extends V ≃ W where
  /-- Preservation and reflection of directed arcs. -/
  map_adj_iff : ∀ {x y : V}, D₂.Adj (toEquiv x) (toEquiv y) ↔ D₁.Adj x y

namespace DigraphIso

/-- Identity isomorphism of a digraph. -/
def refl (D : Digraph V) : DigraphIso D D where
  toEquiv := Equiv.refl V
  map_adj_iff := Iff.rfl

/-- Inverse of a digraph isomorphism. -/
def symm {D₁ : Digraph V} {D₂ : Digraph W} (e : DigraphIso D₁ D₂) : DigraphIso D₂ D₁ where
  toEquiv := e.toEquiv.symm
  map_adj_iff {x y} := by
    have h := e.map_adj_iff (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Composition of digraph isomorphisms. -/
def trans {D₁ : Digraph V} {D₂ : Digraph W} {D₃ : Digraph U}
    (e₁ : DigraphIso D₁ D₂) (e₂ : DigraphIso D₂ D₃) : DigraphIso D₁ D₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_adj_iff := e₂.map_adj_iff.trans e₁.map_adj_iff

/-- Looplessness is preserved across digraph isomorphisms. -/
theorem isLoopless_iff {D₁ : Digraph V} {D₂ : Digraph W} (e : DigraphIso D₁ D₂) :
    IsLoopless D₁ ↔ IsLoopless D₂ :=
  ⟨fun h w hw ↦ h (e.toEquiv.symm w) (e.symm.map_adj_iff.mpr hw),
    fun h v hv ↦ h (e.toEquiv v) (e.map_adj_iff.mpr hv)⟩

/-- Induced isomorphism on underlying simple graphs. -/
def toSimpleGraphIso {D₁ : Digraph V} {D₂ : Digraph W} (e : DigraphIso D₁ D₂) :
    underlyingSimpleGraph D₁ ≃g underlyingSimpleGraph D₂ where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp only [underlyingSimpleGraph_adj, e.toEquiv.injective.ne_iff, e.map_adj_iff]

end DigraphIso

/-- Disjoint sum of two digraphs on `V ⊕ W`. -/
def sumDigraph (D₁ : Digraph V) (D₂ : Digraph W) : Digraph (V ⊕ W) where
  Adj
    | .inl x, .inl y => D₁.Adj x y
    | .inr x, .inr y => D₂.Adj x y
    | .inl _, .inr _ => False
    | .inr _, .inl _ => False

@[simp] theorem sumDigraph_adj_inl_inl (D₁ : Digraph V) (D₂ : Digraph W) (x y : V) :
    (sumDigraph D₁ D₂).Adj (.inl x) (.inl y) ↔ D₁.Adj x y := by rfl

@[simp] theorem sumDigraph_adj_inr_inr (D₁ : Digraph V) (D₂ : Digraph W) (x y : W) :
    (sumDigraph D₁ D₂).Adj (.inr x) (.inr y) ↔ D₂.Adj x y := by rfl

@[simp] theorem sumDigraph_adj_inl_inr (D₁ : Digraph V) (D₂ : Digraph W) (x : V) (y : W) :
    ¬ (sumDigraph D₁ D₂).Adj (.inl x) (.inr y) := fun h ↦ h

@[simp] theorem sumDigraph_adj_inr_inl (D₁ : Digraph V) (D₂ : Digraph W) (x : W) (y : V) :
    ¬ (sumDigraph D₁ D₂).Adj (.inr x) (.inl y) := fun h ↦ h

/-- Congruence of `DigraphIso` under `sumDigraph`. -/
def DigraphIso.sumCongr {V₁ V₂ W₁ W₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} (e₁ : DigraphIso D₁ D₂) (e₂ : DigraphIso E₁ E₂) :
    DigraphIso (sumDigraph D₁ E₁) (sumDigraph D₂ E₂) where
  toEquiv := e₁.toEquiv.sumCongr e₂.toEquiv
  map_adj_iff {x y} := by
    rcases x with x | x <;> rcases y with y | y
    exacts [e₁.map_adj_iff, Iff.rfl, Iff.rfl, e₂.map_adj_iff]

end Basic

section DirectedCliqueWidth

/-- Algebraic directed clique-width `k`-expressions over label alphabet `Fin k`: empty digraph,
single labeled vertex, disjoint union, directed arc insertion from label `src` to distinct label
`dst`, and label renaming from `src` to `dst`. -/
inductive DirCwExpr (k : ℕ) : Type
  | empty : DirCwExpr k
  | vertex (lbl : Fin k) : DirCwExpr k
  | union (e₁ e₂ : DirCwExpr k) : DirCwExpr k
  | arc (src dst : Fin k) (hne : src ≠ dst) (e : DirCwExpr k) : DirCwExpr k
  | relabel (src dst : Fin k) (e : DirCwExpr k) : DirCwExpr k

namespace DirCwExpr

/-- Vertex type generated by a directed `k`-expression `e`. -/
@[expose, reducible]
def Vertex {k : ℕ} : DirCwExpr k → Type
  | .empty => Empty
  | .vertex _ => Unit
  | .union e₁ e₂ => Vertex e₁ ⊕ Vertex e₂
  | .arc _ _ _ e => Vertex e
  | .relabel _ _ e => Vertex e

instance instFintypeVertex {k : ℕ} : (e : DirCwExpr k) → Fintype (Vertex e)
  | .empty => inferInstanceAs (Fintype Empty)
  | .vertex _ => inferInstanceAs (Fintype Unit)
  | .union e₁ e₂ => @instFintypeSum _ _ (instFintypeVertex e₁) (instFintypeVertex e₂)
  | .arc _ _ _ e => instFintypeVertex e
  | .relabel _ _ e => instFintypeVertex e

instance instDecidableEqVertex {k : ℕ} : (e : DirCwExpr k) → DecidableEq (Vertex e)
  | .empty => inferInstanceAs (DecidableEq Empty)
  | .vertex _ => inferInstanceAs (DecidableEq Unit)
  | .union e₁ e₂ => @instDecidableEqSum _ _ (instDecidableEqVertex e₁) (instDecidableEqVertex e₂)
  | .arc _ _ _ e => instDecidableEqVertex e
  | .relabel _ _ e => instDecidableEqVertex e

/-- Final label in `Fin k` assigned to each vertex of `e.Vertex`. -/
def label {k : ℕ} : (e : DirCwExpr k) → Vertex e → Fin k
  | .empty, x => x.elim
  | .vertex l, _ => l
  | .union e₁ _, .inl x => label e₁ x
  | .union _ e₂, .inr y => label e₂ y
  | .arc _ _ _ e, x => label e x
  | .relabel src dst e, x => if label e x = src then dst else label e x

@[simp] theorem label_vertex {k : ℕ} (l : Fin k) (u : Unit) :
    label (.vertex l) u = l := by rfl

@[simp] theorem label_union_inl {k : ℕ} (e₁ e₂ : DirCwExpr k) (x : Vertex e₁) :
    label (.union e₁ e₂) (.inl x) = label e₁ x := by rfl

@[simp] theorem label_union_inr {k : ℕ} (e₁ e₂ : DirCwExpr k) (y : Vertex e₂) :
    label (.union e₁ e₂) (.inr y) = label e₂ y := by rfl

@[simp] theorem label_arc {k : ℕ} (src dst : Fin k) (hne : src ≠ dst) (e : DirCwExpr k)
    (x : Vertex e) : label (.arc src dst hne e) x = label e x := by rfl

@[simp] theorem label_relabel {k : ℕ} (src dst : Fin k) (e : DirCwExpr k) (x : Vertex e) :
    label (.relabel src dst e) x = if label e x = src then dst else label e x := by rfl

/-- Directed adjacency relation evaluated from `e : DirCwExpr k`. -/
def adjRel {k : ℕ} : (e : DirCwExpr k) → Vertex e → Vertex e → Prop
  | .empty, x, _ => x.elim
  | .vertex _, _, _ => False
  | .union e₁ _, .inl x, .inl y => adjRel e₁ x y
  | .union _ e₂, .inr x, .inr y => adjRel e₂ x y
  | .union _ _, .inl _, .inr _ => False
  | .union _ _, .inr _, .inl _ => False
  | .arc src dst _ e, x, y => adjRel e x y ∨ (label e x = src ∧ label e y = dst)
  | .relabel _ _ e, x, y => adjRel e x y

/-- Every directed `k`-expression generates a loopless arc relation. -/
theorem adjRel_loopless {k : ℕ} : ∀ (e : DirCwExpr k) (x : Vertex e), ¬ adjRel e x x
  | .empty, x, _ => x.elim
  | .vertex _, _, h => h
  | .union e₁ _, .inl x, h => adjRel_loopless e₁ x h
  | .union _ e₂, .inr y, h => adjRel_loopless e₂ y h
  | .arc _ _ hne e, x, h => h.elim (adjRel_loopless e x) (fun ⟨h1, h2⟩ ↦ hne (h1.symm.trans h2))
  | .relabel _ _ e, x, h => adjRel_loopless e x h

/-- Digraph evaluated from `e : DirCwExpr k`. -/
def digraph {k : ℕ} (e : DirCwExpr k) : Digraph (Vertex e) where Adj := adjRel e

/-- The digraph evaluated from any `DirCwExpr k` is loopless. -/
theorem isLoopless_digraph {k : ℕ} (e : DirCwExpr k) : IsLoopless e.digraph := adjRel_loopless e

@[simp] theorem digraph_vertex_adj {k : ℕ} (l : Fin k) (x y : Unit) :
    ¬ (digraph (.vertex l)).Adj x y := fun h ↦ h

@[simp] theorem digraph_union {k : ℕ} (e₁ e₂ : DirCwExpr k) :
    digraph (.union e₁ e₂) = sumDigraph (digraph e₁) (digraph e₂) := by
  ext (x | x) (y | y) <;> rfl

@[simp] theorem digraph_arc_adj {k : ℕ} (src dst : Fin k) (hne : src ≠ dst) (e : DirCwExpr k)
    (x y : Vertex e) :
    (digraph (.arc src dst hne e)).Adj x y ↔
      (digraph e).Adj x y ∨ (label e x = src ∧ label e y = dst) := by rfl

@[simp] theorem digraph_relabel {k : ℕ} (src dst : Fin k) (e : DirCwExpr k) :
    digraph (.relabel src dst e) = digraph e := by ext x y; rfl

/-- Embeds `DirCwExpr k₁` into `DirCwExpr k₂` along an injective label map `f`. -/
@[expose]
def mapLabels {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f) :
    DirCwExpr k₁ → DirCwExpr k₂
  | .empty => .empty
  | .vertex l => .vertex (f l)
  | .union e₁ e₂ => .union (mapLabels f hf e₁) (mapLabels f hf e₂)
  | .arc s d hne e => .arc (f s) (f d) (hf.ne hne) (mapLabels f hf e)
  | .relabel s d e => .relabel (f s) (f d) (mapLabels f hf e)

/-- Canonical vertex equivalence between `mapLabels f hf e` and `e`. -/
def mapLabelsEquiv {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f) :
    (e : DirCwExpr k₁) → Vertex (mapLabels f hf e) ≃ Vertex e
  | .empty => Equiv.refl _
  | .vertex _ => Equiv.refl _
  | .union e₁ e₂ => (mapLabelsEquiv f hf e₁).sumCongr (mapLabelsEquiv f hf e₂)
  | .arc _ _ _ e => mapLabelsEquiv f hf e
  | .relabel _ _ e => mapLabelsEquiv f hf e

theorem mapLabels_label {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f) :
    (e : DirCwExpr k₁) → (x : Vertex (mapLabels f hf e)) →
      label (mapLabels f hf e) x = f (label e (mapLabelsEquiv f hf e x))
  | .empty, x => x.elim
  | .vertex _, _ => rfl
  | .union e₁ _, .inl x => mapLabels_label f hf e₁ x
  | .union _ e₂, .inr y => mapLabels_label f hf e₂ y
  | .arc _ _ _ e, x => mapLabels_label f hf e x
  | .relabel s d e, x => by
      change (if label (mapLabels f hf e) x = f s then f d else label (mapLabels f hf e) x) =
        f (if label e (mapLabelsEquiv f hf e x) = s then d
          else label e (mapLabelsEquiv f hf e x))
      simp only [mapLabels_label f hf e x, hf.eq_iff]
      split_ifs <;> rfl

theorem mapLabels_adj {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f) :
    (e : DirCwExpr k₁) → (x y : Vertex (mapLabels f hf e)) →
      (digraph (mapLabels f hf e)).Adj x y ↔
        (digraph e).Adj (mapLabelsEquiv f hf e x) (mapLabelsEquiv f hf e y)
  | .empty, x, _ => x.elim
  | .vertex _, _, _ => Iff.rfl
  | .union e₁ _, .inl x, .inl y => mapLabels_adj f hf e₁ x y
  | .union _ _, .inl _, .inr _ => Iff.rfl
  | .union _ _, .inr _, .inl _ => Iff.rfl
  | .union _ e₂, .inr x, .inr y => mapLabels_adj f hf e₂ x y
  | .arc s d _ e, x, y => by
      change ((digraph (mapLabels f hf e)).Adj x y ∨
          (label (mapLabels f hf e) x = f s ∧ label (mapLabels f hf e) y = f d)) ↔
        ((digraph e).Adj (mapLabelsEquiv f hf e x) (mapLabelsEquiv f hf e y) ∨
          (label e (mapLabelsEquiv f hf e x) = s ∧ label e (mapLabelsEquiv f hf e y) = d))
      simp only [mapLabels_adj f hf e x y, mapLabels_label f hf e x,
        mapLabels_label f hf e y, hf.eq_iff]
  | .relabel _ _ e, x, y => mapLabels_adj f hf e x y

/-- Digraph isomorphism between `(mapLabels f hf e).digraph` and `e.digraph`. -/
def mapLabelsIso {k₁ k₂ : ℕ} (f : Fin k₁ → Fin k₂) (hf : Injective f)
    (e : DirCwExpr k₁) : DigraphIso (digraph (mapLabels f hf e)) (digraph e) where
  toEquiv := mapLabelsEquiv f hf e
  map_adj_iff := (mapLabels_adj f hf e _ _).symm

end DirCwExpr

/-! #### Label-parametric `Constructible` calculus -/

private inductive GenDirExpr (L : Type*) : Type _
  | empty : GenDirExpr L
  | vertex (l : L) : GenDirExpr L
  | union (e₁ e₂ : GenDirExpr L) : GenDirExpr L
  | arc (s d : L) (hne : s ≠ d) (e : GenDirExpr L) : GenDirExpr L
  | relabel (s d : L) (e : GenDirExpr L) : GenDirExpr L

namespace GenDirExpr

@[reducible]
private def Vertex {L : Type*} : GenDirExpr L → Type
  | .empty => Empty | .vertex _ => Unit | .union e₁ e₂ => Vertex e₁ ⊕ Vertex e₂
  | .arc _ _ _ e => Vertex e | .relabel _ _ e => Vertex e

private def label {L : Type*} [DecidableEq L] : (e : GenDirExpr L) → Vertex e → L
  | .empty, x => x.elim | .vertex l, _ => l
  | .union e₁ _, .inl x => label e₁ x | .union _ e₂, .inr y => label e₂ y
  | .arc _ _ _ e, x => label e x
  | .relabel s d e, x => if label e x = s then d else label e x

private def adjRel {L : Type*} [DecidableEq L] : (e : GenDirExpr L) → Vertex e → Vertex e → Prop
  | .empty, x, _ => x.elim | .vertex _, _, _ => False
  | .union e₁ _, .inl x, .inl y => adjRel e₁ x y
  | .union _ e₂, .inr x, .inr y => adjRel e₂ x y
  | .union _ _, .inl _, .inr _ => False | .union _ _, .inr _, .inl _ => False
  | .arc s d _ e, x, y => adjRel e x y ∨ (label e x = s ∧ label e y = d)
  | .relabel _ _ e, x, y => adjRel e x y

private def toDirCwExpr {L : Type*} [Fintype L] (eqL : L ≃ Fin (Fintype.card L)) :
    GenDirExpr L → DirCwExpr (Fintype.card L)
  | .empty => .empty | .vertex l => .vertex (eqL l)
  | .union e₁ e₂ => .union (toDirCwExpr eqL e₁) (toDirCwExpr eqL e₂)
  | .arc s d hne e => .arc (eqL s) (eqL d) (eqL.injective.ne hne) (toDirCwExpr eqL e)
  | .relabel s d e => .relabel (eqL s) (eqL d) (toDirCwExpr eqL e)

private def toDirCwExprEquiv {L : Type*} [Fintype L] (eqL : L ≃ Fin (Fintype.card L)) :
    (e : GenDirExpr L) → (toDirCwExpr eqL e).Vertex ≃ e.Vertex
  | .empty => Equiv.refl _ | .vertex _ => Equiv.refl _
  | .union e₁ e₂ => (toDirCwExprEquiv eqL e₁).sumCongr (toDirCwExprEquiv eqL e₂)
  | .arc _ _ _ e => toDirCwExprEquiv eqL e | .relabel _ _ e => toDirCwExprEquiv eqL e

private theorem toDirCwExpr_label {L : Type*} [Fintype L] [DecidableEq L]
    (eqL : L ≃ Fin (Fintype.card L)) :
    (e : GenDirExpr L) → (x : (toDirCwExpr eqL e).Vertex) →
      (toDirCwExpr eqL e).label x = eqL (e.label (toDirCwExprEquiv eqL e x))
  | .empty, x => x.elim | .vertex _, _ => rfl
  | .union e₁ _, .inl x => toDirCwExpr_label eqL e₁ x
  | .union _ e₂, .inr y => toDirCwExpr_label eqL e₂ y
  | .arc _ _ _ e, x => toDirCwExpr_label eqL e x
  | .relabel s d e, x => by
      dsimp only [toDirCwExpr, toDirCwExprEquiv] at x ⊢
      rw [DirCwExpr.label_relabel]
      change (if (toDirCwExpr eqL e).label x = eqL s then eqL d
          else (toDirCwExpr eqL e).label x) =
        eqL (if e.label (toDirCwExprEquiv eqL e x) = s then d
          else e.label (toDirCwExprEquiv eqL e x))
      simp only [toDirCwExpr_label eqL e x, eqL.injective.eq_iff]; split_ifs <;> rfl

private theorem toDirCwExpr_adj {L : Type*} [Fintype L] [DecidableEq L]
    (eqL : L ≃ Fin (Fintype.card L)) :
    (e : GenDirExpr L) → (x y : (toDirCwExpr eqL e).Vertex) →
      (toDirCwExpr eqL e).digraph.Adj x y ↔
        e.adjRel (toDirCwExprEquiv eqL e x) (toDirCwExprEquiv eqL e y)
  | .empty, x, _ => x.elim | .vertex _, _, _ => Iff.rfl
  | .union e₁ _, .inl x, .inl y => toDirCwExpr_adj eqL e₁ x y
  | .union _ _, .inl _, .inr _ => Iff.rfl | .union _ _, .inr _, .inl _ => Iff.rfl
  | .union _ e₂, .inr x, .inr y => toDirCwExpr_adj eqL e₂ x y
  | .arc s d hne e, x, y => by
      dsimp only [toDirCwExpr, toDirCwExprEquiv] at x y ⊢
      rw [DirCwExpr.digraph_arc_adj]
      change ((toDirCwExpr eqL e).digraph.Adj x y ∨
          ((toDirCwExpr eqL e).label x = eqL s ∧ (toDirCwExpr eqL e).label y = eqL d)) ↔
        (e.adjRel (toDirCwExprEquiv eqL e x) (toDirCwExprEquiv eqL e y) ∨
          (e.label (toDirCwExprEquiv eqL e x) = s ∧ e.label (toDirCwExprEquiv eqL e y) = d))
      simp only [toDirCwExpr_adj eqL e x y, toDirCwExpr_label eqL e x,
        toDirCwExpr_label eqL e y, eqL.injective.eq_iff]
  | .relabel _ _ e, x, y => toDirCwExpr_adj eqL e x y

end GenDirExpr

private inductive Constructible {L : Type*} [DecidableEq L] {W : Type*}
    (R : W → W → Prop) (lbl : W → L) : Prop
  | mk (e : GenDirExpr L) (eqv : e.Vertex ≃ W)
      (hl : ∀ x, e.label x = lbl (eqv x)) (ha : ∀ x y, e.adjRel x y ↔ R (eqv x) (eqv y))

private def sumRel {W₁ W₂ : Type*} (R₁ : W₁ → W₁ → Prop) (R₂ : W₂ → W₂ → Prop) :
    W₁ ⊕ W₂ → W₁ ⊕ W₂ → Prop
  | .inl x, .inl y => R₁ x y
  | .inr x, .inr y => R₂ x y
  | _, _ => False

private theorem Constructible.congr {L : Type*} [DecidableEq L] {W₁ W₂ : Type*}
    {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop} {lbl₁ : W₁ → L} {lbl₂ : W₂ → L}
    (h : Constructible R₁ lbl₁) (eqW : W₁ ≃ W₂) (hR : ∀ a b, R₁ a b ↔ R₂ (eqW a) (eqW b))
    (hlbl : ∀ a, lbl₁ a = lbl₂ (eqW a)) : Constructible R₂ lbl₂ := by
  obtain ⟨e, eqv, hl, ha⟩ := h
  exact ⟨e, eqv.trans eqW, fun x ↦ (hl x).trans (hlbl _), fun x y ↦ (ha x y).trans (hR _ _)⟩

private theorem constructible_empty {L : Type*} [DecidableEq L] {W : Type*} [IsEmpty W]
    (R : W → W → Prop) (lbl : W → L) : Constructible R lbl :=
  ⟨.empty, ⟨fun x : Empty ↦ x.elim, isEmptyElim, fun x ↦ x.elim, isEmptyElim⟩,
    fun x : Empty ↦ x.elim, fun x : Empty ↦ x.elim⟩

private theorem constructible_vertex {L : Type*} [DecidableEq L] (l : L) :
    Constructible (W := Unit) (fun _ _ ↦ False) (fun _ ↦ l) :=
  ⟨.vertex l, Equiv.refl Unit, fun _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

private theorem Constructible.relabel {L : Type*} [DecidableEq L] {W : Type*}
    {R : W → W → Prop} {lbl : W → L} (s d : L) (h : Constructible R lbl) :
    Constructible R (fun w ↦ if lbl w = s then d else lbl w) := by
  obtain ⟨e, eqv, hl, ha⟩ := h
  refine ⟨.relabel s d e, eqv, fun x ↦ ?_, ha⟩
  change (if e.label x = s then d else e.label x) = _; rw [hl x]

private theorem Constructible.arc {L : Type*} [DecidableEq L] {W : Type*}
    {R : W → W → Prop} {lbl : W → L} {s d : L} (hne : s ≠ d) (h : Constructible R lbl) :
    Constructible (fun u v ↦ R u v ∨ (lbl u = s ∧ lbl v = d)) lbl := by
  obtain ⟨e, eqv, hl, ha⟩ := h
  refine ⟨.arc s d hne e, eqv, hl, fun x y ↦ ?_⟩
  change (e.adjRel x y ∨ (e.label x = s ∧ e.label y = d)) ↔ _; rw [ha x y, hl x, hl y]

private theorem Constructible.sum {L : Type*} [DecidableEq L] {W₁ W₂ : Type*}
    {R₁ : W₁ → W₁ → Prop} {R₂ : W₂ → W₂ → Prop} {lbl₁ : W₁ → L} {lbl₂ : W₂ → L}
    (h₁ : Constructible R₁ lbl₁) (h₂ : Constructible R₂ lbl₂) :
    Constructible (W := W₁ ⊕ W₂) (sumRel R₁ R₂) (Sum.elim lbl₁ lbl₂) := by
  obtain ⟨e₁, eqv₁, hl₁, ha₁⟩ := h₁; obtain ⟨e₂, eqv₂, hl₂, ha₂⟩ := h₂
  refine ⟨.union e₁ e₂, eqv₁.sumCongr eqv₂, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · rcases z with x | y; exacts [hl₁ x, hl₂ y]
  · rcases z₁ with x₁ | y₁ <;> rcases z₂ with x₂ | y₂
    exacts [ha₁ x₁ x₂, Iff.rfl, Iff.rfl, ha₂ y₁ y₂]

private theorem Constructible.relabelDisjointList {L : Type*} [DecidableEq L] {W : Type*}
    (f : L → L) :
    ∀ (S : List L), (∀ p ∈ S, f p ∉ S) → ∀ {R : W → W → Prop} {lbl : W → L},
      Constructible R lbl → Constructible R (fun w ↦ if lbl w ∈ S then f (lbl w) else lbl w)
  | [], _, _, _, h => by simpa using h
  | p :: rest, hdisj, _, lbl, h => by
      have hp_not : f p ∉ rest := fun hm ↦ hdisj p List.mem_cons_self (List.mem_cons_of_mem _ hm)
      have h2 := Constructible.relabelDisjointList f rest
        (fun q hq hfq ↦ hdisj q (List.mem_cons_of_mem _ hq) (List.mem_cons_of_mem _ hfq))
        (h.relabel p (f p))
      refine h2.congr (Equiv.refl W) (fun _ _ ↦ Iff.rfl) (fun w ↦ ?_)
      simp only [Equiv.refl_apply, List.mem_cons]
      by_cases hwp : lbl w = p
      · subst hwp; simp [hp_not]
      · by_cases hwr : lbl w ∈ rest <;> simp [hwp, hwr]

private theorem Constructible.arcList {L : Type*} [DecidableEq L] {W : Type*} :
    ∀ (pairs : List {p : L × L // p.1 ≠ p.2}) {R : W → W → Prop} {lbl : W → L},
      Constructible R lbl →
      Constructible (fun u v ↦ R u v ∨ ∃ p ∈ pairs, lbl u = p.1.1 ∧ lbl v = p.1.2) lbl
  | [], _, _, h => by simpa using h
  | ⟨(s, d), hne⟩ :: rest, _, _, h =>
      (Constructible.arcList rest (h.arc hne)).congr (Equiv.refl W)
        (fun _ _ ↦ by simp only [Equiv.refl_apply, List.mem_cons, exists_eq_or_imp]; tauto)
        (fun _ ↦ rfl)

/-- A digraph `D` has *directed clique-width at most `k`* if some `e : DirCwExpr k` evaluates to
a digraph isomorphic to `D`. -/
def HasDirectedCliqueWidth {V : Type*} (D : Digraph V) (k : ℕ) : Prop :=
  ∃ e : DirCwExpr k, Nonempty (DigraphIso e.digraph D)

/-- Characterization of `PaperLib.Digraph.HasDirectedCliqueWidth`. -/
theorem hasDirectedCliqueWidth_iff {V : Type*} {D : Digraph V} {k : ℕ} :
    HasDirectedCliqueWidth D k ↔ ∃ e : DirCwExpr k, Nonempty (DigraphIso e.digraph D) := by
  rfl

/-- Every digraph with finite directed clique-width is loopless. -/
theorem HasDirectedCliqueWidth.isLoopless {V : Type*} {D : Digraph V} {k : ℕ}
    (h : HasDirectedCliqueWidth D k) : IsLoopless D := by
  obtain ⟨e, ⟨iso⟩⟩ := h
  exact (iso.isLoopless_iff).mp e.isLoopless_digraph

/-- Negative sharpness theorem: a digraph with a self-loop admits no directed `k`-expression for
any label bound `k`. -/
theorem not_hasDirectedCliqueWidth_of_not_isLoopless {V : Type*} {D : Digraph V}
    (h : ¬ IsLoopless D) (k : ℕ) : ¬ HasDirectedCliqueWidth D k :=
  fun hcw ↦ h hcw.isLoopless

/-- Monotonicity of `HasDirectedCliqueWidth` in the label bound `k`. -/
theorem HasDirectedCliqueWidth.mono {V : Type*} {D : Digraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : HasDirectedCliqueWidth D k₁) : HasDirectedCliqueWidth D k₂ := by
  obtain ⟨e, ⟨iso⟩⟩ := h
  exact ⟨e.mapLabels (Fin.castLE hk) (Fin.castLE_injective hk),
    ⟨(e.mapLabelsIso _ _).trans iso⟩⟩

/-- Digraph isomorphisms preserve and reflect `HasDirectedCliqueWidth`. -/
theorem DigraphIso.hasDirectedCliqueWidth_iff {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (iso : DigraphIso D₁ D₂) (k : ℕ) :
    HasDirectedCliqueWidth D₁ k ↔ HasDirectedCliqueWidth D₂ k :=
  ⟨fun ⟨e, ⟨i₁⟩⟩ ↦ ⟨e, ⟨i₁.trans iso⟩⟩, fun ⟨e, ⟨i₂⟩⟩ ↦ ⟨e, ⟨i₂.trans iso.symm⟩⟩⟩

/-- Disjoint sums preserve `HasDirectedCliqueWidth k`. -/
theorem HasDirectedCliqueWidth.sum {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W} {k : ℕ}
    (h₁ : HasDirectedCliqueWidth D₁ k) (h₂ : HasDirectedCliqueWidth D₂ k) :
    HasDirectedCliqueWidth (sumDigraph D₁ D₂) k := by
  obtain ⟨e₁, ⟨i₁⟩⟩ := h₁; obtain ⟨e₂, ⟨i₂⟩⟩ := h₂
  refine ⟨.union e₁ e₂, ⟨?_⟩⟩
  rw [DirCwExpr.digraph_union]
  exact DigraphIso.sumCongr i₁ i₂

/-- A digraph has directed clique-width `0` if and only if its vertex type is empty. -/
theorem hasDirectedCliqueWidth_zero_iff {V : Type*} {D : Digraph V} :
    HasDirectedCliqueWidth D 0 ↔ IsEmpty V := by
  refine ⟨fun ⟨e, ⟨iso⟩⟩ ↦ ?_, fun _ ↦ ⟨.empty, ⟨{
    toEquiv := ⟨fun x : Empty ↦ x.elim, isEmptyElim, fun x ↦ x.elim, isEmptyElim⟩
    map_adj_iff := fun {x} ↦ x.elim }⟩⟩⟩
  have hempty : ∀ e₀ : DirCwExpr 0, IsEmpty e₀.Vertex := by
    intro e₀; induction e₀ with
    | empty => exact inferInstanceAs (IsEmpty Empty)
    | vertex l => exact Fin.elim0 l
    | union _ _ iha ihb => exact @instIsEmptySum _ _ iha ihb
    | arc s => exact Fin.elim0 s
    | relabel s => exact Fin.elim0 s
  have _ := hempty e
  exact ⟨fun v ↦ isEmptyElim (iso.toEquiv.symm v)⟩

private def finSumUnitEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun | .inl i => i.castSucc | .inr () => Fin.last m
  invFun := Fin.lastCases (.inr ()) (fun i ↦ .inl i)
  left_inv | .inl _ => by simp | .inr () => by simp
  right_inv i := Fin.lastCases (by simp) (fun _ ↦ by simp) i

/-- Every finite loopless digraph on `V` has directed clique-width at most `Nat.card V`. -/
theorem IsLoopless.hasDirectedCliqueWidth_card {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsLoopless D) : HasDirectedCliqueWidth D (Nat.card V) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Nat.card V
  let eqV : Fin n ≃ V := (Finite.equivFin V).symm
  have hdisc : ∀ (m : ℕ) (hm : m ≤ n),
      Constructible (L := Fin n) (W := Fin m) (fun _ _ ↦ False) (Fin.castLE hm) := by
    intro m; induction m with
    | zero => intro hm; exact constructible_empty _ _
    | succ m ih =>
      intro hm
      refine ((ih (Nat.le_of_succ_le hm)).sum (constructible_vertex ⟨m, hm⟩)).congr
        (finSumUnitEquiv m) (fun a b ↦ by rcases a with _ | ⟨⟩ <;> rcases b with _ | ⟨⟩ <;> rfl)
        (fun a ↦ by rcases a with i | ⟨⟩ <;> (ext; simp [finSumUnitEquiv]))
  let pairs : List {p : Fin n × Fin n // p.1 ≠ p.2} :=
    (List.finRange n).flatMap fun i ↦
      (List.finRange n).filterMap fun j ↦
        if h : i ≠ j ∧ D.Adj (eqV i) (eqV j) then some ⟨(i, j), h.1⟩ else none
  obtain ⟨e, eqv, _, hadj⟩ := (hdisc n le_rfl).arcList pairs
  let eqL : Fin n ≃ Fin (Fintype.card (Fin n)) := (finCongr (Fintype.card_fin n)).symm
  have hcw : HasDirectedCliqueWidth D (Fintype.card (Fin n)) :=
    ⟨e.toDirCwExpr eqL, ⟨{
      toEquiv := (e.toDirCwExprEquiv eqL).trans (eqv.trans eqV)
      map_adj_iff := fun {x y} ↦ by
        rw [e.toDirCwExpr_adj eqL x y, hadj]
        simp only [Equiv.trans_apply, false_or, Fin.castLE_rfl]
        set i := eqv (e.toDirCwExprEquiv eqL x)
        set j := eqv (e.toDirCwExprEquiv eqL y)
        constructor
        · intro hd
          have hij : i ≠ j := fun h ↦ hD.ne_of_adj hd (congrArg eqV h)
          refine ⟨⟨(i, j), hij⟩, ?_, rfl, rfl⟩
          simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, true_and]
          exact ⟨i, j, by simp [hij, hd]⟩
        · rintro ⟨⟨⟨_, _⟩, _⟩, hmem, rfl, rfl⟩
          simp only [pairs, List.mem_flatMap, List.mem_finRange, List.mem_filterMap,
            true_and] at hmem
          obtain ⟨a, b, hab⟩ := hmem
          split_ifs at hab with hc
          simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at hab
          rcases hab with ⟨rfl, rfl⟩; exact hc.2 }⟩⟩
  rwa [Fintype.card_fin] at hcw

/-- The *directed clique-width* of a digraph `D`, defined as the minimum `k : ℕ` for which `D`
admits a directed `k`-expression (or `0` if none exists). -/
noncomputable def directedCliqueWidth {V : Type*} (D : Digraph V) : ℕ :=
  sInf {k : ℕ | HasDirectedCliqueWidth D k}

/-- Every finite loopless digraph realizes its own `directedCliqueWidth`. -/
theorem IsLoopless.hasDirectedCliqueWidth_directedCliqueWidth {V : Type*} [Finite V]
    {D : Digraph V} (hD : IsLoopless D) : HasDirectedCliqueWidth D (directedCliqueWidth D) :=
  Nat.sInf_mem (s := {k : ℕ | HasDirectedCliqueWidth D k})
    ⟨Nat.card V, hD.hasDirectedCliqueWidth_card⟩

/-- Order characterization `directedCliqueWidth D ≤ k ↔ HasDirectedCliqueWidth D k` for finite
loopless digraphs. -/
theorem IsLoopless.directedCliqueWidth_le_iff {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsLoopless D) {k : ℕ} :
    directedCliqueWidth D ≤ k ↔ HasDirectedCliqueWidth D k :=
  ⟨fun h ↦ hD.hasDirectedCliqueWidth_directedCliqueWidth.mono h, fun h ↦ Nat.sInf_le h⟩

/-- For every finite loopless digraph `D`, `directedCliqueWidth D ≤ Nat.card V`. -/
theorem IsLoopless.directedCliqueWidth_le_card {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsLoopless D) : directedCliqueWidth D ≤ Nat.card V :=
  (hD.directedCliqueWidth_le_iff).mpr hD.hasDirectedCliqueWidth_card

/-- Digraph isomorphisms preserve `directedCliqueWidth`. -/
theorem DigraphIso.directedCliqueWidth_eq {V W : Type*} {D₁ : Digraph V} {D₂ : Digraph W}
    (iso : DigraphIso D₁ D₂) : directedCliqueWidth D₁ = directedCliqueWidth D₂ := by
  simp only [directedCliqueWidth, iso.hasDirectedCliqueWidth_iff]

/-- Every empty-vertex digraph has directed clique-width `0`. -/
@[simp]
theorem directedCliqueWidth_of_isEmpty {V : Type*} [IsEmpty V] (D : Digraph V) :
    directedCliqueWidth D = 0 :=
  Nat.eq_zero_of_le_zero ((IsLoopless.directedCliqueWidth_le_iff (fun v ↦ isEmptyElim v)).mpr
    (hasDirectedCliqueWidth_zero_iff.mpr inferInstance))

/-- Every finite edgeless digraph has directed clique-width at most `1`. -/
theorem directedCliqueWidth_bot_le_one {V : Type*} [Finite V] :
    directedCliqueWidth (⊥ : Digraph V) ≤ 1 := by
  rw [isLoopless_bot.directedCliqueWidth_le_iff]
  have hfin : ∀ m : ℕ, HasDirectedCliqueWidth (⊥ : Digraph (Fin m)) 1 := by
    intro m
    induction m with
    | zero =>
      exact (hasDirectedCliqueWidth_zero_iff.mpr (inferInstanceAs (IsEmpty (Fin 0)))).mono
        (Nat.zero_le 1)
    | succ m ih =>
      have h1 : HasDirectedCliqueWidth (⊥ : Digraph Unit) 1 :=
        ⟨.vertex 0, ⟨{
          toEquiv := Equiv.refl Unit
          map_adj_iff := by simp }⟩⟩
      refine (DigraphIso.hasDirectedCliqueWidth_iff ?_ 1).mp (ih.sum h1)
      exact {
        toEquiv := finSumUnitEquiv m
        map_adj_iff := fun {x y} ↦ by rcases x with x | ⟨⟩ <;> rcases y with y | ⟨⟩ <;> rfl }
  let eqV : Fin (Nat.card V) ≃ V := (Finite.equivFin V).symm
  exact (DigraphIso.hasDirectedCliqueWidth_iff
    { toEquiv := eqV, map_adj_iff := Iff.rfl } 1).mp (hfin (Nat.card V))

/-! ### Bridges between directed and undirected clique-width -/

private theorem exists_dirIso_of_cwExpr {k : ℕ} :
    ∀ e : SimpleGraph.CwExpr k,
      ∃ (d : DirCwExpr k) (iso : DigraphIso d.digraph (ofSimpleGraph e.graph)),
        ∀ x, d.label x = e.label (iso.toEquiv x)
  | .empty => ⟨.empty, {
      toEquiv := Equiv.refl Empty
      map_adj_iff := fun {x} ↦ x.elim }, fun x ↦ x.elim⟩
  | .vertex l => ⟨.vertex l, {
      toEquiv := Equiv.refl Unit
      map_adj_iff := fun {x y} ↦ by
        cases x; cases y
        exact iff_of_false ((SimpleGraph.CwExpr.vertex l).graph.loopless.irrefl ())
          (DirCwExpr.digraph_vertex_adj l () ()) }, fun _ ↦ rfl⟩
  | .union e₁ e₂ => by
      obtain ⟨d₁, i₁, hl₁⟩ := exists_dirIso_of_cwExpr e₁
      obtain ⟨d₂, i₂, hl₂⟩ := exists_dirIso_of_cwExpr e₂
      refine ⟨.union d₁ d₂, {
        toEquiv := i₁.toEquiv.sumCongr i₂.toEquiv
        map_adj_iff := fun {a b} ↦ ?_ }, fun a ↦ ?_⟩
      · rcases a with x₁ | x₂ <;> rcases b with y₁ | y₂
        · simpa using i₁.map_adj_iff (x := x₁) (y := y₁)
        · simp
        · simp
        · simpa using i₂.map_adj_iff (x := x₂) (y := y₂)
      · rcases a with x₁ | x₂; exacts [hl₁ x₁, hl₂ x₂]
  | .join s d hne e => by
      obtain ⟨de, iso, hlbl⟩ := exists_dirIso_of_cwExpr e
      refine ⟨.arc d s hne.symm (.arc s d hne de),
        { toEquiv := iso.toEquiv, map_adj_iff := fun {x y} ↦ ?_ }, fun x ↦ ?_⟩
      · rw [ofSimpleGraph_adj, SimpleGraph.CwExpr.graph_join_adj, DirCwExpr.digraph_arc_adj,
          DirCwExpr.digraph_arc_adj, DirCwExpr.label_arc, DirCwExpr.label_arc, hlbl x, hlbl y,
          ← ofSimpleGraph_adj e.graph, iso.map_adj_iff]
        tauto
      · rw [DirCwExpr.label_arc, DirCwExpr.label_arc, SimpleGraph.CwExpr.label_join]; exact hlbl x
  | .relabel s d hne e => by
      obtain ⟨de, iso, hlbl⟩ := exists_dirIso_of_cwExpr e
      refine ⟨.relabel s d de, { toEquiv := iso.toEquiv, map_adj_iff := fun {x y} ↦ ?_ },
        fun x ↦ ?_⟩
      · rw [ofSimpleGraph_adj, SimpleGraph.CwExpr.graph_relabel, DirCwExpr.digraph_relabel,
          ← ofSimpleGraph_adj e.graph]; exact iso.map_adj_iff
      · rw [DirCwExpr.label_relabel, SimpleGraph.CwExpr.label_relabel, hlbl x]

/-- Every simple graph of clique-width at most `k` has symmetric digraph of directed clique-width
at most `k`. -/
theorem hasDirectedCliqueWidth_ofSimpleGraph_of_hasCliqueWidth {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (h : G.HasCliqueWidth k) : HasDirectedCliqueWidth (ofSimpleGraph G) k := by
  obtain ⟨e, ⟨iso⟩⟩ := h; obtain ⟨de, diso, _⟩ := exists_dirIso_of_cwExpr e
  exact ⟨de, ⟨diso.trans { toEquiv := iso.toEquiv, map_adj_iff := fun {_ _} ↦
    (ofSimpleGraph_adj G _ _).trans (iso.map_rel_iff.trans (ofSimpleGraph_adj _ _ _).symm) }⟩⟩

private theorem exists_cwIso_of_dirCwExpr {k : ℕ} :
    ∀ e : DirCwExpr k,
      ∃ (c : SimpleGraph.CwExpr k) (iso : c.graph ≃g underlyingSimpleGraph e.digraph),
        ∀ x, c.label x = e.label (iso.toEquiv x)
  | .empty => ⟨.empty, { toEquiv := Equiv.refl Empty, map_rel_iff' := fun {x} ↦ x.elim },
      fun x ↦ x.elim⟩
  | .vertex l => ⟨.vertex l, {
      toEquiv := Equiv.refl Unit
      map_rel_iff' := fun {x y} ↦ by
        cases x; cases y
        exact iff_of_false ((underlyingSimpleGraph _).loopless.irrefl ())
          ((SimpleGraph.CwExpr.vertex l).graph.loopless.irrefl ()) }, fun _ ↦ rfl⟩
  | .union e₁ e₂ => by
      obtain ⟨c₁, i₁, hl₁⟩ := exists_cwIso_of_dirCwExpr e₁
      obtain ⟨c₂, i₂, hl₂⟩ := exists_cwIso_of_dirCwExpr e₂
      refine ⟨.union c₁ c₂, {
        toEquiv := i₁.toEquiv.sumCongr i₂.toEquiv
        map_rel_iff' := fun {a b} ↦ ?_ }, fun a ↦ ?_⟩
      · rw [SimpleGraph.CwExpr.graph_union, underlyingSimpleGraph_adj, DirCwExpr.digraph_union]
        rcases a with x₁ | x₂ <;> rcases b with y₁ | y₂
        · simpa [underlyingSimpleGraph_adj] using i₁.map_rel_iff (a := x₁) (b := y₁)
        · simp
        · simp
        · simpa [underlyingSimpleGraph_adj] using i₂.map_rel_iff (a := x₂) (b := y₂)
      · rcases a with x₁ | x₂; exacts [hl₁ x₁, hl₂ x₂]
  | .arc s d hne e => by
      obtain ⟨c, iso, hlbl⟩ := exists_cwIso_of_dirCwExpr e
      refine ⟨.join s d hne c, { toEquiv := iso.toEquiv, map_rel_iff' := fun {x y} ↦ ?_ },
        fun x ↦ ?_⟩
      · rw [SimpleGraph.CwExpr.graph_join_adj, hlbl x, hlbl y, underlyingSimpleGraph_adj,
          DirCwExpr.digraph_arc_adj, DirCwExpr.digraph_arc_adj]
        have heq : c.graph.Adj x y ↔
            iso.toEquiv x ≠ iso.toEquiv y ∧
              (e.digraph.Adj (iso.toEquiv x) (iso.toEquiv y) ∨
                e.digraph.Adj (iso.toEquiv y) (iso.toEquiv x)) :=
          iso.map_rel_iff.symm.trans underlyingSimpleGraph_adj
        rw [heq]
        refine ⟨?_, ?_⟩
        · rintro ⟨hne_xy, (h1 | ⟨hx, hy⟩) | (h2 | ⟨hy, hx⟩)⟩
          exacts [Or.inl ⟨hne_xy, Or.inl h1⟩, Or.inr (Or.inl ⟨hx, hy⟩),
            Or.inl ⟨hne_xy, Or.inr h2⟩, Or.inr (Or.inr ⟨hx, hy⟩)]
        · rintro (⟨hne_xy, hadj⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩)
          exacts [⟨hne_xy, hadj.imp Or.inl Or.inl⟩,
            ⟨fun hxy ↦ hne (hx.symm.trans (hxy ▸ hy)), Or.inl (Or.inr ⟨hx, hy⟩)⟩,
            ⟨fun hxy ↦ hne (hy.symm.trans (hxy ▸ hx)), Or.inr (Or.inr ⟨hy, hx⟩)⟩]
      · rw [SimpleGraph.CwExpr.label_join, DirCwExpr.label_arc]; exact hlbl x
  | .relabel s d e => by
      obtain ⟨c, iso, hlbl⟩ := exists_cwIso_of_dirCwExpr e
      by_cases hsd : s = d
      · subst hsd
        refine ⟨c, {
          toEquiv := iso.toEquiv
          map_rel_iff' := by rw [DirCwExpr.digraph_relabel]; exact iso.map_rel_iff }, fun x ↦ ?_⟩
        dsimp only; rw [DirCwExpr.label_relabel, hlbl x]; split_ifs with h; exacts [h, rfl]
      · refine ⟨.relabel s d hsd c, {
          toEquiv := iso.toEquiv
          map_rel_iff' := by
            rw [SimpleGraph.CwExpr.graph_relabel, DirCwExpr.digraph_relabel]
            exact iso.map_rel_iff }, fun x ↦ ?_⟩
        rw [SimpleGraph.CwExpr.label_relabel, DirCwExpr.label_relabel, hlbl x]

/-- The underlying simple graph of a digraph of directed clique-width at most `k` has clique-width
at most `k`. -/
theorem HasDirectedCliqueWidth.hasCliqueWidth_underlyingSimpleGraph {V : Type*} {D : Digraph V}
    {k : ℕ} (h : HasDirectedCliqueWidth D k) : (underlyingSimpleGraph D).HasCliqueWidth k := by
  obtain ⟨e, ⟨iso⟩⟩ := h
  obtain ⟨c, iso₀, _⟩ := exists_cwIso_of_dirCwExpr e
  exact ⟨c, ⟨iso₀.trans iso.toSimpleGraphIso⟩⟩

/-- For every finite loopless digraph `D`, `(underlyingSimpleGraph D).cliqueWidth ≤
directedCliqueWidth D`. -/
theorem IsLoopless.cliqueWidth_underlyingSimpleGraph_le {V : Type*} [Finite V] {D : Digraph V}
    (hD : IsLoopless D) : (underlyingSimpleGraph D).cliqueWidth ≤ directedCliqueWidth D :=
  SimpleGraph.cliqueWidth_le_iff.mpr
    hD.hasDirectedCliqueWidth_directedCliqueWidth.hasCliqueWidth_underlyingSimpleGraph

/-- The directed clique-width of `ofSimpleGraph G` equals `G.cliqueWidth`. -/
theorem directedCliqueWidth_ofSimpleGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    directedCliqueWidth (ofSimpleGraph G) = G.cliqueWidth := by
  apply le_antisymm
  · rw [(isLoopless_ofSimpleGraph G).directedCliqueWidth_le_iff]
    exact hasDirectedCliqueWidth_ofSimpleGraph_of_hasCliqueWidth G.hasCliqueWidth_cliqueWidth
  · simpa using (isLoopless_ofSimpleGraph G).cliqueWidth_underlyingSimpleGraph_le

/-! ### Non-degenerate two-vertex single-arc benchmark -/

/-- Canonical two-vertex digraph with a single directed arc `0 → 1`. -/
def singleArcDigraph : Digraph (Fin 2) where
  Adj x y := x = 0 ∧ y = 1

/-- `singleArcDigraph` is loopless. -/
theorem isLoopless_singleArcDigraph : IsLoopless singleArcDigraph := by
  intro v ⟨h0, h1⟩
  exact absurd (h0.symm.trans h1) (by decide)

/-- `singleArcDigraph` does not have directed clique-width `1`. -/
theorem not_hasDirectedCliqueWidth_singleArcDigraph_one :
    ¬ HasDirectedCliqueWidth singleArcDigraph 1 := by
  intro h
  have hcw := h.hasCliqueWidth_underlyingSimpleGraph
  have hadj : (underlyingSimpleGraph singleArcDigraph).Adj 0 1 := by
    rw [underlyingSimpleGraph_adj]
    exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨e, ⟨iso⟩⟩ := hcw
  have hbot : ∀ e₀ : SimpleGraph.CwExpr 1, e₀.graph = ⊥ := by
    intro e₀
    induction e₀ with
    | empty => ext x; exact x.elim
    | vertex _ => ext x y; exact ⟨fun h ↦ False.elim (h.ne (Subsingleton.elim x y)), False.elim⟩
    | union _ _ iha ihb => ext (x | x) (y | y) <;> simp [iha, ihb]
    | join s d hne _ => exact (hne (Subsingleton.elim s d)).elim
    | relabel s d hne _ => exact (hne (Subsingleton.elim s d)).elim
  obtain ⟨u, v, hfalse⟩ : ∃ u v : e.Vertex, e.graph.Adj u v :=
    ⟨iso.symm 0, iso.symm 1, iso.symm.map_rel_iff.mpr hadj⟩
  rw [hbot e] at hfalse
  exact hfalse

/-- `singleArcDigraph` has directed clique-width `2`. -/
theorem directedCliqueWidth_singleArcDigraph : directedCliqueWidth singleArcDigraph = 2 := by
  apply le_antisymm
  · simpa using isLoopless_singleArcDigraph.directedCliqueWidth_le_card
  · by_contra hlt
    have hle1 : directedCliqueWidth singleArcDigraph ≤ 1 := by omega
    exact not_hasDirectedCliqueWidth_singleArcDigraph_one
      ((isLoopless_singleArcDigraph.directedCliqueWidth_le_iff).mp hle1)

end DirectedCliqueWidth

/-! ### Courcelle–Olariu treewidth upper bounds for directed and undirected clique-width -/

section CourcelleOlariu

/-! #### Self-contained rooted-tree helper on `SimpleGraph (Fin m)` -/

private noncomputable def uPath {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (t r₀ : Fin m) : T.Walk t r₀ :=
  (hT.existsUnique_path t r₀).choose

private theorem uPath_isPath {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (t r₀ : Fin m) : (uPath hT t r₀).IsPath :=
  (hT.existsUnique_path t r₀).choose_spec.1

private theorem uPath_unique {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {t r₀ : Fin m} (p : T.Walk t r₀) (hp : p.IsPath) : p = uPath hT t r₀ :=
  (hT.existsUnique_path t r₀).choose_spec.2 p hp

private noncomputable def uDepth {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ t : Fin m) : ℕ :=
  (uPath hT t r₀).length

private theorem uDepth_lt {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ t : Fin m) : uDepth hT r₀ t < m := by
  simpa [uDepth, Fintype.card_fin] using (uPath_isPath hT t r₀).length_lt

@[simp]
private theorem uPath_self {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r₀ : Fin m) :
    uPath hT r₀ r₀ = .nil :=
  (uPath_unique hT .nil SimpleGraph.Walk.IsPath.nil).symm

@[simp]
private theorem uDepth_root {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r₀ : Fin m) :
    uDepth hT r₀ r₀ = 0 := by
  simp [uDepth]

private noncomputable def tParent {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ t : Fin m) : Fin m :=
  (uPath hT t r₀).getVert 1

@[simp]
private theorem tParent_root {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r₀ : Fin m) :
    tParent hT r₀ r₀ = r₀ := by
  simp [tParent]

private theorem uPath_cons_tParent {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {r₀ t : Fin m} (ht : t ≠ r₀) :
    ∃ hadj : T.Adj t (tParent hT r₀ t),
      uPath hT t r₀ = .cons hadj (uPath hT (tParent hT r₀ t) r₀) := by
  have hp := uPath_isPath hT t r₀
  generalize hq : uPath hT t r₀ = q at hp
  cases q with
  | nil => exact (ht rfl).elim
  | @cons _ u _ hadj rest =>
      have hpar : u = tParent hT r₀ t := by simp [tParent, hq]
      have hrest_eq : rest = uPath hT u r₀ := uPath_unique hT rest hp.of_cons
      rw [← hpar, ← hrest_eq]
      exact ⟨hadj, rfl⟩

private theorem uDepth_tParent_add_one {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {r₀ t : Fin m} (ht : t ≠ r₀) :
    uDepth hT r₀ (tParent hT r₀ t) + 1 = uDepth hT r₀ t := by
  obtain ⟨_, heq⟩ := uPath_cons_tParent hT ht
  simp [uDepth, heq]

private theorem tParent_eq_or_symm_of_adj {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ : Fin m) {x y : Fin m} (hadj : T.Adj x y) :
    tParent hT r₀ x = y ∨ tParent hT r₀ y = x := by
  by_cases hy_mem : y ∈ (uPath hT x r₀).support
  · left
    have hq_path : ((uPath hT x r₀).takeUntil y hy_mem).IsPath :=
      (uPath_isPath hT x r₀).takeUntil hy_mem
    have hp1 : (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil).IsPath :=
      SimpleGraph.Walk.IsPath.nil.cons (by simp [hadj.ne])
    have heig : SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil =
        (uPath hT x r₀).takeUntil y hy_mem :=
      (hT.existsUnique_path x y).unique hp1 hq_path
    have hsplit := ((uPath hT x r₀).take_spec hy_mem).symm
    rw [← heig, SimpleGraph.Walk.cons_append, SimpleGraph.Walk.nil_append] at hsplit
    unfold tParent
    rw [hsplit]
    simp
  · right
    have hp_y : (SimpleGraph.Walk.cons hadj.symm (uPath hT x r₀)).IsPath :=
      (uPath_isPath hT x r₀).cons hy_mem
    have heq := (uPath_unique hT _ hp_y).symm
    unfold tParent
    rw [heq]
    simp

private def tAnc {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r₀ a b : Fin m) : Prop :=
  ∃ n : ℕ, (tParent hT r₀)^[n] b = a

private theorem tAnc_refl {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r₀ a : Fin m) :
    tAnc hT r₀ a a := ⟨0, rfl⟩

private theorem tAnc_trans {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {r₀ a b c : Fin m} (hab : tAnc hT r₀ a b) (hbc : tAnc hT r₀ b c) : tAnc hT r₀ a c := by
  rcases hab with ⟨n₁, rfl⟩
  rcases hbc with ⟨n₂, rfl⟩
  exact ⟨n₁ + n₂, Function.iterate_add_apply _ n₁ n₂ c⟩

private theorem tAnc_total {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {r₀ a b c : Fin m} (hac : tAnc hT r₀ a c) (hbc : tAnc hT r₀ b c) :
    tAnc hT r₀ a b ∨ tAnc hT r₀ b a := by
  rcases hac with ⟨n₁, rfl⟩
  rcases hbc with ⟨n₂, rfl⟩
  rcases le_total n₁ n₂ with hle | hle
  · exact Or.inr ⟨n₂ - n₁, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩
  · exact Or.inl ⟨n₁ - n₂, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]⟩

private theorem tParent_iterate_root {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ : Fin m) : ∀ n : ℕ, (tParent hT r₀)^[n] r₀ = r₀
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply', tParent_iterate_root hT r₀ n, tParent_root]

private theorem uDepth_iterate_le {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ : Fin m) : ∀ (n : ℕ) (b : Fin m),
      uDepth hT r₀ ((tParent hT r₀)^[n] b) ≤ uDepth hT r₀ b
  | 0, _ => le_rfl
  | n + 1, b => by
      rw [Function.iterate_succ_apply]
      refine (uDepth_iterate_le hT r₀ n _).trans ?_
      by_cases hb : b = r₀
      · subst hb; simp
      · have h := uDepth_tParent_add_one hT hb; omega

private theorem uDepth_lt_of_tAnc_ne {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    {r₀ a b : Fin m} (hab : tAnc hT r₀ a b) (hne : a ≠ b) :
    uDepth hT r₀ a < uDepth hT r₀ b := by
  rcases hab with ⟨n, rfl⟩
  rcases n with _ | n'
  · exact (hne rfl).elim
  · by_cases hb : b = r₀
    · subst hb
      exact (hne (tParent_iterate_root hT b (n' + 1))).elim
    · rw [Function.iterate_succ_apply]
      have h1 := uDepth_iterate_le hT r₀ n' (tParent hT r₀ b)
      have h2 := uDepth_tParent_add_one hT hb
      omega

private theorem tAnc_root {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree) (r₀ b : Fin m) :
    tAnc hT r₀ r₀ b := by
  suffices ∀ (d : ℕ) (x : Fin m), uDepth hT r₀ x = d → tAnc hT r₀ r₀ x from
    this _ b rfl
  intro d
  induction d with
  | zero =>
      intro x hd0
      by_contra hnot
      have hne : x ≠ r₀ := fun h ↦ hnot (h ▸ tAnc_refl hT r₀ r₀)
      have := uDepth_tParent_add_one hT hne
      omega
  | succ d ih =>
      intro x hd
      have hne : x ≠ r₀ := by rintro rfl; simp at hd
      have hpar := uDepth_tParent_add_one hT hne
      exact tAnc_trans hT (ih (tParent hT r₀ x) (by omega)) ⟨1, rfl⟩

private theorem mem_uPath_iff_tAnc {m : ℕ} {T : SimpleGraph (Fin m)} (hT : T.IsTree)
    (r₀ : Fin m) : ∀ (d : ℕ) {b : Fin m}, uDepth hT r₀ b = d →
      ∀ a : Fin m, a ∈ (uPath hT b r₀).support ↔ tAnc hT r₀ a b
  | 0, b, hd, a => by
      have hbr : b = r₀ := by
        by_contra hne
        have := uDepth_tParent_add_one hT hne; omega
      subst hbr
      simp only [uPath_self, SimpleGraph.Walk.support_nil, List.mem_singleton]
      refine ⟨fun ha ↦ ha ▸ tAnc_refl hT b b, fun ⟨n, hn⟩ ↦ ?_⟩
      rw [← hn, tParent_iterate_root hT b n]
  | d + 1, b, hd, a => by
      have hne : b ≠ r₀ := by rintro rfl; simp at hd
      obtain ⟨_, heq⟩ := uPath_cons_tParent hT hne
      have hd_par : uDepth hT r₀ (tParent hT r₀ b) = d := by
        have := uDepth_tParent_add_one hT hne; omega
      rw [heq, SimpleGraph.Walk.support_cons, List.mem_cons,
        mem_uPath_iff_tAnc hT r₀ d hd_par a]
      refine ⟨?_, ?_⟩
      · rintro (rfl | hpar)
        · exact tAnc_refl hT r₀ a
        · exact tAnc_trans hT hpar ⟨1, rfl⟩
      · rintro ⟨_ | n, hn⟩
        · exact Or.inl hn.symm
        · rw [Function.iterate_succ_apply] at hn
          exact Or.inr ⟨n, hn⟩

private theorem constructible_of_treeDecomposition.{u}
    {V : Type u} [Finite V] {P : Type} [Fintype P]
    (zeroP : P) (mkProf : Bool → Bool → P) (fwd bwd : P → Bool)
    (hzero : mkProf false false = zeroP) (D : Digraph V) [DecidableRel D.Adj] (hD : IsLoopless D)
    (hfwd : ∀ u v : V,
      D.Adj u v ↔ fwd (mkProf (decide (D.Adj u v)) (decide (D.Adj v u))) = true)
    (hbwd : ∀ u v : V,
      D.Adj v u ↔ bwd (mkProf (decide (D.Adj u v)) (decide (D.Adj v u))) = true)
    {m k : ℕ} (hm : 0 < m) (T : SimpleGraph (Fin m)) (X : Fin m → Set V)
    (hTD : (underlyingSimpleGraph D).IsTreeDecomposition T X)
    (hbags : ∀ t : Fin m, (X t).Finite ∧ (X t).ncard ≤ k + 1) :
    HasDirectedCliqueWidth D (Fintype.card (Option (Fin (k + 1) → P))) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let H_X : SimpleGraph V := SimpleGraph.fromRel (fun u v ↦ ∃ t : Fin m, u ∈ X t ∧ v ∈ X t)
  have hHX_td : H_X.IsTreeDecompositionOfWidthLe T X k :=
    ⟨⟨hTD.isTree, hTD.iUnion_eq_univ,
      fun u v hadj ↦ by
        obtain ⟨_, hex | hex⟩ := (SimpleGraph.fromRel_adj _ u v).mp hadj
        · exact hex
        · obtain ⟨t, hv, hu⟩ := hex; exact ⟨t, hu, hv⟩,
      hTD.preconnected_fiber⟩, hbags⟩
  have hHX_col : H_X.Colorable (k + 1) :=
    H_X.colorable_treewidth_add_one.mono
      (Nat.add_le_add_right (SimpleGraph.treewidth_le_iff_hasTreewidthLe.mpr ⟨m, T, X, hHX_td⟩) 1)
  let col : V → Fin (k + 1) := hHX_col.some
  have hcol_inj : ∀ {t : Fin m} {u v : V}, u ∈ X t → v ∈ X t → col u = col v → u = v := by
    intro t u v hu hv heq; by_contra hne
    exact hHX_col.some.valid ((SimpleGraph.fromRel_adj _ u v).mpr ⟨hne, Or.inl ⟨t, hu, hv⟩⟩) heq
  let r₀ : Fin m := ⟨0, hm⟩
  have hex_top : ∀ v : V, ∃ t₀ : Fin m, v ∈ X t₀ ∧
      ∀ t : Fin m, v ∈ X t → uDepth hTD.isTree r₀ t₀ ≤ uDepth hTD.isTree r₀ t := by
    intro v
    obtain ⟨t₀, ht₀, hmin⟩ := (Finset.univ.filter (fun t ↦ v ∈ X t)).exists_min_image
      (uDepth hTD.isTree r₀) (by
        obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex v
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩)
    exact ⟨t₀, (Finset.mem_filter.mp ht₀).2,
      fun t ht ↦ hmin t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)⟩
  let top : V → Fin m := fun v ↦ (hex_top v).choose
  have htop_mem : ∀ v : V, v ∈ X (top v) := fun v ↦ (hex_top v).choose_spec.1
  have htop_min : ∀ (v : V) (t : Fin m), v ∈ X t →
      uDepth hTD.isTree r₀ (top v) ≤ uDepth hTD.isTree r₀ t := fun v ↦ (hex_top v).choose_spec.2
  have htop_anc : ∀ (v : V) (t : Fin m), v ∈ X t → tAnc hTD.isTree r₀ (top v) t := by
    intro v t ht
    obtain ⟨w⟩ := hTD.preconnected_fiber v ⟨top v, htop_mem v⟩ ⟨t, ht⟩
    suffices ∀ (a b : {s : Fin m | v ∈ X s}) (q : (T.induce {s | v ∈ X s}).Walk a b),
        tAnc hTD.isTree r₀ (top v) a.1 → tAnc hTD.isTree r₀ (top v) b.1 from
      this _ _ w (tAnc_refl hTD.isTree r₀ (top v))
    intro a b q; induction q with
    | nil => exact id
    | @cons x y _ hadj _ ih =>
      intro hx; apply ih
      rcases tParent_eq_or_symm_of_adj hTD.isTree r₀ (show T.Adj x.1 y.1 from hadj) with hxy | hyx
      · rcases tAnc_total hTD.isTree hx ⟨1, hxy⟩ with hty | hyt
        · exact hty
        · by_cases heq : y.1 = top v
          · exact heq ▸ tAnc_refl hTD.isTree r₀ (top v)
          · exact absurd (uDepth_lt_of_tAnc_ne hTD.isTree hyt heq)
              (not_lt_of_ge (htop_min v y.1 y.2))
      · exact tAnc_trans hTD.isTree hx ⟨1, hyx⟩
  have hbag_convex : ∀ {v : V} {a b : Fin m},
      tAnc hTD.isTree r₀ (top v) a → tAnc hTD.isTree r₀ a b → v ∈ X b → v ∈ X a := by
    intro v a b hta hab hvb
    let p := uPath hTD.isTree b r₀
    have hp : p.IsPath := uPath_isPath hTD.isTree b r₀
    have hmem_a : a ∈ p.support := (mem_uPath_iff_tAnc hTD.isTree r₀ _ rfl a).mpr hab
    have hp_drop : (p.dropUntil a hmem_a).IsPath := hp.dropUntil hmem_a
    have heq_pa : p.dropUntil a hmem_a = uPath hTD.isTree a r₀ := uPath_unique hTD.isTree _ hp_drop
    have hmem_top_drop : top v ∈ (p.dropUntil a hmem_a).support := by
      rw [heq_pa]; exact (mem_uPath_iff_tAnc hTD.isTree r₀ _ rfl (top v)).mpr hta
    let q₁ := p.takeUntil a hmem_a
    let q₂ := (p.dropUntil a hmem_a).takeUntil (top v) hmem_top_drop
    let q₃ := (p.dropUntil a hmem_a).dropUntil (top v) hmem_top_drop
    have hp_eq : (q₁.append q₂).append q₃ = p := by
      rw [← SimpleGraph.Walk.append_assoc]
      exact ((p.dropUntil a hmem_a).take_spec hmem_top_drop).symm ▸ p.take_spec hmem_a
    have hq_path : (q₁.append q₂).reverse.IsPath := by
      rw [SimpleGraph.Walk.isPath_reverse_iff, SimpleGraph.Walk.isPath_def]
      refine hp.support_nodup.sublist ?_
      rw [← hp_eq, SimpleGraph.Walk.support_append (q₁.append q₂) q₃]
      exact List.sublist_append_left _ _
    have ha_in : a ∈ (q₁.append q₂).reverse.support := by
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse, SimpleGraph.Walk.support_append]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support q₁)
    exact (hTD.isTree.preconnected_induce_iff_forall_isPath_subset.mp (hTD.preconnected_fiber v))
      (htop_mem v) hvb hq_path ha_in
  let LType := Option (Fin (k + 1) → P)
  let profile (t : Fin m) (w : V) : Fin (k + 1) → P := fun c ↦
    if h : ∃ u ∈ X t, col u = c then
      mkProf (decide (D.Adj h.choose w)) (decide (D.Adj w h.choose))
    else zeroP
  have profile_spec : ∀ {t : Fin m} {u w : V} (hu : u ∈ X t),
      profile t w (col u) = mkProf (decide (D.Adj u w)) (decide (D.Adj w u)) := by
    intro t u w hu
    have hex : ∃ u' ∈ X t, col u' = col u := ⟨u, hu, rfl⟩
    have hEq : hex.choose = u := hcol_inj hex.choose_spec.1 hu hex.choose_spec.2
    simp only [profile, hex, ↓reduceDIte, hEq]
  have hclear_coord : ∀ (c : Fin (k + 1)) {W : Type u} {R : W → W → Prop}
      {f : W → Fin (k + 1) → P},
      Constructible (L := LType) R (fun w ↦ some (f w)) →
      Constructible (L := LType) R (fun w ↦ some (Function.update (f w) c zeroP)) := by
    intro c W R f hc
    let S : List LType :=
      ((Finset.univ.filter fun p : Fin (k + 1) → P ↦ p c ≠ zeroP).toList).map some
    let stepF : LType → LType
      | none => none
      | some p => some (Function.update p c zeroP)
    have hdisj : ∀ l ∈ S, stepF l ∉ S := by
      intro l hl hfl
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hl
      obtain ⟨q, hq, heq⟩ := List.mem_map.mp hfl
      dsimp only [stepF] at heq; injection heq with heq
      have hqc : q c ≠ zeroP := (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
      exact hqc (heq ▸ Function.update_self c zeroP p)
    refine (hc.relabelDisjointList stepF S hdisj).congr (Equiv.refl W)
      (fun _ _ ↦ Iff.rfl) (fun w ↦ ?_)
    simp only [Equiv.refl_apply]
    by_cases hne : f w c ≠ zeroP
    · have hmem : some (f w) ∈ S :=
        List.mem_map.mpr ⟨f w, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩), rfl⟩
      simp [hmem, stepF]
    · have heq0 : f w c = zeroP := not_ne_iff.mp hne
      have hnmem : some (f w) ∉ S := by
        intro hm; obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hm
        injection hp_eq with hp_eq'
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2 (hp_eq' ▸ heq0)
      have hupd : Function.update (f w) c zeroP = f w := by
        funext i; by_cases hi : i = c
        · subst hi; rw [Function.update_self, heq0]
        · rw [Function.update_of_ne hi]
      simp only [hnmem, ↓reduceIte, hupd]
  have hmask_coords : ∀ (keep : Fin (k + 1) → Bool) (cs : List (Fin (k + 1)))
      {W : Type u} {R : W → W → Prop} {f : W → Fin (k + 1) → P},
      Constructible (L := LType) R (fun w ↦ some (f w)) →
      Constructible (L := LType) R
        (fun w ↦ some (fun i ↦ if i ∈ cs ∧ keep i = false then zeroP else f w i)) := by
    intro keep cs; induction cs with
    | nil => intro W R f hc; exact hc.congr (Equiv.refl W) (fun _ _ ↦ Iff.rfl) (fun _ ↦ by simp)
    | cons c rest ih =>
      intro W R f hc
      by_cases hkc : keep c = true
      · refine (ih hc).congr (Equiv.refl W) (fun _ _ ↦ Iff.rfl) (fun w ↦ ?_)
        congr 1; funext i; by_cases hic : i = c <;> simp [hic, hkc]
      · have hkcf : keep c = false := Bool.eq_false_iff.mpr hkc
        refine (ih (hclear_coord c hc)).congr (Equiv.refl W) (fun _ _ ↦ Iff.rfl) (fun w ↦ ?_)
        congr 1; funext i; by_cases hic : i = c <;> simp [hic, hkcf]
  let children (t : Fin m) : List (Fin m) :=
    (Finset.univ.filter fun s : Fin m ↦ s ≠ t ∧ tParent hTD.isTree r₀ s = t).toList
  have hchild_dist : ∀ {t s : Fin m}, s ∈ children t →
      uDepth hTD.isTree r₀ t + 1 = uDepth hTD.isTree r₀ s := by
    intro t s hs
    obtain ⟨hst, hps⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2
    have hsr : s ≠ r₀ :=
      fun hr ↦ hst (by subst hr; exact (tParent_root hTD.isTree r₀).symm.trans hps)
    simpa [hps] using uDepth_tParent_add_one hTD.isTree hsr
  have hanc_split : ∀ {t x : Fin m},
      tAnc hTD.isTree r₀ t x ↔ x = t ∨ ∃ s ∈ children t, tAnc hTD.isTree r₀ s x := by
    intro t x; refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxt : x = t
      · exact Or.inl hxt
      · right
        have hstep : ∀ (l : ℕ) (z : Fin m), z ≠ t → (tParent hTD.isTree r₀)^[l] z = t →
            ∃ s ∈ children t, tAnc hTD.isTree r₀ s z := by
          intro l; induction l with
          | zero => intro z hzt h0; exact (hzt h0).elim
          | succ l ih_l =>
            intro z hzt hsucc; rw [Function.iterate_succ_apply] at hsucc
            let pz := tParent hTD.isTree r₀ z
            by_cases hpzt : pz = t
            · exact ⟨z, Finset.mem_toList.mpr (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hzt, hpzt⟩), tAnc_refl hTD.isTree r₀ z⟩
            · obtain ⟨s, hs, hsz⟩ := ih_l pz hpzt hsucc
              exact ⟨s, hs, tAnc_trans hTD.isTree hsz ⟨1, rfl⟩⟩
        exact hstep n x hxt hn
    · rcases h with rfl | ⟨s, hs, hsx⟩
      · exact tAnc_refl hTD.isTree r₀ x
      · exact tAnc_trans hTD.isTree ⟨1, (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2.2⟩ hsx
  have hchild_disj : ∀ {t s₁ s₂ x : Fin m},
      s₁ ∈ children t → s₂ ∈ children t →
      tAnc hTD.isTree r₀ s₁ x → tAnc hTD.isTree r₀ s₂ x → s₁ = s₂ := by
    intro t s₁ s₂ x hs₁ hs₂ h1 h2
    have hd1 := hchild_dist hs₁; have hd2 := hchild_dist hs₂
    rcases tAnc_total hTD.isTree h1 h2 with h12 | h21
    · by_cases hse : s₁ = s₂; · exact hse
      exact absurd (uDepth_lt_of_tAnc_ne hTD.isTree h12 hse) (by omega)
    · by_cases hse : s₁ = s₂; · exact hse
      exact absurd (uDepth_lt_of_tAnc_ne hTD.isTree h21 (Ne.symm hse)) (by omega)
  let SubPred (t : Fin m) (w : V) : Prop := tAnc hTD.isTree r₀ t (top w)
  have hSubV_step : ∀ (B : ℕ) (t : Fin m), m - uDepth hTD.isTree r₀ t ≤ B →
      Constructible (L := LType) (W := {w : V // SubPred t w})
        (fun x y ↦ D.Adj x.1 y.1) (fun x ↦ some (profile t x.1)) := by
    intro B; induction B with
    | zero => intro t _; have := uDepth_lt hTD.isTree r₀ t; omega
    | succ B ih =>
      intro t hB
      have hmerge_children : ∀ (cs : List (Fin m)),
          cs.Nodup → (∀ s ∈ cs, s ∈ children t) →
          Constructible (L := LType) (W := {w : V // ∃ s ∈ cs, SubPred s w})
            (fun x y ↦ D.Adj x.1 y.1) (fun x ↦ some (profile t x.1)) := by
        intro cs hnd hsub; induction cs with
        | nil =>
          have _ : IsEmpty {w : V // ∃ s ∈ ([] : List (Fin m)), SubPred s w} :=
            ⟨fun x ↦ by obtain ⟨_, _, hs, _⟩ := x; exact List.not_mem_nil hs⟩
          exact constructible_empty _ _
        | cons s rest ih_cs =>
          rw [List.nodup_cons] at hnd
          have hs_mem := hsub s List.mem_cons_self
          have hdist_s := hchild_dist hs_mem
          have hlt_s := uDepth_lt hTD.isTree r₀ s
          have hcs := ih s (by omega)
          have hcr := ih_cs hnd.2 (fun s' hs' ↦ hsub s' (List.mem_cons_of_mem _ hs'))
          let keep : Fin (k + 1) → Bool := fun c ↦ decide (∃ u ∈ X t, u ∈ X s ∧ col u = c)
          have hcs_m : Constructible (L := LType) (W := {w : V // SubPred s w})
              (fun x y ↦ D.Adj x.1 y.1) (fun x ↦ some (profile t x.1)) := by
            refine (hmask_coords keep (List.finRange (k + 1)) hcs).congr
              (Equiv.refl _) (fun _ _ ↦ Iff.rfl) (fun x ↦ ?_)
            congr 1; funext c
            simp only [Equiv.refl_apply, List.mem_finRange, true_and]
            obtain ⟨_, hps⟩ := (Finset.mem_filter.mp (Finset.mem_toList.mp hs_mem)).2
            by_cases hkeep : keep c = true
            · simp only [hkeep, Bool.true_eq_false, ↓reduceIte]
              obtain ⟨u, hut, hus, rfl⟩ := of_decide_eq_true hkeep
              rw [profile_spec hus, profile_spec hut]
            · simp only [Bool.eq_false_iff.mpr hkeep, ↓reduceIte]
              by_cases hex_t : ∃ u ∈ X t, col u = c
              · obtain ⟨u, hut, rfl⟩ := hex_t
                have hus : u ∉ X s := fun hus ↦ hkeep (decide_eq_true ⟨u, hut, hus, rfl⟩)
                have hnotU : ¬ (underlyingSimpleGraph D).Adj u x.1 := fun hadjU ↦ by
                  obtain ⟨t₁, hu₁, hw₁⟩ := hTD.exists_bag_of_adj hadjU
                  exact hus (hbag_convex
                    (tAnc_trans hTD.isTree (htop_anc u t hut) ⟨1, hps⟩)
                    (tAnc_trans hTD.isTree x.2 (htop_anc _ t₁ hw₁)) hu₁)
                have hn1 : ¬ D.Adj u x.1 := fun h1 ↦
                  hnotU (underlyingSimpleGraph_adj.mpr ⟨hD.ne_of_adj h1, Or.inl h1⟩)
                have hn2 : ¬ D.Adj x.1 u := fun h2 ↦
                  hnotU (underlyingSimpleGraph_adj.mpr ⟨(hD.ne_of_adj h2).symm, Or.inr h2⟩)
                rw [profile_spec hut, decide_eq_false hn1, decide_eq_false hn2, hzero]
              · simp only [profile, hex_t, ↓reduceDIte]
          let eqSplit : ({w : V // SubPred s w} ⊕ {w : V // ∃ s' ∈ rest, SubPred s' w}) ≃
              {w : V // ∃ s' ∈ s :: rest, SubPred s' w} :=
            { toFun
                | .inl x => ⟨x.1, s, List.mem_cons_self, x.2⟩
                | .inr y => ⟨y.1, y.2.choose,
                    List.mem_cons_of_mem s y.2.choose_spec.1, y.2.choose_spec.2⟩
              invFun := fun z ↦
                if hz : SubPred s z.1 then .inl ⟨z.1, hz⟩
                else .inr ⟨z.1, by
                  obtain ⟨s', hs', hanc⟩ := z.2
                  rcases List.mem_cons.mp hs' with rfl | hrest
                  · exact (hz hanc).elim
                  · exact ⟨s', hrest, hanc⟩⟩
              left_inv
                | .inl x => by simp only [x.2, ↓reduceDIte]
                | .inr y => by
                  obtain ⟨s', hs', hanc'⟩ := y.2
                  have hnot : ¬ SubPred s y.1 := fun hs_anc ↦
                    hnd.1 (hchild_disj hs_mem (hsub s' (List.mem_cons_of_mem _ hs'))
                      hs_anc hanc' ▸ hs')
                  simp only [hnot, ↓reduceDIte]
              right_inv := fun z ↦ by
                by_cases hz : SubPred s z.1 <;> simp only [hz, ↓reduceDIte] }
          refine (hcs_m.sum hcr).congr eqSplit (fun a b ↦ ?_) (fun a ↦ ?_)
          · rcases a with x₁ | y₁ <;> rcases b with x₂ | y₂
            · exact Iff.rfl
            · simp only [sumRel, eqSplit, false_iff]
              obtain ⟨s', hs', hanc'⟩ := y₂.2; intro hadj_c
              obtain ⟨t₁, hx₁, hy₁⟩ := hTD.exists_bag_of_adj
                (underlyingSimpleGraph_adj.mpr ⟨hD.ne_of_adj hadj_c, Or.inl hadj_c⟩)
              exact hnd.1 (hchild_disj hs_mem (hsub s' (List.mem_cons_of_mem _ hs'))
                (tAnc_trans hTD.isTree x₁.2 (htop_anc _ t₁ hx₁))
                (tAnc_trans hTD.isTree hanc' (htop_anc _ t₁ hy₁)) ▸ hs')
            · simp only [sumRel, eqSplit, false_iff]
              obtain ⟨s', hs', hanc'⟩ := y₁.2; intro hadj_c
              obtain ⟨t₁, hy₁, hx₁⟩ := hTD.exists_bag_of_adj
                (underlyingSimpleGraph_adj.mpr ⟨hD.ne_of_adj hadj_c, Or.inl hadj_c⟩)
              exact hnd.1 (hchild_disj hs_mem (hsub s' (List.mem_cons_of_mem _ hs'))
                (tAnc_trans hTD.isTree x₂.2 (htop_anc _ t₁ hx₁))
                (tAnc_trans hTD.isTree hanc' (htop_anc _ t₁ hy₁)) ▸ hs')
            · exact Iff.rfl
          · rcases a with _ | _ <;> rfl
      have hBase := hmerge_children (children t) (Finset.nodup_toList _) (fun _ h ↦ h)
      let newVs : List V := (Finset.univ.filter fun v : V ↦ top v = t).toList
      have hadd_new : ∀ (vs : List V), vs.Nodup → (∀ v ∈ vs, top v = t) →
          Constructible (L := LType)
            (W := {w : V // (∃ s ∈ children t, SubPred s w) ∨ w ∈ vs})
            (fun x y ↦ D.Adj x.1 y.1) (fun x ↦ some (profile t x.1)) := by
        intro vs hnd_vs htop_vs; induction vs with
        | nil =>
          exact hBase.congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
            (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
        | cons v rest ih_vs =>
          rw [List.nodup_cons] at hnd_vs
          have hrest := ih_vs hnd_vs.2 (fun v' hv' ↦ htop_vs v' (List.mem_cons_of_mem _ hv'))
          have hv_top : top v = t := htop_vs v List.mem_cons_self
          have hv_bag : v ∈ X t := hv_top ▸ htop_mem v
          have hv_not : ¬ ((∃ s ∈ children t, SubPred s v) ∨ v ∈ rest) := by
            rintro (⟨s, hs, l, hl⟩ | hmem)
            · have hd := hchild_dist hs
              have hle := uDepth_iterate_le hTD.isTree r₀ l (top v)
              rw [hl, hv_top] at hle; omega
            · exact hnd_vs.1 hmem
          have hU := hrest.sum (constructible_vertex (none : LType))
          let outPairs : List {pair : LType × LType // pair.1 ≠ pair.2} :=
            ((Finset.univ.filter fun p : Fin (k + 1) → P ↦ fwd (p (col v)) = true).toList).map
              fun p ↦ ⟨(none, some p), by simp⟩
          let inPairs : List {pair : LType × LType // pair.1 ≠ pair.2} :=
            ((Finset.univ.filter fun p : Fin (k + 1) → P ↦ bwd (p (col v)) = true).toList).map
              fun p ↦ ⟨(some p, none), by simp⟩
          have hConn := (hU.arcList (outPairs ++ inPairs)).relabel none (some (profile t v))
          let eqStep : ({w : V // (∃ s ∈ children t, SubPred s w) ∨ w ∈ rest} ⊕ Unit) ≃
              {w : V // (∃ s ∈ children t, SubPred s w) ∨ w ∈ v :: rest} :=
            { toFun
                | .inl x => ⟨x.1, x.2.imp id (List.mem_cons_of_mem v)⟩
                | .inr () => ⟨v, Or.inr List.mem_cons_self⟩
              invFun := fun z ↦
                if hzv : z.1 = v then .inr ()
                else .inl ⟨z.1, z.2.imp id (fun hm ↦ (List.mem_cons.mp hm).resolve_left hzv)⟩
              left_inv
                | .inl x => by
                  have hne : x.1 ≠ v := fun heq ↦ hv_not (heq ▸ x.2)
                  simp only [hne, ↓reduceDIte]
                | .inr () => by simp only [↓reduceDIte]
              right_inv := fun z ↦ by
                by_cases hzv : z.1 = v
                · simp only [hzv, ↓reduceDIte]; ext; exact hzv.symm
                · simp only [hzv, ↓reduceDIte] }
          refine hConn.congr eqStep (fun a b ↦ ?_) (fun a ↦ ?_)
          · rcases a with x | u₁ <;> rcases b with y | u₂
            · simp only [sumRel, eqStep, Sum.elim_inl, outPairs, inPairs, List.mem_append,
                List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨fun h ↦ h.elim id (fun ⟨pair, hp, h1, h2⟩ ↦ ?_), Or.inl⟩
              rcases hp with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
              · cases h1
              · cases h2
            · cases u₂
              simp only [sumRel, eqStep, Sum.elim_inl, Sum.elim_inr, false_or, outPairs, inPairs,
                List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
                Finset.mem_univ, true_and]
              refine ⟨?_, fun hadj_xv ↦ ⟨⟨(some (profile t x.1), none), by simp⟩,
                Or.inr ⟨profile t x.1, by rw [profile_spec hv_bag]; exact (hbwd v x.1).mp hadj_xv,
                  rfl⟩, rfl, rfl⟩⟩
              rintro ⟨pair, (⟨p, _, rfl⟩ | ⟨p, hp_bwd, rfl⟩), h1, _⟩
              · cases h1
              · injection h1 with hpeq; rw [← hpeq, profile_spec hv_bag] at hp_bwd
                exact (hbwd v x.1).mpr hp_bwd
            · cases u₁
              simp only [sumRel, eqStep, Sum.elim_inl, Sum.elim_inr, false_or, outPairs, inPairs,
                List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
                Finset.mem_univ, true_and]
              refine ⟨?_, fun hadj_vy ↦ ⟨⟨(none, some (profile t y.1)), by simp⟩,
                Or.inl ⟨profile t y.1, by rw [profile_spec hv_bag]; exact (hfwd v y.1).mp hadj_vy,
                  rfl⟩, rfl, rfl⟩⟩
              rintro ⟨pair, (⟨p, hp_fwd, rfl⟩ | ⟨p, _, rfl⟩), h1, h2⟩
              · injection h2 with hpeq; rw [← hpeq, profile_spec hv_bag] at hp_fwd
                exact (hfwd v y.1).mpr hp_fwd
              · cases h1
            · cases u₁; cases u₂
              simp only [sumRel, eqStep, Equiv.coe_fn_mk, Sum.elim_inr, false_or, hD v, iff_false]
              rintro ⟨pair, _, h1, h2⟩; exact pair.2 (h1.symm.trans h2)
          · rcases a with x | ⟨⟩ <;> simp [eqStep]
      have hAll := hadd_new newVs (Finset.nodup_toList _)
        (fun v hv ↦ (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2)
      exact hAll.congr (Equiv.subtypeEquivRight fun w ↦ by
        simp only [SubPred, newVs, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hanc_split, or_comm]) (fun _ _ ↦ Iff.rfl) (fun _ ↦ rfl)
  obtain ⟨eRoot, eqvRoot, _, hadjRoot⟩ := hSubV_step m r₀ (by omega)
  let eqL : LType ≃ Fin (Fintype.card LType) := Fintype.equivFin LType
  let subRootEquiv : {w : V // SubPred r₀ w} ≃ V :=
    ⟨Subtype.val, fun w ↦ ⟨w, tAnc_root hTD.isTree r₀ (top w)⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨eRoot.toDirCwExpr eqL, ⟨{
    toEquiv := (eRoot.toDirCwExprEquiv eqL).trans (eqvRoot.trans subRootEquiv)
    map_adj_iff := fun {x y} ↦ ((eRoot.toDirCwExpr_adj eqL x y).trans (hadjRoot _ _)).symm }⟩⟩

/-- **Courcelle–Olariu Directed Clique-Width Bound**: every finite loopless digraph `D` whose
underlying simple graph has treewidth at most `k` admits a directed `(4 ^ (k + 1) + 1)`-expression:
`HasDirectedCliqueWidth D (4 ^ (k + 1) + 1)`. -/
theorem IsLoopless.hasDirectedCliqueWidth_of_hasTreewidthLe {V : Type*} [Finite V]
    {D : Digraph V} (hD : IsLoopless D) {k : ℕ}
    (htw : (underlyingSimpleGraph D).HasTreewidthLe k) :
    HasDirectedCliqueWidth D (4 ^ (k + 1) + 1) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨m, T, X, hTD, hbags⟩ := htw
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hEmpty : IsEmpty V := ⟨fun v ↦ Fin.elim0 (hTD.exists_mem_of_vertex v).choose⟩
    exact (hasDirectedCliqueWidth_zero_iff.mpr hEmpty).mono (Nat.zero_le _)
  have hcw := constructible_of_treeDecomposition (P := Bool × Bool)
    (false, false) Prod.mk Prod.fst Prod.snd rfl D hD
    (fun _ _ ↦ decide_eq_true_iff.symm) (fun _ _ ↦ decide_eq_true_iff.symm)
    hm T X hTD hbags
  have hcard : Fintype.card (Option (Fin (k + 1) → Bool × Bool)) = 4 ^ (k + 1) + 1 := by
    simp only [Fintype.card_option, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool]
  rwa [hcard] at hcw

/-- **Courcelle–Olariu Directed Clique-Width Theorem**: for every finite loopless digraph `D`,
`directedCliqueWidth D ≤ 4 ^ ((underlyingSimpleGraph D).treewidth + 1) + 1`. -/
theorem IsLoopless.directedCliqueWidth_le_four_pow_treewidth_add_one {V : Type*} [Finite V]
    {D : Digraph V} (hD : IsLoopless D) :
    directedCliqueWidth D ≤ 4 ^ ((underlyingSimpleGraph D).treewidth + 1) + 1 :=
  (hD.directedCliqueWidth_le_iff).mpr
    (hD.hasDirectedCliqueWidth_of_hasTreewidthLe (underlyingSimpleGraph D).hasTreewidthLe_treewidth)

/-- **Courcelle–Olariu Undirected Clique-Width Theorem**: for every finite simple graph `G`,
`G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1`. -/
theorem cliqueWidth_le_two_pow_treewidth_add_one {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.cliqueWidth ≤ 2 ^ (G.treewidth + 1) + 1 := by
  classical
  let k := G.treewidth
  obtain ⟨m, T, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hEmpty : IsEmpty V := ⟨fun v ↦ Fin.elim0 (hTD.exists_mem_of_vertex v).choose⟩
    rw [SimpleGraph.cliqueWidth_le_iff]
    exact ⟨.empty, ⟨{
      toEquiv := ⟨fun x : Empty ↦ x.elim, isEmptyElim, fun x ↦ x.elim, isEmptyElim⟩
      map_rel_iff' := fun {x} ↦ x.elim }⟩⟩
  have hTD' : (underlyingSimpleGraph (ofSimpleGraph G)).IsTreeDecomposition T X := by
    rwa [underlyingSimpleGraph_ofSimpleGraph]
  have hDir := constructible_of_treeDecomposition (P := Bool)
    false (fun a _ ↦ a) id id rfl (ofSimpleGraph G) (isLoopless_ofSimpleGraph G)
    (fun u v ↦ by rw [ofSimpleGraph_adj]; exact decide_eq_true_iff.symm)
    (fun u v ↦ by
      rw [ofSimpleGraph_adj, ofSimpleGraph_adj, G.adj_comm]
      exact decide_eq_true_iff.symm)
    hm T X hTD' hbags
  have hcard : Fintype.card (Option (Fin (k + 1) → Bool)) = 2 ^ (k + 1) + 1 := by
    simp [Fintype.card_option]
  have hCw := hDir.hasCliqueWidth_underlyingSimpleGraph
  rw [underlyingSimpleGraph_ofSimpleGraph, hcard] at hCw
  exact SimpleGraph.cliqueWidth_le_iff.mpr hCw

end CourcelleOlariu

end PaperLib.Digraph
