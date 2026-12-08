module

public import Mathlib.CategoryTheory.Endomorphism
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
public import TauCeti.GroupTheory.GraphOfGroups.BaseVertex
public import TauCeti.GroupTheory.GraphOfGroups.Path

import TauCeti.GroupTheory.GraphOfGroups.OneEdge

/-!
# Higgins's Fundamental Groupoid and Serre's Spanning-Tree Presentation Isomorphism

For a graph of groups `𝔸` over a Serre graph `Γ`, this module constructs Higgins's fundamental
groupoid `TauCeti.GraphOfGroups.FundamentalGroupoid 𝔸`, establishes the change-of-basepoint
isomorphisms between the path fundamental groups `π₁(𝔸, a)` along `𝔸`-paths and Serre-graph paths,
and proves Serre's spanning-tree isomorphism `π₁(𝔸, a) ≃* π₁(𝔸, T)` for any spanning tree `T` of
`Γ` and base vertex `a`.

* **Lifting Serre-graph paths (`TauCeti.GraphOfGroups.Path.ofGraphPath`)**: Every quiver path in
  `Γ` lifts to a pure-dart `𝔸`-path, preserving concatenation, reversal, length, dart weights in
  `π₁(𝔸, T)`, and backtrack homotopy (`TauCeti.GraphOfGroups.Path.Homotopic.of_graphHomotopic`).
* **Higgins's fundamental groupoid (`TauCeti.GraphOfGroups.FundamentalGroupoid`)**: Objects are the
  vertices of `Γ` and morphisms from `⟨a⟩` to `⟨b⟩` are homotopy classes of `𝔸`-paths from `a` to
  `b`. Vertex group elements give endomorphisms `vertexArrow a g` and darts give morphisms
  `dartArrow e` satisfying the edge-conjugation relation
  `dartArrow (Γ.dart e) ≫ vertexArrow (Γ.tgt e) (𝔸.ω e c) =
  vertexArrow (Γ.src e) (𝔸.α e c) ≫ dartArrow (Γ.dart e)`. Both `(End ⟨a⟩)ᵐᵒᵖ` and `End ⟨a⟩`
  are canonically isomorphic to `π₁(𝔸, a)` via `endMulOpEquiv` and `endEquiv`.
* **Change of basepoint (`TauCeti.GraphOfGroups.π₁.conjPathEquiv`)**: Conjugation by any `𝔸`-path
  `p` from `a` to `b` defines an explicit group isomorphism `π₁(𝔸, b) ≃* π₁(𝔸, a)` compatible with
  `vertexHom` and `toπ₁Tree`. In particular, `π₁(𝔸, a)` and `π₁(𝔸, b)` are isomorphic whenever `a`
  and `b` are joined by a path in `Γ`, hence across any preconnected Serre graph.
* **Serre's spanning-tree isomorphism (`TauCeti.SerreGraph.SpanningTree.π₁Equivπ₁Tree`)**: Given a
  spanning tree `T` of `Γ` and a base vertex `a`, reading closed `𝔸`-paths in `π₁(𝔸, T.darts)` is
  mutually inverse to `fromπ₁Tree`, which conjugates each vertex group `A_v` along the tree geodesic
  `T.path a v` and sends each dart `e` to its based tree loop at `a`. Consequently `π₁(𝔸, T₁.darts)`
  and `π₁(𝔸, T₂.darts)` are canonically isomorphic via `π₁TreeEquiv` for any two spanning trees
  `T₁` and `T₂`.

## Main declarations

* `TauCeti.GraphOfGroups.Path.ofGraphPath`, `TauCeti.GraphOfGroups.Path.Homotopic.of_graphHomotopic`
* `TauCeti.GraphOfGroups.FundamentalGroupoid`, `TauCeti.GraphOfGroups.FundamentalGroupoid.quotMk`,
  `TauCeti.GraphOfGroups.FundamentalGroupoid.vertexArrow`,
  `TauCeti.GraphOfGroups.FundamentalGroupoid.dartArrow`,
  `TauCeti.GraphOfGroups.FundamentalGroupoid.endMulOpEquiv`,
  `TauCeti.GraphOfGroups.FundamentalGroupoid.endEquiv`
* `TauCeti.GraphOfGroups.π₁.conjPathEquiv`,
  `TauCeti.GraphOfGroups.π₁.nonempty_mulEquiv_of_path`
* `TauCeti.SerreGraph.SpanningTree.fromπ₁Tree`,
  `TauCeti.SerreGraph.SpanningTree.π₁Equivπ₁Tree`,
  `TauCeti.SerreGraph.SpanningTree.π₁TreeEquiv`
-/

public section

open CategoryTheory

universe u v w x

namespace TauCeti

namespace GraphOfGroups

/-! ### Lifting Serre-graph paths to `𝔸`-paths -/

namespace Path

section OfGraphPath

variable {Γ : SerreGraph.{u, v}}

/-- Lift a Serre-graph path `p : Γ.Path a b` to an `𝔸`-path from `⟨a⟩` to `⟨b⟩` by reading each
dart arrow along `p` as a dart letter with no intermediate vertex-group letters. -/
def ofGraphPath (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b : Γ.V} (p : Γ.Path a b) :
    𝔸.Path ⟨a⟩ ⟨b⟩ :=
  (Prefunctor.mk (fun v ↦ (⟨v⟩ : 𝔸.LetterVertex)) fun e ↦ Letter.dart e).mapPath p

/-- `Path.ofGraphPath` is the path map of the quiver prefunctor sending vertices `v` to `⟨v⟩` and
dart arrows `e` to `Letter.dart e`. -/
theorem ofGraphPath_def (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b : Γ.V} (p : Γ.Path a b) :
    ofGraphPath 𝔸 p =
      (Prefunctor.mk (fun v ↦ (⟨v⟩ : 𝔸.LetterVertex)) fun e ↦ Letter.dart e).mapPath p := (rfl)

/-- Lifting the empty Serre-graph path yields the empty `𝔸`-path. -/
@[simp, grind =] theorem ofGraphPath_nil (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a : Γ.V} :
    ofGraphPath 𝔸 (Quiver.Path.nil : Γ.Path a a) = .nil := (rfl)

/-- Lifting `p.cons e` appends the dart letter `e` to `ofGraphPath 𝔸 p`. -/
@[simp, grind =] theorem ofGraphPath_cons (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b c : Γ.V}
    (p : Γ.Path a b) (e : b ⟶ c) :
    ofGraphPath 𝔸 (p.cons e) = (ofGraphPath 𝔸 p).cons (Letter.dart e) := (rfl)


/-- Lifting a single-dart graph path `e.toPath` yields `Path.ofDart e`. -/
@[simp, grind =]
theorem ofGraphPath_toPath (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b : Γ.V} (e : a ⟶ b) :
    ofGraphPath 𝔸 e.toPath = ofDart e := by
  rw [← Quiver.Path.nil_comp (ofDart e), comp_ofDart]
  rfl

/-- Pure-dart lifting preserves path concatenation. -/
@[simp, grind =] theorem ofGraphPath_comp (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    ofGraphPath 𝔸 (p.comp q) = (ofGraphPath 𝔸 p).comp (ofGraphPath 𝔸 q) :=
  Prefunctor.mapPath_comp _ p q


/-- Pure-dart lifting commutes with path reversal. -/
@[simp, grind =]
theorem ofGraphPath_reverse (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b : Γ.V} (p : Γ.Path a b) :
    ofGraphPath 𝔸 p.reverse = (ofGraphPath 𝔸 p).reverse := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    simp only [ofGraphPath_cons, ofGraphPath_nil, Quiver.Path.reverse, ofGraphPath_comp, ih,
      Quiver.Hom.toPath, Letter.reverse_dart]


/-- Pure-dart lifting preserves path length. -/
@[simp, grind =]
theorem ofGraphPath_length (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {a b : Γ.V} (p : Γ.Path a b) :
    (ofGraphPath 𝔸 p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

/-- Evaluating `ofGraphPath 𝔸 p` in `π₁Tree 𝔸 T` multiplies the dart generators along `p`. -/
@[simp, grind =] theorem toπ₁Tree_ofGraphPath (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (T : Set Γ.E)
    {a b : Γ.V} (p : Γ.Path a b) :
    (ofGraphPath 𝔸 p).toπ₁Tree T =
      p.weight (fun {u v : Γ.V} (e : u ⟶ v) ↦ π₁Tree.edge T e.1) := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- If every dart traversed by a Serre-graph path `p` belongs to `T`, then the lifted `𝔸`-path
`Path.ofGraphPath 𝔸 p` maps to `1` in `π₁(𝔸, T)`. -/
theorem toπ₁Tree_ofGraphPath_eq_one (𝔸 : GraphOfGroups.{u, v, w, x} Γ) {T : Set Γ.E}
    {a b : Γ.V} (p : Γ.Path a b) (hp : ∀ e ∈ SerreGraph.Path.darts Γ p, e ∈ T) :
    (ofGraphPath 𝔸 p).toπ₁Tree T = 1 := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [ofGraphPath_cons, toπ₁Tree_cons, ih fun d hd ↦ hp d (by simp [hd]),
      Letter.toπ₁Tree_dart, π₁Tree.edge_eq_one (hp e.1 (by simp)), mul_one]

/-- Backtrack-homotopic paths in the underlying Serre graph `Γ` lift to homotopic `𝔸`-paths. -/
theorem Homotopic.of_graphHomotopic {𝔸 : GraphOfGroups.{u, v, w, x} Γ} {a b : Γ.V}
    {p q : Γ.Path a b} (h : SerreGraph.Path.Homotopic Γ p q) :
    (ofGraphPath 𝔸 p).Homotopic (ofGraphPath 𝔸 q) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ e ih => exact ih.cons (Letter.dart e)
  | backtrack p e => exact .dart_reverse (ofGraphPath 𝔸 p) e

end OfGraphPath

end Path

/-! ### Higgins's fundamental groupoid -/

section FundamentalGroupoid

variable {Γ : SerreGraph.{u, v}}

/-- Higgins's fundamental groupoid of a graph of groups `𝔸` over a Serre graph `Γ`: its objects
are the vertices of `Γ` and its morphisms from `⟨a⟩` to `⟨b⟩` are homotopy classes of `𝔸`-paths
from `a` to `b`, composed by path concatenation and inverted by path reversal. -/
@[ext] structure FundamentalGroupoid (𝔸 : GraphOfGroups.{u, v, w, x} Γ) : Type u where
  /-- The vertex of `Γ` underlying an object of the fundamental groupoid. -/
  as : Γ.V

namespace FundamentalGroupoid

/-- The `CategoryTheory.Groupoid` structure on `FundamentalGroupoid 𝔸`, with morphisms given by
homotopy classes of `𝔸`-paths, composition by `Quiver.Path.comp`, and inverses by
`Quiver.Path.reverse`. -/
instance instGroupoid (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    Groupoid.{max u v w} (FundamentalGroupoid 𝔸) where
  Hom x y := Quotient (Path.setoid 𝔸 ⟨x.as⟩ ⟨y.as⟩)
  id _ := Quotient.mk _ .nil
  comp := Quotient.map₂ Quiver.Path.comp fun _ _ hp _ _ hq ↦ hp.comp hq
  id_comp := by
    intro x y f
    induction f using Quotient.ind with | _ p =>
    exact congrArg (Quotient.mk _) (Quiver.Path.nil_comp p)
  comp_id := by
    intro x y f
    induction f using Quotient.ind with | _ _ => rfl
  assoc := by
    intro a b c d f g h
    induction f using Quotient.ind with | _ p =>
    induction g using Quotient.ind with | _ q =>
    induction h using Quotient.ind with | _ r =>
    exact congrArg (Quotient.mk _) (Quiver.Path.comp_assoc p q r)
  inv := Quotient.map Quiver.Path.reverse fun _ _ hp ↦ hp.reverse
  inv_comp := by
    intro x y f
    induction f using Quotient.ind with | _ p =>
    exact Quotient.sound (Path.Homotopic.reverse_comp p)
  comp_inv := by
    intro x y f
    induction f using Quotient.ind with | _ p =>
    exact Quotient.sound (Path.Homotopic.comp_reverse p)

section Morphisms

variable {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

/-- The morphism in `FundamentalGroupoid 𝔸` represented by an `𝔸`-path `p` from `a` to `b`. -/
def quotMk {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) : (⟨a⟩ : FundamentalGroupoid 𝔸) ⟶ ⟨b⟩ :=
  Quotient.mk _ p

/-- `FundamentalGroupoid.quotMk` is the quotient projection onto homotopy classes of `𝔸`-paths. -/
theorem quotMk_def {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    quotMk p = Quotient.mk (Path.setoid 𝔸 ⟨a⟩ ⟨b⟩) p := (rfl)

/-- Every morphism in `FundamentalGroupoid 𝔸` is represented by an `𝔸`-path. -/
theorem quotMk_surjective {a b : Γ.V} :
    Function.Surjective (quotMk : 𝔸.Path ⟨a⟩ ⟨b⟩ → ((⟨a⟩ : FundamentalGroupoid 𝔸) ⟶ ⟨b⟩)) :=
  Quotient.mk_surjective

/-- Prove a property of morphisms in `FundamentalGroupoid 𝔸` by checking it on representing
`𝔸`-paths. -/
@[elab_as_elim]
theorem hom_induction_on {x y : FundamentalGroupoid 𝔸} {P : (x ⟶ y) → Prop} (f : x ⟶ y)
    (h : ∀ p : 𝔸.Path ⟨x.as⟩ ⟨y.as⟩, P (quotMk p)) : P f := Quotient.ind h f

/-- Two `𝔸`-paths define the same morphism in `FundamentalGroupoid 𝔸` if and only if they are
homotopic. -/
theorem quotMk_eq_quotMk_iff {a b : Γ.V} {p q : 𝔸.Path ⟨a⟩ ⟨b⟩} :
    quotMk p = quotMk q ↔ p.Homotopic q := Quotient.eq

/-- The homotopy class of the empty path at `a` is the identity morphism in
`FundamentalGroupoid 𝔸`. -/
@[simp, grind =] theorem quotMk_nil {a : Γ.V} :
    quotMk (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) = 𝟙 (⟨a⟩ : FundamentalGroupoid 𝔸) := (rfl)

/-- Concatenation of `𝔸`-paths descends to composition in `FundamentalGroupoid 𝔸`. -/
@[simp, grind =] theorem quotMk_comp {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (q : 𝔸.Path ⟨b⟩ ⟨c⟩) :
    quotMk (p.comp q) = quotMk p ≫ quotMk q := (rfl)

/-- Path reversal descends to morphism inversion in `FundamentalGroupoid 𝔸`. -/
@[simp, grind =] theorem quotMk_reverse {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    quotMk p.reverse = CategoryTheory.inv (quotMk p) :=
  Groupoid.inv_eq_inv (quotMk p)

/-- The categorical inverse of `quotMk p` in `FundamentalGroupoid 𝔸` is represented by
`p.reverse`. -/
theorem inv_quotMk {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    CategoryTheory.inv (quotMk p) = quotMk p.reverse :=
  (quotMk_reverse p).symm

/-- The endomorphism of `⟨a⟩` in `FundamentalGroupoid 𝔸` given by an element `g` of the vertex
group `A_a`. -/
def vertexArrow (a : Γ.V) (g : 𝔸.vertexGroup a) : (⟨a⟩ : FundamentalGroupoid 𝔸) ⟶ ⟨a⟩ :=
  quotMk (Path.ofVertex g)

/-- `FundamentalGroupoid.vertexArrow` sends `g` to the homotopy class of `Path.ofVertex g`. -/
theorem vertexArrow_def (a : Γ.V) (g : 𝔸.vertexGroup a) :
    vertexArrow a g = quotMk (Path.ofVertex g) := (rfl)

/-- The identity vertex-group element maps to the identity endomorphism. -/
@[simp, grind =] theorem vertexArrow_one (a : Γ.V) :
    vertexArrow (𝔸 := 𝔸) a 1 = 𝟙 (⟨a⟩ : FundamentalGroupoid 𝔸) := by
  rw [vertexArrow_def, ← quotMk_nil, quotMk_eq_quotMk_iff,
    ← Quiver.Path.nil_comp (Path.ofVertex 1), Path.comp_ofVertex]
  exact Path.Homotopic.one .nil

/-- Vertex-group multiplication maps to diagrammatic composition of `vertexArrow`. -/
@[simp, grind =] theorem vertexArrow_mul (a : Γ.V) (g h : 𝔸.vertexGroup a) :
    vertexArrow a (g * h) = vertexArrow a g ≫ vertexArrow a h := by
  rw [vertexArrow_def, vertexArrow_def, vertexArrow_def, ← quotMk_comp, quotMk_eq_quotMk_iff,
    ← Quiver.Path.nil_comp (Path.ofVertex (g * h)), Path.comp_ofVertex,
    ← Quiver.Path.nil_comp (Path.ofVertex g), Path.comp_ofVertex, Path.comp_ofVertex]
  exact (Path.Homotopic.mul .nil g h).symm

/-- Vertex-group inversion maps to morphism inversion of `vertexArrow`. -/
@[simp, grind =] theorem vertexArrow_inv (a : Γ.V) (g : 𝔸.vertexGroup a) :
    vertexArrow a g⁻¹ = CategoryTheory.inv (vertexArrow a g) := by
  rw [vertexArrow_def, vertexArrow_def, ← Path.reverse_ofVertex, quotMk_reverse]

/-- The morphism from `⟨a⟩` to `⟨b⟩` in `FundamentalGroupoid 𝔸` given by a dart arrow `e : a ⟶ b`
of `Γ`. -/
def dartArrow {a b : Γ.V} (e : a ⟶ b) : (⟨a⟩ : FundamentalGroupoid 𝔸) ⟶ ⟨b⟩ :=
  quotMk (Path.ofDart e)

/-- `FundamentalGroupoid.dartArrow` sends `e` to the homotopy class of `Path.ofDart e`. -/
theorem dartArrow_def {a b : Γ.V} (e : a ⟶ b) :
    dartArrow (𝔸 := 𝔸) e = quotMk (Path.ofDart e) := (rfl)

/-- Reversing a quiver dart inverts its morphism in `FundamentalGroupoid 𝔸`. -/
@[simp, grind =] theorem dartArrow_reverse {a b : Γ.V} (e : a ⟶ b) :
    dartArrow (𝔸 := 𝔸) (Quiver.reverse e) = CategoryTheory.inv (dartArrow e) := by
  rw [dartArrow_def, dartArrow_def, ← Path.reverse_ofDart, quotMk_reverse]

/-- In `FundamentalGroupoid 𝔸`, the dart morphism `dartArrow (Γ.dart e)` intertwines the boundary
monomorphisms `ω_e` and `α_e` via `e ≫ ω_e(c) = α_e(c) ≫ e`. -/
theorem dartArrow_comp_vertexArrow_ω (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    dartArrow (Γ.dart e) ≫ vertexArrow (Γ.tgt e) (𝔸.ω e c) =
      vertexArrow (Γ.src e) (𝔸.α e c) ≫ dartArrow (Γ.dart e) := by
  rw [dartArrow_def, vertexArrow_def, vertexArrow_def, ← quotMk_comp, ← quotMk_comp,
    quotMk_eq_quotMk_iff,
    ← Quiver.Path.nil_comp (Path.ofDart (Γ.dart e)), Path.comp_ofDart, Path.comp_ofVertex,
    ← Quiver.Path.nil_comp (Path.ofVertex (𝔸.α e c)), Path.comp_ofVertex]
  exact Path.Homotopic.dart_ω e c .nil

/-- Edge-conjugation relation in `FundamentalGroupoid 𝔸`: conjugating `ω_e(c)` by
`dartArrow (Γ.dart e)` yields `α_e(c)`. -/
theorem dartArrow_comp_vertexArrow_ω_comp_inv (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    dartArrow (Γ.dart e) ≫ vertexArrow (Γ.tgt e) (𝔸.ω e c) ≫
        CategoryTheory.inv (dartArrow (Γ.dart e)) =
      vertexArrow (Γ.src e) (𝔸.α e c) := by
  rw [← Category.assoc, dartArrow_comp_vertexArrow_ω, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

end Morphisms

section EndEquiv

/-- The canonical group isomorphism `(End ⟨a⟩)ᵐᵒᵖ ≃* π₁(𝔸, a)` sending `op (.of (quotMk p))` to
`π₁.mk p`. Taking the multiplicative opposite aligns `CategoryTheory.End`'s reverse-order
composition `f * g = g ≫ f` with path concatenation in `π₁(𝔸, a)`. -/
def endMulOpEquiv (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V) :
    (End (⟨a⟩ : FundamentalGroupoid 𝔸))ᵐᵒᵖ ≃* π₁ 𝔸 a where
  toFun m := Quotient.lift π₁.mk (fun _ _ h ↦ π₁.mk_eq_mk_iff.mpr h) m.unop.asHom
  invFun g := MulOpposite.op (.of (π₁.lift quotMk (fun _ _ h ↦ quotMk_eq_quotMk_iff.mpr h) g))
  left_inv m := by
    induction m using MulOpposite.rec' with | h e =>
    rcases e with ⟨f⟩
    induction f using hom_induction_on with | h p =>
    change MulOpposite.op (End.of (π₁.lift quotMk _ (π₁.mk p))) = _
    rw [π₁.lift_mk]
  right_inv g := by
    induction g using π₁.induction_on with | h p =>
    change Quotient.lift π₁.mk _ (π₁.lift quotMk _ (π₁.mk p)) = _
    rw [π₁.lift_mk]
    rfl
  map_mul' m₁ m₂ := by
    induction m₁ using MulOpposite.rec' with | h e₁ =>
    induction m₂ using MulOpposite.rec' with | h e₂ =>
    rcases e₁ with ⟨f₁⟩
    rcases e₂ with ⟨f₂⟩
    induction f₁ using hom_induction_on with | h p₁ =>
    induction f₂ using hom_induction_on with | h p₂ =>
    exact π₁.mk_comp p₁ p₂

/-- Forward evaluation of `endMulOpEquiv` on an opposite path-class endomorphism. -/
@[simp, grind =] theorem endMulOpEquiv_op_of_quotMk (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)
    (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    endMulOpEquiv 𝔸 a (MulOpposite.op (.of (quotMk p))) = π₁.mk p := (rfl)

/-- Inverse evaluation of `endMulOpEquiv` on a loop class `π₁.mk p`. -/
@[simp, grind =] theorem endMulOpEquiv_symm_mk (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)
    (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    (endMulOpEquiv 𝔸 a).symm (π₁.mk p) = MulOpposite.op (.of (quotMk p)) := by
  apply (endMulOpEquiv 𝔸 a).injective
  simp

/-- The group isomorphism `End ⟨a⟩ ≃* π₁(𝔸, a)` sending `.of (quotMk p)` to
`π₁.mk p.reverse = (π₁.mk p)⁻¹`. Inversion reconciles `CategoryTheory.End`'s reverse-order
multiplication `f * g = g ≫ f` with path concatenation in `π₁(𝔸, a)`. -/
def endEquiv (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V) :
    End (⟨a⟩ : FundamentalGroupoid 𝔸) ≃* π₁ 𝔸 a where
  toFun e := Quotient.lift (fun p ↦ π₁.mk p.reverse)
    (fun _ _ (h : Path.Homotopic _ _) ↦ π₁.mk_eq_mk_iff.mpr h.reverse) e.asHom
  invFun g := .of (π₁.lift (fun p ↦ quotMk p.reverse)
    (fun _ _ h ↦ quotMk_eq_quotMk_iff.mpr h.reverse) g)
  left_inv e := by
    rcases e with ⟨f⟩
    induction f using hom_induction_on with | h p =>
    change End.of (π₁.lift _ _ (π₁.mk p.reverse)) = _
    rw [π₁.lift_mk, Quiver.Path.reverse_reverse]
  right_inv g := by
    induction g using π₁.induction_on with | h p =>
    change Quotient.lift _ _ (π₁.lift _ _ (π₁.mk p)) = _
    rw [π₁.lift_mk]
    change π₁.mk p.reverse.reverse = π₁.mk p
    rw [Quiver.Path.reverse_reverse]
  map_mul' e₁ e₂ := by
    rcases e₁ with ⟨f₁⟩
    rcases e₂ with ⟨f₂⟩
    induction f₁ using hom_induction_on with | h p₁ =>
    induction f₂ using hom_induction_on with | h p₂ =>
    change π₁.mk (p₂.comp p₁).reverse = π₁.mk p₁.reverse * π₁.mk p₂.reverse
    rw [Quiver.Path.reverse_comp, π₁.mk_comp]

/-- Forward evaluation of `endEquiv` sends `[p]` to `(π₁.mk p)⁻¹`. -/
@[simp, grind =] theorem endEquiv_of_quotMk (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)
    (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    endEquiv 𝔸 a (.of (quotMk p)) = (π₁.mk p)⁻¹ :=
  π₁.mk_reverse p

/-- Inverse evaluation of `endEquiv` sends `π₁.mk p` to `[p]⁻¹`. -/
@[simp, grind =] theorem endEquiv_symm_mk (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (a : Γ.V)
    (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    (endEquiv 𝔸 a).symm (π₁.mk p) = (.of (quotMk p))⁻¹ := by
  apply (endEquiv 𝔸 a).injective
  rw [MulEquiv.apply_symm_apply, map_inv, endEquiv_of_quotMk, inv_inv]

end EndEquiv

end FundamentalGroupoid

end FundamentalGroupoid

/-! ### Change-of-basepoint isomorphism on `π₁` -/

namespace π₁

section ConjPath

variable {Γ : SerreGraph.{u, v}} {𝔸 : GraphOfGroups.{u, v, w, x} Γ}

private def conjPathFun {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) : π₁ 𝔸 b → π₁ 𝔸 a :=
  lift (fun q ↦ mk ((p.comp q).comp p.reverse)) fun _ _ h ↦
    mk_eq_mk_iff.mpr ((h.comp_left p).comp_right p.reverse)

private theorem conjPathFun_reverse_comp {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (g : π₁ 𝔸 b) :
    conjPathFun p.reverse (conjPathFun p g) = g := by
  induction g using induction_on with | h q =>
  simp only [conjPathFun, lift_mk, Quiver.Path.reverse_reverse, mk_eq_mk_iff]
  have h₁ : Path.Homotopic (((p.reverse.comp p).comp q).comp (p.reverse.comp p)) q := by
    simpa only [Quiver.Path.nil_comp, Quiver.Path.comp_nil] using
      ((Path.Homotopic.reverse_comp p).comp (.refl q)).comp (Path.Homotopic.reverse_comp p)
  simpa only [Quiver.Path.comp_assoc] using h₁

/-- Change-of-basepoint isomorphism `π₁(𝔸, b) ≃* π₁(𝔸, a)` induced by an `𝔸`-path `p` from `a`
to `b`, sending the homotopy class of a closed path `q` at `b` to `(p.comp q).comp p.reverse`, with
explicit inverse given by conjugation along `p.reverse`. -/
def conjPathEquiv {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) : π₁ 𝔸 b ≃* π₁ 𝔸 a where
  toFun := conjPathFun p
  invFun := conjPathFun p.reverse
  left_inv := conjPathFun_reverse_comp p
  right_inv g := by
    have h := conjPathFun_reverse_comp p.reverse g
    rwa [Quiver.Path.reverse_reverse] at h
  map_mul' g₁ g₂ := by
    induction g₁ using induction_on with | h q₁ =>
    induction g₂ using induction_on with | h q₂ =>
    simp only [← mk_comp, conjPathFun, lift_mk, mk_eq_mk_iff]
    have h := Path.Homotopic.comp_reverse_comp_comp (p.comp q₁) p (q₂.comp p.reverse)
    simpa only [Quiver.Path.comp_assoc] using h.symm

/-- Conjugation isomorphism along `p` sends `[q]` to `[p · q · p⁻¹]`. -/
@[simp, grind =] theorem conjPathEquiv_mk {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (q : 𝔸.Path ⟨b⟩ ⟨b⟩) :
    conjPathEquiv p (mk q) = mk ((p.comp q).comp p.reverse) :=
  lift_mk _ _ q

/-- The inverse of `conjPathEquiv p` is `conjPathEquiv p.reverse`. -/
@[simp, grind =] theorem conjPathEquiv_symm {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) :
    (conjPathEquiv p).symm = conjPathEquiv p.reverse :=
  MulEquiv.ext fun _ ↦ rfl

/-- Conjugation along the empty path is the identity isomorphism of `π₁(𝔸, a)`. -/
@[simp, grind =] theorem conjPathEquiv_nil {a : Γ.V} :
    conjPathEquiv (Quiver.Path.nil : 𝔸.Path ⟨a⟩ ⟨a⟩) = MulEquiv.refl (π₁ 𝔸 a) := by
  ext g
  induction g using induction_on with | h q => simp


/-- Conjugation along a composite path `p.comp q` factors as
`(conjPathEquiv q).trans (conjPathEquiv p)`. -/
@[simp, grind =]
theorem conjPathEquiv_comp {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (q : 𝔸.Path ⟨b⟩ ⟨c⟩) :
    conjPathEquiv (p.comp q) = (conjPathEquiv q).trans (conjPathEquiv p) := by
  ext g
  induction g using induction_on with | h r => simp [Quiver.Path.comp_assoc]

/-- Homotopic `𝔸`-paths from `a` to `b` induce the same change-of-basepoint isomorphism
`π₁(𝔸, b) ≃* π₁(𝔸, a)`. -/
theorem conjPathEquiv_congr {a b : Γ.V} {p q : 𝔸.Path ⟨a⟩ ⟨b⟩} (h : p.Homotopic q) :
    conjPathEquiv p = conjPathEquiv q := by
  ext g
  induction g using induction_on with | h r =>
  simp only [conjPathEquiv_mk, mk_eq_mk_iff]
  exact (h.comp_right r).comp h.reverse


/-- Composing `conjPathEquiv p` with `vertexHom r` yields `vertexHom (p.comp r)`. -/
@[simp, grind =]
theorem coe_conjPathEquiv_comp_vertexHom {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (r : 𝔸.Path ⟨b⟩ ⟨c⟩) :
    (conjPathEquiv p : π₁ 𝔸 b →* π₁ 𝔸 a).comp (vertexHom r) = vertexHom (p.comp r) := by
  ext g
  simp [vertexHom_apply, ← Quiver.Path.comp_assoc]

/-- Composing `conjPathEquiv p` with `vertexHom r` yields `vertexHom (p.comp r)`. -/
theorem conjPathEquiv_vertexHom {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (r : 𝔸.Path ⟨b⟩ ⟨c⟩) :
    (conjPathEquiv p).toMonoidHom.comp (vertexHom r) = vertexHom (p.comp r) :=
  coe_conjPathEquiv_comp_vertexHom p r


/-- Applying `conjPathEquiv p` to `vertexHom r g` yields `vertexHom (p.comp r) g`. -/
@[simp, grind =]
theorem conjPathEquiv_vertexHom_apply {a b c : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (r : 𝔸.Path ⟨b⟩ ⟨c⟩)
    (g : 𝔸.vertexGroup c) :
    conjPathEquiv p (vertexHom r g) = vertexHom (p.comp r) g := by
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using
    DFunLike.congr_fun (conjPathEquiv_vertexHom p r) g


/-- Evaluating `conjPathEquiv p g` in `π₁Tree 𝔸 T` conjugates `toπ₁Tree` by `p.toπ₁Tree T`. -/
@[simp, grind =]
theorem conjPathEquiv_toπ₁Tree (T : Set Γ.E) {a b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (g : π₁ 𝔸 b) :
    toπ₁Tree 𝔸 a T (conjPathEquiv p g) = p.toπ₁Tree T * toπ₁Tree 𝔸 b T g * (p.toπ₁Tree T)⁻¹ := by
  induction g using induction_on with | h q => simp [mul_assoc]

/-- Any path from `a` to `b` in the underlying Serre graph `Γ` yields an isomorphism between the
fundamental groups `π₁(𝔸, a)` and `π₁(𝔸, b)`. -/
theorem nonempty_mulEquiv_of_path {a b : Γ.V} (p : Γ.Path a b) :
    Nonempty (π₁ 𝔸 a ≃* π₁ 𝔸 b) :=
  ⟨(conjPathEquiv (Path.ofGraphPath 𝔸 p)).symm⟩

end ConjPath

end π₁

end GraphOfGroups

/-! ### Serre's spanning-tree presentation isomorphism -/

namespace SerreGraph.SpanningTree

section SingleTree

variable {Γ : SerreGraph.{u, v}} (T : Γ.SpanningTree) (a : Γ.V) (𝔸 : GraphOfGroups.{u, v, w, x} Γ)

private noncomputable def basedGraphPath {u v : Γ.V} (p : Γ.Path u v) : Γ.Path a a :=
  ((T.path a u).comp p).comp (T.path v a)

private theorem basedGraphPath_reverse {u v : Γ.V} (p : Γ.Path u v) :
    (basedGraphPath T a p).reverse = basedGraphPath T a p.reverse := by
  simp [basedGraphPath, Quiver.Path.comp_assoc]

private theorem basedGraphPath_toPath {u v : Γ.V} (f : u ⟶ v) :
    basedGraphPath T a f.toPath =
      ((T.path a (Γ.src f.1)).cons (Γ.dart f.1)).comp (T.path (Γ.tgt f.1) a) := by
  obtain ⟨d, rfl, rfl⟩ := f
  simp only [basedGraphPath, Quiver.Path.comp_toPath_eq_cons]
  congr 2
  exact Subtype.ext (Γ.dart_val d).symm

private theorem graphHomotopic_basedGraphPath_nil {u v : Γ.V} (p : Γ.Path u v)
    (hp : ∀ d ∈ Path.darts Γ p, d ∈ T.darts) :
    Path.Homotopic Γ (basedGraphPath T a p) .nil := by
  have hred : Path.reduce Γ (basedGraphPath T a p) = .nil := by
    refine (Γ.isAcyclic_restrict_iff T.darts T.rev_mem).mp T.isTree.isAcyclic a _
      (Path.isReduced_reduce Γ _) fun d hd ↦ ?_
    have hd' := (Path.darts_reduce_sublist Γ _).subset hd
    simp only [basedGraphPath, Path.darts_comp, List.mem_append] at hd'
    rcases hd' with (hd' | hd') | hd'
    · exact T.mem_of_mem_darts_path hd'
    · exact hp d hd'
    · exact T.mem_of_mem_darts_path hd'
  simpa only [hred] using Path.homotopic_reduce Γ (basedGraphPath T a p)

private noncomputable def dartLoopPath (e : Γ.E) : 𝔸.Path ⟨a⟩ ⟨a⟩ :=
  ((GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src e))).cons
    (GraphOfGroups.Letter.dart (Γ.dart e))).comp
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path (Γ.tgt e) a))

private theorem ofGraphPath_basedGraphPath_toPath {u v : Γ.V} (f : u ⟶ v) :
    GraphOfGroups.Path.ofGraphPath 𝔸 (basedGraphPath T a f.toPath) = dartLoopPath T a 𝔸 f.1 := by
  rw [basedGraphPath_toPath, dartLoopPath, GraphOfGroups.Path.ofGraphPath_comp,
    GraphOfGroups.Path.ofGraphPath_cons]

private theorem mk_dartLoopPath_eq_one {e : Γ.E} (he : e ∈ T.darts) :
    GraphOfGroups.π₁.mk (dartLoopPath T a 𝔸 e) = 1 := by
  have hEq : dartLoopPath T a 𝔸 e =
      GraphOfGroups.Path.ofGraphPath 𝔸 (basedGraphPath T a (Γ.dart e).toPath) := by
    simpa only [Γ.dart_val] using (ofGraphPath_basedGraphPath_toPath T a 𝔸 (Γ.dart e)).symm
  rw [hEq, ← GraphOfGroups.π₁.mk_nil, GraphOfGroups.π₁.mk_eq_mk_iff]
  exact GraphOfGroups.Path.Homotopic.of_graphHomotopic
    (graphHomotopic_basedGraphPath_nil T a (Γ.dart e).toPath (by simpa using he))

private theorem mk_dartLoopPath_rev (e : Γ.E) :
    GraphOfGroups.π₁.mk (dartLoopPath T a 𝔸 (Γ.rev e)) =
      (GraphOfGroups.π₁.mk (dartLoopPath T a 𝔸 e))⁻¹ := by
  have h₁ : dartLoopPath T a 𝔸 (Γ.rev e) =
      GraphOfGroups.Path.ofGraphPath 𝔸
        (basedGraphPath T a (Quiver.reverse (Γ.dart e)).toPath) := by
    simpa only [Γ.reverse_val, Γ.dart_val] using
      (ofGraphPath_basedGraphPath_toPath T a 𝔸 (Quiver.reverse (Γ.dart e))).symm
  have h₂ : dartLoopPath T a 𝔸 e =
      GraphOfGroups.Path.ofGraphPath 𝔸 (basedGraphPath T a (Γ.dart e).toPath) := by
    simpa only [Γ.dart_val] using (ofGraphPath_basedGraphPath_toPath T a 𝔸 (Γ.dart e)).symm
  rw [h₁, h₂, ← GraphOfGroups.π₁.mk_reverse, ← GraphOfGroups.Path.ofGraphPath_reverse,
    basedGraphPath_reverse, Quiver.Path.reverse_toPath]

private theorem mk_dartLoopPath_rel (e : Γ.E) (c : 𝔸.edgeGroup (Γ.toGeomEdge e)) :
    GraphOfGroups.π₁.mk (dartLoopPath T a 𝔸 e) *
        GraphOfGroups.π₁.vertexHom (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.tgt e)))
          (𝔸.ω e c) *
        (GraphOfGroups.π₁.mk (dartLoopPath T a 𝔸 e))⁻¹ =
      GraphOfGroups.π₁.vertexHom (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src e)))
        (𝔸.α e c) := by
  rw [mul_inv_eq_iff_eq_mul]
  let pSrc := GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src e))
  let pTgt := GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.tgt e))
  have hTgtRev : GraphOfGroups.Path.ofGraphPath 𝔸 (T.path (Γ.tgt e) a) = pTgt.reverse := by
    rw [← T.reverse_path a (Γ.tgt e), GraphOfGroups.Path.ofGraphPath_reverse]
  rw [GraphOfGroups.π₁.vertexHom_apply, GraphOfGroups.π₁.vertexHom_apply, dartLoopPath, hTgtRev,
    ← GraphOfGroups.π₁.mk_comp, ← GraphOfGroups.π₁.mk_comp, GraphOfGroups.π₁.mk_eq_mk_iff]
  have hL : GraphOfGroups.Path.Homotopic
      (((pSrc.cons (GraphOfGroups.Letter.dart (Γ.dart e))).comp pTgt.reverse).comp
        ((pTgt.comp (GraphOfGroups.Path.ofVertex (𝔸.ω e c))).comp pTgt.reverse))
      (((pSrc.cons (GraphOfGroups.Letter.dart (Γ.dart e))).cons
        (GraphOfGroups.Letter.vertex (𝔸.ω e c))).comp pTgt.reverse) := by
    rw [Quiver.Path.comp_assoc pTgt]
    refine (GraphOfGroups.Path.Homotopic.comp_reverse_comp_comp _ pTgt _).trans ?_
    rw [← Quiver.Path.comp_assoc, GraphOfGroups.Path.comp_ofVertex]
    exact .refl _
  have hM : GraphOfGroups.Path.Homotopic
      (((pSrc.cons (GraphOfGroups.Letter.dart (Γ.dart e))).cons
        (GraphOfGroups.Letter.vertex (𝔸.ω e c))).comp pTgt.reverse)
      (((pSrc.cons (GraphOfGroups.Letter.vertex (𝔸.α e c))).cons
        (GraphOfGroups.Letter.dart (Γ.dart e))).comp pTgt.reverse) :=
    (GraphOfGroups.Path.Homotopic.dart_ω e c pSrc).comp_right pTgt.reverse
  have hR : GraphOfGroups.Path.Homotopic
      (((pSrc.comp (GraphOfGroups.Path.ofVertex (𝔸.α e c))).comp pSrc.reverse).comp
        ((pSrc.cons (GraphOfGroups.Letter.dart (Γ.dart e))).comp pTgt.reverse))
      (((pSrc.cons (GraphOfGroups.Letter.vertex (𝔸.α e c))).cons
        (GraphOfGroups.Letter.dart (Γ.dart e))).comp pTgt.reverse) := by
    rw [← GraphOfGroups.Path.comp_ofDart pSrc (Γ.dart e),
      Quiver.Path.comp_assoc pSrc (GraphOfGroups.Path.ofDart (Γ.dart e))]
    refine (GraphOfGroups.Path.Homotopic.comp_reverse_comp_comp _ pSrc _).trans ?_
    rw [← Quiver.Path.comp_assoc, GraphOfGroups.Path.comp_ofVertex,
      GraphOfGroups.Path.comp_ofDart]
    exact .refl _
  exact (hL.trans hM).trans hR.symm

/-- Homomorphism `π₁(𝔸, T.darts) →* π₁(𝔸, a)` from Serre's spanning-tree presentation to the path
fundamental group at `a`: each vertex group `A_v` embeds via conjugation along the tree geodesic
`T.path a v`, and each dart `e` maps to the closed `𝔸`-path following `T.path a (src e)`, crossing
`e`, and returning along `T.path (tgt e) a`. -/
noncomputable def fromπ₁Tree : GraphOfGroups.π₁Tree 𝔸 T.darts →* GraphOfGroups.π₁ 𝔸 a :=
  GraphOfGroups.π₁Tree.lift
    (fun v ↦ GraphOfGroups.π₁.vertexHom (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a v)))
    (fun e ↦ GraphOfGroups.π₁.mk
      (((GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src e))).cons
        (GraphOfGroups.Letter.dart (Γ.dart e))).comp
          (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path (Γ.tgt e) a))))
    (fun _ he ↦ mk_dartLoopPath_eq_one T a 𝔸 he)
    (mk_dartLoopPath_rev T a 𝔸)
    (mk_dartLoopPath_rel T a 𝔸)

/-- `fromπ₁Tree` sends vertex generator `of T.darts v g` to the tree-path conjugate of `g`. -/
@[simp, grind =] theorem fromπ₁Tree_of (v : Γ.V) (g : 𝔸.vertexGroup v) :
    T.fromπ₁Tree a 𝔸 (GraphOfGroups.π₁Tree.of T.darts v g) =
      GraphOfGroups.π₁.vertexHom (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a v)) g :=
  GraphOfGroups.π₁Tree.lift_of ..

/-- Composing `fromπ₁Tree` with `π₁Tree.of T.darts v` recovers `π₁.vertexHom` along the
unique tree path from `a` to `v`. -/
@[simp, grind =] theorem fromπ₁Tree_comp_of (v : Γ.V) :
    (T.fromπ₁Tree a 𝔸).comp (GraphOfGroups.π₁Tree.of T.darts v) =
      GraphOfGroups.π₁.vertexHom (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a v)) :=
  GraphOfGroups.π₁Tree.lift_comp_of ..

/-- `fromπ₁Tree` sends dart generator `edge T.darts e` to its based spanning-tree loop at `a`. -/
@[simp, grind =] theorem fromπ₁Tree_edge (e : Γ.E) :
    T.fromπ₁Tree a 𝔸 (GraphOfGroups.π₁Tree.edge T.darts e) =
      GraphOfGroups.π₁.mk
        (((GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src e))).cons
          (GraphOfGroups.Letter.dart (Γ.dart e))).comp
            (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path (Γ.tgt e) a))) :=
  GraphOfGroups.π₁Tree.lift_edge ..

private theorem fromπ₁Tree_toπ₁Tree_path {x y : 𝔸.LetterVertex} (p : 𝔸.Path x y) :
    T.fromπ₁Tree a 𝔸 (p.toπ₁Tree T.darts) =
      GraphOfGroups.π₁.mk
        (((GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a x.as)).comp p).comp
          (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path y.as a))) := by
  induction p with
  | nil =>
    rw [GraphOfGroups.Path.toπ₁Tree_nil, map_one, Quiver.Path.comp_nil,
      ← T.reverse_path a x.as, GraphOfGroups.Path.ofGraphPath_reverse,
      ← GraphOfGroups.π₁.mk_nil, eq_comm, GraphOfGroups.π₁.mk_eq_mk_iff]
    exact GraphOfGroups.Path.Homotopic.comp_reverse _
  | @cons y z p l ih =>
    rw [GraphOfGroups.Path.toπ₁Tree_cons, map_mul, ih]
    cases l with
    | @vertex b g =>
      rw [GraphOfGroups.Letter.toπ₁Tree_vertex, fromπ₁Tree_of,
        GraphOfGroups.π₁.vertexHom_apply, ← GraphOfGroups.π₁.mk_comp,
        GraphOfGroups.π₁.mk_eq_mk_iff]
      have hRev : GraphOfGroups.Path.ofGraphPath 𝔸 (T.path b a) =
          (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a b)).reverse := by
        rw [← T.reverse_path a b, GraphOfGroups.Path.ofGraphPath_reverse]
      rw [hRev, Quiver.Path.comp_assoc (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a b))]
      refine (GraphOfGroups.Path.Homotopic.comp_reverse_comp_comp _
        (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a b)) _).trans ?_
      rw [← Quiver.Path.comp_assoc, GraphOfGroups.Path.comp_ofVertex, Quiver.Path.comp_cons]
      exact .refl _
    | @dart b c f =>
      obtain ⟨d, rfl, rfl⟩ := f
      have hf : (⟨d, rfl, rfl⟩ : Γ.src d ⟶ Γ.tgt d) = Γ.dart d :=
        Subtype.ext (Γ.dart_val d).symm
      rw [GraphOfGroups.Letter.toπ₁Tree_dart]
      dsimp only
      rw [fromπ₁Tree_edge, ← GraphOfGroups.π₁.mk_comp, GraphOfGroups.π₁.mk_eq_mk_iff, hf]
      have hRev : GraphOfGroups.Path.ofGraphPath 𝔸 (T.path (Γ.src d) a) =
          (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src d))).reverse := by
        rw [← T.reverse_path a (Γ.src d), GraphOfGroups.Path.ofGraphPath_reverse]
      rw [hRev,
        ← GraphOfGroups.Path.comp_ofDart
          (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src d))) (Γ.dart d),
        Quiver.Path.comp_assoc (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src d)))]
      refine (GraphOfGroups.Path.Homotopic.comp_reverse_comp_comp _
        (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src d))) _).trans ?_
      rw [← Quiver.Path.comp_assoc, GraphOfGroups.Path.comp_ofDart, Quiver.Path.comp_cons]
      exact .refl _

/-- Serre's spanning-tree presentation isomorphism: for any spanning tree `T` of `Γ` and base
vertex `a`, reading closed `𝔸`-paths at `a` in `π₁(𝔸, T.darts)` is a group isomorphism with
explicit inverse `T.fromπ₁Tree a 𝔸`. -/
noncomputable def π₁Equivπ₁Tree :
    GraphOfGroups.π₁ 𝔸 a ≃* GraphOfGroups.π₁Tree 𝔸 T.darts :=
  MonoidHom.toMulEquiv (GraphOfGroups.π₁.toπ₁Tree 𝔸 a T.darts) (T.fromπ₁Tree a 𝔸)
    (MonoidHom.ext fun g ↦ by
      induction g using GraphOfGroups.π₁.induction_on with | h p =>
      simpa using fromπ₁Tree_toπ₁Tree_path T a 𝔸 p)
    (GraphOfGroups.π₁Tree.hom_ext
      (fun v ↦ MonoidHom.ext fun g ↦ by
        simp [GraphOfGroups.Path.toπ₁Tree_ofGraphPath_eq_one 𝔸 (T.path a v)
          fun _ ↦ T.mem_of_mem_darts_path])
      (fun e ↦ by
        simp [GraphOfGroups.Path.toπ₁Tree_ofGraphPath_eq_one 𝔸 (T.path a (Γ.src e))
          fun _ ↦ T.mem_of_mem_darts_path,
          GraphOfGroups.Path.toπ₁Tree_ofGraphPath_eq_one 𝔸 (T.path (Γ.tgt e) a)
          fun _ ↦ T.mem_of_mem_darts_path]))

/-- Forward application of `SpanningTree.π₁Equivπ₁Tree` coincides with
`GraphOfGroups.π₁.toπ₁Tree 𝔸 a T.darts`. -/
theorem π₁Equivπ₁Tree_apply (x : GraphOfGroups.π₁ 𝔸 a) :
    T.π₁Equivπ₁Tree a 𝔸 x = GraphOfGroups.π₁.toπ₁Tree 𝔸 a T.darts x := (rfl)

/-- The underlying homomorphism of `T.π₁Equivπ₁Tree a 𝔸` is `π₁.toπ₁Tree 𝔸 a T.darts`. -/
@[simp, grind =] theorem coe_π₁Equivπ₁Tree :
    (T.π₁Equivπ₁Tree a 𝔸 : GraphOfGroups.π₁ 𝔸 a →* GraphOfGroups.π₁Tree 𝔸 T.darts) =
      GraphOfGroups.π₁.toπ₁Tree 𝔸 a T.darts := (rfl)

/-- Evaluating `T.π₁Equivπ₁Tree a 𝔸` on `π₁.mk p` yields `p.toπ₁Tree T.darts`. -/
@[simp, grind =] theorem π₁Equivπ₁Tree_mk (p : 𝔸.Path ⟨a⟩ ⟨a⟩) :
    T.π₁Equivπ₁Tree a 𝔸 (GraphOfGroups.π₁.mk p) = p.toπ₁Tree T.darts :=
  GraphOfGroups.π₁.toπ₁Tree_mk T.darts p


/-- Evaluating `T.π₁Equivπ₁Tree a 𝔸` on `π₁.vertexHom p g` conjugates `of T.darts b g` by
`p.toπ₁Tree T.darts`. -/
@[simp, grind =]
theorem π₁Equivπ₁Tree_vertexHom {b : Γ.V} (p : 𝔸.Path ⟨a⟩ ⟨b⟩) (g : 𝔸.vertexGroup b) :
    T.π₁Equivπ₁Tree a 𝔸 (GraphOfGroups.π₁.vertexHom p g) =
      p.toπ₁Tree T.darts * GraphOfGroups.π₁Tree.of T.darts b g * (p.toπ₁Tree T.darts)⁻¹ :=
  GraphOfGroups.π₁.toπ₁Tree_vertexHom T.darts p g

/-- Inverse application of `SpanningTree.π₁Equivπ₁Tree` coincides with `T.fromπ₁Tree a 𝔸`. -/
theorem π₁Equivπ₁Tree_symm_apply (y : GraphOfGroups.π₁Tree 𝔸 T.darts) :
    (T.π₁Equivπ₁Tree a 𝔸).symm y = T.fromπ₁Tree a 𝔸 y := (rfl)

/-- The underlying homomorphism of `(T.π₁Equivπ₁Tree a 𝔸).symm` is `T.fromπ₁Tree a 𝔸`. -/
@[simp, grind =] theorem coe_π₁Equivπ₁Tree_symm :
    ((T.π₁Equivπ₁Tree a 𝔸).symm : GraphOfGroups.π₁Tree 𝔸 T.darts →* GraphOfGroups.π₁ 𝔸 a) =
      T.fromπ₁Tree a 𝔸 := (rfl)

/-- Inverse evaluation of `T.π₁Equivπ₁Tree a 𝔸` on a vertex generator `of T.darts v g`. -/
@[simp, grind =] theorem π₁Equivπ₁Tree_symm_of (v : Γ.V) (g : 𝔸.vertexGroup v) :
    (T.π₁Equivπ₁Tree a 𝔸).symm (GraphOfGroups.π₁Tree.of T.darts v g) =
      GraphOfGroups.π₁.vertexHom (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a v)) g :=
  T.fromπ₁Tree_of a 𝔸 v g

/-- At the base vertex `a`, `(T.π₁Equivπ₁Tree a 𝔸).symm` sends `of T.darts a g` to
`vertexHom .nil g`. -/
theorem π₁Equivπ₁Tree_symm_of_base (g : 𝔸.vertexGroup a) :
    (T.π₁Equivπ₁Tree a 𝔸).symm (GraphOfGroups.π₁Tree.of T.darts a g) =
      GraphOfGroups.π₁.vertexHom .nil g := by
  rw [π₁Equivπ₁Tree_symm_of, T.path_self a, GraphOfGroups.Path.ofGraphPath_nil]

/-- Inverse evaluation of `T.π₁Equivπ₁Tree a 𝔸` on a dart generator `edge T.darts e`. -/
@[simp, grind =] theorem π₁Equivπ₁Tree_symm_edge (e : Γ.E) :
    (T.π₁Equivπ₁Tree a 𝔸).symm (GraphOfGroups.π₁Tree.edge T.darts e) =
      GraphOfGroups.π₁.mk
        (((GraphOfGroups.Path.ofGraphPath 𝔸 (T.path a (Γ.src e))).cons
          (GraphOfGroups.Letter.dart (Γ.dart e))).comp
            (GraphOfGroups.Path.ofGraphPath 𝔸 (T.path (Γ.tgt e) a))) :=
  T.fromπ₁Tree_edge a 𝔸 e

end SingleTree

section ChangeOfTree

variable {Γ : SerreGraph.{u, v}}

/-- Change-of-spanning-tree isomorphism `π₁(𝔸, T₁.darts) ≃* π₁(𝔸, T₂.darts)` routed through the
path fundamental group `π₁(𝔸, a)` at a chosen base vertex `a`. -/
noncomputable def π₁TreeEquiv (T₁ T₂ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    GraphOfGroups.π₁Tree 𝔸 T₁.darts ≃* GraphOfGroups.π₁Tree 𝔸 T₂.darts :=
  (T₁.π₁Equivπ₁Tree a 𝔸).symm.trans (T₂.π₁Equivπ₁Tree a 𝔸)

/-- `SpanningTree.π₁TreeEquiv` transports elements via `(T₁.π₁Equivπ₁Tree a 𝔸).symm` followed by
`T₂.π₁Equivπ₁Tree a 𝔸`. -/
theorem π₁TreeEquiv_apply (T₁ T₂ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (x : GraphOfGroups.π₁Tree 𝔸 T₁.darts) :
    T₁.π₁TreeEquiv T₂ a 𝔸 x = T₂.π₁Equivπ₁Tree a 𝔸 ((T₁.π₁Equivπ₁Tree a 𝔸).symm x) := (rfl)


/-- Comparing a spanning tree `T` with itself yields the identity isomorphism. -/
@[simp, grind =]
theorem π₁TreeEquiv_refl (T : Γ.SpanningTree) (a : Γ.V) (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    T.π₁TreeEquiv T a 𝔸 = MulEquiv.refl (GraphOfGroups.π₁Tree 𝔸 T.darts) := by
  ext x
  exact (T.π₁Equivπ₁Tree a 𝔸).apply_symm_apply x

/-- The inverse of `T₁.π₁TreeEquiv T₂ a 𝔸` is `T₂.π₁TreeEquiv T₁ a 𝔸`. -/
@[simp, grind =] theorem π₁TreeEquiv_symm (T₁ T₂ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    (T₁.π₁TreeEquiv T₂ a 𝔸).symm = T₂.π₁TreeEquiv T₁ a 𝔸 := (rfl)

/-- Spanning-tree comparison isomorphisms compose transitively. -/
@[simp, grind =] theorem π₁TreeEquiv_trans (T₁ T₂ T₃ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) :
    (T₁.π₁TreeEquiv T₂ a 𝔸).trans (T₂.π₁TreeEquiv T₃ a 𝔸) = T₁.π₁TreeEquiv T₃ a 𝔸 := by
  ext x
  simp [π₁TreeEquiv_apply]

/-- Evaluation of `T₁.π₁TreeEquiv T₂ a 𝔸` on a vertex generator `of T₁.darts v g`. -/
@[simp, grind =] theorem π₁TreeEquiv_of (T₁ T₂ : Γ.SpanningTree) (a v : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (g : 𝔸.vertexGroup v) :
    T₁.π₁TreeEquiv T₂ a 𝔸 (GraphOfGroups.π₁Tree.of T₁.darts v g) =
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a v)).toπ₁Tree T₂.darts *
        GraphOfGroups.π₁Tree.of T₂.darts v g *
        ((GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a v)).toπ₁Tree T₂.darts)⁻¹ := by
  rw [π₁TreeEquiv_apply, π₁Equivπ₁Tree_symm_of, π₁Equivπ₁Tree_vertexHom]

/-- At the base vertex `a`, `T₁.π₁TreeEquiv T₂ a 𝔸` maps `of T₁.darts a g` directly to
`of T₂.darts a g`. -/
theorem π₁TreeEquiv_of_base (T₁ T₂ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (g : 𝔸.vertexGroup a) :
    T₁.π₁TreeEquiv T₂ a 𝔸 (GraphOfGroups.π₁Tree.of T₁.darts a g) =
      GraphOfGroups.π₁Tree.of T₂.darts a g := by
  simp

/-- Evaluation of `T₁.π₁TreeEquiv T₂ a 𝔸` on a dart generator `edge T₁.darts e`. -/
@[simp, grind =] theorem π₁TreeEquiv_edge (T₁ T₂ : Γ.SpanningTree) (a : Γ.V)
    (𝔸 : GraphOfGroups.{u, v, w, x} Γ) (e : Γ.E) :
    T₁.π₁TreeEquiv T₂ a 𝔸 (GraphOfGroups.π₁Tree.edge T₁.darts e) =
      (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path a (Γ.src e))).toπ₁Tree T₂.darts *
        GraphOfGroups.π₁Tree.edge T₂.darts e *
        (GraphOfGroups.Path.ofGraphPath 𝔸 (T₁.path (Γ.tgt e) a)).toπ₁Tree T₂.darts := by
  rw [π₁TreeEquiv_apply, π₁Equivπ₁Tree_symm_edge, π₁Equivπ₁Tree_mk,
    GraphOfGroups.Path.toπ₁Tree_comp, GraphOfGroups.Path.toπ₁Tree_cons,
    GraphOfGroups.Letter.toπ₁Tree_dart, Γ.dart_val]

end ChangeOfTree

end SerreGraph.SpanningTree

/-! ### Non-vacuity witnesses on nontrivial one-edge graphs of groups -/

namespace GraphOfGroups

section Witnesses

/-- In `GraphOfGroups.loop` over `Multiplicative ℤ` with identity boundary maps, both the vertex
generator `ofAdd 1` and the loop dart `((), false)` give nontrivial elements of `π₁(𝔸, default)`
(verified via `SpanningTree.π₁Equivπ₁Tree` and `π₁Tree.equivHNNExtension`), and the corresponding
vertex endomorphism in `FundamentalGroupoid` is distinct from the identity. -/
theorem exists_nontrivial_loop_int :
    ∃ (v₀ : (SerreGraph.rose Unit).V) (e₀ : v₀ ⟶ v₀)
      (g : (loop (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
        Function.injective_id Function.injective_id).vertexGroup v₀),
      let 𝔸 := loop (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
        Function.injective_id Function.injective_id
      π₁.vertexHom .nil g ≠ (1 : π₁ 𝔸 v₀) ∧
        π₁.mk (Path.ofDart e₀) ≠ (1 : π₁ 𝔸 v₀) ∧
        FundamentalGroupoid.vertexArrow (𝔸 := 𝔸) v₀ g ≠
          𝟙 (⟨v₀⟩ : FundamentalGroupoid 𝔸) := by
  let 𝔸 := loop (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
    Function.injective_id Function.injective_id
  let v₀ : (SerreGraph.rose Unit).V := PUnit.unit
  let e₀ : v₀ ⟶ v₀ := ⟨((), false), rfl, rfl⟩
  let g : 𝔸.vertexGroup v₀ := Multiplicative.ofAdd (1 : ℤ)
  have hg_ne : g ≠ 1 := fun hg ↦
    one_ne_zero (Multiplicative.toAdd.congr_arg hg : (1 : ℤ) = 0)
  have hv : π₁.vertexHom .nil g ≠ (1 : π₁ 𝔸 v₀) := by
    intro h
    have h₁ : (SerreGraph.roseTree Unit).π₁Equivπ₁Tree v₀ 𝔸 (π₁.vertexHom .nil g) = 1 := by
      rw [h, map_one]
    rw [SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom, Path.toπ₁Tree_nil, one_mul, inv_one,
      mul_one, SerreGraph.roseTree_darts] at h₁
    have h₂ : π₁Tree.of (𝔸 := 𝔸) ∅ v₀ g = π₁Tree.of (𝔸 := 𝔸) ∅ v₀ 1 := by
      simpa only [map_one] using h₁
    exact hg_ne (π₁Tree.of_injective_loop _ _ Function.injective_id Function.injective_id h₂)
  have hd : π₁.mk (Path.ofDart e₀) ≠ (1 : π₁ 𝔸 v₀) := by
    intro h
    have h₁ : (SerreGraph.roseTree Unit).π₁Equivπ₁Tree v₀ 𝔸 (π₁.mk (Path.ofDart e₀)) = 1 := by
      rw [h, map_one]
    rw [SerreGraph.SpanningTree.π₁Equivπ₁Tree_mk, Path.toπ₁Tree_ofDart,
      SerreGraph.roseTree_darts] at h₁
    let eHNN := π₁Tree.equivHNNExtension
      (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
      Function.injective_id Function.injective_id
    have h₂ : eHNN (π₁Tree.edge ∅ ((), false)) = 1 := by
      change eHNN (π₁Tree.edge ∅ e₀.1) = 1
      rw [h₁, map_one]
    rw [π₁Tree.equivHNNExtension_edge_false] at h₂
    let proj := HNNExtension.lift
      (φ := loopEquiv (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
        Function.injective_id Function.injective_id)
      (1 : Multiplicative ℤ →* Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ)) (by intro; simp)
    have h₃ : proj HNNExtension.t = 1 := by rw [h₂, map_one]
    rw [HNNExtension.lift_t] at h₃
    exact one_ne_zero (Multiplicative.toAdd.congr_arg h₃ : (1 : ℤ) = 0)
  have hfg : FundamentalGroupoid.vertexArrow (𝔸 := 𝔸) v₀ g ≠
      𝟙 (⟨v₀⟩ : FundamentalGroupoid 𝔸) := fun h ↦
    hv (by
      rw [π₁.vertexHom_nil_apply, ← π₁.mk_nil, π₁.mk_eq_mk_iff,
        ← FundamentalGroupoid.quotMk_eq_quotMk_iff]
      exact h)
  exact ⟨v₀, e₀, g, hv, hd, hfg⟩

/-- In `GraphOfGroups.segment` over `Multiplicative ℤ` with identity boundary maps, the vertex
generator `ofAdd 1` at `false` gives a nontrivial element of `π₁(𝔸, false)` (verified via
`SpanningTree.π₁Equivπ₁Tree` and `π₁Tree.equivPushoutI`), and transport along the segment dart
yields a nontrivial element of `π₁(𝔸, true)`. -/
theorem exists_nontrivial_segment_int :
    ∃ (v₀ v₁ : SerreGraph.segment.V) (p : (segment (MonoidHom.id (Multiplicative ℤ))
        (MonoidHom.id (Multiplicative ℤ)) Function.injective_id Function.injective_id).Path
          ⟨v₁⟩ ⟨v₀⟩)
      (g : (segment (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
        Function.injective_id Function.injective_id).vertexGroup v₀),
      let 𝔸 := segment (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
        Function.injective_id Function.injective_id
      v₀ ≠ v₁ ∧ π₁.vertexHom .nil g ≠ (1 : π₁ 𝔸 v₀) ∧
        π₁.conjPathEquiv p (π₁.vertexHom .nil g) ≠ (1 : π₁ 𝔸 v₁) := by
  let 𝔸 := segment (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
    Function.injective_id Function.injective_id
  let v₀ : SerreGraph.segment.V := false
  let v₁ : SerreGraph.segment.V := true
  let g : 𝔸.vertexGroup v₀ := Multiplicative.ofAdd (1 : ℤ)
  let p : 𝔸.Path ⟨v₁⟩ ⟨v₀⟩ := Path.ofDart (SerreGraph.segment.dart true)
  have hg_ne : g ≠ 1 := by
    intro hg
    exact one_ne_zero (Multiplicative.toAdd.congr_arg hg : (1 : ℤ) = 0)
  have hConn : SerreGraph.segment.Connected := SerreGraph.segment_isTree.connected
  obtain ⟨T⟩ := SerreGraph.exists_spanningTree SerreGraph.segment hConn
  have hTne : T.darts.Nonempty := by
    rcases hp : SerreGraph.Path.darts SerreGraph.segment (T.path v₀ v₁) with _ | ⟨e, _⟩
    · exact absurd (SerreGraph.Path.eq_of_darts_eq_nil SerreGraph.segment _ hp) Bool.false_ne_true
    · exact ⟨e, T.mem_of_mem_darts_path (by rw [hp]; exact List.mem_cons_self)⟩
  have hv : π₁.vertexHom .nil g ≠ (1 : π₁ 𝔸 v₀) := by
    intro h
    have h₁ : T.π₁Equivπ₁Tree v₀ 𝔸 (π₁.vertexHom .nil g) = 1 := by rw [h, map_one]
    rw [SerreGraph.SpanningTree.π₁Equivπ₁Tree_vertexHom, Path.toπ₁Tree_nil, one_mul, inv_one,
      mul_one] at h₁
    let ePush := π₁Tree.equivPushoutI
      (MonoidHom.id (Multiplicative ℤ)) (MonoidHom.id (Multiplicative ℤ))
      Function.injective_id Function.injective_id hTne
    have h₂ : ePush (π₁Tree.of T.darts v₀ g) = ePush (π₁Tree.of T.darts v₀ 1) := by
      rw [h₁, map_one, map_one, map_one]
    exact hg_ne (π₁Tree.of_injective_segment hTne v₀ (ePush.injective h₂))
  exact ⟨v₀, v₁, p, g, Bool.false_ne_true, hv,
    (map_ne_one_iff (π₁.conjPathEquiv p) (MulEquiv.injective _)).mpr hv⟩

end Witnesses

end GraphOfGroups

end TauCeti
