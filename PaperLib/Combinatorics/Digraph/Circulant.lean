module

public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Circulant Digraphs, Bridges to Cayley Digraphs and Circulant Matrices, and `ZMod` Families

This module develops the theory of directed circulant graphs `Digraph.circulant S` on arbitrary
additive groups `G` (`(circulant S).Adj x y ↔ -x + y ∈ S`), bridging additive circulant digraphs
with multiplicative Cayley digraphs (`Digraph.cayley`), undirected circulant graphs
(`SimpleGraph.circulantGraph`), and circulant matrices (`Matrix.circulant`):

1. **Definition, basic algebra, and left-translation automorphisms**:
   `Digraph.circulant`, adjacency characterization `Digraph.circulant_adj`, decidability instance,
   injectivity, extreme cases (`∅`, `Set.univ`), monotonicity, converse reversal
   (`(circulant S).reverse = circulant (-S)`), reflexivity/looplessness/symmetry/orientation
   characterizations, reflexive closure, loopless truncation, left-addition automorphisms
   `Digraph.circulantLeftAddIso`, and vertex-transitivity `Digraph.isVertexTransitive_circulant`.
2. **Bridge to `Digraph.cayley`**:
   pullback identity `Digraph.circulant_eq_cayley_comap` and explicit digraph isomorphism
   `Digraph.circulantIsoCayleyMultiplicative` to
   `Digraph.cayley (Multiplicative G) (Multiplicative.ofAdd '' S)`.
3. **Bridge to `SimpleGraph.circulantGraph`**:
   under `[AddCommGroup G]`, exact identifications `(circulant S).toSimpleGraphInclusive =
   SimpleGraph.circulantGraph S` and `(circulant S).toSimpleGraphStrict =
   SimpleGraph.circulantGraph (S ∩ -S)`, and orientation characterization.
4. **Neighborhoods, regularity, local finiteness, and set images**:
   explicit out- and in-neighborhood formulas, uniform `Set.encard` and `Set.ncard` regularities,
   finite outdegree/indegree/`IsRegularOfDegree S.ncard` and `arcCount` formulas, local finiteness
   equivalences (`S.Finite`), and pointwise sumset formulas `outImage` (`F + S`), `inImage`
   (`F + -S`), and `extBoundary` (`(F + S) \ F`).
5. **Bridge to `Matrix.circulant`**:
   exact transpose identification `adjMatrix (circulant S) R =
   (Matrix.circulant fun k : G ↦ if k ∈ S then (1 : R) else 0)ᵀ` and reversed-step form
   `Matrix.circulant fun k : G ↦ if -k ∈ S then (1 : R) else 0` over `[AddCommGroup G]`.
6. **Specialization to `ZMod n` and two-arc directed circulants**:
   `Digraph.circulantZMod`, the two-step directed circulant `Digraph.twoArcCirculant`, looplessness,
   `2`-regularity, vertex-transitivity, and explicit witnesses on `ZMod 7`.

## Main declarations

- `Digraph.circulant`, `Digraph.circulant_def`, `Digraph.circulant_adj`,
  `Digraph.circulant_empty`, `Digraph.circulant_univ`, `Digraph.circulant_mono`,
  `Digraph.reverse_circulant`, `Digraph.isReflexive_circulant_iff`,
  `Digraph.isLoopless_circulant_iff`, `Digraph.reflClosure_circulant`, `Digraph.loopless_circulant`,
  `Digraph.isSymmetric_circulant_iff`, `Digraph.isOriented_circulant_iff`,
  `Digraph.circulantLeftAddIso`, `Digraph.isVertexTransitive_circulant`
- `Digraph.circulant_adj_iff_cayley`, `Digraph.circulant_eq_cayley_comap`,
  `Digraph.circulantIsoCayleyMultiplicative`
- `Digraph.toSimpleGraphInclusive_circulant`, `Digraph.toSimpleGraphStrict_circulant`,
  `Digraph.isOrientationOf_circulant_circulantGraph_iff`
- `Digraph.outNeighborSet_circulant`, `Digraph.inNeighborSet_circulant`,
  `Digraph.outDegree_circulant`, `Digraph.inDegree_circulant`,
  `Digraph.isRegularOfDegree_circulant`, `Digraph.arcCount_circulant`,
  `Digraph.isOutLocallyFinite_circulant_iff`, `Digraph.isLocallyFinite_circulant_iff`,
  `Digraph.outImage_circulant`, `Digraph.inImage_circulant`, `Digraph.extBoundary_circulant`
- `Digraph.adjMatrix_circulant`, `Digraph.adjMatrix_circulant_eq_circulant_neg`,
  `Digraph.adjMatrix_reverse_circulant`
- `Digraph.circulantZMod`, `Digraph.twoArcCirculant`, `Digraph.twoArcCirculant_adj_iff`,
  `Digraph.isLoopless_twoArcCirculant`, `Digraph.outDegree_twoArcCirculant`,
  `Digraph.inDegree_twoArcCirculant`, `Digraph.isRegularOfDegree_twoArcCirculant`,
  `Digraph.isVertexTransitive_twoArcCirculant`, `Digraph.twoArcCirculant_seven_witness`
-/

@[expose] public section
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

section Basic
open scoped Pointwise

/-- The circulant digraph on an additive group `G` with step set `S`, having a directed arc from
`x` to `y` whenever `-x + y ∈ S`. -/
def circulant {G : Type*} [AddGroup G] (S : Set G) : Digraph G where
  Adj x y := -x + y ∈ S

/-- Definitional unfolding of `Digraph.circulant`. -/
lemma circulant_def {G : Type*} [AddGroup G] (S : Set G) :
    circulant S = ⟨fun x y ↦ -x + y ∈ S⟩ := rfl

variable {G : Type*} [AddGroup G]

/-- Adjacency characterization for `Digraph.circulant`. -/
@[simp, grind =] theorem circulant_adj (S : Set G) (x y : G) :
    (circulant S).Adj x y ↔ -x + y ∈ S := .rfl

/-- Decidable adjacency instance for `Digraph.circulant` when membership in `S` is decidable. -/
instance instDecidableRelCirculantAdj (S : Set G) [DecidablePred (· ∈ S)] :
    DecidableRel (circulant S).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (-x + y ∈ S))

/-- Sending a step set `S` to `circulant S` is injective. -/
theorem circulant_injective : Function.Injective (circulant (G := G)) := by
  intro S T h
  ext s
  have hadj : (circulant S).Adj 0 s ↔ (circulant T).Adj 0 s :=
    (congrArg (fun D : Digraph G ↦ D.Adj 0 s) h).to_iff
  simpa using hadj

/-- Two circulant digraphs on `G` are equal if and only if their step sets are equal. -/
@[simp] theorem circulant_inj {S T : Set G} : circulant S = circulant T ↔ S = T :=
  circulant_injective.eq_iff

/-- The circulant digraph with empty step set is the empty digraph `⊥`. -/
@[simp] theorem circulant_empty : circulant (∅ : Set G) = ⊥ := by
  ext x y; simp

/-- The circulant digraph with universal step set is the complete digraph `⊤`. -/
@[simp] theorem circulant_univ : circulant (Set.univ : Set G) = ⊤ := by
  ext x y; simp

/-- `Digraph.circulant` is monotone with respect to subset inclusion of step sets. -/
@[gcongr, mono] theorem circulant_mono : Monotone (circulant (G := G)) :=
  fun _ _ hST _ _ h ↦ hST h

/-- Reversing all arcs of a circulant digraph negates its step set. -/
@[simp] theorem reverse_circulant (S : Set G) : (circulant S).reverse = circulant (-S) := by
  ext x y
  simp [Set.mem_neg, neg_add_rev]

/-- A circulant digraph is reflexive if and only if its step set contains `0`. -/
theorem isReflexive_circulant_iff (S : Set G) : (circulant S).IsReflexive ↔ (0 : G) ∈ S := by
  simp [isReflexive_iff]

/-- A circulant digraph is loopless if and only if its step set does not contain `0`. -/
theorem isLoopless_circulant_iff (S : Set G) : (circulant S).IsLoopless ↔ (0 : G) ∉ S := by
  simp [isLoopless_iff]

/-- The reflexive closure of a circulant digraph adjoins `0` to its step set. -/
theorem reflClosure_circulant (S : Set G) : (circulant S).reflClosure = circulant (insert 0 S) := by
  ext x y
  simp only [reflClosure_adj, circulant_adj, Set.mem_insert_iff, neg_add_eq_zero, or_comm]

/-- The loopless truncation of a circulant digraph removes `0` from its step set. -/
theorem loopless_circulant (S : Set G) : (circulant S).loopless = circulant (S \ {0}) := by
  ext x y
  simp only [loopless_adj, circulant_adj, Set.mem_sdiff, Set.mem_singleton_iff, ne_eq,
    neg_add_eq_zero]

/-- A circulant digraph is symmetric if and only if its step set is closed under negation. -/
theorem isSymmetric_circulant_iff (S : Set G) : (circulant S).IsSymmetric ↔ -S = S := by
  rw [isSymmetric_iff_reverse_eq, reverse_circulant, circulant_inj]

/-- A circulant digraph is oriented (asymmetric) if and only if `S` and `-S` are disjoint. -/
theorem isOriented_circulant_iff (S : Set G) : (circulant S).IsOriented ↔ Disjoint S (-S) := by
  rw [isOriented_iff_inf_reverse_eq_bot, reverse_circulant]
  constructor
  · intro h
    refine Set.disjoint_left.mpr fun s hs hns ↦ ?_
    have hadj : (circulant S ⊓ circulant (-S)).Adj 0 s := by simpa using ⟨hs, hns⟩
    rw [h] at hadj
    exact hadj
  · intro h
    ext x y
    simp only [inf_adj, circulant_adj, Set.mem_neg, bot_adj, iff_false, not_and]
    intro hxy hneg
    exact Set.disjoint_left.mp h hxy hneg

end Basic

section Automorphisms

/-- Left addition by `g : G` as an automorphism of the circulant digraph `circulant S`. -/
def circulantLeftAddIso {G : Type*} [AddGroup G] (S : Set G) (g : G) :
    (circulant S).Iso (circulant S) where
  toFun x := g + x
  invFun x := -g + x
  left_inv x := neg_add_cancel_left g x
  right_inv x := add_neg_cancel_left g x
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, circulant_adj, neg_add_rev, add_assoc, neg_add_cancel_left]

/-- The underlying vertex equivalence of `Digraph.circulantLeftAddIso` is left addition. -/
lemma circulantLeftAddIso_def {G : Type*} [AddGroup G] (S : Set G) (g : G) :
    (circulantLeftAddIso S g).toEquiv = Equiv.addLeft g := rfl

section
variable {G : Type*} [AddGroup G]

/-- Evaluation of `Digraph.circulantLeftAddIso` acts by left addition. -/
@[simp] theorem circulantLeftAddIso_apply (S : Set G) (g x : G) :
    circulantLeftAddIso S g x = g + x := rfl

/-- Evaluation of `(circulantLeftAddIso S g).symm` acts by left addition of `-g`. -/
@[simp] theorem circulantLeftAddIso_symm_apply (S : Set G) (g x : G) :
    (circulantLeftAddIso S g).symm x = -g + x := rfl

/-- Left addition by `0` induces the identity automorphism of `circulant S`. -/
@[simp] theorem circulantLeftAddIso_zero (S : Set G) :
    circulantLeftAddIso S 0 = RelIso.refl _ := by
  ext x; simp

/-- Left-addition automorphisms compose contravariantly with group addition. -/
theorem circulantLeftAddIso_add (S : Set G) (g h : G) :
    circulantLeftAddIso S (g + h) =
      (circulantLeftAddIso S h).trans (circulantLeftAddIso S g) := by
  ext x; simp [add_assoc]

/-- Every circulant digraph on an additive group is vertex-transitive. -/
theorem isVertexTransitive_circulant (S : Set G) : (circulant S).IsVertexTransitive :=
  fun u v ↦ ⟨circulantLeftAddIso S (v + -u), by simp [add_assoc]⟩

end
end Automorphisms

section CayleyBridge
variable {G : Type*} [AddGroup G]

/-- Adjacency in `circulant S` coincides with adjacency in the Cayley digraph of
`Multiplicative G` with connection set `Multiplicative.ofAdd '' S` pulled back along
`Multiplicative.ofAdd`. -/
theorem circulant_adj_iff_cayley (S : Set G) (x y : G) :
    (circulant S).Adj x y ↔
      (cayley (Multiplicative G) (Multiplicative.ofAdd '' S)).Adj
        (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) := by
  rw [circulant_adj, cayley_adj, ← ofAdd_neg, ← ofAdd_add,
    Multiplicative.ofAdd.injective.mem_set_image]

/-- Pullback realization of `circulant S` as the comap of
`cayley (Multiplicative G) (Multiplicative.ofAdd '' S)` along `Multiplicative.ofAdd`. -/
theorem circulant_eq_cayley_comap (S : Set G) :
    circulant S = ⟨fun x y ↦
      (cayley (Multiplicative G) (Multiplicative.ofAdd '' S)).Adj
        (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)⟩ := by
  ext x y; exact circulant_adj_iff_cayley S x y

/-- Canonical digraph isomorphism between `circulant S` and
`cayley (Multiplicative G) (Multiplicative.ofAdd '' S)`. -/
def circulantIsoCayleyMultiplicative (S : Set G) :
    (circulant S).Iso (cayley (Multiplicative G) (Multiplicative.ofAdd '' S)) where
  toEquiv := Multiplicative.ofAdd
  map_rel_iff' := fun {x y} ↦ (circulant_adj_iff_cayley S x y).symm

/-- The underlying vertex equivalence of `Digraph.circulantIsoCayleyMultiplicative` is
`Multiplicative.ofAdd`. -/
lemma circulantIsoCayleyMultiplicative_def (S : Set G) :
    (circulantIsoCayleyMultiplicative S).toEquiv = Multiplicative.ofAdd := rfl

/-- Evaluation of `Digraph.circulantIsoCayleyMultiplicative` sends `x` to `Multiplicative.ofAdd x`.
-/
@[simp] theorem circulantIsoCayleyMultiplicative_apply (S : Set G) (x : G) :
    circulantIsoCayleyMultiplicative S x = Multiplicative.ofAdd x := rfl

/-- Evaluation of `(circulantIsoCayleyMultiplicative S).symm` sends `y` to `y.toAdd`. -/
@[simp] theorem circulantIsoCayleyMultiplicative_symm_apply (S : Set G) (y : Multiplicative G) :
    (circulantIsoCayleyMultiplicative S).symm y = y.toAdd := rfl

end CayleyBridge

section SimpleGraphBridge
open scoped Pointwise
variable {G : Type*} [AddCommGroup G]

/-- Over an additive commutative group, the inclusive underlying simple graph of `circulant S`
coincides with `SimpleGraph.circulantGraph S`. -/
@[simp] theorem toSimpleGraphInclusive_circulant (S : Set G) :
    (circulant S).toSimpleGraphInclusive = SimpleGraph.circulantGraph S := by
  ext u v
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj, circulant_adj,
    SimpleGraph.circulantGraph_adj, ne_eq, neg_add_eq_sub, or_comm]

/-- Over an additive commutative group, the strict underlying simple graph of `circulant S`
coincides with `SimpleGraph.circulantGraph (S ∩ -S)`. -/
@[simp] theorem toSimpleGraphStrict_circulant (S : Set G) :
    (circulant S).toSimpleGraphStrict = SimpleGraph.circulantGraph (S ∩ -S) := by
  ext u v
  simp only [toSimpleGraphStrict, circulant_adj, SimpleGraph.circulantGraph_adj, Set.mem_inter_iff,
    Set.mem_neg, neg_add_eq_sub, neg_sub, ne_eq]
  grind

/-- Over an additive commutative group, `circulant S` is an orientation of
`SimpleGraph.circulantGraph S` if and only if `S` and `-S` are disjoint. -/
theorem isOrientationOf_circulant_circulantGraph_iff (S : Set G) :
    (circulant S).IsOrientationOf (SimpleGraph.circulantGraph S) ↔ Disjoint S (-S) := by
  rw [isOrientationOf_iff, isOriented_circulant_iff, toSimpleGraphInclusive_circulant]
  exact ⟨And.left, fun h ↦ ⟨h, rfl⟩⟩

end SimpleGraphBridge

section NeighborhoodsAndImages
open scoped Pointwise
variable {G : Type*} [AddGroup G]

/-- The out-neighborhood of `x` in `circulant S` is the left translate `(x + ·) '' S`. -/
theorem outNeighborSet_circulant (S : Set G) (x : G) :
    (circulant S).outNeighborSet x = (x + ·) '' S := by
  ext y
  refine ⟨fun hy ↦ ⟨-x + y, hy, add_neg_cancel_left x y⟩, ?_⟩
  rintro ⟨s, hs, rfl⟩
  simpa using hs

/-- The out-neighborhood of `0` in `circulant S` is `S`. -/
@[simp] theorem outNeighborSet_circulant_zero (S : Set G) :
    (circulant S).outNeighborSet 0 = S := by
  simp [outNeighborSet_circulant]

/-- The in-neighborhood of `x` in `circulant S` is the left translate `(x + ·) '' (-S)`. -/
theorem inNeighborSet_circulant (S : Set G) (x : G) :
    (circulant S).inNeighborSet x = (x + ·) '' (-S) := by
  rw [← outNeighborSet_reverse, reverse_circulant, outNeighborSet_circulant]

/-- The in-neighborhood of `0` in `circulant S` is `-S`. -/
@[simp] theorem inNeighborSet_circulant_zero (S : Set G) :
    (circulant S).inNeighborSet 0 = -S := by
  simp [inNeighborSet_circulant]

/-- Every vertex in `circulant S` has out-neighborhood of `encard` equal to `S.encard`. -/
theorem encard_outNeighborSet_circulant (S : Set G) (x : G) :
    ((circulant S).outNeighborSet x).encard = S.encard := by
  rw [outNeighborSet_circulant, (add_right_injective x).encard_image]

/-- Every vertex in `circulant S` has in-neighborhood of `encard` equal to `S.encard`. -/
theorem encard_inNeighborSet_circulant (S : Set G) (x : G) :
    ((circulant S).inNeighborSet x).encard = S.encard := by
  rw [inNeighborSet_circulant, (add_right_injective x).encard_image, ← Set.image_neg_eq_neg,
    neg_injective.encard_image]

/-- Every vertex in `circulant S` has out-neighborhood of `ncard` equal to `S.ncard`. -/
theorem ncard_outNeighborSet_circulant (S : Set G) (x : G) :
    ((circulant S).outNeighborSet x).ncard = S.ncard := by
  rw [outNeighborSet_circulant, Set.ncard_image_of_injective S (add_right_injective x)]

/-- Every vertex in `circulant S` has in-neighborhood of `ncard` equal to `S.ncard`. -/
theorem ncard_inNeighborSet_circulant (S : Set G) (x : G) :
    ((circulant S).inNeighborSet x).ncard = S.ncard := by
  rw [inNeighborSet_circulant, Set.ncard_image_of_injective (-S) (add_right_injective x),
    ← Set.image_neg_eq_neg, Set.ncard_image_of_injective S neg_injective]

/-- Every vertex in a finite circulant digraph `circulant S` has outdegree `S.ncard`. -/
theorem outDegree_circulant [Fintype G] (S : Set G) (x : G) :
    (circulant S).outDegree x = S.ncard := by
  rw [outDegree_def, ncard_outNeighborSet_circulant]

/-- Every vertex in a finite circulant digraph `circulant S` has indegree `S.ncard`. -/
theorem inDegree_circulant [Fintype G] (S : Set G) (x : G) :
    (circulant S).inDegree x = S.ncard := by
  rw [inDegree_def, ncard_inNeighborSet_circulant]

/-- Every finite circulant digraph `circulant S` is `S.ncard`-regular. -/
theorem isRegularOfDegree_circulant [Fintype G] (S : Set G) :
    (circulant S).IsRegularOfDegree S.ncard :=
  fun x ↦ ⟨outDegree_circulant S x, inDegree_circulant S x⟩

/-- The total arc count of a finite circulant digraph `circulant S` is
`Fintype.card G * S.ncard`. -/
theorem arcCount_circulant [Fintype G] (S : Set G) :
    (circulant S).arcCount = Fintype.card G * S.ncard :=
  (isRegularOfDegree_circulant S).arcCount_eq

/-- A circulant digraph is out-locally finite if and only if its step set is finite. -/
theorem isOutLocallyFinite_circulant_iff (S : Set G) :
    (circulant S).IsOutLocallyFinite ↔ S.Finite :=
  ⟨fun h ↦ outNeighborSet_circulant_zero S ▸ h 0, fun hS x ↦ by
    rw [outNeighborSet_circulant]; exact hS.image _⟩

/-- A circulant digraph is locally finite if and only if its step set is finite. -/
theorem isLocallyFinite_circulant_iff (S : Set G) :
    (circulant S).IsLocallyFinite ↔ S.Finite :=
  ⟨fun h ↦ (isOutLocallyFinite_circulant_iff S).mp h.isOutLocallyFinite, fun hS x ↦
    ⟨(isOutLocallyFinite_circulant_iff S).mpr hS x, by
      rw [inNeighborSet_circulant, ← Set.image_neg_eq_neg]
      exact (hS.image _).image _⟩⟩

/-- The set-level out-image of `F` in `circulant S` is the sumset `F + S`. -/
theorem outImage_circulant (S F : Set G) : (circulant S).outImage F = F + S := by
  ext y
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, ?_⟩
  · exact Set.mem_add.mpr ⟨x, hx, -x + y, hxy, add_neg_cancel_left x y⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨x, hx, by simpa using hs⟩

/-- The set-level in-image of `F` in `circulant S` is the sumset `F + -S`. -/
theorem inImage_circulant (S F : Set G) : (circulant S).inImage F = F + -S := by
  rw [inImage_def, reverse_circulant, outImage_circulant]

/-- The exterior boundary of `F` in `circulant S` is `(F + S) \ F`. -/
theorem extBoundary_circulant (S F : Set G) : (circulant S).extBoundary F = (F + S) \ F := by
  rw [extBoundary_def, outImage_circulant]

end NeighborhoodsAndImages

section MatrixCirculantBridge
open scoped Matrix
variable {G : Type*} [AddCommGroup G]

/-- Over an additive commutative group, the adjacency matrix of `circulant S` is the transpose of
the column-circulant matrix generated by the indicator of `S` (since `(Matrix.circulant v) i j =
v (i - j)` while `adjMatrix (circulant S) R i j` checks `-i + j = j - i ∈ S`). -/
theorem adjMatrix_circulant (S : Set G) (R : Type*) [Zero R] [One R] [DecidablePred (· ∈ S)] :
    adjMatrix (circulant S) R =
      (Matrix.circulant fun k : G ↦ if k ∈ S then (1 : R) else 0)ᵀ := by
  ext i j
  simp only [adjMatrix_apply, circulant_adj, Matrix.transpose_apply, Matrix.circulant_apply,
    neg_add_eq_sub]

/-- Equivalently, `(circulant S).adjMatrix R` equals the `Matrix.circulant` generated by the
negated indicator `k ↦ if -k ∈ S then 1 else 0`. -/
theorem adjMatrix_circulant_eq_circulant_neg (S : Set G) (R : Type*) [Zero R] [One R]
    [DecidablePred (· ∈ S)] :
    adjMatrix (circulant S) R =
      Matrix.circulant fun k : G ↦ if -k ∈ S then (1 : R) else 0 := by
  rw [adjMatrix_circulant, Matrix.transpose_circulant]

/-- The adjacency matrix of the converse `(circulant S).reverse` equals `Matrix.circulant` of the
unnegated indicator of `S`. -/
theorem adjMatrix_reverse_circulant (S : Set G) (R : Type*) [Zero R] [One R]
    [DecidablePred (· ∈ S)] :
    adjMatrix (circulant S).reverse R =
      Matrix.circulant fun k : G ↦ if k ∈ S then (1 : R) else 0 := by
  rw [← adjMatrix_transpose, adjMatrix_circulant, Matrix.transpose_transpose]

end MatrixCirculantBridge

section ZModCirculant

/-- Circulant digraph on `ZMod n` with step set `S : Set (ZMod n)`. -/
def circulantZMod (n : ℕ) (S : Set (ZMod n)) : Digraph (ZMod n) := circulant S

/-- Definitional unfolding of `Digraph.circulantZMod`. -/
lemma circulantZMod_def (n : ℕ) (S : Set (ZMod n)) : circulantZMod n S = circulant S := rfl

/-- Adjacency characterization for `Digraph.circulantZMod`. -/
@[simp, grind =] theorem circulantZMod_adj (n : ℕ) (S : Set (ZMod n)) (u v : ZMod n) :
    (circulantZMod n S).Adj u v ↔ v - u ∈ S := by
  rw [circulantZMod_def, circulant_adj, neg_add_eq_sub]

/-- The classical two-arc directed circulant `C_n(a₁, a₂)` on `ZMod n`, with directed steps
`a₁` and `a₂`. -/
def twoArcCirculant (n a₁ a₂ : ℕ) : Digraph (ZMod n) :=
  circulantZMod n {(a₁ : ZMod n), (a₂ : ZMod n)}

/-- Definitional unfolding of `Digraph.twoArcCirculant`. -/
lemma twoArcCirculant_def (n a₁ a₂ : ℕ) :
    twoArcCirculant n a₁ a₂ = circulantZMod n {(a₁ : ZMod n), (a₂ : ZMod n)} := rfl

/-- Adjacency characterization for `Digraph.twoArcCirculant`. -/
@[simp, grind =] theorem twoArcCirculant_adj_iff (n a₁ a₂ : ℕ) (u v : ZMod n) :
    (twoArcCirculant n a₁ a₂).Adj u v ↔ v - u = (a₁ : ZMod n) ∨ v - u = (a₂ : ZMod n) := by
  rw [twoArcCirculant_def, circulantZMod_adj, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Decidable adjacency instance for `Digraph.twoArcCirculant`. -/
instance instDecidableRelTwoArcCirculantAdj (n a₁ a₂ : ℕ) :
    DecidableRel (twoArcCirculant n a₁ a₂).Adj :=
  fun u v ↦ decidable_of_iff (v - u = (a₁ : ZMod n) ∨ v - u = (a₂ : ZMod n))
    (twoArcCirculant_adj_iff n a₁ a₂ u v).symm

private lemma natCast_ne_zero_zmod_of_pos_of_lt {n a : ℕ} (ha0 : 0 < a) (han : a < n) :
    (a : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast_of_lt han] at hv
  omega

private lemma natCast_ne_natCast_zmod_of_lt {n a₁ a₂ : ℕ} (ha₁₂ : a₁ < a₂)
    (ha₂ : a₂ < n) : (a₁ : ZMod n) ≠ (a₂ : ZMod n) := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (ha₁₂.trans ha₂), ZMod.val_natCast_of_lt ha₂] at hv
  omega

/-- Whenever `0 < a₁ < a₂ < n`, the two-arc directed circulant `twoArcCirculant n a₁ a₂` is
loopless. -/
theorem isLoopless_twoArcCirculant {n a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n) :
    (twoArcCirculant n a₁ a₂).IsLoopless := by
  have : NeZero n := ⟨by omega⟩
  rw [twoArcCirculant_def, circulantZMod_def, isLoopless_circulant_iff]
  rintro (h1 | h2)
  · exact natCast_ne_zero_zmod_of_pos_of_lt ha₁ (ha₁₂.trans ha₂) h1.symm
  · exact natCast_ne_zero_zmod_of_pos_of_lt (ha₁.trans ha₁₂) ha₂ h2.symm

/-- Every vertex in `twoArcCirculant n a₁ a₂` has outdegree `2` when `(a₁ : ZMod n) ≠ a₂`. -/
theorem outDegree_twoArcCirculant {n : ℕ} [NeZero n] {a₁ a₂ : ℕ}
    (hne : (a₁ : ZMod n) ≠ (a₂ : ZMod n)) (v : ZMod n) :
    (twoArcCirculant n a₁ a₂).outDegree v = 2 := by
  rw [twoArcCirculant_def, circulantZMod_def, outDegree_circulant, Set.ncard_pair hne]

/-- Every vertex in `twoArcCirculant n a₁ a₂` has indegree `2` when `(a₁ : ZMod n) ≠ a₂`. -/
theorem inDegree_twoArcCirculant {n : ℕ} [NeZero n] {a₁ a₂ : ℕ}
    (hne : (a₁ : ZMod n) ≠ (a₂ : ZMod n)) (v : ZMod n) :
    (twoArcCirculant n a₁ a₂).inDegree v = 2 := by
  rw [twoArcCirculant_def, circulantZMod_def, inDegree_circulant, Set.ncard_pair hne]

/-- When `(a₁ : ZMod n) ≠ a₂`, `twoArcCirculant n a₁ a₂` is `2`-regular. -/
theorem isRegularOfDegree_twoArcCirculant {n : ℕ} [NeZero n] {a₁ a₂ : ℕ}
    (hne : (a₁ : ZMod n) ≠ (a₂ : ZMod n)) :
    (twoArcCirculant n a₁ a₂).IsRegularOfDegree 2 :=
  fun v ↦ ⟨outDegree_twoArcCirculant hne v, inDegree_twoArcCirculant hne v⟩

/-- Every vertex in `twoArcCirculant n a₁ a₂` has outdegree `2` whenever `a₁ < a₂ < n`. -/
theorem outDegree_twoArcCirculant_of_lt {n : ℕ} [NeZero n] {a₁ a₂ : ℕ}
    (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n) (v : ZMod n) :
    (twoArcCirculant n a₁ a₂).outDegree v = 2 :=
  outDegree_twoArcCirculant (natCast_ne_natCast_zmod_of_lt ha₁₂ ha₂) v

/-- Every vertex in `twoArcCirculant n a₁ a₂` has indegree `2` whenever `a₁ < a₂ < n`. -/
theorem inDegree_twoArcCirculant_of_lt {n : ℕ} [NeZero n] {a₁ a₂ : ℕ}
    (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n) (v : ZMod n) :
    (twoArcCirculant n a₁ a₂).inDegree v = 2 :=
  inDegree_twoArcCirculant (natCast_ne_natCast_zmod_of_lt ha₁₂ ha₂) v

/-- Whenever `a₁ < a₂ < n`, `twoArcCirculant n a₁ a₂` is `2`-regular. -/
theorem isRegularOfDegree_twoArcCirculant_of_lt {n : ℕ} [NeZero n] {a₁ a₂ : ℕ}
    (ha₁₂ : a₁ < a₂) (ha₂ : a₂ < n) :
    (twoArcCirculant n a₁ a₂).IsRegularOfDegree 2 :=
  isRegularOfDegree_twoArcCirculant (natCast_ne_natCast_zmod_of_lt ha₁₂ ha₂)

/-- Every two-arc directed circulant `twoArcCirculant n a₁ a₂` is vertex-transitive. -/
theorem isVertexTransitive_twoArcCirculant (n a₁ a₂ : ℕ) :
    (twoArcCirculant n a₁ a₂).IsVertexTransitive :=
  isVertexTransitive_circulant _

end ZModCirculant

section Witnesses
open scoped Pointwise

/-- Concrete `7`-vertex witness `C₇(1, 2) = twoArcCirculant 7 1 2`: loopless, `2`-regular,
vertex-transitive, oriented, and non-symmetric, with directed arcs `0 → 1` and `0 → 2` and absent
reverse arcs `1 ↛ 0` and `2 ↛ 0`. -/
theorem twoArcCirculant_seven_witness :
    let D := twoArcCirculant 7 1 2
    D.IsLoopless ∧ D.IsRegularOfDegree 2 ∧ D.IsVertexTransitive ∧
      D.IsOriented ∧ ¬ D.IsSymmetric ∧
      D.Adj 0 1 ∧ D.Adj 0 2 ∧ ¬ D.Adj 1 0 ∧ ¬ D.Adj 2 0 := by
  refine ⟨isLoopless_twoArcCirculant (by omega) (by omega) (by omega),
    isRegularOfDegree_twoArcCirculant_of_lt (by omega) (by omega),
    isVertexTransitive_twoArcCirculant 7 1 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [twoArcCirculant_def, circulantZMod_def, isOriented_circulant_iff, Set.disjoint_left]
    intro s hs hns
    simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff] at hs hns
    revert s; decide
  · intro hsymm
    have h10 : (twoArcCirculant 7 1 2).Adj 1 0 :=
      hsymm (by decide : (twoArcCirculant 7 1 2).Adj 0 1)
    revert h10; decide
  · decide
  · decide
  · decide
  · decide

/-- Contrasting `ZMod 7` witnesses separating reflexivity and symmetry from looplessness and
orientation: `circulantZMod 7 {0}` is reflexive and non-loopless, while `circulantZMod 7 {1, 6}`
is loopless, symmetric, and non-oriented. -/
theorem exists_zmod_seven_circulant_symmetry_witnesses :
    (∃ S : Set (ZMod 7), (circulantZMod 7 S).IsReflexive ∧ ¬ (circulantZMod 7 S).IsLoopless) ∧
      (∃ S : Set (ZMod 7), (circulantZMod 7 S).IsLoopless ∧
        (circulantZMod 7 S).IsSymmetric ∧ ¬ (circulantZMod 7 S).IsOriented) := by
  refine ⟨⟨{0}, ?_, ?_⟩, ⟨{(1 : ZMod 7), 6}, ?_, ?_, ?_⟩⟩
  · rw [circulantZMod_def, isReflexive_circulant_iff]; exact rfl
  · rw [circulantZMod_def, isLoopless_circulant_iff]; exact not_not.mpr rfl
  · rw [circulantZMod_def, isLoopless_circulant_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; decide
  · rw [circulantZMod_def, isSymmetric_circulant_iff]; ext x
    simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff]; revert x; decide
  · rw [circulantZMod_def, isOriented_circulant_iff]; intro h
    have h1 : (1 : ZMod 7) ∈ ({(1 : ZMod 7), 6} : Set (ZMod 7)) := by simp
    have h6 : (1 : ZMod 7) ∈ -({(1 : ZMod 7), 6} : Set (ZMod 7)) := by
      simp only [Set.mem_neg, Set.mem_insert_iff, Set.mem_singleton_iff]; decide
    exact Set.disjoint_left.mp h h1 h6

end Witnesses

end Digraph
