module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.WalkCounting

/-!
# Tensor Products and Indexed Walks of Directed Graphs

This module develops the binary tensor (direct / Kronecker) product `Digraph.tensorProd` and fixed-
length indexed directed walks `Digraph.FinWalk` for directed graphs (`Digraph V`, permitting
self-loops unless excluded explicitly) on arbitrary and finite vertex types:

1. **Binary tensor products of directed graphs (`Digraph.tensorProd`)**:
   adjacency `(D.tensorProd E).Adj p q ↔ D.Adj p.1 q.1 ∧ E.Adj p.2 q.2`, decidability, lattice and
   converse interactions, inheritance of looplessness, asymmetry (`Digraph.IsOriented`), and
   symmetry, neighborhood/degree/arc-count product formulas, adjacency-matrix Kronecker entries,
   coordinate projection homomorphisms (`Digraph.tensorProdFst`, `Digraph.tensorProdSnd`),
   bifunctoriality (`Digraph.Hom.tensorProdMap`, `Digraph.Iso.tensorProdMap`), commutativity
   (`Digraph.tensorProdCommIso`), and associativity (`Digraph.tensorProdAssocIso`).
2. **Indexed fixed-length walks (`Digraph.FinWalk`)**:
   explicit vertex-indexed walks `w : Fin (m + 1) → V` with consecutive adjacency `w i.castSucc`
   to `w i.succ`, endpoints `FinWalk.head` and `FinWalk.last`, truncation `FinWalk.init` and
   extension `FinWalk.snoc`, classical `Fintype (D.FinWalk m)` depending solely on `[Fintype V]`,
   canonical equivalence `Digraph.finWalkEndpointsEquivArrowWalk` with length-`m`
   `TauCeti.ArrowWalk`s, adjacency-matrix power counting
   `Digraph.adjMatrix_pow_apply_eq_card_finWalk` and trace identities, and
   homomorphism/isomorphism transport (`Digraph.Hom.mapFinWalk`, `Digraph.Iso.mapFinWalkEquiv`,
   `Digraph.Iso.mapFinWalkEndpointsEquiv`).
3. **Tensor-product walk bijections and directed-cycle witnesses**:
   explicit product equivalences `Digraph.tensorProdFinWalkEquiv`,
   `Digraph.tensorProdFinWalkEndpointsEquiv`, and `Digraph.tensorProdArrowWalkLengthEquiv`, exact
   walk-count multiplicativity (`Digraph.card_finWalk_tensorProd`,
   `Digraph.card_finWalk_tensorProd_endpoints`), entrywise and trace multiplicativity for matrix
   powers (`Digraph.adjMatrix_tensorProd_pow_apply`, `Digraph.trace_adjMatrix_tensorProd_pow`), and
   finite witnesses on `Digraph.directedCycleTwo` (`Fin 2`), `Digraph.finThreeCycle` (`Fin 3`),
   and their tensor products separating periods and reachability.

## Main declarations

- `Digraph.tensorProd`, `Digraph.tensorProd_def`, `Digraph.tensorProd_adj`,
  `Digraph.instDecidableRelTensorProdAdj`, `Digraph.outDegree_tensorProd`,
  `Digraph.inDegree_tensorProd`, `Digraph.arcCount_tensorProd`, `Digraph.adjMatrix_tensorProd_apply`
- `Digraph.tensorProdFst`, `Digraph.tensorProdSnd`, `Digraph.Hom.tensorProdMap`,
  `Digraph.Iso.tensorProdMap`, `Digraph.tensorProdCommIso`, `Digraph.tensorProdAssocIso`
- `Digraph.FinWalk`, `Digraph.FinWalk.ext`, `Digraph.FinWalk.mk_apply`, `Digraph.FinWalk.adj`,
  `Digraph.FinWalk.head`, `Digraph.FinWalk.last`, `Digraph.FinWalk.const`,
  `Digraph.FinWalk.head_const`, `Digraph.FinWalk.last_const`, `Digraph.FinWalk.init`,
  `Digraph.FinWalk.snoc`, `Digraph.FinWalk.snoc_head`, `Digraph.instFintypeFinWalk`
- `Digraph.arrowWalkCast`, `Digraph.FinWalk.toArrowWalk`, `Digraph.FinWalk.ofArrowWalk`,
  `Digraph.finWalkEndpointsEquivArrowWalk`, `Digraph.adjMatrix_pow_apply_eq_card_finWalk`,
  `Digraph.adjMatrix_pow_apply_nat_eq_card_finWalk`,
  `Digraph.trace_adjMatrix_pow_eq_sum_card_closedFinWalk`, `Digraph.card_finWalk_eq_sum_endpoints`
- `Digraph.Hom.mapFinWalk`, `Digraph.Hom.toArrowWalk_mapFinWalk`, `Digraph.Iso.mapFinWalkEquiv`,
  `Digraph.Iso.mapFinWalkEndpointsEquiv`, `Digraph.Iso.card_finWalk_eq`,
  `Digraph.Iso.card_finWalk_endpoints_eq`
- `Digraph.tensorProdFinWalkEquiv`, `Digraph.tensorProdFinWalkEndpointsEquiv`,
  `Digraph.tensorProdArrowWalkLengthEquiv`, `Digraph.card_finWalk_tensorProd`,
  `Digraph.card_finWalk_tensorProd_endpoints`, `Digraph.adjMatrix_tensorProd_pow_apply`,
  `Digraph.trace_adjMatrix_tensorProd_pow`
- `Digraph.card_finWalk_directedCycleTwo`, `Digraph.card_finWalk_finThreeCycle`,
  `Digraph.card_finWalk_directedCycleTwo_tensorProd_finThreeCycle`,
  `Digraph.card_finWalk_endpoints_directedCycleTwo_tensorProd_finThreeCycle`,
  `Digraph.adjMatrix_pow_directedCycleTwo_tensorProd_finThreeCycle`,
  `Digraph.isEmpty_finWalk_directedCycleTwo_sq_zero_to_one`
-/

@[expose] public section

open Finset Function
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### Binary Tensor Product of Directed Graphs -/

section TensorProd

variable {V V₁ V₂ V₃ W W₁ W₂ W₃ X : Type*}

/-- The tensor (direct / Kronecker) product `D.tensorProd E` of two directed graphs `D` on `V`
and `E` on `W`, defined on `V × W` with an arc `p → q` if and only if `D.Adj p.1 q.1` and
`E.Adj p.2 q.2`. -/
def tensorProd (D : Digraph V) (E : Digraph W) : Digraph (V × W) where
  Adj p q := D.Adj p.1 q.1 ∧ E.Adj p.2 q.2

/-- Definitional unfolding of `Digraph.tensorProd`. -/
lemma tensorProd_def (D : Digraph V) (E : Digraph W) :
    D.tensorProd E = ⟨fun p q ↦ D.Adj p.1 q.1 ∧ E.Adj p.2 q.2⟩ := rfl

/-- Adjacency characterization in `D.tensorProd E`. -/
@[simp, grind =] theorem tensorProd_adj (D : Digraph V) (E : Digraph W) (p q : V × W) :
    (D.tensorProd E).Adj p q ↔ D.Adj p.1 q.1 ∧ E.Adj p.2 q.2 := .rfl

/-- Decidability of adjacency in `D.tensorProd E` from decidable factor adjacencies. -/
instance instDecidableRelTensorProdAdj (D : Digraph V) (E : Digraph W)
    [DecidableRel D.Adj] [DecidableRel E.Adj] : DecidableRel (D.tensorProd E).Adj := fun p q ↦
  inferInstanceAs <| Decidable (D.Adj p.1 q.1 ∧ E.Adj p.2 q.2)

/-- The tensor product with the empty digraph on the left is empty. -/
@[simp] theorem tensorProd_bot_left (E : Digraph W) : (⊥ : Digraph V).tensorProd E = ⊥ := by
  ext p q; simp

/-- The tensor product with the empty digraph on the right is empty. -/
@[simp] theorem tensorProd_bot_right (D : Digraph V) : D.tensorProd (⊥ : Digraph W) = ⊥ := by
  ext p q; simp

/-- The tensor product of complete looped digraphs is the complete looped digraph. -/
@[simp] theorem tensorProd_top : (⊤ : Digraph V).tensorProd (⊤ : Digraph W) = ⊤ := by
  ext p q; simp

/-- Monotonicity of `Digraph.tensorProd` with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem tensorProd_mono {D₁ D₂ : Digraph V} {E₁ E₂ : Digraph W} (hD : D₁ ≤ D₂)
    (hE : E₁ ≤ E₂) : D₁.tensorProd E₁ ≤ D₂.tensorProd E₂ := fun _ _ h ↦ ⟨hD h.1, hE h.2⟩

/-- Arc reversal commutes with `Digraph.tensorProd`. -/
@[simp] theorem reverse_tensorProd (D : Digraph V) (E : Digraph W) :
    (D.tensorProd E).reverse = D.reverse.tensorProd E.reverse := rfl

/-- If `D` is loopless, then `D.tensorProd E` is loopless. -/
theorem IsLoopless.tensorProd_left {D : Digraph V} (hD : D.IsLoopless) (E : Digraph W) :
    (D.tensorProd E).IsLoopless := fun p hp ↦ hD p.1 hp.1

/-- If `E` is loopless, then `D.tensorProd E` is loopless. -/
theorem IsLoopless.tensorProd_right (D : Digraph V) {E : Digraph W} (hE : E.IsLoopless) :
    (D.tensorProd E).IsLoopless := fun p hp ↦ hE p.2 hp.2

/-- If `D` is oriented (asymmetric), then `D.tensorProd E` is oriented. -/
theorem IsOriented.tensorProd_left {D : Digraph V} (hD : D.IsOriented) (E : Digraph W) :
    (D.tensorProd E).IsOriented := fun _ _ hpq hqp ↦ hD hpq.1 hqp.1

/-- If `E` is oriented (asymmetric), then `D.tensorProd E` is oriented. -/
theorem IsOriented.tensorProd_right (D : Digraph V) {E : Digraph W} (hE : E.IsOriented) :
    (D.tensorProd E).IsOriented := fun _ _ hpq hqp ↦ hE hpq.2 hqp.2

/-- The tensor product of symmetric digraphs is symmetric. -/
theorem IsSymmetric.tensorProd {D : Digraph V} {E : Digraph W} (hD : D.IsSymmetric)
    (hE : E.IsSymmetric) : (D.tensorProd E).IsSymmetric :=
  fun _ _ hpq ↦ ⟨hD hpq.1, hE hpq.2⟩

/-- Out-neighborhoods in `D.tensorProd E` are Cartesian products of factor out-neighborhoods. -/
theorem outNeighborSet_tensorProd (D : Digraph V) (E : Digraph W) (p : V × W) :
    (D.tensorProd E).outNeighborSet p = D.outNeighborSet p.1 ×ˢ E.outNeighborSet p.2 := rfl

/-- In-neighborhoods in `D.tensorProd E` are Cartesian products of factor in-neighborhoods. -/
theorem inNeighborSet_tensorProd (D : Digraph V) (E : Digraph W) (p : V × W) :
    (D.tensorProd E).inNeighborSet p = D.inNeighborSet p.1 ×ˢ E.inNeighborSet p.2 := rfl

/-- Outdegrees in `D.tensorProd E` multiply across the two coordinates. -/
theorem outDegree_tensorProd [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W)
    (p : V × W) : (D.tensorProd E).outDegree p = D.outDegree p.1 * E.outDegree p.2 := by
  classical
  rw [outDegree_eq_card_filter, outDegree_eq_card_filter, outDegree_eq_card_filter,
    ← Finset.card_product]
  congr 1; ext q; simp

/-- Indegrees in `D.tensorProd E` multiply across the two coordinates. -/
theorem inDegree_tensorProd [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W)
    (p : V × W) : (D.tensorProd E).inDegree p = D.inDegree p.1 * E.inDegree p.2 := by
  classical
  rw [inDegree_eq_card_filter, inDegree_eq_card_filter, inDegree_eq_card_filter,
    ← Finset.card_product]
  congr 1; ext q; simp

/-- The total arc count of `D.tensorProd E` is the product of the factor arc counts. -/
theorem arcCount_tensorProd [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W) :
    (D.tensorProd E).arcCount = D.arcCount * E.arcCount := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_prod_type]
  simp_rw [outDegree_tensorProd, ← Finset.mul_sum, ← Finset.sum_mul, sum_outDegree_eq_arcCount]

/-- Entrywise Kronecker product formula for `(D.tensorProd E).adjMatrix R`. -/
theorem adjMatrix_tensorProd_apply (D : Digraph V) (E : Digraph W) (R : Type*)
    [MulZeroOneClass R] (p q : V × W) :
    adjMatrix (D.tensorProd E) R p q = adjMatrix D R p.1 q.1 * adjMatrix E R p.2 q.2 := by
  classical
  simp only [adjMatrix_apply, tensorProd_adj]
  by_cases h1 : D.Adj p.1 q.1 <;> by_cases h2 : E.Adj p.2 q.2 <;> simp [h1, h2]

/-! ### Projections, Functoriality, Commutativity, and Associativity -/

/-- First coordinate projection homomorphism `(D.tensorProd E).Hom D`. -/
def tensorProdFst (D : Digraph V) (E : Digraph W) : (D.tensorProd E).Hom D where
  toFun := Prod.fst
  map_rel' h := h.1

/-- Definitional formula for `Digraph.tensorProdFst`. -/
lemma tensorProdFst_def (D : Digraph V) (E : Digraph W) :
    (D.tensorProdFst E : V × W → V) = Prod.fst := rfl

@[simp, grind =] theorem tensorProdFst_apply (D : Digraph V) (E : Digraph W) (p : V × W) :
    D.tensorProdFst E p = p.1 := rfl

/-- Second coordinate projection homomorphism `(D.tensorProd E).Hom E`. -/
def tensorProdSnd (D : Digraph V) (E : Digraph W) : (D.tensorProd E).Hom E where
  toFun := Prod.snd
  map_rel' h := h.2

/-- Definitional formula for `Digraph.tensorProdSnd`. -/
lemma tensorProdSnd_def (D : Digraph V) (E : Digraph W) :
    (D.tensorProdSnd E : V × W → W) = Prod.snd := rfl

@[simp, grind =] theorem tensorProdSnd_apply (D : Digraph V) (E : Digraph W) (p : V × W) :
    D.tensorProdSnd E p = p.2 := rfl

/-- Functorial action of `Digraph.tensorProd` on digraph homomorphisms `φ : D₁.Hom D₂` and
`ψ : E₁.Hom E₂`. -/
def Hom.tensorProdMap {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁} {E₂ : Digraph W₂}
    (φ : D₁.Hom D₂) (ψ : E₁.Hom E₂) : (D₁.tensorProd E₁).Hom (D₂.tensorProd E₂) where
  toFun := Prod.map φ ψ
  map_rel' h := ⟨φ.map_rel h.1, ψ.map_rel h.2⟩

/-- Definitional formula for `Digraph.Hom.tensorProdMap`. -/
lemma Hom.tensorProdMap_def {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ : D₁.Hom D₂) (ψ : E₁.Hom E₂) :
    (Hom.tensorProdMap φ ψ : V₁ × W₁ → V₂ × W₂) = Prod.map φ ψ := rfl

@[simp, grind =] theorem Hom.tensorProdMap_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} (φ : D₁.Hom D₂) (ψ : E₁.Hom E₂) (p : V₁ × W₁) :
    Hom.tensorProdMap φ ψ p = (φ p.1, ψ p.2) := rfl

/-- Tensor product of identity homomorphisms is the identity homomorphism. -/
@[simp] theorem Hom.tensorProdMap_id (D : Digraph V) (E : Digraph W) :
    Hom.tensorProdMap (RelHom.id D.Adj) (RelHom.id E.Adj) = RelHom.id (D.tensorProd E).Adj := by
  ext p <;> rfl

/-- Functoriality of `Digraph.Hom.tensorProdMap` under composition. -/
theorem Hom.tensorProdMap_comp {D₁ : Digraph V₁} {D₂ : Digraph V₂} {D₃ : Digraph V₃}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} {E₃ : Digraph W₃} (φ₂ : D₂.Hom D₃) (φ₁ : D₁.Hom D₂)
    (ψ₂ : E₂.Hom E₃) (ψ₁ : E₁.Hom E₂) :
    Hom.tensorProdMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) =
      (Hom.tensorProdMap φ₂ ψ₂).comp (Hom.tensorProdMap φ₁ ψ₁) :=
  rfl

/-- Naturality of the first projection under `Digraph.Hom.tensorProdMap`. -/
theorem tensorProdFst_comp_tensorProdMap {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ : D₁.Hom D₂) (ψ : E₁.Hom E₂) :
    (D₂.tensorProdFst E₂).comp (Hom.tensorProdMap φ ψ) = φ.comp (D₁.tensorProdFst E₁) := rfl

/-- Naturality of the second projection under `Digraph.Hom.tensorProdMap`. -/
theorem tensorProdSnd_comp_tensorProdMap {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ : D₁.Hom D₂) (ψ : E₁.Hom E₂) :
    (D₂.tensorProdSnd E₂).comp (Hom.tensorProdMap φ ψ) = ψ.comp (D₁.tensorProdSnd E₁) := rfl

/-- Functorial action of `Digraph.tensorProd` on digraph isomorphisms `φ : D₁.Iso D₂` and
`ψ : E₁.Iso E₂`. -/
def Iso.tensorProdMap {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁} {E₂ : Digraph W₂}
    (φ : D₁.Iso D₂) (ψ : E₁.Iso E₂) : (D₁.tensorProd E₁).Iso (D₂.tensorProd E₂) where
  toEquiv := Equiv.prodCongr φ.toEquiv ψ.toEquiv
  map_rel_iff' := by intro p q; exact and_congr φ.map_rel_iff ψ.map_rel_iff

/-- Definitional formula for `Digraph.Iso.tensorProdMap`. -/
lemma Iso.tensorProdMap_def {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ : D₁.Iso D₂) (ψ : E₁.Iso E₂) :
    (Iso.tensorProdMap φ ψ).toEquiv = Equiv.prodCongr φ.toEquiv ψ.toEquiv := rfl

@[simp, grind =] theorem Iso.tensorProdMap_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} (φ : D₁.Iso D₂) (ψ : E₁.Iso E₂) (p : V₁ × W₁) :
    Iso.tensorProdMap φ ψ p = (φ p.1, ψ p.2) := rfl

/-- Inverse evaluation of `Digraph.Iso.tensorProdMap`. -/
theorem Iso.tensorProdMap_symm_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} (φ : D₁.Iso D₂) (ψ : E₁.Iso E₂) (q : V₂ × W₂) :
    (Iso.tensorProdMap φ ψ).symm q = (φ.symm q.1, ψ.symm q.2) := rfl

/-- Tensor product of reflexive isomorphisms is the reflexive isomorphism. -/
@[simp] theorem Iso.tensorProdMap_refl (D : Digraph V) (E : Digraph W) :
    Iso.tensorProdMap (RelIso.refl D.Adj) (RelIso.refl E.Adj) =
      RelIso.refl (D.tensorProd E).Adj := by
  ext p <;> rfl

/-- Composition compatibility of `Digraph.Iso.tensorProdMap`. -/
theorem Iso.tensorProdMap_trans {D₁ : Digraph V₁} {D₂ : Digraph V₂} {D₃ : Digraph V₃}
    {E₁ : Digraph W₁} {E₂ : Digraph W₂} {E₃ : Digraph W₃} (φ₁ : D₁.Iso D₂) (φ₂ : D₂.Iso D₃)
    (ψ₁ : E₁.Iso E₂) (ψ₂ : E₂.Iso E₃) :
    Iso.tensorProdMap (φ₁.trans φ₂) (ψ₁.trans ψ₂) =
      (Iso.tensorProdMap φ₁ ψ₁).trans (Iso.tensorProdMap φ₂ ψ₂) := rfl

/-- Inversion compatibility of `Digraph.Iso.tensorProdMap`. -/
@[simp] theorem Iso.tensorProdMap_symm {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ : D₁.Iso D₂) (ψ : E₁.Iso E₂) :
    (Iso.tensorProdMap φ ψ).symm = Iso.tensorProdMap φ.symm ψ.symm := rfl

/-- Commutativity isomorphism `(D.tensorProd E).Iso (E.tensorProd D)` via `Equiv.prodComm`. -/
def tensorProdCommIso (D : Digraph V) (E : Digraph W) : (D.tensorProd E).Iso (E.tensorProd D) where
  toEquiv := Equiv.prodComm V W
  map_rel_iff' := by intro p q; simp [and_comm]

/-- Definitional formula for `Digraph.tensorProdCommIso`. -/
lemma tensorProdCommIso_def (D : Digraph V) (E : Digraph W) :
    (D.tensorProdCommIso E).toEquiv = Equiv.prodComm V W := rfl

@[simp, grind =] theorem tensorProdCommIso_apply (D : Digraph V) (E : Digraph W) (p : V × W) :
    D.tensorProdCommIso E p = (p.2, p.1) := rfl

@[simp, grind =] theorem tensorProdCommIso_symm_apply (D : Digraph V) (E : Digraph W)
    (q : W × V) : (D.tensorProdCommIso E).symm q = (q.2, q.1) := rfl

/-- Associativity isomorphism `((D.tensorProd E).tensorProd F).Iso (D.tensorProd (E.tensorProd F))`
via `Equiv.prodAssoc`. -/
def tensorProdAssocIso (D : Digraph V) (E : Digraph W) (F : Digraph X) :
    ((D.tensorProd E).tensorProd F).Iso (D.tensorProd (E.tensorProd F)) where
  toEquiv := Equiv.prodAssoc V W X
  map_rel_iff' := by intro p q; simp [and_assoc]

/-- Definitional formula for `Digraph.tensorProdAssocIso`. -/
lemma tensorProdAssocIso_def (D : Digraph V) (E : Digraph W) (F : Digraph X) :
    (tensorProdAssocIso D E F).toEquiv = Equiv.prodAssoc V W X := rfl

@[simp, grind =] theorem tensorProdAssocIso_apply (D : Digraph V) (E : Digraph W) (F : Digraph X)
    (p : (V × W) × X) : tensorProdAssocIso D E F p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp, grind =] theorem tensorProdAssocIso_symm_apply (D : Digraph V) (E : Digraph W)
    (F : Digraph X) (q : V × (W × X)) :
    (tensorProdAssocIso D E F).symm q = ((q.1, q.2.1), q.2.2) := rfl

end TensorProd

/-! ### Indexed Fixed-Length Walks (`Digraph.FinWalk`) -/

section FinWalk

variable {V W : Type*}

/-- An indexed directed walk of fixed arc-length `m` in a digraph `D`, represented as a vertex
sequence `toFun : Fin (m + 1) → V` whose consecutive entries are adjacent in `D`. -/
structure FinWalk (D : Digraph V) (m : ℕ) where
  /-- The sequence of `m + 1` vertices visited by the walk. -/
  toFun : Fin (m + 1) → V
  /-- Each step from index `i.castSucc` to `i.succ` is an arc of `D`. -/
  adj' : ∀ i : Fin m, D.Adj (toFun i.castSucc) (toFun i.succ)

/-- Function-like coercion from `D.FinWalk m` to `Fin (m + 1) → V`. -/
instance instFunLikeFinWalk {D : Digraph V} {m : ℕ} :
    FunLike (D.FinWalk m) (Fin (m + 1)) V where
  coe := FinWalk.toFun
  coe_injective w₁ w₂ h := by cases w₁; cases w₂; congr

/-- Two indexed walks of the same length are equal if and only if they agree at every index
`i : Fin (m + 1)`. -/
@[ext] theorem FinWalk.ext {D : Digraph V} {m : ℕ} {w₁ w₂ : D.FinWalk m}
    (h : ∀ i : Fin (m + 1), w₁ i = w₂ i) : w₁ = w₂ :=
  DFunLike.ext _ _ h

/-- Evaluation of a constructed `FinWalk` at index `i`. -/
@[simp] theorem FinWalk.mk_apply {D : Digraph V} {m : ℕ} (f : Fin (m + 1) → V)
    (h : ∀ i : Fin m, D.Adj (f i.castSucc) (f i.succ)) (i : Fin (m + 1)) :
    (⟨f, h⟩ : D.FinWalk m) i = f i := rfl

/-- Coercion to `Fin (m + 1) → V` equals `toFun`. -/
@[simp] theorem FinWalk.toFun_eq_coe {D : Digraph V} {m : ℕ} (w : D.FinWalk m) :
    w.toFun = w := rfl

/-- Step adjacency for `w : D.FinWalk m`. -/
theorem FinWalk.adj {D : Digraph V} {m : ℕ} (w : D.FinWalk m) (i : Fin m) :
    D.Adj (w i.castSucc) (w i.succ) := w.adj' i

/-- The initial vertex `w 0` of an indexed directed walk `w : D.FinWalk m`. -/
def FinWalk.head {D : Digraph V} {m : ℕ} (w : D.FinWalk m) : V := w 0

/-- Definitional unfolding of `Digraph.FinWalk.head`. -/
lemma FinWalk.head_def {D : Digraph V} {m : ℕ} (w : D.FinWalk m) : w.head = w 0 := rfl

@[simp] theorem FinWalk.head_mk {D : Digraph V} {m : ℕ} (f : Fin (m + 1) → V)
    (h : ∀ i : Fin m, D.Adj (f i.castSucc) (f i.succ)) :
    (⟨f, h⟩ : D.FinWalk m).head = f 0 := rfl

/-- The terminal vertex `w (Fin.last m)` of an indexed directed walk `w : D.FinWalk m`. -/
def FinWalk.last {D : Digraph V} {m : ℕ} (w : D.FinWalk m) : V := w (Fin.last m)

/-- Definitional unfolding of `Digraph.FinWalk.last`. -/
lemma FinWalk.last_def {D : Digraph V} {m : ℕ} (w : D.FinWalk m) :
    w.last = w (Fin.last m) := rfl

@[simp] theorem FinWalk.last_mk {D : Digraph V} {m : ℕ} (f : Fin (m + 1) → V)
    (h : ∀ i : Fin m, D.Adj (f i.castSucc) (f i.succ)) :
    (⟨f, h⟩ : D.FinWalk m).last = f (Fin.last m) := rfl

/-- The length-`0` constant indexed walk stationed at vertex `v`. -/
def FinWalk.const (D : Digraph V) (v : V) : D.FinWalk 0 where
  toFun _ := v
  adj' i := Fin.elim0 i

@[simp] theorem FinWalk.const_apply (D : Digraph V) (v : V) (i : Fin 1) :
    FinWalk.const D v i = v := rfl

@[simp] theorem FinWalk.head_const (D : Digraph V) (v : V) : (FinWalk.const D v).head = v := rfl

@[simp] theorem FinWalk.last_const (D : Digraph V) (v : V) : (FinWalk.const D v).last = v := rfl

/-- Truncate a walk of length `m + 1` to its length-`m` initial prefix. -/
def FinWalk.init {D : Digraph V} {m : ℕ} (w : D.FinWalk (m + 1)) : D.FinWalk m where
  toFun i := w i.castSucc
  adj' i := w.adj' i.castSucc

@[simp] theorem FinWalk.init_apply {D : Digraph V} {m : ℕ} (w : D.FinWalk (m + 1))
    (i : Fin (m + 1)) : w.init i = w i.castSucc := rfl

/-- Extend a walk `w : D.FinWalk m` by appending an arc `D.Adj w.last v` at the right end. -/
def FinWalk.snoc {D : Digraph V} {m : ℕ} (w : D.FinWalk m) {v : V} (hadj : D.Adj w.last v) :
    D.FinWalk (m + 1) where
  toFun i := if h : i.1 < m + 1 then w ⟨i.1, h⟩ else v
  adj' i := by
    by_cases h : i.1 < m
    · split_ifs with h1 h2
      · exact w.adj' ⟨i.1, h⟩
      · exact absurd (Nat.succ_lt_succ h) h2
      · exact absurd (Nat.lt_succ_of_lt h) h1
      · exact absurd (Nat.lt_succ_of_lt h) h1
    · have hi : i.1 = m := by have := i.isLt; omega
      split_ifs with h1 h2
      · exfalso; simp [hi] at h2
      · have hcast : (⟨i.castSucc.1, h1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hi
        rw [hcast]
        exact hadj
      · exfalso; simp [hi] at h1
      · exfalso; simp [hi] at h1

@[simp] theorem FinWalk.snoc_castSucc {D : Digraph V} {m : ℕ} (w : D.FinWalk m) {v : V}
    (hadj : D.Adj w.last v) (i : Fin (m + 1)) : w.snoc hadj i.castSucc = w i := by
  change (if h : i.castSucc.1 < m + 1 then w ⟨i.castSucc.1, h⟩ else v) = w i
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

@[simp] theorem FinWalk.snoc_last {D : Digraph V} {m : ℕ} (w : D.FinWalk m) {v : V}
    (hadj : D.Adj w.last v) : (w.snoc hadj).last = v := by
  change (if h : (Fin.last (m + 1)).1 < m + 1 then w ⟨(Fin.last (m + 1)).1, h⟩ else v) = v
  split_ifs with h
  · exfalso; simp at h
  · rfl

@[simp] theorem FinWalk.snoc_head {D : Digraph V} {m : ℕ} (w : D.FinWalk m) {v : V}
    (hadj : D.Adj w.last v) : (w.snoc hadj).head = w.head :=
  w.snoc_castSucc hadj 0

/-- Finiteness of `D.FinWalk m` on any finite vertex type `V`, obtained classically by embedding
into `Fin (m + 1) → V` without requiring `[DecidableEq V]` or `[DecidableRel D.Adj]`. -/
noncomputable instance instFintypeFinWalk [Fintype V] (D : Digraph V) (m : ℕ) :
    Fintype (D.FinWalk m) := by
  classical
  exact Fintype.ofInjective (fun w : D.FinWalk m ↦ (w : Fin (m + 1) → V))
    DFunLike.coe_injective

end FinWalk

/-! ### Equivalence with `TauCeti.ArrowWalk` and Adjacency Matrix Powers -/

section ArrowWalkBridge

variable {V : Type*}

/-- Transport an arrow walk along endpoint equalities `s = s'` and `t = t'`. -/
def arrowWalkCast {D : Digraph V} {s s' t t' : V} (hs : s = s') (ht : t = t')
    (p : TauCeti.ArrowWalk D.AdjHom s t) : TauCeti.ArrowWalk D.AdjHom s' t' := by
  subst hs ht; exact p

@[simp] theorem arrowWalkCast_vertices {D : Digraph V} {s s' t t' : V} (hs : s = s') (ht : t = t')
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkCast hs ht p).vertices = p.vertices := by
  subst hs ht; rfl

@[simp] theorem arrowWalkCast_length {D : Digraph V} {s s' t t' : V} (hs : s = s') (ht : t = t')
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (arrowWalkCast hs ht p).length = p.length := by
  subst hs ht; rfl

/-- Convert an indexed walk `w : D.FinWalk m` into a `TauCeti.ArrowWalk` from `w 0` to
`w (Fin.last m)`. -/
def FinWalk.toArrowWalk {D : Digraph V} :
    ∀ {m : ℕ} (w : D.FinWalk m), TauCeti.ArrowWalk D.AdjHom (w 0) (w (Fin.last m))
  | 0, w => TauCeti.ArrowWalk.nil (w 0)
  | _ + 1, w => (w.init.toArrowWalk).cons ⟨w.adj' (Fin.last _)⟩

/-- The `ArrowWalk` associated to `w : D.FinWalk m` has length `m`. -/
@[simp] theorem FinWalk.length_toArrowWalk {D : Digraph V} :
    ∀ {m : ℕ} (w : D.FinWalk m), w.toArrowWalk.length = m
  | 0, _ => rfl
  | _ + 1, w => congrArg Nat.succ (FinWalk.length_toArrowWalk w.init)

/-- The vertex list of `w.toArrowWalk` is `List.ofFn w`. -/
@[simp] theorem FinWalk.vertices_toArrowWalk {D : Digraph V} :
    ∀ {m : ℕ} (w : D.FinWalk m), w.toArrowWalk.vertices = List.ofFn w
  | 0, w => by
    change [w 0] = List.ofFn w
    rw [List.ofFn_succ, List.ofFn_zero]
  | m + 1, w => by
    change (w.init.toArrowWalk.cons ⟨w.adj' (Fin.last m)⟩).vertices = List.ofFn w
    rw [TauCeti.ArrowWalk.vertices_cons, FinWalk.vertices_toArrowWalk w.init,
      List.concat_eq_append]
    symm
    rw [List.ofFn_succ', List.concat_eq_append]
    rfl

/-- Convert a `TauCeti.ArrowWalk D.AdjHom s t` of length `m` into an indexed walk `D.FinWalk m`.
-/
def FinWalk.ofArrowWalk {D : Digraph V} {m : ℕ} {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t)
    (hp : p.length = m) : D.FinWalk m where
  toFun i := p.vertices[i.1]'(by
    have hv : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p
    omega)
  adj' i := by
    have hv : p.vertices.length = p.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p
    exact List.isChain_iff_getElem.mp (isChain_vertices p) i.1 (by omega)

/-- Vertex evaluation of `FinWalk.ofArrowWalk`. -/
theorem FinWalk.ofArrowWalk_apply {D : Digraph V} {m : ℕ} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hp : p.length = m) (i : Fin (m + 1)) :
    FinWalk.ofArrowWalk p hp i = p.vertices[i.1]'(by
      have hv : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p
      omega) := rfl

@[simp] theorem FinWalk.ofArrowWalk_zero {D : Digraph V} {m : ℕ} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hp : p.length = m) :
    FinWalk.ofArrowWalk p hp 0 = s := by
  have hh : p.vertices.head? = some s := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ s t p
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s t p
  rw [FinWalk.ofArrowWalk_apply]
  rw [List.head?_eq_some_head hne, Option.some.injEq] at hh
  calc
    p.vertices[0] = p.vertices.head hne := (List.head_eq_getElem hne).symm
    _ = s := hh

@[simp] theorem FinWalk.ofArrowWalk_last {D : Digraph V} {m : ℕ} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) (hp : p.length = m) :
    FinWalk.ofArrowWalk p hp (Fin.last m) = t := by
  have hv : p.vertices.length = p.length + 1 :=
    @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p
  have hl : p.vertices.getLast? = some t := p.vertices_getLast?
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨D.AdjHom⟩ s t p
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
  rw [FinWalk.ofArrowWalk_apply]
  calc
    p.vertices[m] = p.vertices[p.vertices.length - 1] := by
      congr 1; omega
    _ = p.vertices.getLast hne := (List.getLast_eq_getElem hne).symm
    _ = t := hl

/-- Canonical equivalence between indexed walks `w : D.FinWalk m` with fixed endpoints `w 0 = s`
and `w (Fin.last m) = t` and length-`m` directed arrow walks `TauCeti.ArrowWalk D.AdjHom s t`. -/
def finWalkEndpointsEquivArrowWalk (D : Digraph V) (m : ℕ) (s t : V) :
    { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } ≃
      { p : TauCeti.ArrowWalk D.AdjHom s t // p.length = m } where
  toFun w := ⟨arrowWalkCast w.2.1 w.2.2 w.1.toArrowWalk, by
    rw [arrowWalkCast_length w.2.1 w.2.2, FinWalk.length_toArrowWalk]⟩
  invFun p := ⟨FinWalk.ofArrowWalk p.1 p.2,
    FinWalk.ofArrowWalk_zero p.1 p.2, FinWalk.ofArrowWalk_last p.1 p.2⟩
  left_inv w := by
    apply Subtype.ext
    refine DFunLike.ext _ _ fun i ↦ ?_
    dsimp only
    rw [FinWalk.ofArrowWalk_apply]
    have hverts :
        (arrowWalkCast w.2.1 w.2.2 w.1.toArrowWalk).vertices = List.ofFn w.1 := by
      rw [arrowWalkCast_vertices w.2.1 w.2.2, FinWalk.vertices_toArrowWalk]
    simp_rw [hverts, List.getElem_ofFn]
  right_inv p := by
    apply Subtype.ext
    apply TauCeti.ArrowWalk.vertices_injective
    have hp0 : FinWalk.ofArrowWalk p.1 p.2 0 = s := FinWalk.ofArrowWalk_zero p.1 p.2
    have hpm : FinWalk.ofArrowWalk p.1 p.2 (Fin.last m) = t := FinWalk.ofArrowWalk_last p.1 p.2
    rw [arrowWalkCast_vertices hp0 hpm, FinWalk.vertices_toArrowWalk]
    apply List.ext_getElem
    · have hv : p.1.vertices.length = p.1.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p.1
      simp [hv, p.2]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn]
      rfl

@[simp] theorem vertices_finWalkEndpointsEquivArrowWalk_apply (D : Digraph V) (m : ℕ) (s t : V)
    (w : { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t }) :
    (D.finWalkEndpointsEquivArrowWalk m s t w).1.vertices = List.ofFn w.1 := by
  change (arrowWalkCast w.2.1 w.2.2 w.1.toArrowWalk).vertices = List.ofFn w.1
  rw [arrowWalkCast_vertices w.2.1 w.2.2, FinWalk.vertices_toArrowWalk]

@[simp] theorem finWalkEndpointsEquivArrowWalk_symm_apply_apply (D : Digraph V) (m : ℕ) (s t : V)
    (p : { p : TauCeti.ArrowWalk D.AdjHom s t // p.length = m }) (i : Fin (m + 1)) :
    ((D.finWalkEndpointsEquivArrowWalk m s t).symm p).1 i =
      p.1.vertices[i.1]'(by
        have hv : p.1.vertices.length = p.1.length + 1 :=
          @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ s t p.1
        omega) := rfl

/-- Over any semiring `R`, entry `(s, t)` of `D.adjMatrix R ^ m` counts indexed directed walks
`w : D.FinWalk m` from `s` to `t`. -/
theorem adjMatrix_pow_apply_eq_card_finWalk [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] (m : ℕ) (s t : V) :
    (adjMatrix D R ^ m) s t =
      (Fintype.card { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } : R) := by
  rw [D.adjMatrix_pow_apply_eq_card_walk R m s t,
    Fintype.card_congr (D.finWalkEndpointsEquivArrowWalk m s t).symm]

/-- Over `ℕ`, entry `(s, t)` of `D.adjMatrix ℕ ^ m` equals the cardinality of endpoint-constrained
`FinWalk`s from `s` to `t`. -/
theorem adjMatrix_pow_apply_nat_eq_card_finWalk [Fintype V] [DecidableEq V] (D : Digraph V)
    (m : ℕ) (s t : V) :
    (adjMatrix D ℕ ^ m) s t =
      Fintype.card { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } := by
  simpa using D.adjMatrix_pow_apply_eq_card_finWalk ℕ m s t

/-- The trace of `D.adjMatrix R ^ m` equals the cast total number of closed indexed walks of
length `m` in `D`. -/
theorem trace_adjMatrix_pow_eq_sum_card_closedFinWalk [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] (m : ℕ) :
    Matrix.trace (adjMatrix D R ^ m) =
      ∑ v : V, (Fintype.card { w : D.FinWalk m // w 0 = v ∧ w (Fin.last m) = v } : R) := by
  simp only [Matrix.trace, Matrix.diag_apply, adjMatrix_pow_apply_eq_card_finWalk]

/-- Total count of length-`m` indexed walks decomposed by initial and terminal vertices, matching
the grand sum of entries of `adjMatrix D ℕ ^ m`. -/
theorem card_finWalk_eq_sum_endpoints [Fintype V] [DecidableEq V] (D : Digraph V) (m : ℕ) :
    Fintype.card (D.FinWalk m) =
      ∑ s : V, ∑ t : V, Fintype.card { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } := by
  let e : D.FinWalk m ≃ Σ p : V × V, { w : D.FinWalk m // w 0 = p.1 ∧ w (Fin.last m) = p.2 } :=
    { toFun := fun w ↦ ⟨(w 0, w (Fin.last m)), ⟨w, rfl, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := by
        rintro ⟨p, ⟨w, hw0, hwm⟩⟩
        have hp : (w 0, w (Fin.last m)) = p := Prod.ext hw0 hwm
        cases hp
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma, Fintype.sum_prod_type]

end ArrowWalkBridge

/-! ### Homomorphism and Isomorphism Transport -/

section WalkTransport

variable {V V₁ V₂ W : Type*}

/-- Push an indexed walk `w : D.FinWalk m` forward along a digraph homomorphism `φ : D.Hom E`. -/
def Hom.mapFinWalk {D : Digraph V} {E : Digraph W} (φ : D.Hom E) {m : ℕ} (w : D.FinWalk m) :
    E.FinWalk m where
  toFun i := φ (w i)
  adj' i := φ.map_rel (w.adj' i)

/-- Definitional formula for `Digraph.Hom.mapFinWalk`. -/
lemma Hom.mapFinWalk_def {D : Digraph V} {E : Digraph W} (φ : D.Hom E) {m : ℕ}
    (w : D.FinWalk m) : (φ.mapFinWalk w : Fin (m + 1) → W) = fun i ↦ φ (w i) := rfl

@[simp, grind =] theorem Hom.mapFinWalk_apply {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {m : ℕ} (w : D.FinWalk m) (i : Fin (m + 1)) : φ.mapFinWalk w i = φ (w i) := rfl

/-- Identity homomorphism acts as the identity on indexed walks. -/
@[simp] theorem Hom.mapFinWalk_id (D : Digraph V) {m : ℕ} (w : D.FinWalk m) :
    Hom.mapFinWalk (RelHom.id D.Adj) w = w := by
  ext i; rfl

/-- Composition law for `Digraph.Hom.mapFinWalk`. -/
theorem Hom.mapFinWalk_comp {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E : Digraph W} (ψ : D₂.Hom E)
    (φ : D₁.Hom D₂) {m : ℕ} (w : D₁.FinWalk m) :
    Hom.mapFinWalk (ψ.comp φ) w = Hom.mapFinWalk ψ (Hom.mapFinWalk φ w) := rfl

@[simp] theorem Hom.mapFinWalk_head {D : Digraph V} {E : Digraph W} (φ : D.Hom E) {m : ℕ}
    (w : D.FinWalk m) : (Hom.mapFinWalk φ w).head = φ w.head := rfl

@[simp] theorem Hom.mapFinWalk_last {D : Digraph V} {E : Digraph W} (φ : D.Hom E) {m : ℕ}
    (w : D.FinWalk m) : (Hom.mapFinWalk φ w).last = φ w.last := rfl

/-- Pushing an indexed walk along `φ : D.Hom E` commutes with conversion to `TauCeti.ArrowWalk`.
-/
@[simp] theorem Hom.toArrowWalk_mapFinWalk {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {m : ℕ} (w : D.FinWalk m) :
    (Hom.mapFinWalk φ w).toArrowWalk = φ.mapArrowWalk w.toArrowWalk := by
  apply TauCeti.ArrowWalk.vertices_injective
  refine (FinWalk.vertices_toArrowWalk _).trans ?_
  refine Eq.trans ?_ (Hom.vertices_mapArrowWalk φ w.toArrowWalk).symm
  rw [FinWalk.vertices_toArrowWalk, List.map_ofFn]
  rfl

/-- Canonical bijection `D.FinWalk m ≃ E.FinWalk m` induced by a digraph isomorphism
`φ : D.Iso E`. -/
def Iso.mapFinWalkEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (m : ℕ) :
    D.FinWalk m ≃ E.FinWalk m where
  toFun := Hom.mapFinWalk φ.toRelEmbedding.toRelHom
  invFun := Hom.mapFinWalk φ.symm.toRelEmbedding.toRelHom
  left_inv w := by ext i; exact φ.symm_apply_apply (w i)
  right_inv w := by ext i; exact φ.apply_symm_apply (w i)

@[simp, grind =] theorem Iso.mapFinWalkEquiv_apply {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (m : ℕ) (w : D.FinWalk m) (i : Fin (m + 1)) :
    Iso.mapFinWalkEquiv φ m w i = φ (w i) := rfl

@[simp, grind =] theorem Iso.mapFinWalkEquiv_symm_apply {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (m : ℕ) (w : E.FinWalk m) (i : Fin (m + 1)) :
    (Iso.mapFinWalkEquiv φ m).symm w i = φ.symm (w i) := rfl

/-- Digraph isomorphisms preserve the total number of length-`m` indexed walks. -/
theorem Iso.card_finWalk_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (m : ℕ) : Fintype.card (E.FinWalk m) = Fintype.card (D.FinWalk m) :=
  Fintype.card_congr (Iso.mapFinWalkEquiv φ m).symm

/-- Endpoint-preserving equivalence of indexed walks induced by a digraph isomorphism
`φ : D.Iso E`. -/
def Iso.mapFinWalkEndpointsEquiv {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (m : ℕ) (s t : V) :
    { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } ≃
      { w : E.FinWalk m // w 0 = φ s ∧ w (Fin.last m) = φ t } where
  toFun w := ⟨Iso.mapFinWalkEquiv φ m w.1,
    ⟨congrArg φ w.2.1, congrArg φ w.2.2⟩⟩
  invFun w := ⟨(Iso.mapFinWalkEquiv φ m).symm w.1,
    ⟨by simp [w.2.1], by simp [w.2.2]⟩⟩
  left_inv w := Subtype.ext ((Iso.mapFinWalkEquiv φ m).symm_apply_apply w.1)
  right_inv w := Subtype.ext ((Iso.mapFinWalkEquiv φ m).apply_symm_apply w.1)

@[simp] theorem Iso.mapFinWalkEndpointsEquiv_apply_coe {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (m : ℕ) (s t : V)
    (w : { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t }) :
    (Iso.mapFinWalkEndpointsEquiv φ m s t w).1 = Iso.mapFinWalkEquiv φ m w.1 := rfl

@[simp] theorem Iso.mapFinWalkEndpointsEquiv_symm_apply_coe {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (m : ℕ) (s t : V)
    (w : { w : E.FinWalk m // w 0 = φ s ∧ w (Fin.last m) = φ t }) :
    ((Iso.mapFinWalkEndpointsEquiv φ m s t).symm w).1 = (Iso.mapFinWalkEquiv φ m).symm w.1 := rfl

/-- Digraph isomorphisms preserve the number of length-`m` indexed walks between corresponding
endpoints. -/
theorem Iso.card_finWalk_endpoints_eq [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (m : ℕ) (s t : V) :
    Fintype.card { w : E.FinWalk m // w 0 = φ s ∧ w (Fin.last m) = φ t } =
      Fintype.card { w : D.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } :=
  Fintype.card_congr (Iso.mapFinWalkEndpointsEquiv φ m s t).symm

end WalkTransport

/-! ### Tensor Product Walk Bijections and Multiplicativity -/

section TensorWalks

variable {V W : Type*}

/-- Canonical bijection between length-`m` indexed walks in `D.tensorProd E` and pairs of
length-`m` indexed walks in `D` and `E`. -/
def tensorProdFinWalkEquiv (D : Digraph V) (E : Digraph W) (m : ℕ) :
    (D.tensorProd E).FinWalk m ≃ D.FinWalk m × E.FinWalk m where
  toFun w := (Hom.mapFinWalk (D.tensorProdFst E) w, Hom.mapFinWalk (D.tensorProdSnd E) w)
  invFun p := ⟨fun i ↦ (p.1 i, p.2 i), fun i ↦ ⟨p.1.adj' i, p.2.adj' i⟩⟩
  left_inv w := by ext i <;> rfl
  right_inv p := Prod.ext (by ext i; rfl) (by ext i; rfl)

@[simp, grind =] theorem tensorProdFinWalkEquiv_apply_fst (D : Digraph V) (E : Digraph W) (m : ℕ)
    (w : (D.tensorProd E).FinWalk m) (i : Fin (m + 1)) :
    (tensorProdFinWalkEquiv D E m w).1 i = (w i).1 := rfl

@[simp, grind =] theorem tensorProdFinWalkEquiv_apply_snd (D : Digraph V) (E : Digraph W) (m : ℕ)
    (w : (D.tensorProd E).FinWalk m) (i : Fin (m + 1)) :
    (tensorProdFinWalkEquiv D E m w).2 i = (w i).2 := rfl

@[simp, grind =] theorem tensorProdFinWalkEquiv_symm_apply (D : Digraph V) (E : Digraph W) (m : ℕ)
    (p : D.FinWalk m × E.FinWalk m) (i : Fin (m + 1)) :
    (tensorProdFinWalkEquiv D E m).symm p i = (p.1 i, p.2 i) := rfl

/-- Endpoint-preserving bijection between length-`m` indexed walks from `p` to `q` in
`D.tensorProd E` and pairs of length-`m` indexed walks from `p.1` to `q.1` in `D` and from `p.2`
to `q.2` in `E`. -/
def tensorProdFinWalkEndpointsEquiv (D : Digraph V) (E : Digraph W) (m : ℕ) (p q : V × W) :
    { w : (D.tensorProd E).FinWalk m // w 0 = p ∧ w (Fin.last m) = q } ≃
      { w₁ : D.FinWalk m // w₁ 0 = p.1 ∧ w₁ (Fin.last m) = q.1 } ×
        { w₂ : E.FinWalk m // w₂ 0 = p.2 ∧ w₂ (Fin.last m) = q.2 } where
  toFun w :=
    (⟨(tensorProdFinWalkEquiv D E m w.1).1,
      ⟨congrArg Prod.fst w.2.1, congrArg Prod.fst w.2.2⟩⟩,
     ⟨(tensorProdFinWalkEquiv D E m w.1).2,
      ⟨congrArg Prod.snd w.2.1, congrArg Prod.snd w.2.2⟩⟩)
  invFun r :=
    ⟨(tensorProdFinWalkEquiv D E m).symm (r.1.1, r.2.1),
      ⟨Prod.ext r.1.2.1 r.2.2.1, Prod.ext r.1.2.2 r.2.2.2⟩⟩
  left_inv w := Subtype.ext ((tensorProdFinWalkEquiv D E m).symm_apply_apply w.1)
  right_inv r := Prod.ext (Subtype.ext (by ext i; rfl)) (Subtype.ext (by ext i; rfl))

@[simp] theorem tensorProdFinWalkEndpointsEquiv_apply_fst_coe (D : Digraph V) (E : Digraph W)
    (m : ℕ) (p q : V × W)
    (w : { w : (D.tensorProd E).FinWalk m // w 0 = p ∧ w (Fin.last m) = q }) :
    (tensorProdFinWalkEndpointsEquiv D E m p q w).1.1 = (tensorProdFinWalkEquiv D E m w.1).1 := rfl

@[simp] theorem tensorProdFinWalkEndpointsEquiv_apply_snd_coe (D : Digraph V) (E : Digraph W)
    (m : ℕ) (p q : V × W)
    (w : { w : (D.tensorProd E).FinWalk m // w 0 = p ∧ w (Fin.last m) = q }) :
    (tensorProdFinWalkEndpointsEquiv D E m p q w).2.1 = (tensorProdFinWalkEquiv D E m w.1).2 := rfl

@[simp] theorem tensorProdFinWalkEndpointsEquiv_symm_apply_coe (D : Digraph V) (E : Digraph W)
    (m : ℕ) (p q : V × W)
    (r : { w₁ : D.FinWalk m // w₁ 0 = p.1 ∧ w₁ (Fin.last m) = q.1 } ×
      { w₂ : E.FinWalk m // w₂ 0 = p.2 ∧ w₂ (Fin.last m) = q.2 }) :
    ((tensorProdFinWalkEndpointsEquiv D E m p q).symm r).1 =
      (tensorProdFinWalkEquiv D E m).symm (r.1.1, r.2.1) := rfl

/-- Canonical bijection between length-`m` `TauCeti.ArrowWalk`s in `D.tensorProd E` and pairs of
length-`m` `TauCeti.ArrowWalk`s in `D` and `E`. -/
def tensorProdArrowWalkLengthEquiv (D : Digraph V) (E : Digraph W) (m : ℕ) (p q : V × W) :
    { r : TauCeti.ArrowWalk (D.tensorProd E).AdjHom p q // r.length = m } ≃
      { r₁ : TauCeti.ArrowWalk D.AdjHom p.1 q.1 // r₁.length = m } ×
        { r₂ : TauCeti.ArrowWalk E.AdjHom p.2 q.2 // r₂.length = m } :=
  (((D.tensorProd E).finWalkEndpointsEquivArrowWalk m p q).symm.trans
    (tensorProdFinWalkEndpointsEquiv D E m p q)).trans
    (Equiv.prodCongr (D.finWalkEndpointsEquivArrowWalk m p.1 q.1)
      (E.finWalkEndpointsEquivArrowWalk m p.2 q.2))

/-- Total number of length-`m` indexed walks is multiplicative under `Digraph.tensorProd`. -/
theorem card_finWalk_tensorProd [Fintype V] [Fintype W] (D : Digraph V) (E : Digraph W) (m : ℕ) :
    Fintype.card ((D.tensorProd E).FinWalk m) =
      Fintype.card (D.FinWalk m) * Fintype.card (E.FinWalk m) := by
  rw [Fintype.card_congr (tensorProdFinWalkEquiv D E m), Fintype.card_prod]

/-- Number of length-`m` indexed walks between fixed endpoints is multiplicative under
`Digraph.tensorProd`. -/
theorem card_finWalk_tensorProd_endpoints [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (E : Digraph W) (m : ℕ) (p q : V × W) :
    Fintype.card { w : (D.tensorProd E).FinWalk m // w 0 = p ∧ w (Fin.last m) = q } =
      Fintype.card { w₁ : D.FinWalk m // w₁ 0 = p.1 ∧ w₁ (Fin.last m) = q.1 } *
        Fintype.card { w₂ : E.FinWalk m // w₂ 0 = p.2 ∧ w₂ (Fin.last m) = q.2 } := by
  rw [Fintype.card_congr (tensorProdFinWalkEndpointsEquiv D E m p q), Fintype.card_prod]

/-- Entry `(p, q)` of `(D.tensorProd E).adjMatrix R ^ m` equals
`(adjMatrix D R ^ m) p.1 q.1 * (adjMatrix E R ^ m) p.2 q.2` over any semiring `R`. -/
theorem adjMatrix_tensorProd_pow_apply [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (E : Digraph W) (R : Type*) [Semiring R] (m : ℕ) (p q : V × W) :
    (adjMatrix (D.tensorProd E) R ^ m) p q =
      (adjMatrix D R ^ m) p.1 q.1 * (adjMatrix E R ^ m) p.2 q.2 := by
  rw [(D.tensorProd E).adjMatrix_pow_apply_eq_card_finWalk R m p q,
    D.adjMatrix_pow_apply_eq_card_finWalk R m p.1 q.1,
    E.adjMatrix_pow_apply_eq_card_finWalk R m p.2 q.2,
    card_finWalk_tensorProd_endpoints, Nat.cast_mul]

/-- The trace of `(D.tensorProd E).adjMatrix R ^ m` equals the product of the traces of
`adjMatrix D R ^ m` and `adjMatrix E R ^ m` over any semiring `R`. -/
theorem trace_adjMatrix_tensorProd_pow [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (D : Digraph V) (E : Digraph W) (R : Type*) [Semiring R] (m : ℕ) :
    Matrix.trace (adjMatrix (D.tensorProd E) R ^ m) =
      Matrix.trace (adjMatrix D R ^ m) * Matrix.trace (adjMatrix E R ^ m) := by
  simp only [Matrix.trace, Matrix.diag_apply, adjMatrix_tensorProd_pow_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]

end TensorWalks

/-! ### Finite Witnesses on Directed Cycles -/

section CycleWitnesses

private def modTwo (k : ℕ) : Fin 2 := ⟨k % 2, Nat.mod_lt _ (by decide)⟩

private def modThree (k : ℕ) : Fin 3 := ⟨k % 3, Nat.mod_lt _ (by decide)⟩

@[simp] private lemma modTwo_zero : modTwo 0 = 0 := rfl

private lemma modTwo_succ (k : ℕ) : modTwo (k + 1) = modTwo k + 1 := by
  ext; change (k + 1) % 2 = (k % 2 + 1) % 2; omega

@[simp] private lemma modThree_zero : modThree 0 = 0 := rfl

private lemma modThree_succ (k : ℕ) : modThree (k + 1) = modThree k + 1 := by
  ext; change (k + 1) % 3 = (k % 3 + 1) % 3; omega

private lemma directedCycleTwo_adj_iff_add_one {u v : Fin 2} :
    directedCycleTwo.Adj u v ↔ v = u + 1 := by
  fin_cases u <;> fin_cases v <;> decide

private lemma finThreeCycle_adj_iff_add_one {u v : Fin 3} :
    finThreeCycle.Adj u v ↔ v = u + 1 := by
  fin_cases u <;> fin_cases v <;> simp [finThreeCycle_adj_iff]

private lemma directedCycleTwo_finWalk_eq (m : ℕ) (w : directedCycleTwo.FinWalk m)
    (i : Fin (m + 1)) : w i = w 0 + modTwo i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt_succ hk
    have hadj := directedCycleTwo_adj_iff_add_one.mp (w.adj ⟨k, hk'⟩)
    change w ⟨k + 1, hk⟩ = w 0 + modTwo (k + 1)
    have hstep : w ⟨k + 1, hk⟩ = w ⟨k, Nat.lt_succ_of_lt hk'⟩ + 1 := hadj
    rw [hstep, ih (Nat.lt_succ_of_lt hk'), modTwo_succ, add_assoc]

private lemma finThreeCycle_finWalk_eq (m : ℕ) (w : finThreeCycle.FinWalk m)
    (i : Fin (m + 1)) : w i = w 0 + modThree i.1 := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt_succ hk
    have hadj := finThreeCycle_adj_iff_add_one.mp (w.adj ⟨k, hk'⟩)
    change w ⟨k + 1, hk⟩ = w 0 + modThree (k + 1)
    have hstep : w ⟨k + 1, hk⟩ = w ⟨k, Nat.lt_succ_of_lt hk'⟩ + 1 := hadj
    rw [hstep, ih (Nat.lt_succ_of_lt hk'), modThree_succ, add_assoc]

/-- For every length `m : ℕ`, the directed `2`-cycle `directedCycleTwo` has exactly `2` indexed
walks of length `m`, uniquely determined by their initial vertex. -/
theorem card_finWalk_directedCycleTwo (m : ℕ) :
    Fintype.card (directedCycleTwo.FinWalk m) = 2 := by
  let e : directedCycleTwo.FinWalk m ≃ Fin 2 :=
    { toFun := fun w ↦ w 0
      invFun := fun u ↦ ⟨fun i ↦ u + modTwo i.1, fun i ↦ by
        rw [directedCycleTwo_adj_iff_add_one]
        change u + modTwo (i.1 + 1) = u + modTwo i.1 + 1
        rw [modTwo_succ, add_assoc]⟩
      left_inv := fun w ↦ DFunLike.ext _ _ fun i ↦ (directedCycleTwo_finWalk_eq m w i).symm
      right_inv := fun u ↦ by simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- For every length `m : ℕ`, the directed `3`-cycle `finThreeCycle` has exactly `3` indexed
walks of length `m`, uniquely determined by their initial vertex. -/
theorem card_finWalk_finThreeCycle (m : ℕ) :
    Fintype.card (finThreeCycle.FinWalk m) = 3 := by
  let e : finThreeCycle.FinWalk m ≃ Fin 3 :=
    { toFun := fun w ↦ w 0
      invFun := fun u ↦ ⟨fun i ↦ u + modThree i.1, fun i ↦ by
        rw [finThreeCycle_adj_iff_add_one]
        change u + modThree (i.1 + 1) = u + modThree i.1 + 1
        rw [modThree_succ, add_assoc]⟩
      left_inv := fun w ↦ DFunLike.ext _ _ fun i ↦ (finThreeCycle_finWalk_eq m w i).symm
      right_inv := fun u ↦ by simp }
  rw [Fintype.card_congr e, Fintype.card_fin]

/-- Exact endpoint-constrained walk count in `directedCycleTwo`. -/
theorem card_finWalk_endpoints_directedCycleTwo (m : ℕ) (s t : Fin 2) :
    Fintype.card { w : directedCycleTwo.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } =
      if s + ⟨m % 2, Nat.mod_lt _ (by decide)⟩ = t then 1 else 0 := by
  by_cases h : s + modTwo m = t
  · have : Unique { w : directedCycleTwo.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } :=
      ⟨⟨⟨⟨fun i ↦ s + modTwo i.1, fun i ↦ by
          rw [directedCycleTwo_adj_iff_add_one]
          change s + modTwo (i.1 + 1) = s + modTwo i.1 + 1
          rw [modTwo_succ, add_assoc]⟩, by simp, by simpa using h⟩⟩,
        fun ⟨w, hw0, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun i ↦ by
          rw [directedCycleTwo_finWalk_eq m w i, hw0]; rfl)⟩
    change Fintype.card { w : directedCycleTwo.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } =
      if s + modTwo m = t then 1 else 0
    simp [h]
  · have : IsEmpty { w : directedCycleTwo.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } :=
      ⟨fun ⟨w, hw0, hwm⟩ ↦ h <| by
        have := directedCycleTwo_finWalk_eq m w (Fin.last m)
        simpa [hw0, hwm] using this.symm⟩
    change Fintype.card { w : directedCycleTwo.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } =
      if s + modTwo m = t then 1 else 0
    simp [h]

/-- Exact endpoint-constrained walk count in `finThreeCycle`. -/
theorem card_finWalk_endpoints_finThreeCycle (m : ℕ) (s t : Fin 3) :
    Fintype.card { w : finThreeCycle.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } =
      if s + ⟨m % 3, Nat.mod_lt _ (by decide)⟩ = t then 1 else 0 := by
  by_cases h : s + modThree m = t
  · have : Unique { w : finThreeCycle.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } :=
      ⟨⟨⟨⟨fun i ↦ s + modThree i.1, fun i ↦ by
          rw [finThreeCycle_adj_iff_add_one]
          change s + modThree (i.1 + 1) = s + modThree i.1 + 1
          rw [modThree_succ, add_assoc]⟩, by simp, by simpa using h⟩⟩,
        fun ⟨w, hw0, _⟩ ↦ Subtype.ext (DFunLike.ext _ _ fun i ↦ by
          rw [finThreeCycle_finWalk_eq m w i, hw0]; rfl)⟩
    change Fintype.card { w : finThreeCycle.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } =
      if s + modThree m = t then 1 else 0
    simp [h]
  · have : IsEmpty { w : finThreeCycle.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } :=
      ⟨fun ⟨w, hw0, hwm⟩ ↦ h <| by
        have := finThreeCycle_finWalk_eq m w (Fin.last m)
        simpa [hw0, hwm] using this.symm⟩
    change Fintype.card { w : finThreeCycle.FinWalk m // w 0 = s ∧ w (Fin.last m) = t } =
      if s + modThree m = t then 1 else 0
    simp [h]

/-- For every `m : ℕ`, `directedCycleTwo.tensorProd finThreeCycle` admits `6` indexed walks of
length `m`. -/
theorem card_finWalk_directedCycleTwo_tensorProd_finThreeCycle (m : ℕ) :
    Fintype.card ((directedCycleTwo.tensorProd finThreeCycle).FinWalk m) = 6 := by
  rw [card_finWalk_tensorProd, card_finWalk_directedCycleTwo, card_finWalk_finThreeCycle]

/-- Closed indexed walk counts at `(0, 0)` in `directedCycleTwo.tensorProd finThreeCycle`: `0`
at lengths `2` and `3`, and `1` at length `6`. -/
theorem card_finWalk_endpoints_directedCycleTwo_tensorProd_finThreeCycle :
    Fintype.card { w : (directedCycleTwo.tensorProd finThreeCycle).FinWalk 2 //
        w 0 = (0, 0) ∧ w (Fin.last 2) = (0, 0) } = 0 ∧
      Fintype.card { w : (directedCycleTwo.tensorProd finThreeCycle).FinWalk 3 //
          w 0 = (0, 0) ∧ w (Fin.last 3) = (0, 0) } = 0 ∧
      Fintype.card { w : (directedCycleTwo.tensorProd finThreeCycle).FinWalk 6 //
          w 0 = (0, 0) ∧ w (Fin.last 6) = (0, 0) } = 1 := by
  simp only [card_finWalk_tensorProd_endpoints, card_finWalk_endpoints_directedCycleTwo,
    card_finWalk_endpoints_finThreeCycle]
  decide

/-- Real adjacency matrix power witnesses at `(0, 0)` for
`directedCycleTwo.tensorProd finThreeCycle` at lengths `2`, `3`, and `6`. -/
theorem adjMatrix_pow_directedCycleTwo_tensorProd_finThreeCycle :
    (adjMatrix (directedCycleTwo.tensorProd finThreeCycle) ℝ ^ 2) (0, 0) (0, 0) = 0 ∧
      (adjMatrix (directedCycleTwo.tensorProd finThreeCycle) ℝ ^ 3) (0, 0) (0, 0) = 0 ∧
      (adjMatrix (directedCycleTwo.tensorProd finThreeCycle) ℝ ^ 6) (0, 0) (0, 0) = 1 := by
  obtain ⟨h2, h3, h6⟩ := card_finWalk_endpoints_directedCycleTwo_tensorProd_finThreeCycle
  rw [adjMatrix_pow_apply_eq_card_finWalk, adjMatrix_pow_apply_eq_card_finWalk,
    adjMatrix_pow_apply_eq_card_finWalk, h2, h3, h6]
  norm_num

/-- In `directedCycleTwo.tensorProd directedCycleTwo`, no indexed walk of any length joins `(0, 0)`
to `(0, 1)`, whereas `directedCycleTwo.tensorProd directedCycleTwo` admits `4` walks of each length
`m`. -/
theorem isEmpty_finWalk_directedCycleTwo_sq_zero_to_one :
    (∀ m : ℕ, Fintype.card ((directedCycleTwo.tensorProd directedCycleTwo).FinWalk m) = 4) ∧
      ∀ m : ℕ, IsEmpty { w : (directedCycleTwo.tensorProd directedCycleTwo).FinWalk m //
        w 0 = (0, 0) ∧ w (Fin.last m) = (0, 1) } := by
  refine ⟨fun m ↦ by
      rw [card_finWalk_tensorProd, card_finWalk_directedCycleTwo], fun m ↦ ⟨fun ⟨w, hw0, hwm⟩ ↦ ?_⟩⟩
  have h1 := directedCycleTwo_finWalk_eq m ((tensorProdFinWalkEquiv _ _ m w).1) (Fin.last m)
  have h2 := directedCycleTwo_finWalk_eq m ((tensorProdFinWalkEquiv _ _ m w).2) (Fin.last m)
  have h10 : (tensorProdFinWalkEquiv _ _ m w).1 0 = 0 := congrArg Prod.fst hw0
  have h20 : (tensorProdFinWalkEquiv _ _ m w).2 0 = 0 := congrArg Prod.snd hw0
  have h1m : (tensorProdFinWalkEquiv _ _ m w).1 (Fin.last m) = 0 := congrArg Prod.fst hwm
  have h2m : (tensorProdFinWalkEquiv _ _ m w).2 (Fin.last m) = 1 := congrArg Prod.snd hwm
  rw [h10, h1m, zero_add] at h1
  rw [h20, h2m, zero_add] at h2
  have heq : (0 : Fin 2) = 1 := h1.trans h2.symm
  exact Fin.zero_ne_one heq

end CycleWitnesses

end Digraph
