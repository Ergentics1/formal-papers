module

public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Cartesian Box Products of Directed Graphs and Walk Neighborhoods

This module develops the Cartesian box product of directed graphs (`Digraph.boxProd`), $k$-step
directed walk out-neighborhoods (`Digraph.walkOutSet`, `Digraph.walkOutFinset`), their walk
multiplicity interpretation via powers of the $(0, 1)$-adjacency matrix
(`PaperLib.Digraph.adjMatrix`), the binomial Kronecker-sum power expansion on box products, exact
$k$-step reachability formulas on directed paths and directed grids, and an explicit separation
witness showing that box products do not preserve walk uniqueness or unweighted matrix-vector
neighborhood sums:

1. **Cartesian box product of digraphs**:
   `Digraph.boxProd`, compatibility with bidirected simple graphs (`SimpleGraph.toDigraph_boxProd`)
   and arc reversal (`Digraph.reverse_boxProd`), preservation of `IsLoopless`, `IsSymmetric`, and
   `IsOriented`, structural isomorphisms (`Digraph.boxProdComm`, `Digraph.boxProdAssoc`,
   `Digraph.Iso.boxProd`, `Digraph.boxProdUniqueLeft`, `Digraph.boxProdUniqueRight`), and exact
   neighborhood and finite degree/arc-count identities (`Digraph.outNeighborSet_boxProd`,
   `Digraph.inNeighborSet_boxProd`, `Digraph.outDegree_boxProd`, `Digraph.inDegree_boxProd`,
   `Digraph.arcCount_boxProd`).
2. **$k$-step directed walk out-neighborhoods**:
   `Digraph.walkOutSet` and finite `Digraph.walkOutFinset`, base cases at $k = 0$ and $k = 1$,
   concatenation/splitting law `Digraph.walkOutSet_add`, one-step recursion
   `Digraph.walkOutSet_succ`, empty-digraph vanishing, isomorphism covariance
   (`Digraph.Iso.mem_walkOutSet_iff`, `Digraph.Iso.walkOutFinset_eq`), and nonemptiness on sink-free
   digraphs (`Digraph.walkOutFinset_nonempty_of_forall_exists_adj`).
3. **Adjacency-matrix powers and walk multiplicity**:
   semiring cast naturality `Digraph.natCast_adjMatrix_pow_apply`, exact walk-count formula
   `Digraph.adjMatrix_pow_apply_eq_ncard_arrowWalk`, positivity characterization
   `Digraph.mem_walkOutFinset_iff_adjMatrix_pow_pos`, multiplicity-one bounds at $k = 0, 1$ and on
   all out-forests (`Digraph.IsOutForest.adjMatrix_pow_le_one`), and unweighted matrix-vector
   neighborhood summation (`Digraph.adjMatrix_pow_mulVec_eq_sum_walkOutFinset`).
4. **Box-product walk decomposition, binomial matrix powers, directed grids, and separation**:
   coordinate step-splitting `Digraph.mem_walkOutSet_boxProd_iff`, binomial matrix-power formula
   `Digraph.adjMatrix_boxProd_pow_apply` when at least one factor is loopless, exact reachability on
   `Digraph.directedPath` and its box products with `⊥` and `Digraph.directedPath`, and the concrete
   `Fin 3 × Fin 2` witness
   `Digraph.orientedPath_three_boxProd_top_adjMatrix_sq_and_walkOutFinset`.

## Main declarations

- `Digraph.boxProd`, `SimpleGraph.toDigraph_boxProd`, `Digraph.reverse_boxProd`,
  `Digraph.IsLoopless.boxProd`, `Digraph.IsSymmetric.boxProd`, `Digraph.IsOriented.boxProd`
- `Digraph.boxProdComm`, `Digraph.boxProdAssoc`, `Digraph.Iso.boxProd`,
  `Digraph.boxProdUniqueLeft`, `Digraph.boxProdUniqueRight`
- `Digraph.outNeighborSet_boxProd`, `Digraph.inNeighborSet_boxProd`, `Digraph.outDegree_boxProd`,
  `Digraph.inDegree_boxProd`, `Digraph.arcCount_boxProd`
- `Digraph.walkOutSet`, `Digraph.walkOutFinset`, `Digraph.walkOutSet_zero`,
  `Digraph.walkOutSet_one`, `Digraph.card_walkOutFinset_one`, `Digraph.walkOutSet_add`,
  `Digraph.walkOutSet_succ`, `Digraph.Iso.mem_walkOutSet_iff`, `Digraph.Iso.walkOutFinset_eq`,
  `Digraph.walkOutFinset_nonempty_of_forall_exists_adj`
- `Digraph.natCast_adjMatrix_pow_apply`, `Digraph.adjMatrix_pow_apply_eq_ncard_arrowWalk`,
  `Digraph.mem_walkOutFinset_iff_adjMatrix_pow_pos`, `Digraph.adjMatrix_pow_zero_le_one`,
  `Digraph.adjMatrix_pow_one_le_one`, `Digraph.IsOutForest.adjMatrix_pow_le_one`,
  `Digraph.adjMatrix_pow_mulVec_eq_sum_walkOutFinset`
- `Digraph.mem_walkOutSet_boxProd_iff`, `Digraph.adjMatrix_boxProd_pow_apply`,
  `Digraph.mem_walkOutSet_orientedPath_iff`, `Digraph.isOutForest_orientedPath`,
  `Digraph.adjMatrix_orientedPath_pow_le_one`,
  `Digraph.mem_walkOutSet_orientedPath_boxProd_bot_iff`,
  `Digraph.mem_walkOutSet_orientedPath_boxProd_orientedPath_iff`,
  `Digraph.orientedPath_three_boxProd_top_adjMatrix_sq_and_walkOutFinset`
-/

@[expose] public section

open Finset Function
open scoped Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### Cartesian Box Product of Digraphs -/

section BoxProd
variable {V₁ V₂ V₃ W₁ W₂ : Type*}

/-- The Cartesian box product of two digraphs `D₁` and `D₂` on `V₁ × V₂`: an arc connects `p` to
`q` when either `D₁.Adj p.1 q.1` with `p.2 = q.2`, or `p.1 = q.1` with `D₂.Adj p.2 q.2`. -/
def boxProd (D₁ : Digraph V₁) (D₂ : Digraph V₂) : Digraph (V₁ × V₂) where
  Adj p q := (D₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ D₂.Adj p.2 q.2)

/-- Definitional unfolding of `Digraph.boxProd`. -/
lemma boxProd_def (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    D₁.boxProd D₂ =
      ⟨fun p q ↦ (D₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ D₂.Adj p.2 q.2)⟩ := rfl

/-- Adjacency characterization for `Digraph.boxProd`. -/
@[simp, grind =] theorem boxProd_adj (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p q : V₁ × V₂) :
    (D₁.boxProd D₂).Adj p q ↔ (D₁.Adj p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ D₂.Adj p.2 q.2) := .rfl

/-- Decidable adjacency instance for `Digraph.boxProd`. -/
instance instDecidableRelBoxProdAdj [DecidableEq V₁] [DecidableEq V₂]
    (D₁ : Digraph V₁) (D₂ : Digraph V₂) [DecidableRel D₁.Adj] [DecidableRel D₂.Adj] :
    DecidableRel (D₁.boxProd D₂).Adj :=
  fun p q ↦ decidable_of_iff _ (boxProd_adj D₁ D₂ p q).symm

/-- Reversing arcs commutes with taking the Cartesian box product. -/
@[simp] theorem reverse_boxProd (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    (D₁.boxProd D₂).reverse = D₁.reverse.boxProd D₂.reverse := by
  ext p q
  simp [eq_comm]

/-- `Digraph.boxProd` is monotone in both factors under spanning subdigraph inclusion. -/
@[gcongr] theorem boxProd_mono {D₁ D₁' : Digraph V₁} {D₂ D₂' : Digraph V₂}
    (h₁ : D₁ ≤ D₁') (h₂ : D₂ ≤ D₂') : D₁.boxProd D₂ ≤ D₁'.boxProd D₂' :=
  fun _ _ hadj ↦ hadj.imp (fun h ↦ ⟨h₁ h.1, h.2⟩) (fun h ↦ ⟨h.1, h₂ h.2⟩)

/-- The box product of two empty digraphs is empty. -/
@[simp] theorem bot_boxProd_bot : (⊥ : Digraph V₁).boxProd (⊥ : Digraph V₂) = ⊥ := by
  ext p q
  simp

/-- The Cartesian box product of two loopless digraphs is loopless. -/
theorem IsLoopless.boxProd {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (h₁ : D₁.IsLoopless) (h₂ : D₂.IsLoopless) : (D₁.boxProd D₂).IsLoopless := by
  rw [isLoopless_iff]
  rintro ⟨u₁, u₂⟩ (⟨ha₁, -⟩ | ⟨-, ha₂⟩)
  · exact h₁.not_adj_self u₁ ha₁
  · exact h₂.not_adj_self u₂ ha₂

/-- The Cartesian box product of two symmetric digraphs is symmetric. -/
theorem IsSymmetric.boxProd {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (h₁ : D₁.IsSymmetric) (h₂ : D₂.IsSymmetric) : (D₁.boxProd D₂).IsSymmetric := by
  rw [isSymmetric_iff_reverse_eq, reverse_boxProd, isSymmetric_iff_reverse_eq.mp h₁,
    isSymmetric_iff_reverse_eq.mp h₂]

/-- The Cartesian box product of two oriented (asymmetric) digraphs is oriented. -/
theorem IsOriented.boxProd {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (h₁ : D₁.IsOriented) (h₂ : D₂.IsOriented) : (D₁.boxProd D₂).IsOriented := by
  rw [isOriented_iff]
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ huv hvu
  simp only [boxProd_adj] at huv hvu
  rcases huv with ⟨huv₁, _⟩ | ⟨hu₁, huv₂⟩ <;> rcases hvu with ⟨hvu₁, _⟩ | ⟨hv₁, hvu₂⟩
  · exact h₁.not_adj_symm huv₁ hvu₁
  · exact h₁.isLoopless.not_adj_self u₁ (hv₁ ▸ huv₁)
  · exact h₁.isLoopless.not_adj_self v₁ (hu₁ ▸ hvu₁)
  · exact h₂.not_adj_symm huv₂ hvu₂

/-- Commutativity isomorphism `D₁.boxProd D₂ ≅ D₂.boxProd D₁` induced by `Equiv.prodComm`. -/
def boxProdComm (D₁ : Digraph V₁) (D₂ : Digraph V₂) :
    (D₁.boxProd D₂).Iso (D₂.boxProd D₁) where
  toEquiv := Equiv.prodComm V₁ V₂
  map_rel_iff' {p q} := by
    simp only [Equiv.prodComm_apply, boxProd_adj, Prod.fst_swap, Prod.snd_swap]
    tauto

@[simp] theorem boxProdComm_apply (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p : V₁ × V₂) :
    boxProdComm D₁ D₂ p = p.swap := rfl

@[simp] theorem boxProdComm_symm_apply (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p : V₂ × V₁) :
    (boxProdComm D₁ D₂).symm p = p.swap := rfl

/-- Associativity isomorphism `(D₁.boxProd D₂).boxProd D₃ ≅ D₁.boxProd (D₂.boxProd D₃)` induced
by `Equiv.prodAssoc`. -/
def boxProdAssoc (D₁ : Digraph V₁) (D₂ : Digraph V₂) (D₃ : Digraph V₃) :
    ((D₁.boxProd D₂).boxProd D₃).Iso (D₁.boxProd (D₂.boxProd D₃)) where
  toEquiv := Equiv.prodAssoc V₁ V₂ V₃
  map_rel_iff' {p q} := by
    simp only [Equiv.prodAssoc_apply, boxProd_adj, Prod.ext_iff]
    tauto

@[simp] theorem boxProdAssoc_apply (D₁ : Digraph V₁) (D₂ : Digraph V₂) (D₃ : Digraph V₃)
    (p : (V₁ × V₂) × V₃) :
    boxProdAssoc D₁ D₂ D₃ p = (p.1.1, (p.1.2, p.2)) := rfl

@[simp] theorem boxProdAssoc_symm_apply (D₁ : Digraph V₁) (D₂ : Digraph V₂) (D₃ : Digraph V₃)
    (p : V₁ × (V₂ × V₃)) :
    (boxProdAssoc D₁ D₂ D₃).symm p = ((p.1, p.2.1), p.2.2) := rfl

/-- Functoriality of `Digraph.boxProd` on digraph isomorphisms. -/
def Iso.boxProd {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁} {E₂ : Digraph W₂}
    (φ₁ : D₁.Iso E₁) (φ₂ : D₂.Iso E₂) : (D₁.boxProd D₂).Iso (E₁.boxProd E₂) where
  toEquiv := Equiv.prodCongr φ₁.toEquiv φ₂.toEquiv
  map_rel_iff' {p q} := by
    rcases p with ⟨u₁, u₂⟩
    rcases q with ⟨v₁, v₂⟩
    simp only [Equiv.prodCongr_apply, Prod.map_apply, RelIso.coe_fn_toEquiv, boxProd_adj,
      φ₁.map_rel_iff, φ₂.map_rel_iff, φ₁.injective.eq_iff, φ₂.injective.eq_iff]

@[simp] theorem Iso.boxProd_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ₁ : D₁.Iso E₁) (φ₂ : D₂.Iso E₂) (p : V₁ × V₂) :
    φ₁.boxProd φ₂ p = (φ₁ p.1, φ₂ p.2) := rfl

@[simp] theorem Iso.boxProd_symm_apply {D₁ : Digraph V₁} {D₂ : Digraph V₂} {E₁ : Digraph W₁}
    {E₂ : Digraph W₂} (φ₁ : D₁.Iso E₁) (φ₂ : D₂.Iso E₂) (q : W₁ × W₂) :
    (φ₁.boxProd φ₂).symm q = (φ₁.symm q.1, φ₂.symm q.2) := rfl

/-- Left unit isomorphism `D₁.boxProd D₂ ≅ D₂` when `V₁` has a unique vertex and `D₁` is
loopless. -/
def boxProdUniqueLeft [Unique V₁] {D₁ : Digraph V₁} (h₁ : D₁.IsLoopless) (D₂ : Digraph V₂) :
    (D₁.boxProd D₂).Iso D₂ where
  toFun p := p.2
  invFun v := (default, v)
  left_inv p := Prod.ext (Unique.eq_default p.1).symm rfl
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hpq : p.1 = q.1 := Subsingleton.elim p.1 q.1
    simp only [Equiv.coe_fn_mk, boxProd_adj, hpq, true_and, h₁.not_adj_self q.1, false_and,
      false_or]

@[simp] theorem boxProdUniqueLeft_apply [Unique V₁] {D₁ : Digraph V₁} (h₁ : D₁.IsLoopless)
    (D₂ : Digraph V₂) (p : V₁ × V₂) : boxProdUniqueLeft h₁ D₂ p = p.2 := rfl

@[simp] theorem boxProdUniqueLeft_symm_apply [Unique V₁] {D₁ : Digraph V₁} (h₁ : D₁.IsLoopless)
    (D₂ : Digraph V₂) (v : V₂) : (boxProdUniqueLeft h₁ D₂).symm v = (default, v) := rfl

/-- Right unit isomorphism `D₁.boxProd D₂ ≅ D₁` when `V₂` has a unique vertex and `D₂` is
loopless. -/
def boxProdUniqueRight [Unique V₂] (D₁ : Digraph V₁) {D₂ : Digraph V₂} (h₂ : D₂.IsLoopless) :
    (D₁.boxProd D₂).Iso D₁ where
  toFun p := p.1
  invFun u := (u, default)
  left_inv p := Prod.ext rfl (Unique.eq_default p.2).symm
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    have hpq : p.2 = q.2 := Subsingleton.elim p.2 q.2
    simp only [Equiv.coe_fn_mk, boxProd_adj, hpq, and_true, h₂.not_adj_self q.2, and_false,
      or_false]

@[simp] theorem boxProdUniqueRight_apply [Unique V₂] (D₁ : Digraph V₁) {D₂ : Digraph V₂}
    (h₂ : D₂.IsLoopless) (p : V₁ × V₂) : boxProdUniqueRight D₁ h₂ p = p.1 := rfl

@[simp] theorem boxProdUniqueRight_symm_apply [Unique V₂] (D₁ : Digraph V₁) {D₂ : Digraph V₂}
    (h₂ : D₂.IsLoopless) (u : V₁) : (boxProdUniqueRight D₁ h₂).symm u = (u, default) := rfl

/-- Out-neighborhood decomposition in a Cartesian box product `D₁.boxProd D₂`. -/
theorem outNeighborSet_boxProd (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p : V₁ × V₂) :
    (D₁.boxProd D₂).outNeighborSet p =
      D₁.outNeighborSet p.1 ×ˢ {p.2} ∪ {p.1} ×ˢ D₂.outNeighborSet p.2 := by
  ext ⟨v₁, v₂⟩
  simp [eq_comm]

/-- In-neighborhood decomposition in a Cartesian box product `D₁.boxProd D₂`. -/
theorem inNeighborSet_boxProd (D₁ : Digraph V₁) (D₂ : Digraph V₂) (p : V₁ × V₂) :
    (D₁.boxProd D₂).inNeighborSet p =
      D₁.inNeighborSet p.1 ×ˢ {p.2} ∪ {p.1} ×ˢ D₂.inNeighborSet p.2 := by
  rw [← outNeighborSet_reverse, reverse_boxProd, outNeighborSet_boxProd, outNeighborSet_reverse,
    outNeighborSet_reverse]

/-- Outdegree additivity in `D₁.boxProd D₂` on finite vertex sets when at least one factor is
loopless. -/
theorem outDegree_boxProd [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop : D₁.IsLoopless ∨ D₂.IsLoopless) (p : V₁ × V₂) :
    (D₁.boxProd D₂).outDegree p = D₁.outDegree p.1 + D₂.outDegree p.2 := by
  rw [outDegree_def, outDegree_def, outDegree_def, outNeighborSet_boxProd]
  have hdisj : Disjoint (D₁.outNeighborSet p.1 ×ˢ {p.2}) ({p.1} ×ˢ D₂.outNeighborSet p.2) := by
    refine Set.disjoint_left.mpr ?_
    rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩ ⟨hu₁, hu₂⟩
    simp only [Set.mem_singleton_iff] at hv₂ hu₁
    subst hv₂ hu₁
    exact hloop.elim (fun h₁ ↦ h₁.not_adj_self p.1 hv₁) (fun h₂ ↦ h₂.not_adj_self p.2 hu₂)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), Set.ncard_prod, Set.ncard_prod,
    Set.ncard_singleton, Set.ncard_singleton, mul_one, one_mul]

/-- Indegree additivity in `D₁.boxProd D₂` on finite vertex sets when at least one factor is
loopless. -/
theorem inDegree_boxProd [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop : D₁.IsLoopless ∨ D₂.IsLoopless) (p : V₁ × V₂) :
    (D₁.boxProd D₂).inDegree p = D₁.inDegree p.1 + D₂.inDegree p.2 := by
  have hrev : D₁.reverse.IsLoopless ∨ D₂.reverse.IsLoopless := by simpa using hloop
  rw [← outDegree_reverse, reverse_boxProd, outDegree_boxProd hrev, outDegree_reverse,
    outDegree_reverse]

/-- Total arc count of `D₁.boxProd D₂` on finite vertex sets when at least one factor is
loopless. -/
theorem arcCount_boxProd [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop : D₁.IsLoopless ∨ D₂.IsLoopless) :
    (D₁.boxProd D₂).arcCount =
      D₁.arcCount * Fintype.card V₂ + Fintype.card V₁ * D₂.arcCount := by
  rw [← sum_outDegree_eq_arcCount, Fintype.sum_prod_type]
  simp_rw [outDegree_boxProd hloop, sum_add_distrib, sum_const, card_univ, smul_eq_mul,
    ← mul_sum, sum_outDegree_eq_arcCount, mul_comm (Fintype.card V₂)]

end BoxProd

end Digraph

namespace SimpleGraph

/-- Taking the bidirected digraph commutes with the Cartesian box product of simple graphs. -/
@[simp] theorem toDigraph_boxProd {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    (G₁.boxProd G₂).toDigraph = G₁.toDigraph.boxProd G₂.toDigraph := by
  ext p q
  simp [Digraph.boxProd_adj, and_comm]

end SimpleGraph

namespace Digraph

/-! ### $k$-Step Directed Walk Out-Neighborhoods -/

section WalkOutSet
variable {V V₁ V₂ : Type*}

/-- The $k$-step directed walk out-neighborhood of `u` in `D`: the set of vertices `v` reachable
from `u` by at least one directed walk (`TauCeti.ArrowWalk D.AdjHom u v`) of length `k`. -/
def walkOutSet (D : Digraph V) (k : ℕ) (u : V) : Set V :=
  {v : V | ∃ w : TauCeti.ArrowWalk D.AdjHom u v, w.length = k}

/-- Definitional unfolding of `Digraph.walkOutSet`. -/
lemma walkOutSet_def (D : Digraph V) (k : ℕ) (u : V) :
    D.walkOutSet k u = {v : V | ∃ w : TauCeti.ArrowWalk D.AdjHom u v, w.length = k} := rfl

/-- Membership characterization for `Digraph.walkOutSet`. -/
@[simp, grind =] theorem mem_walkOutSet_iff {D : Digraph V} {k : ℕ} {u v : V} :
    v ∈ D.walkOutSet k u ↔ ∃ w : TauCeti.ArrowWalk D.AdjHom u v, w.length = k := .rfl

/-- Finite `Finset` form of `Digraph.walkOutSet` on a finite vertex type, constructed using
`Classical.decPred` to avoid decidability diamonds. -/
noncomputable def walkOutFinset [Fintype V] (D : Digraph V) (k : ℕ) (u : V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∈ D.walkOutSet k u) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Digraph.walkOutFinset`. -/
lemma walkOutFinset_def [Fintype V] (D : Digraph V) (k : ℕ) (u : V) :
    D.walkOutFinset k u =
      @Finset.filter V (fun v ↦ v ∈ D.walkOutSet k u) (Classical.decPred _) Finset.univ := rfl

/-- Membership in `D.walkOutFinset k u` coincides with membership in `D.walkOutSet k u`. -/
@[simp, grind =] theorem mem_walkOutFinset_iff [Fintype V] {D : Digraph V} {k : ℕ} {u v : V} :
    v ∈ D.walkOutFinset k u ↔ v ∈ D.walkOutSet k u := by
  simp only [walkOutFinset_def, @Finset.mem_filter V _ (Classical.decPred _), Finset.mem_univ,
    true_and]

/-- Coercing `D.walkOutFinset k u` to `Set V` recovers `D.walkOutSet k u`. -/
@[simp] theorem coe_walkOutFinset [Fintype V] (D : Digraph V) (k : ℕ) (u : V) :
    (D.walkOutFinset k u : Set V) = D.walkOutSet k u := by
  ext v
  simp

/-- The $0$-step directed walk out-neighborhood of `u` is the singleton `{u}`. -/
@[simp] theorem walkOutSet_zero (D : Digraph V) (u : V) : D.walkOutSet 0 u = {u} := by
  ext v
  simp only [mem_walkOutSet_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v w hw).symm, ?_⟩
  rintro rfl
  exact ⟨TauCeti.ArrowWalk.nil v, rfl⟩

/-- Finite $0$-step directed walk out-neighborhood `D.walkOutFinset 0 u = {u}`. -/
@[simp] theorem walkOutFinset_zero [Fintype V] (D : Digraph V) (u : V) :
    D.walkOutFinset 0 u = {u} := by
  ext v
  rw [mem_walkOutFinset_iff, walkOutSet_zero]
  simp

/-- The $1$-step directed walk out-neighborhood of `u` equals `D.outNeighborSet u`. -/
@[simp] theorem walkOutSet_one (D : Digraph V) (u : V) :
    D.walkOutSet 1 u = D.outNeighborSet u := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  ext v
  simp only [mem_walkOutSet_iff, mem_outNeighborSet_iff]
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | nil => nomatch hw
    | @cons z _ p e =>
      have hp0 : p.length = 0 := Nat.succ.inj hw
      have hzu : u = z := @Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u z p hp0
      exact hzu ▸ e.down
  · intro huv
    exact ⟨(TauCeti.ArrowWalk.nil u).cons ⟨huv⟩, rfl⟩

/-- The cardinality of `D.walkOutFinset 1 u` equals `D.outDegree u`. -/
theorem card_walkOutFinset_one [Fintype V] (D : Digraph V) (u : V) :
    #(D.walkOutFinset 1 u) = D.outDegree u := by
  rw [← Set.ncard_coe_finset, coe_walkOutFinset, walkOutSet_one, ← outDegree_def]

/-- Walk concatenation and splitting law for `Digraph.walkOutSet` at step sum `k₁ + k₂`. -/
theorem walkOutSet_add (D : Digraph V) (k₁ k₂ : ℕ) (u v : V) :
    v ∈ D.walkOutSet (k₁ + k₂) u ↔ ∃ z ∈ D.walkOutSet k₁ u, v ∈ D.walkOutSet k₂ z := by
  let _ : Quiver V := ⟨D.AdjHom⟩
  constructor
  · induction k₂ generalizing v with
    | zero =>
      intro hv
      exact ⟨v, by simpa using hv, by simp⟩
    | succ k₂ ih =>
      rintro ⟨w, hw⟩
      cases w with
      | nil => nomatch hw
      | @cons y _ p e =>
        have hp : p.length = k₁ + k₂ := Nat.succ.inj hw
        obtain ⟨z, hz, w₂, hw₂⟩ := ih y ⟨p, hp⟩
        exact ⟨z, hz, w₂.cons e, by simpa using congrArg Nat.succ hw₂⟩
  · rintro ⟨z, ⟨w₁, rfl⟩, ⟨w₂, rfl⟩⟩
    exact ⟨w₁.comp w₂, @Quiver.Path.length_comp V ⟨D.AdjHom⟩ u z w₁ v w₂⟩

/-- One-step recursion for `Digraph.walkOutSet`: the $(k + 1)$-step out-neighborhood is the union of
the $1$-step out-neighborhoods over the $k$-step out-neighborhood. -/
theorem walkOutSet_succ (D : Digraph V) (k : ℕ) (u : V) :
    D.walkOutSet (k + 1) u = ⋃ z ∈ D.walkOutSet k u, D.outNeighborSet z := by
  ext v
  rw [walkOutSet_add D k 1 u v]
  simp

/-- Membership form of `Digraph.walkOutSet_succ`. -/
theorem mem_walkOutSet_succ_iff {D : Digraph V} {k : ℕ} {u v : V} :
    v ∈ D.walkOutSet (k + 1) u ↔ ∃ z ∈ D.walkOutSet k u, D.Adj z v := by
  rw [walkOutSet_succ]
  simp

/-- Every positive-length walk out-neighborhood in the empty digraph `⊥` is empty. -/
@[simp] theorem walkOutSet_bot_succ (k : ℕ) (u : V) :
    (⊥ : Digraph V).walkOutSet (k + 1) u = ∅ := by
  rw [walkOutSet_succ]
  simp

/-- Finite positive-length walk out-neighborhood in `⊥` is empty. -/
@[simp] theorem walkOutFinset_bot_succ [Fintype V] (k : ℕ) (u : V) :
    (⊥ : Digraph V).walkOutFinset (k + 1) u = ∅ := by
  ext v
  rw [mem_walkOutFinset_iff, walkOutSet_bot_succ]
  simp

/-- Digraph isomorphisms preserve and reflect membership in `walkOutSet`. -/
theorem Iso.mem_walkOutSet_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} (φ : D₁.Iso D₂)
    {k : ℕ} {u v : V₁} : φ v ∈ D₂.walkOutSet k (φ u) ↔ v ∈ D₁.walkOutSet k u := by
  constructor
  · rintro ⟨w, rfl⟩
    let q : TauCeti.ArrowWalk D₁.AdjHom (φ.symm (φ u)) (φ.symm (φ v)) :=
      Hom.mapArrowWalk φ.symm.toRelEmbedding.toRelHom w
    have hlen : q.length = w.length := Hom.length_mapArrowWalk φ.symm.toRelEmbedding.toRelHom w
    have hu : φ.symm (φ u) = u := φ.symm_apply_apply u
    have hv : φ.symm (φ v) = v := φ.symm_apply_apply v
    have hcast : ∀ {a₁ a₂ b₁ b₂ : V₁} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (r : TauCeti.ArrowWalk D₁.AdjHom a₁ b₁),
        (hb ▸ ha ▸ r : TauCeti.ArrowWalk D₁.AdjHom a₂ b₂).length = r.length := by
      rintro a₁ _ b₁ _ rfl rfl _
      rfl
    exact ⟨hv ▸ hu ▸ q, (hcast hu hv q).trans hlen⟩
  · rintro ⟨w, rfl⟩
    exact ⟨Hom.mapArrowWalk φ.toRelEmbedding.toRelHom w,
      Hom.length_mapArrowWalk φ.toRelEmbedding.toRelHom w⟩

/-- Digraph isomorphisms map `walkOutFinset` via `Finset.map`. -/
theorem Iso.walkOutFinset_eq [Fintype V₁] [Fintype V₂] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) (k : ℕ) (u : V₁) :
    D₂.walkOutFinset k (φ u) = (D₁.walkOutFinset k u).map φ.toEquiv.toEmbedding := by
  ext y
  obtain ⟨v, rfl⟩ := φ.surjective y
  simp only [mem_walkOutFinset_iff, φ.mem_walkOutSet_iff, mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv, φ.injective.eq_iff, exists_eq_right]

/-- On a sink-free digraph (where every vertex has at least one outgoing arc), `D.walkOutSet k u` is
nonempty for every `k : ℕ` and `u : V`. -/
theorem walkOutSet_nonempty_of_forall_exists_adj {D : Digraph V} (h : ∀ x, ∃ y, D.Adj x y)
    (k : ℕ) (u : V) : (D.walkOutSet k u).Nonempty := by
  induction k with
  | zero => exact ⟨u, by simp⟩
  | succ k ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨y, hzy⟩ := h z
    exact ⟨y, mem_walkOutSet_succ_iff.mpr ⟨z, hz, hzy⟩⟩

/-- On a finite sink-free digraph, `D.walkOutFinset k u` is nonempty for every `k : ℕ` and `u : V`.
-/
theorem walkOutFinset_nonempty_of_forall_exists_adj [Fintype V] {D : Digraph V}
    (h : ∀ x, ∃ y, D.Adj x y) (k : ℕ) (u : V) : (D.walkOutFinset k u).Nonempty := by
  obtain ⟨v, hv⟩ := walkOutSet_nonempty_of_forall_exists_adj h k u
  exact ⟨v, mem_walkOutFinset_iff.mpr hv⟩

end WalkOutSet

/-! ### Adjacency-Matrix Powers and Walk Multiplicity -/

section AdjMatrixPowers
variable {V : Type*}

private def arrowWalkLengthZeroEquiv (D : Digraph V) (u v : V) :
    {w : TauCeti.ArrowWalk D.AdjHom u v // w.length = 0} ≃ PLift (u = v) where
  toFun w := ⟨@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ u v w.1 w.2⟩
  invFun h := ⟨h.down ▸ TauCeti.ArrowWalk.nil u, by cases h.down; rfl⟩
  left_inv := by
    let _ : Quiver V := ⟨D.AdjHom⟩
    rintro ⟨w, hw⟩
    apply Subtype.ext
    cases w with
    | nil => rfl
    | cons _ _ => nomatch hw
  right_inv := by
    rintro ⟨rfl⟩
    rfl

private def arrowWalkLengthSuccEquiv (D : Digraph V) (k : ℕ) (u v : V) :
    {w : TauCeti.ArrowWalk D.AdjHom u v // w.length = k + 1} ≃
      Σ z : {z : V // D.Adj z v}, {p : TauCeti.ArrowWalk D.AdjHom u z.1 // p.length = k} where
  toFun := fun ⟨w, hw⟩ ↦
    match w, hw with
    | @Quiver.Path.nil _ .(_) _, hw => nomatch hw
    | @Quiver.Path.cons _ .(_) _ z _ p e, hw => ⟨⟨z, e.down⟩, ⟨p, Nat.succ.inj hw⟩⟩
  invFun := fun ⟨⟨_, hzv⟩, ⟨p, hp⟩⟩ ↦ ⟨p.cons ⟨hzv⟩, congrArg Nat.succ hp⟩
  left_inv := by
    let _ : Quiver V := ⟨D.AdjHom⟩
    rintro ⟨w, hw⟩
    cases w with
    | nil => nomatch hw
    | cons p e =>
      cases e
      rfl
  right_inv := by
    rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩
    rfl

private lemma finite_arrowWalk_length_eq [Finite V] (D : Digraph V) (k : ℕ) :
    ∀ u v : V, Finite {w : TauCeti.ArrowWalk D.AdjHom u v // w.length = k} := by
  induction k with
  | zero =>
    intro u v
    exact Finite.of_equiv (PLift (u = v)) (arrowWalkLengthZeroEquiv D u v).symm
  | succ k ih =>
    intro u v
    have _ := fun z : {z : V // D.Adj z v} ↦ ih u z.1
    exact Finite.of_equiv _ (arrowWalkLengthSuccEquiv D k u v).symm

section FintypeDecidableEq
variable [Fintype V] [DecidableEq V]

/-- Casting the `(u, v)`-entry of `D.adjMatrix ℕ ^ k` into any semiring `R` recovers
`(adjMatrix D R ^ k) u v`. -/
theorem natCast_adjMatrix_pow_apply {R : Type*} [Semiring R] (D : Digraph V) (k : ℕ) (u v : V) :
    (((adjMatrix D ℕ ^ k) u v : ℕ) : R) = (adjMatrix D R ^ k) u v := by
  have hmap : ((adjMatrix D ℕ) ^ k).map (Nat.castRingHom R) = (adjMatrix D R) ^ k := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply,
      map_adjMatrix D _ (map_zero _) (map_one _)]
  simpa using congrArg (fun M : Matrix V V R ↦ M u v) hmap

private lemma adjMatrix_nat_pow_apply_eq_natCard (D : Digraph V) (k : ℕ) (u v : V) :
    (adjMatrix D ℕ ^ k) u v =
      Nat.card {w : TauCeti.ArrowWalk D.AdjHom u v // w.length = k} := by
  induction k generalizing u v with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Nat.card_congr (arrowWalkLengthZeroEquiv D u v)]
    by_cases huv : u = v
    · subst huv
      have : Unique (PLift (u = u)) := ⟨⟨⟨rfl⟩⟩, fun ⟨_⟩ ↦ rfl⟩
      simp
    · have : IsEmpty (PLift (u = v)) := ⟨fun ⟨h⟩ ↦ huv h⟩
      simp [huv]
  | succ k ih =>
    classical
    have _ := fun z : {z : V // D.Adj z v} ↦ finite_arrowWalk_length_eq D k u z.1
    let _ : Fintype {z : V // D.Adj z v} := Subtype.fintype (fun z ↦ D.Adj z v)
    let f : V → ℕ := fun z ↦ (adjMatrix D ℕ ^ k) u z
    have hcard : Nat.card {w : TauCeti.ArrowWalk D.AdjHom u v // w.length = k + 1} =
        ∑ z : V, f z * adjMatrix D ℕ z v := by
      rw [Nat.card_congr (arrowWalkLengthSuccEquiv D k u v), Nat.card_sigma]
      simp_rw [← ih]
      change ∑ x : {z : V // D.Adj z v}, f x.1 = ∑ z : V, f z * adjMatrix D ℕ z v
      have hbij : ∑ x : {z : V // D.Adj z v}, f x.1 =
          ∑ z ∈ univ.filter (fun z : V ↦ D.Adj z v), f z :=
        Finset.sum_bij (fun x _ ↦ x.1)
          (fun x _ ↦ mem_filter.mpr ⟨mem_univ _, x.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun z hz ↦ ⟨⟨z, (mem_filter.mp hz).2⟩, mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hbij, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [adjMatrix_apply]
      split_ifs <;> simp
    rw [hcard, pow_succ, Matrix.mul_apply]

/-- The `(u, v)`-entry of `D.adjMatrix ℕ ^ k` equals the number `Set.ncard` of length-`k` directed
walks from `u` to `v` in `D`. -/
theorem adjMatrix_nat_pow_apply_eq_ncard_arrowWalk (D : Digraph V) (k : ℕ) (u v : V) :
    (adjMatrix D ℕ ^ k) u v = {w : TauCeti.ArrowWalk D.AdjHom u v | w.length = k}.ncard := by
  rw [adjMatrix_nat_pow_apply_eq_natCard, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.refl _)

/-- Over any semiring `R`, `(D.adjMatrix R ^ k) u v` is the cast of the number of length-`k`
directed walks from `u` to `v` in `D`. -/
theorem adjMatrix_pow_apply_eq_ncard_arrowWalk {R : Type*} [Semiring R] (D : Digraph V) (k : ℕ)
    (u v : V) :
    (adjMatrix D R ^ k) u v =
      ({w : TauCeti.ArrowWalk D.AdjHom u v | w.length = k}.ncard : R) := by
  rw [← natCast_adjMatrix_pow_apply, adjMatrix_nat_pow_apply_eq_ncard_arrowWalk]

/-- A vertex `v` lies in `D.walkOutFinset k u` if and only if `(D.adjMatrix ℕ ^ k) u v` is strictly
positive. -/
theorem mem_walkOutFinset_iff_adjMatrix_pow_pos (D : Digraph V) (k : ℕ) (u v : V) :
    v ∈ D.walkOutFinset k u ↔ 0 < (adjMatrix D ℕ ^ k) u v := by
  have hfin : {w : TauCeti.ArrowWalk D.AdjHom u v | w.length = k}.Finite :=
    finite_arrowWalk_length_eq D k u v
  rw [mem_walkOutFinset_iff, adjMatrix_nat_pow_apply_eq_ncard_arrowWalk, Set.ncard_pos hfin]
  rfl

/-- Every entry of `D.adjMatrix ℕ ^ 0` is at most `1`. -/
theorem adjMatrix_pow_zero_le_one (D : Digraph V) (u v : V) :
    (adjMatrix D ℕ ^ 0) u v ≤ 1 := by
  rw [pow_zero, Matrix.one_apply]
  split_ifs <;> omega

/-- Every entry of `D.adjMatrix ℕ ^ 1` is at most `1`. -/
theorem adjMatrix_pow_one_le_one (D : Digraph V) (u v : V) :
    (adjMatrix D ℕ ^ 1) u v ≤ 1 := by
  classical
  rw [pow_one, adjMatrix_apply]
  split_ifs <;> omega

/-- In any finite out-forest `D`, every entry of `D.adjMatrix ℕ ^ k` is at most `1` (at most one
directed walk of length `k` connects any pair of vertices). -/
theorem IsOutForest.adjMatrix_pow_le_one {D : Digraph V} (hF : D.IsOutForest) (k : ℕ) (u v : V) :
    (adjMatrix D ℕ ^ k) u v ≤ 1 := by
  have _ : Subsingleton (TauCeti.ArrowWalk D.AdjHom u v) := hF.arrowWalk_subsingleton u v
  rw [adjMatrix_nat_pow_apply_eq_ncard_arrowWalk]
  exact Set.ncard_le_one_of_subsingleton _

/-- Over any semiring `R`, if every vertex `v` is reached from `u` by at most one walk of length
`k`, then `((adjMatrix D R ^ k) *ᵥ x) u` equals the unweighted sum of `x` over
`D.walkOutFinset k u`. -/
theorem adjMatrix_pow_mulVec_eq_sum_walkOutFinset_semiring {R : Type*} [Semiring R]
    (D : Digraph V) (x : V → R) (k : ℕ) (u : V)
    (huniq : ∀ v, (adjMatrix D ℕ ^ k) u v ≤ 1) :
    ((adjMatrix D R ^ k) *ᵥ x) u = ∑ v ∈ D.walkOutFinset k u, x v := by
  classical
  have hsum : ∑ v ∈ D.walkOutFinset k u, x v = ∑ v : V, (adjMatrix D R ^ k) u v * x v := by
    have hflt : D.walkOutFinset k u = univ.filter (fun v ↦ v ∈ D.walkOutFinset k u) := by
      ext v
      simp
    conv_lhs => rw [hflt]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← natCast_adjMatrix_pow_apply (R := R) D k u v]
    by_cases hv : v ∈ D.walkOutFinset k u
    · have hpos : 0 < (adjMatrix D ℕ ^ k) u v :=
        (mem_walkOutFinset_iff_adjMatrix_pow_pos D k u v).mp hv
      have heq : (adjMatrix D ℕ ^ k) u v = 1 := Nat.le_antisymm (huniq v) hpos
      simp [hv, heq]
    · have hnp : ¬ 0 < (adjMatrix D ℕ ^ k) u v :=
        mt (mem_walkOutFinset_iff_adjMatrix_pow_pos D k u v).mpr hv
      have heq : (adjMatrix D ℕ ^ k) u v = 0 := Nat.eq_zero_of_not_pos hnp
      simp [hv, heq]
  exact hsum.symm

/-- Real specialization of `adjMatrix_pow_mulVec_eq_sum_walkOutFinset_semiring`: when every vertex
`v` is reached from `u` by at most one walk of length `k`, `((adjMatrix D ℝ ^ k) *ᵥ x) u` equals
`∑ v ∈ D.walkOutFinset k u, x v`. -/
theorem adjMatrix_pow_mulVec_eq_sum_walkOutFinset (D : Digraph V) (x : V → ℝ) (k : ℕ) (u : V)
    (huniq : ∀ v, (adjMatrix D ℕ ^ k) u v ≤ 1) :
    ((adjMatrix D ℝ ^ k) *ᵥ x) u = ∑ v ∈ D.walkOutFinset k u, x v :=
  adjMatrix_pow_mulVec_eq_sum_walkOutFinset_semiring D x k u huniq

end FintypeDecidableEq

end AdjMatrixPowers

/-! ### Box-Product $k$-Walks, Binomial Matrix Powers, Directed Grids, and Multiplicity Witness -/

section BoxProdWalksAndGrids
variable {V₁ V₂ : Type*}

private def boxProdLeftHom (D₁ : Digraph V₁) (D₂ : Digraph V₂) (b : V₂) :
    D₁.Hom (D₁.boxProd D₂) where
  toFun x := (x, b)
  map_rel' h := .inl ⟨h, rfl⟩

private def boxProdRightHom (D₁ : Digraph V₁) (D₂ : Digraph V₂) (a : V₁) :
    D₂.Hom (D₁.boxProd D₂) where
  toFun y := (a, y)
  map_rel' h := .inr ⟨rfl, h⟩

/-- Coordinate decomposition of $k$-step walk out-neighborhoods in `D₁.boxProd D₂`: `q` is reachable
from `p` in `k` directed steps if and only if `q.1` is reachable from `p.1` in `r` steps and `q.2`
is reachable from `p.2` in `k - r` steps for some `r ≤ k`. -/
theorem mem_walkOutSet_boxProd_iff {D₁ : Digraph V₁} {D₂ : Digraph V₂} {k : ℕ} {p q : V₁ × V₂} :
    q ∈ (D₁.boxProd D₂).walkOutSet k p ↔
      ∃ r ≤ k, q.1 ∈ D₁.walkOutSet r p.1 ∧ q.2 ∈ D₂.walkOutSet (k - r) p.2 := by
  constructor
  · induction k generalizing q with
    | zero =>
      rw [walkOutSet_zero, Set.mem_singleton_iff]
      rintro rfl
      exact ⟨0, le_rfl, by simp, by simp⟩
    | succ k ih =>
      rw [mem_walkOutSet_succ_iff]
      rintro ⟨z, hz, hadj⟩
      obtain ⟨r, hr, hz₁, hz₂⟩ := ih hz
      rcases hadj with ⟨hadj₁, h₂⟩ | ⟨h₁, hadj₂⟩
      · refine ⟨r + 1, Nat.succ_le_succ hr, mem_walkOutSet_succ_iff.mpr ⟨z.1, hz₁, hadj₁⟩, ?_⟩
        simpa [Nat.succ_sub_succ_eq_sub, ← h₂] using hz₂
      · refine ⟨r, Nat.le_succ_of_le hr, h₁ ▸ hz₁, ?_⟩
        rw [Nat.succ_sub hr]
        exact mem_walkOutSet_succ_iff.mpr ⟨z.2, hz₂, hadj₂⟩
  · rintro ⟨r, hr, ⟨w₁, rfl⟩, ⟨w₂, hw₂⟩⟩
    have h₁ : (q.1, p.2) ∈ (D₁.boxProd D₂).walkOutSet w₁.length p :=
      ⟨Hom.mapArrowWalk (boxProdLeftHom D₁ D₂ p.2) w₁,
        Hom.length_mapArrowWalk (boxProdLeftHom D₁ D₂ p.2) w₁⟩
    have h₂ : q ∈ (D₁.boxProd D₂).walkOutSet (k - w₁.length) (q.1, p.2) :=
      ⟨Hom.mapArrowWalk (boxProdRightHom D₁ D₂ q.1) w₂,
        (Hom.length_mapArrowWalk (boxProdRightHom D₁ D₂ q.1) w₂).trans hw₂⟩
    have hsum : w₁.length + (k - w₁.length) = k := Nat.add_sub_of_le hr
    exact hsum ▸ (walkOutSet_add (D₁.boxProd D₂) w₁.length (k - w₁.length) p q).mpr
      ⟨(q.1, p.2), h₁, h₂⟩

section BinomialMatrixPow

private def prodFactorMatrix {R : Type*} [Mul R]
    (P₁ : Matrix V₁ V₁ R) (P₂ : Matrix V₂ V₂ R) : Matrix (V₁ × V₂) (V₁ × V₂) R :=
  Matrix.of fun p q ↦ P₁ p.1 q.1 * P₂ p.2 q.2

private lemma prodFactorMatrix_mul [Fintype V₁] [Fintype V₂] {R : Type*} [CommSemiring R]
    (P₁ Q₁ : Matrix V₁ V₁ R) (P₂ Q₂ : Matrix V₂ V₂ R) :
    prodFactorMatrix P₁ P₂ * prodFactorMatrix Q₁ Q₂ =
      prodFactorMatrix (P₁ * Q₁) (P₂ * Q₂) := by
  ext p q
  simp only [prodFactorMatrix, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

private lemma prodFactorMatrix_one [DecidableEq V₁] [DecidableEq V₂] {R : Type*} [Semiring R] :
    prodFactorMatrix (1 : Matrix V₁ V₁ R) (1 : Matrix V₂ V₂ R) = 1 := by
  ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  simp only [prodFactorMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h₁ : u₁ = v₁ <;> by_cases h₂ : u₂ = v₂ <;> simp [h₁, h₂]

private lemma prodFactorMatrix_pow [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {R : Type*} [CommSemiring R] (P₁ : Matrix V₁ V₁ R) (P₂ : Matrix V₂ V₂ R) (m : ℕ) :
    prodFactorMatrix P₁ P₂ ^ m = prodFactorMatrix (P₁ ^ m) (P₂ ^ m) := by
  induction m with
  | zero => simp [prodFactorMatrix_one]
  | succ m ih => rw [pow_succ, ih, prodFactorMatrix_mul, ← pow_succ, ← pow_succ]

/-- Binomial Kronecker-sum formula for `(D₁.boxProd D₂).adjMatrix R ^ k` over any commutative
semiring `R` when at least one of `D₁, D₂` is loopless. -/
theorem adjMatrix_boxProd_pow_apply [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {R : Type*} [CommSemiring R] {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (hloop : D₁.IsLoopless ∨ D₂.IsLoopless) (k : ℕ) (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    (adjMatrix (D₁.boxProd D₂) R ^ k) (u₁, u₂) (v₁, v₂) =
      ∑ r ∈ Finset.range (k + 1),
        k.choose r • ((adjMatrix D₁ R ^ r) u₁ v₁ * (adjMatrix D₂ R ^ (k - r)) u₂ v₂) := by
  classical
  let M₁ : Matrix (V₁ × V₂) (V₁ × V₂) R := prodFactorMatrix (adjMatrix D₁ R) 1
  let M₂ : Matrix (V₁ × V₂) (V₁ × V₂) R := prodFactorMatrix 1 (adjMatrix D₂ R)
  have hsum : adjMatrix (D₁.boxProd D₂) R = M₁ + M₂ := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [M₁, M₂, prodFactorMatrix, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
      adjMatrix_apply, boxProd_adj]
    by_cases h₁ : D₁.Adj x₁ y₁ <;> by_cases h₂ : D₂.Adj x₂ y₂ <;>
      by_cases hx₁ : x₁ = y₁ <;> by_cases hx₂ : x₂ = y₂
    · subst hx₁ hx₂
      exact (hloop.elim (fun hl₁ ↦ hl₁.not_adj_self x₁ h₁)
        (fun hl₂ ↦ hl₂.not_adj_self x₂ h₂)).elim
    all_goals simp_all
  have hcomm : Commute M₁ M₂ := by
    change M₁ * M₂ = M₂ * M₁
    simp only [M₁, M₂, prodFactorMatrix_mul, Matrix.mul_one, Matrix.one_mul]
  have hnsmul : ∀ (A : Matrix (V₁ × V₂) (V₁ × V₂) R) (m : ℕ),
      A * (m : Matrix (V₁ × V₂) (V₁ × V₂) R) = m • A := by
    intro A m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, mul_add, ih, Matrix.mul_one, succ_nsmul]
  rw [hsum, hcomm.add_pow k, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hterm : (M₁ ^ r * M₂ ^ (k - r)) (u₁, u₂) (v₁, v₂) =
      (adjMatrix D₁ R ^ r) u₁ v₁ * (adjMatrix D₂ R ^ (k - r)) u₂ v₂ := by
    dsimp only [M₁, M₂]
    rw [prodFactorMatrix_pow, prodFactorMatrix_pow, prodFactorMatrix_mul]
    simp only [one_pow, Matrix.mul_one, Matrix.one_mul, prodFactorMatrix, Matrix.of_apply]
  rw [hnsmul, Matrix.smul_apply, hterm]

end BinomialMatrixPow

/-- In `directedPath n` on `Fin n`, vertex `j` lies in the $k$-step walk out-neighborhood of `i` if
and only if `i.val + k = j.val`. -/
theorem mem_walkOutSet_orientedPath_iff (n k : ℕ) (i j : Fin n) :
    j ∈ (directedPath n).walkOutSet k i ↔ i.val + k = j.val := by
  induction k generalizing j with
  | zero =>
    simp [Fin.ext_iff, eq_comm]
  | succ k ih =>
    rw [mem_walkOutSet_succ_iff]
    constructor
    · rintro ⟨z, hz, hzj⟩
      rw [ih z] at hz
      rw [directedPath_adj] at hzj
      omega
    · intro h
      have hlt : i.val + k < n := by omega
      exact ⟨⟨i.val + k, hlt⟩, (ih ⟨i.val + k, hlt⟩).mpr rfl, by rw [directedPath_adj]; omega⟩

/-- Every directed path `directedPath n` is an out-forest. -/
theorem isOutForest_orientedPath (n : ℕ) : (directedPath n).IsOutForest :=
  isOutForest_iff.mpr ⟨(isRootedForest_orientedPath n).isAcyclic,
    fun _ _ _ h₁ h₂ ↦ (isRootedForest_orientedPath n).eq_of_adj_right h₁ h₂⟩

/-- Every entry of `(directedPath n).adjMatrix ℕ ^ k` is at most `1`. -/
theorem adjMatrix_orientedPath_pow_le_one (n k : ℕ) (i j : Fin n) :
    (adjMatrix (directedPath n) ℕ ^ k) i j ≤ 1 :=
  (isOutForest_orientedPath n).adjMatrix_pow_le_one k i j

/-- Reachability in `k` directed steps in `(directedPath n).boxProd ⊥` shifts the first coordinate
by `k` while keeping the second coordinate fixed. -/
theorem mem_walkOutSet_orientedPath_boxProd_bot_iff (n k : ℕ) (p q : Fin n × V₂) :
    q ∈ ((directedPath n).boxProd (⊥ : Digraph V₂)).walkOutSet k p ↔
      p.1.val + k = q.1.val ∧ p.2 = q.2 := by
  rw [mem_walkOutSet_boxProd_iff]
  constructor
  · rintro ⟨r, hr, h₁, h₂⟩
    obtain rfl | hlt := eq_or_lt_of_le hr
    · rw [Nat.sub_self, walkOutSet_zero, Set.mem_singleton_iff] at h₂
      exact ⟨(mem_walkOutSet_orientedPath_iff n r p.1 q.1).mp h₁, h₂.symm⟩
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hlt)
      rw [hm, walkOutSet_bot_succ] at h₂
      exact h₂.elim
  · rintro ⟨h₁, h₂⟩
    exact ⟨k, le_rfl, (mem_walkOutSet_orientedPath_iff n k p.1 q.1).mpr h₁,
      by simp [h₂]⟩

/-- Reachability in `k` directed steps in the two-dimensional directed grid
`(directedPath n).boxProd (directedPath p)`: `y` is reachable from `x` in `k` steps iff `x` is
coordinatewise at most `y` and the coordinatewise `ℓ¹` displacement equals `k`. -/
theorem mem_walkOutSet_orientedPath_boxProd_orientedPath_iff (n p k : ℕ)
    (x y : Fin n × Fin p) :
    y ∈ ((directedPath n).boxProd (directedPath p)).walkOutSet k x ↔
      x.1.val ≤ y.1.val ∧ x.2.val ≤ y.2.val ∧
        (y.1.val - x.1.val) + (y.2.val - x.2.val) = k := by
  rw [mem_walkOutSet_boxProd_iff]
  simp_rw [mem_walkOutSet_orientedPath_iff]
  constructor
  · rintro ⟨r, hr, h₁, h₂⟩
    omega
  · rintro ⟨h₁, h₂, hsum⟩
    exact ⟨y.1.val - x.1.val, by omega, by omega, by omega⟩

/-- Explicit separation witness on `Fin 3 × Fin 2` for
`D := (directedPath 3).boxProd (⊤ : SimpleGraph (Fin 2)).toDigraph`: vertex `(1, 1)` is reached from
`(0, 0)` by two distinct $2$-step walks, `#(D.walkOutFinset 2 (0, 0)) = 3`, and therefore
`((adjMatrix D ℝ ^ 2) *ᵥ 1) (0, 0) ≠ ∑ v ∈ D.walkOutFinset 2 (0, 0), 1`. -/
theorem orientedPath_three_boxProd_top_adjMatrix_sq_and_walkOutFinset :
    let D := (directedPath 3).boxProd (⊤ : SimpleGraph (Fin 2)).toDigraph
    (adjMatrix D ℕ ^ 2) (0, 0) (1, 1) = 2 ∧
      #(D.walkOutFinset 2 (0, 0)) = 3 ∧
      ((adjMatrix D ℝ ^ 2) *ᵥ (fun _ ↦ (1 : ℝ))) (0, 0) ≠
        ∑ _ ∈ D.walkOutFinset 2 (0, 0), (1 : ℝ) := by
  intro D
  classical
  have hentry : ∀ p : Fin 3 × Fin 2,
      (adjMatrix D ℕ ^ 2) (0, 0) p =
        if p = (0, 0) then 1 else if p = (1, 1) then 2 else if p = (2, 0) then 1 else 0 := by
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;>
      simp [D, sq, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two, Fintype.sum_prod_type]
  have h11 : (adjMatrix D ℕ ^ 2) (0, 0) (1, 1) = 2 := by
    rw [hentry (1, 1)]
    decide
  have hfinset : D.walkOutFinset 2 (0, 0) = {(0, 0), (1, 1), (2, 0)} := by
    ext ⟨a, b⟩
    rw [mem_walkOutFinset_iff_adjMatrix_pow_pos, hentry (a, b)]
    fin_cases a <;> fin_cases b <;> decide
  have hcard : #(D.walkOutFinset 2 (0, 0)) = 3 := by
    rw [hfinset]
    decide
  refine ⟨h11, hcard, ?_⟩
  have hlhs : ((adjMatrix D ℝ ^ 2) *ᵥ (fun _ ↦ (1 : ℝ))) (0, 0) = 4 := by
    simp only [Matrix.mulVec, dotProduct, mul_one, ← natCast_adjMatrix_pow_apply (R := ℝ), hentry,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]
    norm_num
  have hrhs : (∑ _ ∈ D.walkOutFinset 2 (0, 0), (1 : ℝ)) = 3 := by
    rw [sum_const, hcard]
    norm_num
  rw [hlhs, hrhs]
  norm_num

end BoxProdWalksAndGrids

end Digraph
