/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.GrundyDomination.Basic
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Adjacency and Degree Matrix Identities for Graph Operations, Splitting Graphs, and Coalescence

This module develops two canonical graph constructions — the Sampathkumar–Walikar splitting graph
`SimpleGraph.splittingGraph` and vertex coalescence (gluing) `SimpleGraph.vertexGlue` with its
vertex-isolation equivalences `SimpleGraph.vertexIsolateEquiv` and
`SimpleGraph.vertexGlueDecompEquiv` — together with exact degree, block-matrix, and Kronecker
matrix formulas for the adjacency matrix `SimpleGraph.adjMatrix` and degree matrix
`SimpleGraph.degMatrix` under all standard graph operations:

- **Splitting graph** $S(G)$ (`SimpleGraph.splittingGraph`);
- **Vertex coalescence** $G \cdot H$ (`SimpleGraph.vertexGlue`);
- **Disjoint union** $G \oplus_g H$ (`SimpleGraph.sum`);
- **Complete join** $G \vee H$ (`SimpleGraph.join`);
- **Cartesian (box) product** $G \mathbin{\square} H$ (`SimpleGraph.boxProd`, reusing
  `SimpleGraph.adjMatrix_boxProd` and `SimpleGraph.degree_boxProd`);
- **Direct (tensor) product** $G \times H$ (`SimpleGraph.tensorProd`);
- **Strong product** $G \boxtimes H$ (`PaperLib.GrundyDomination.strongProd`).

## Main declarations

- **Splitting graph**: `SimpleGraph.splittingGraph`, `SimpleGraph.splittingGraph_def`,
  `SimpleGraph.instDecidableRelSplittingGraphAdj`, `SimpleGraph.splittingGraph_adj_inl_inl`,
  `SimpleGraph.splittingGraph_adj_inl_inr`, `SimpleGraph.splittingGraph_adj_inr_inl`,
  `SimpleGraph.splittingGraph_adj_inr_inr`, `SimpleGraph.degree_splittingGraph_inl`,
  `SimpleGraph.degree_splittingGraph_inr`, `SimpleGraph.adjMatrix_splittingGraph`,
  `SimpleGraph.degMatrix_splittingGraph`.
- **Vertex isolation and vertex coalescence (gluing)**: `SimpleGraph.vertexIsolateEquiv`,
  `SimpleGraph.vertexIsolateEquiv_def`, `SimpleGraph.vertexIsolateEquiv_apply_self`,
  `SimpleGraph.vertexIsolateEquiv_apply_of_ne`, `SimpleGraph.vertexIsolateEquiv_symm_apply_inl`,
  `SimpleGraph.vertexIsolateEquiv_symm_apply_inr`, `SimpleGraph.vertexGlue`,
  `SimpleGraph.vertexGlue_def`, `SimpleGraph.instDecidableRelVertexGlueAdj`,
  `SimpleGraph.vertexGlue_adj_inl_inl`, `SimpleGraph.vertexGlue_adj_inr_inr`,
  `SimpleGraph.vertexGlue_adj_inl_inr`, `SimpleGraph.vertexGlue_adj_inr_inl`,
  `SimpleGraph.vertexGlueDecompEquiv`, `SimpleGraph.vertexGlueDecompEquiv_def`,
  `SimpleGraph.vertexGlueDecompEquiv_apply_inl_self`,
  `SimpleGraph.vertexGlueDecompEquiv_apply_inl_of_ne`,
  `SimpleGraph.vertexGlueDecompEquiv_apply_inr`,
  `SimpleGraph.vertexGlueDecompEquiv_symm_apply_inl`,
  `SimpleGraph.vertexGlueDecompEquiv_symm_apply_inr_inl`,
  `SimpleGraph.vertexGlueDecompEquiv_symm_apply_inr_inr`,
  `SimpleGraph.degree_vertexGlue_inl_self`, `SimpleGraph.degree_vertexGlue_inl_of_ne`,
  `SimpleGraph.degree_vertexGlue_inr`, `SimpleGraph.reindex_vertexIsolateEquiv_adjMatrix`,
  `SimpleGraph.reindex_vertexIsolateEquiv_degMatrix`,
  `SimpleGraph.reindex_vertexGlueDecompEquiv_adjMatrix`,
  `SimpleGraph.reindex_vertexGlueDecompEquiv_degMatrix`.
- **Disjoint union and join matrices**: `SimpleGraph.adjMatrix_sum_eq_fromBlocks`,
  `SimpleGraph.degMatrix_sum`, `SimpleGraph.adjMatrix_join`, `SimpleGraph.degMatrix_join`.
- **Product degrees and matrices**: `SimpleGraph.degMatrix_boxProd`,
  `SimpleGraph.degree_tensorProd`, `SimpleGraph.adjMatrix_tensorProd`,
  `SimpleGraph.degMatrix_tensorProd`, `SimpleGraph.degree_strongProd`,
  `SimpleGraph.adjMatrix_strongProd`, `SimpleGraph.degMatrix_strongProd`,
  `SimpleGraph.adjMatrix_strongProd_eq_add`, `SimpleGraph.degMatrix_strongProd_eq_add`.
- **Concrete nontriviality witnesses**: `SimpleGraph.splittingGraph_fin_two_witness`,
  `SimpleGraph.vertexGlue_fin_two_witness`, `SimpleGraph.tensorProd_fin_two_witness`,
  `SimpleGraph.strongProd_fin_two_witness`.
-/

@[expose] public section

open scoped Matrix Kronecker

namespace SimpleGraph

/-! ### 1. Sampathkumar–Walikar Splitting Graph -/

section SplittingGraph

variable {V : Type*}

/-- The Sampathkumar–Walikar *splitting graph* `S(G)` of a simple graph `G : SimpleGraph V` on
`V ⊕ V`: the left copy `Sum.inl '' Set.univ` induces `G`, the right copy `Sum.inr '' Set.univ` is
an independent set of shadow vertices, and each shadow vertex `Sum.inr u` is adjacent to `Sum.inl v`
if and only if `G.Adj u v`. -/
def splittingGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ V) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => G.Adj u v
    | .inr u, .inl v => G.Adj u v
    | .inr _, .inr _ => False
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inl _, .inr _ => G.adj_symm
    | .inr _, .inl _ => G.adj_symm
    | .inr _, .inr _ => id
  loopless.irrefl
    | .inl u => G.loopless.irrefl u
    | .inr _ => id

/-- Definitional unfolding of adjacency in `SimpleGraph.splittingGraph`. -/
theorem splittingGraph_def (G : SimpleGraph V) :
    G.splittingGraph.Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => G.Adj u v
      | .inl u, .inr v => G.Adj u v
      | .inr u, .inl v => G.Adj u v
      | .inr _, .inr _ => False := rfl

/-- Adjacency in `G.splittingGraph` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelSplittingGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.splittingGraph.Adj
  | .inl u, .inl v => ‹DecidableRel G.Adj› u v
  | .inl u, .inr v => ‹DecidableRel G.Adj› u v
  | .inr u, .inl v => ‹DecidableRel G.Adj› u v
  | .inr _, .inr _ => isFalse id

@[simp, grind =]
theorem splittingGraph_adj_inl_inl {G : SimpleGraph V} {u v : V} :
    G.splittingGraph.Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem splittingGraph_adj_inl_inr {G : SimpleGraph V} {u v : V} :
    G.splittingGraph.Adj (.inl u) (.inr v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem splittingGraph_adj_inr_inl {G : SimpleGraph V} {u v : V} :
    G.splittingGraph.Adj (.inr u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp, grind =]
theorem splittingGraph_adj_inr_inr {G : SimpleGraph V} {u v : V} :
    G.splittingGraph.Adj (.inr u) (.inr v) ↔ False := Iff.rfl

/-- Every original vertex `Sum.inl u` in `G.splittingGraph` has degree `2 * G.degree u`. -/
theorem degree_splittingGraph_inl {G : SimpleGraph V} (u : V)
    [Fintype (G.splittingGraph.neighborSet (.inl u))] [Fintype (G.neighborSet u)] :
    G.splittingGraph.degree (.inl u) = 2 * G.degree u := by
  have hnb : G.splittingGraph.neighborFinset (.inl u) =
      (G.neighborFinset u).disjSum (G.neighborFinset u) := by
    ext (v | v) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, card_neighborFinset_eq_degree,
    two_mul]

/-- Every shadow vertex `Sum.inr u` in `G.splittingGraph` has degree `G.degree u`. -/
theorem degree_splittingGraph_inr {G : SimpleGraph V} (u : V)
    [Fintype (G.splittingGraph.neighborSet (.inr u))] [Fintype (G.neighborSet u)] :
    G.splittingGraph.degree (.inr u) = G.degree u := by
  have hnb : G.splittingGraph.neighborFinset (.inr u) =
      (G.neighborFinset u).disjSum ∅ := by
    ext (v | v) <;> simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, add_zero,
    card_neighborFinset_eq_degree]

/-- Over any semiring `R`, the adjacency matrix of `G.splittingGraph` has the $2 \times 2$ block
form $\begin{bmatrix} A(G) & A(G) \\ A(G) & 0 \end{bmatrix}$. -/
theorem adjMatrix_splittingGraph (G : SimpleGraph V) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] :
    G.splittingGraph.adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) (G.adjMatrix R) (G.adjMatrix R) 0 := by
  ext (u | u) (v | v) <;> simp [adjMatrix_apply]

/-- Over any semiring `R`, the degree matrix of `G.splittingGraph` has the $2 \times 2$ block
diagonal form $\mathrm{diag}(2 D(G), D(G))$. -/
theorem degMatrix_splittingGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] :
    G.splittingGraph.degMatrix R =
      Matrix.fromBlocks ((2 : R) • G.degMatrix R) 0 0 (G.degMatrix R) := by
  ext (u | u) (v | v)
  · by_cases huv : u = v
    · subst huv
      simp [degMatrix, degree_splittingGraph_inl]
    · simp [degMatrix, huv]
  · simp [degMatrix]
  · simp [degMatrix]
  · by_cases huv : u = v
    · subst huv
      simp [degMatrix, degree_splittingGraph_inr]
    · simp [degMatrix, huv]

end SplittingGraph

/-! ### 2. Vertex Isolation Equivalence and Vertex Coalescence (Gluing) -/

section VertexGlue

variable {V V₁ V₂ : Type*}

/-- Canonical equivalence isolating a distinguished vertex `u : V` as `Sum.inl ()` and placing the
remaining vertices `{x : V // x ≠ u}` in the right summand. -/
def vertexIsolateEquiv [DecidableEq V] (u : V) : V ≃ Unit ⊕ {x : V // x ≠ u} where
  toFun x := if hx : x = u then .inl () else .inr ⟨x, hx⟩
  invFun
    | .inl () => u
    | .inr x => x.1
  left_inv x := by
    by_cases hx : x = u
    · simp [hx]
    · simp [hx]
  right_inv
    | .inl () => by simp
    | .inr ⟨x, hx⟩ => by simp [hx]

/-- Definitional formula for the forward map of `SimpleGraph.vertexIsolateEquiv`. -/
theorem vertexIsolateEquiv_def [DecidableEq V] (u : V) (x : V) :
    vertexIsolateEquiv u x = if hx : x = u then .inl () else .inr ⟨x, hx⟩ := rfl

@[simp, grind =]
theorem vertexIsolateEquiv_apply_self [DecidableEq V] (u : V) :
    vertexIsolateEquiv u u = .inl () := by
  simp [vertexIsolateEquiv_def]

@[simp, grind =]
theorem vertexIsolateEquiv_apply_of_ne [DecidableEq V] {u x : V} (hx : x ≠ u) :
    vertexIsolateEquiv u x = .inr ⟨x, hx⟩ := by
  simp [vertexIsolateEquiv_def, hx]

@[simp, grind =]
theorem vertexIsolateEquiv_symm_apply_inl [DecidableEq V] (u : V) (a : Unit) :
    (vertexIsolateEquiv u).symm (.inl a) = u := rfl

@[simp, grind =]
theorem vertexIsolateEquiv_symm_apply_inr [DecidableEq V] (u : V) (x : {x : V // x ≠ u}) :
    (vertexIsolateEquiv u).symm (.inr x) = x.1 := rfl

/-- The *vertex coalescence* (or *vertex gluing*) `G.vertexGlue u H v` of `G : SimpleGraph V₁` at
`u : V₁` and `H : SimpleGraph V₂` at `v : V₂`, realized on `V₁ ⊕ {y : V₂ // y ≠ v}` with `Sum.inl u`
representing the identified vertex. -/
def vertexGlue (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂) :
    SimpleGraph (V₁ ⊕ {y : V₂ // y ≠ v}) where
  Adj
    | .inl x₁, .inl x₂ => G.Adj x₁ x₂
    | .inr y₁, .inr y₂ => H.Adj y₁.1 y₂.1
    | .inl x, .inr y => x = u ∧ H.Adj v y.1
    | .inr y, .inl x => x = u ∧ H.Adj v y.1
  symm.symm
    | .inl _, .inl _ => G.adj_symm
    | .inr _, .inr _ => H.adj_symm
    | .inl _, .inr _ => id
    | .inr _, .inl _ => id
  loopless.irrefl
    | .inl x => G.loopless.irrefl x
    | .inr y => H.loopless.irrefl y.1

/-- Definitional unfolding of adjacency in `SimpleGraph.vertexGlue`. -/
theorem vertexGlue_def (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂) :
    (G.vertexGlue u H v).Adj = fun a b ↦ match a, b with
      | .inl x₁, .inl x₂ => G.Adj x₁ x₂
      | .inr y₁, .inr y₂ => H.Adj y₁.1 y₂.1
      | .inl x, .inr y => x = u ∧ H.Adj v y.1
      | .inr y, .inl x => x = u ∧ H.Adj v y.1 := rfl

/-- Adjacency in `G.vertexGlue u H v` is decidable when equality on `V₁` and adjacencies in `G`
and `H` are decidable. -/
instance instDecidableRelVertexGlueAdj [DecidableEq V₁]
    (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    DecidableRel (G.vertexGlue u H v).Adj
  | .inl x₁, .inl x₂ => ‹DecidableRel G.Adj› x₁ x₂
  | .inr y₁, .inr y₂ => ‹DecidableRel H.Adj› y₁.1 y₂.1
  | .inl x, .inr y => inferInstanceAs (Decidable (x = u ∧ H.Adj v y.1))
  | .inr y, .inl x => inferInstanceAs (Decidable (x = u ∧ H.Adj v y.1))

@[simp, grind =]
theorem vertexGlue_adj_inl_inl {G : SimpleGraph V₁} {u : V₁} {H : SimpleGraph V₂} {v : V₂}
    {x₁ x₂ : V₁} :
    (G.vertexGlue u H v).Adj (.inl x₁) (.inl x₂) ↔ G.Adj x₁ x₂ := Iff.rfl

@[simp, grind =]
theorem vertexGlue_adj_inr_inr {G : SimpleGraph V₁} {u : V₁} {H : SimpleGraph V₂} {v : V₂}
    {y₁ y₂ : {y : V₂ // y ≠ v}} :
    (G.vertexGlue u H v).Adj (.inr y₁) (.inr y₂) ↔ H.Adj y₁.1 y₂.1 := Iff.rfl

@[simp, grind =]
theorem vertexGlue_adj_inl_inr {G : SimpleGraph V₁} {u : V₁} {H : SimpleGraph V₂} {v : V₂}
    {x : V₁} {y : {y : V₂ // y ≠ v}} :
    (G.vertexGlue u H v).Adj (.inl x) (.inr y) ↔ x = u ∧ H.Adj v y.1 := Iff.rfl

@[simp, grind =]
theorem vertexGlue_adj_inr_inl {G : SimpleGraph V₁} {u : V₁} {H : SimpleGraph V₂} {v : V₂}
    {y : {y : V₂ // y ≠ v}} {x : V₁} :
    (G.vertexGlue u H v).Adj (.inr y) (.inl x) ↔ x = u ∧ H.Adj v y.1 := Iff.rfl

/-- Canonical equivalence decomposing the vertex type `V₁ ⊕ {y : V₂ // y ≠ v}` of
`G.vertexGlue u H v` into the identified vertex `Unit` and the disjoint union
`{x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v}` of the two deleted vertex sets. -/
def vertexGlueDecompEquiv [DecidableEq V₁] (u : V₁) (v : V₂) :
    (V₁ ⊕ {y : V₂ // y ≠ v}) ≃ Unit ⊕ ({x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v}) where
  toFun
    | .inl x => if hx : x = u then .inl () else .inr (.inl ⟨x, hx⟩)
    | .inr y => .inr (.inr y)
  invFun
    | .inl () => .inl u
    | .inr (.inl x) => .inl x.1
    | .inr (.inr y) => .inr y
  left_inv
    | .inl x => by
      by_cases hx : x = u
      · simp [hx]
      · simp [hx]
    | .inr _ => rfl
  right_inv
    | .inl () => by simp
    | .inr (.inl ⟨x, hx⟩) => by simp [hx]
    | .inr (.inr _) => rfl

/-- Definitional formula for the forward map of `SimpleGraph.vertexGlueDecompEquiv`. -/
theorem vertexGlueDecompEquiv_def [DecidableEq V₁] (u : V₁) (v : V₂)
    (a : V₁ ⊕ {y : V₂ // y ≠ v}) :
    vertexGlueDecompEquiv u v a = match a with
      | .inl x => if hx : x = u then .inl () else .inr (.inl ⟨x, hx⟩)
      | .inr y => .inr (.inr y) := rfl

@[simp, grind =]
theorem vertexGlueDecompEquiv_apply_inl_self [DecidableEq V₁] (u : V₁) (v : V₂) :
    vertexGlueDecompEquiv u v (.inl u) = .inl () := by
  simp [vertexGlueDecompEquiv_def]

@[simp, grind =]
theorem vertexGlueDecompEquiv_apply_inl_of_ne [DecidableEq V₁] {u x : V₁} (hx : x ≠ u) (v : V₂) :
    vertexGlueDecompEquiv u v (.inl x) = .inr (.inl ⟨x, hx⟩) := by
  simp [vertexGlueDecompEquiv_def, hx]

@[simp, grind =]
theorem vertexGlueDecompEquiv_apply_inr [DecidableEq V₁] (u : V₁) {v : V₂}
    (y : {y : V₂ // y ≠ v}) :
    vertexGlueDecompEquiv u v (.inr y) = .inr (.inr y) := rfl

@[simp, grind =]
theorem vertexGlueDecompEquiv_symm_apply_inl [DecidableEq V₁] (u : V₁) (v : V₂) (a : Unit) :
    (vertexGlueDecompEquiv u v).symm (.inl a) = .inl u := rfl

@[simp, grind =]
theorem vertexGlueDecompEquiv_symm_apply_inr_inl [DecidableEq V₁] (u : V₁) (v : V₂)
    (x : {x : V₁ // x ≠ u}) :
    (vertexGlueDecompEquiv u v).symm (.inr (.inl x)) = .inl x.1 := rfl

@[simp, grind =]
theorem vertexGlueDecompEquiv_symm_apply_inr_inr [DecidableEq V₁] (u : V₁) {v : V₂}
    (y : {y : V₂ // y ≠ v}) :
    (vertexGlueDecompEquiv u v).symm (.inr (.inr y)) = .inr y := rfl

/-- The glued vertex `Sum.inl u` in `G.vertexGlue u H v` has degree `G.degree u + H.degree v`. -/
theorem degree_vertexGlue_inl_self [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.vertexGlue u H v).degree (.inl u) = G.degree u + H.degree v := by
  let S : Finset {y : V₂ // y ≠ v} := Finset.univ.filter fun y ↦ H.Adj v y.1
  have hnb : (G.vertexGlue u H v).neighborFinset (.inl u) =
      (G.neighborFinset u).disjSum S := by
    ext (x | y) <;> simp [S]
  have hcardS : S.card = H.degree v := by
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
    · intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact (mem_neighborFinset H v y.1).mpr hy
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro w hw
      have hvw : H.Adj v w := (mem_neighborFinset H v w).mp hw
      refine ⟨⟨w, (H.ne_of_adj hvw).symm⟩, ?_, rfl⟩
      simp [S, hvw]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, card_neighborFinset_eq_degree,
    hcardS]

/-- Every non-glued left vertex `Sum.inl x` (`x ≠ u`) in `G.vertexGlue u H v` retains its original
degree `G.degree x`. -/
theorem degree_vertexGlue_inl_of_ne [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) {u x : V₁} (hx : x ≠ u) (H : SimpleGraph V₂) (v : V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.vertexGlue u H v).degree (.inl x) = G.degree x := by
  have hnb : (G.vertexGlue u H v).neighborFinset (.inl x) = (G.neighborFinset x).disjSum ∅ := by
    ext (x' | y) <;> simp [hx]
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_disjSum, Finset.card_empty, add_zero,
    card_neighborFinset_eq_degree]

/-- Every right vertex `Sum.inr y` (`y.1 ≠ v`) in `G.vertexGlue u H v` retains its original degree
`H.degree y.1`. -/
theorem degree_vertexGlue_inr [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂) (y : {y : V₂ // y ≠ v})
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.vertexGlue u H v).degree (.inr y) = H.degree y.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun (a : V₁ ⊕ {z : V₂ // z ≠ v}) _ ↦ match a with
      | .inl _ => v
      | .inr z => z.1) ?_ ?_ ?_
  · rintro (x | z) ha
    · simp only [mem_neighborFinset, vertexGlue_adj_inr_inl] at ha
      exact (mem_neighborFinset H y.1 v).mpr ha.2.symm
    · simp only [mem_neighborFinset, vertexGlue_adj_inr_inr] at ha
      exact (mem_neighborFinset H y.1 z.1).mpr ha
  · rintro (x₁ | z₁) ha₁ (x₂ | z₂) ha₂ heq
    · simp only [mem_neighborFinset, vertexGlue_adj_inr_inl] at ha₁ ha₂
      rw [ha₁.1, ha₂.1]
    · exact absurd heq.symm z₂.2
    · exact absurd heq z₁.2
    · exact congrArg Sum.inr (Subtype.ext heq)
  · intro w hw
    have hyw : H.Adj y.1 w := (mem_neighborFinset H y.1 w).mp hw
    by_cases hwv : w = v
    · subst hwv
      exact ⟨.inl u, by simp [hyw.symm], rfl⟩
    · exact ⟨.inr ⟨w, hwv⟩, by simp [hyw], rfl⟩

/-- Over any semiring `R`, reindexing the adjacency matrix of `G` along `vertexIsolateEquiv u`
yields the $1 \times 1$-bordered block matrix with top-left block `0`, border row and column
`A(G)_{u,·}`, and bottom-right principal submatrix `A(G)[\neq u, \neq u]`. -/
theorem reindex_vertexIsolateEquiv_adjMatrix [DecidableEq V₁]
    (G : SimpleGraph V₁) (u : V₁) (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    (G.adjMatrix R).reindex (vertexIsolateEquiv u) (vertexIsolateEquiv u) =
      Matrix.fromBlocks
        (0 : Matrix Unit Unit R)
        (Matrix.replicateRow Unit (fun x : {x : V₁ // x ≠ u} ↦ G.adjMatrix R u x.1))
        (Matrix.replicateCol Unit (fun x : {x : V₁ // x ≠ u} ↦ G.adjMatrix R u x.1))
        ((G.adjMatrix R).submatrix Subtype.val Subtype.val) := by
  ext (⟨⟩ | x₁) (⟨⟩ | x₂)
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply, G.adj_comm]
  · simp [adjMatrix_apply]

/-- Over any semiring `R`, reindexing the degree matrix of `G` along `vertexIsolateEquiv u` yields
the $1 \times 1$-bordered diagonal matrix with top-left entry `d_G(u)` and bottom-right principal
submatrix `D(G)[\neq u, \neq u]`. -/
theorem reindex_vertexIsolateEquiv_degMatrix [Fintype V₁] [DecidableEq V₁]
    (G : SimpleGraph V₁) (u : V₁) (R : Type*) [Semiring R] [DecidableRel G.Adj] :
    (G.degMatrix R).reindex (vertexIsolateEquiv u) (vertexIsolateEquiv u) =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ (G.degree u : R))
        (0 : Matrix Unit {x : V₁ // x ≠ u} R)
        (0 : Matrix {x : V₁ // x ≠ u} Unit R)
        ((G.degMatrix R).submatrix Subtype.val Subtype.val) := by
  ext (⟨⟩ | x₁) (⟨⟩ | x₂)
  · simp [degMatrix]
  · simp [degMatrix, x₂.2.symm]
  · simp [degMatrix, x₁.2]
  · by_cases h : x₁ = x₂
    · subst h; simp [degMatrix]
    · have hval : x₁.1 ≠ x₂.1 := fun hv ↦ h (Subtype.ext hv)
      simp [degMatrix, hval]

/-- Over any semiring `R`, reindexing the adjacency matrix of `G.vertexGlue u H v` along
`vertexGlueDecompEquiv u v` yields the $1 \times 1$-bordered two-block-diagonal adjacency matrix
with top-left block `0`, border row and column `(A(G)_{u,·}, A(H)_{v,·})`, and diagonal principal
submatrices `A(G)[\neq u, \neq u]` and `A(H)[\neq v, \neq v]`. -/
theorem reindex_vertexGlueDecompEquiv_adjMatrix [DecidableEq V₁]
    (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G.vertexGlue u H v).adjMatrix R).reindex
        (vertexGlueDecompEquiv u v) (vertexGlueDecompEquiv u v) =
      Matrix.fromBlocks
        (0 : Matrix Unit Unit R)
        (Matrix.replicateRow Unit
          (Sum.elim (fun x : {x : V₁ // x ≠ u} ↦ G.adjMatrix R u x.1)
            (fun y : {y : V₂ // y ≠ v} ↦ H.adjMatrix R v y.1)))
        (Matrix.replicateCol Unit
          (Sum.elim (fun x : {x : V₁ // x ≠ u} ↦ G.adjMatrix R u x.1)
            (fun y : {y : V₂ // y ≠ v} ↦ H.adjMatrix R v y.1)))
        (Matrix.fromBlocks
          ((G.adjMatrix R).submatrix Subtype.val Subtype.val)
          (0 : Matrix {x : V₁ // x ≠ u} {y : V₂ // y ≠ v} R)
          (0 : Matrix {y : V₂ // y ≠ v} {x : V₁ // x ≠ u} R)
          ((H.adjMatrix R).submatrix Subtype.val Subtype.val)) := by
  ext (⟨⟩ | x₁ | y₁) (⟨⟩ | x₂ | y₂)
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply, G.adj_comm]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply, x₁.2]
  · simp [adjMatrix_apply]
  · simp [adjMatrix_apply, x₂.2]
  · simp [adjMatrix_apply]

/-- Over any semiring `R`, reindexing the degree matrix of `G.vertexGlue u H v` along
`vertexGlueDecompEquiv u v` yields the $1 \times 1$-bordered diagonal matrix with top-left entry
`d_G(u) + d_H(v)` and diagonal principal submatrices `D(G)[\neq u, \neq u]` and
`D(H)[\neq v, \neq v]`. -/
theorem reindex_vertexGlueDecompEquiv_degMatrix [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (u : V₁) (H : SimpleGraph V₂) (v : V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ((G.vertexGlue u H v).degMatrix R).reindex
        (vertexGlueDecompEquiv u v) (vertexGlueDecompEquiv u v) =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Unit ↦ (G.degree u : R) + (H.degree v : R))
        (0 : Matrix Unit ({x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v}) R)
        (0 : Matrix ({x : V₁ // x ≠ u} ⊕ {y : V₂ // y ≠ v}) Unit R)
        (Matrix.fromBlocks
          ((G.degMatrix R).submatrix Subtype.val Subtype.val)
          (0 : Matrix {x : V₁ // x ≠ u} {y : V₂ // y ≠ v} R)
          (0 : Matrix {y : V₂ // y ≠ v} {x : V₁ // x ≠ u} R)
          ((H.degMatrix R).submatrix Subtype.val Subtype.val)) := by
  ext (⟨⟩ | x₁ | y₁) (⟨⟩ | x₂ | y₂)
  · simp [degMatrix, degree_vertexGlue_inl_self]
  · simp [degMatrix, x₂.2.symm]
  · simp [degMatrix]
  · simp [degMatrix, x₁.2]
  · by_cases h : x₁ = x₂
    · subst h
      simp [degMatrix, degree_vertexGlue_inl_of_ne G x₁.2 H v]
    · have hval : x₁.1 ≠ x₂.1 := fun hv ↦ h (Subtype.ext hv)
      simp [degMatrix, hval]
  · simp [degMatrix]
  · simp [degMatrix]
  · simp [degMatrix]
  · by_cases h : y₁ = y₂
    · subst h
      simp [degMatrix, degree_vertexGlue_inr]
    · have hval : y₁.1 ≠ y₂.1 := fun hv ↦ h (Subtype.ext hv)
      simp [degMatrix, h, hval]

end VertexGlue

/-! ### 3. Adjacency and Degree Matrices of Disjoint Unions and Complete Joins -/

section SumAndJoinMatrices

variable {V₁ V₂ : Type*}

/-- Over any semiring `R`, the adjacency matrix of the disjoint union `G ⊕g H` is block-diagonal
$\mathrm{diag}(A(G), A(H))$. -/
theorem adjMatrix_sum_eq_fromBlocks (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*)
    [Semiring R] [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).adjMatrix R = Matrix.fromBlocks (G.adjMatrix R) 0 0 (H.adjMatrix R) := by
  ext (u₁ | v₁) (u₂ | v₂) <;> simp [adjMatrix_apply]

/-- Over any semiring `R`, the degree matrix of the disjoint union `G ⊕g H` is block-diagonal
$\mathrm{diag}(D(G), D(H))$. -/
theorem degMatrix_sum [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊕g H).degMatrix R = Matrix.fromBlocks (G.degMatrix R) 0 0 (H.degMatrix R) := by
  ext (u₁ | v₁) (u₂ | v₂)
  · by_cases h : u₁ = u₂
    · subst h; simp [degMatrix, degree_sum_inl]
    · simp [degMatrix, h]
  · simp [degMatrix]
  · simp [degMatrix]
  · by_cases h : v₁ = v₂
    · subst h; simp [degMatrix, degree_sum_inr]
    · simp [degMatrix, h]

/-- Over any semiring `R`, the adjacency matrix of the complete join `G.join H` has the $2 \times 2$
block form $\begin{bmatrix} A(G) & J \\ J & A(H) \end{bmatrix}$ where $J$ is the all-ones matrix.
-/
theorem adjMatrix_join (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.join H).adjMatrix R =
      Matrix.fromBlocks (G.adjMatrix R) (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ 1) (H.adjMatrix R) := by
  ext (u₁ | v₁) (u₂ | v₂) <;> simp [adjMatrix_apply]

/-- Over any semiring `R`, the degree matrix of the complete join `G.join H` is the block-diagonal
matrix $\mathrm{diag}(D(G) + |V_2| I_{V_1}, D(H) + |V_1| I_{V_2})$. -/
theorem degMatrix_join [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.join H).degMatrix R =
      Matrix.fromBlocks
        (G.degMatrix R + (Fintype.card V₂ : R) • 1) 0
        0 (H.degMatrix R + (Fintype.card V₁ : R) • 1) := by
  ext (u₁ | v₁) (u₂ | v₂)
  · by_cases h : u₁ = u₂
    · subst h; simp [degMatrix, degree_join_inl]
    · simp [degMatrix, h]
  · simp [degMatrix]
  · simp [degMatrix]
  · by_cases h : v₁ = v₂
    · subst h; simp [degMatrix, degree_join_inr]
    · simp [degMatrix, h]

end SumAndJoinMatrices

/-! ### 4. Degrees, Adjacency Matrices, and Degree Matrices of Graph Products -/

section ProductMatrices

variable {V₁ V₂ : Type*}

/-- Over any semiring `R`, the degree matrix of the Cartesian (box) product `G □ H` equals the
Kronecker sum `D(G) ⊗ I + I ⊗ D(H)`. -/
theorem degMatrix_boxProd [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G □ H).degMatrix R =
      (G.degMatrix R) ⊗ₖ (1 : Matrix V₂ V₂ R) + (1 : Matrix V₁ V₁ R) ⊗ₖ (H.degMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv
    simp [degMatrix, degree_boxProd]
  · simp [degMatrix, hu, hv]
  · simp [degMatrix, hu, hv]
  · simp [degMatrix, hu, hv]

/-- Every vertex `(u, v)` in the direct (tensor) product `G.tensorProd H` has degree
`G.degree u * H.degree v`. -/
theorem degree_tensorProd (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype ((G.tensorProd H).neighborSet (u, v))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)] :
    (G.tensorProd H).degree (u, v) = G.degree u * H.degree v := by
  have hnb : (G.tensorProd H).neighborFinset (u, v) =
      G.neighborFinset u ×ˢ H.neighborFinset v := by
    ext ⟨u', v'⟩
    simp
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_product,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- Over any semiring `R`, the adjacency matrix of the direct (tensor) product `G.tensorProd H`
equals the Kronecker product `A(G) ⊗ A(H)`. -/
theorem adjMatrix_tensorProd (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.tensorProd H).adjMatrix R = (G.adjMatrix R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hG : G.Adj u₁ u₂ <;> by_cases hH : H.Adj v₁ v₂ <;> simp [adjMatrix_apply, hG, hH]

/-- Over any semiring `R`, the degree matrix of the direct (tensor) product `G.tensorProd H` equals
the Kronecker product `D(G) ⊗ D(H)`. -/
theorem degMatrix_tensorProd [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G.tensorProd H).degMatrix R = (G.degMatrix R) ⊗ₖ (H.degMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv
    simp [degMatrix, degree_tensorProd]
  · simp [degMatrix, hu, hv]
  · simp [degMatrix, hu, hv]
  · simp [degMatrix, hu, hv]

/-- Every vertex `(u, v)` in the strong product `G ⊠ H` has degree
`G.degree u * H.degree v + G.degree u + H.degree v`. -/
theorem degree_strongProd (G : SimpleGraph V₁) (H : SimpleGraph V₂) (u : V₁) (v : V₂)
    [Fintype ((G ⊠ H).neighborSet (u, v))]
    [Fintype (G.neighborSet u)] [Fintype (H.neighborSet v)] :
    (G ⊠ H).degree (u, v) = G.degree u * H.degree v + G.degree u + H.degree v := by
  classical
  have hdisj₁ : Disjoint (G.neighborFinset u ×ˢ H.neighborFinset v)
      (G.neighborFinset u ×ˢ {v}) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_product, mem_neighborFinset, Finset.mem_singleton] at hp₁ hp₂
    exact H.loopless.irrefl v (hp₂.2 ▸ hp₁.2)
  have hdisj₂ : Disjoint ((G.neighborFinset u ×ˢ H.neighborFinset v) ∪
      (G.neighborFinset u ×ˢ {v})) ({u} ×ˢ H.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_union, Finset.mem_product, mem_neighborFinset,
      Finset.mem_singleton] at hp₁ hp₂
    rcases hp₁ with ⟨hG, _⟩ | ⟨hG, _⟩ <;> exact G.loopless.irrefl u (hp₂.1 ▸ hG)
  have hnb : (G ⊠ H).neighborFinset (u, v) =
      ((G.neighborFinset u ×ˢ H.neighborFinset v) ∪ (G.neighborFinset u ×ˢ {v})) ∪
        ({u} ×ˢ H.neighborFinset v) := by
    ext ⟨u', v'⟩
    simp only [mem_neighborFinset, strongProd_adj_iff_three_cases, Finset.mem_union,
      Finset.mem_product, Finset.mem_singleton]
    tauto
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_union_of_disjoint hdisj₂,
    Finset.card_union_of_disjoint hdisj₁, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one, one_mul,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]

/-- Over any semiring `R`, the adjacency matrix of the strong product `G ⊠ H` equals
`A(G) ⊗ A(H) + A(G) ⊗ I + I ⊗ A(H)`. -/
theorem adjMatrix_strongProd [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).adjMatrix R =
      (G.adjMatrix R) ⊗ₖ (H.adjMatrix R) +
        (G.adjMatrix R) ⊗ₖ (1 : Matrix V₂ V₂ R) +
        (1 : Matrix V₁ V₁ R) ⊗ₖ (H.adjMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  simp only [adjMatrix_apply, strongProd_adj_iff_three_cases, Matrix.add_apply,
    Matrix.kronecker_apply, Matrix.one_apply]
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv; simp
  · subst hu
    by_cases hH : H.Adj v₁ v₂ <;> simp [hv, hH]
  · subst hv
    by_cases hG : G.Adj u₁ u₂ <;> simp [hu, hG]
  · by_cases hG : G.Adj u₁ u₂ <;> by_cases hH : H.Adj v₁ v₂ <;> simp [hu, hv, hG, hH]

/-- Over any semiring `R`, the adjacency matrix of the strong product `G ⊠ H` is the sum of the
adjacency matrices of `G □ H` and `G.tensorProd H`. -/
theorem adjMatrix_strongProd_eq_add [DecidableEq V₁] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).adjMatrix R = (G □ H).adjMatrix R + (G.tensorProd H).adjMatrix R := by
  rw [adjMatrix_strongProd, adjMatrix_boxProd, Matrix.kroneckerSum_def, adjMatrix_tensorProd]
  abel

/-- Over any semiring `R`, the degree matrix of the strong product `G ⊠ H` equals
`D(G) ⊗ D(H) + D(G) ⊗ I + I ⊗ D(H)`. -/
theorem degMatrix_strongProd [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).degMatrix R =
      (G.degMatrix R) ⊗ₖ (H.degMatrix R) +
        (G.degMatrix R) ⊗ₖ (1 : Matrix V₂ V₂ R) +
        (1 : Matrix V₁ V₁ R) ⊗ₖ (H.degMatrix R) := by
  ext ⟨u₁, v₁⟩ ⟨u₂, v₂⟩
  by_cases hu : u₁ = u₂ <;> by_cases hv : v₁ = v₂
  · subst hu hv
    simp [degMatrix, degree_strongProd]
  · simp [degMatrix, hu, hv]
  · simp [degMatrix, hu, hv]
  · simp [degMatrix, hu, hv]

/-- Over any semiring `R`, the degree matrix of the strong product `G ⊠ H` is the sum of the degree
matrices of `G □ H` and `G.tensorProd H`. -/
theorem degMatrix_strongProd_eq_add [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂) (R : Type*) [Semiring R]
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    (G ⊠ H).degMatrix R = (G □ H).degMatrix R + (G.tensorProd H).degMatrix R := by
  rw [degMatrix_strongProd, degMatrix_boxProd, degMatrix_tensorProd]
  abel

end ProductMatrices

/-! ### 5. Concrete Nontriviality Witnesses -/

section Witnesses

/-- Concrete nontriviality witness for `SimpleGraph.splittingGraph` on the complete graph `K_2`
(`⊤ : SimpleGraph (Fin 2)`): original vertices have degree `2`, shadow vertices have degree `1`,
and shadow vertices are mutually non-adjacent while adjacent to the opposite original vertex. -/
theorem splittingGraph_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    G.splittingGraph.Adj (.inl 0) (.inr 1) ∧
    ¬ G.splittingGraph.Adj (.inr 0) (.inr 1) ∧
    G.splittingGraph.degree (.inl 0) = 2 ∧
    G.splittingGraph.degree (.inr 0) = 1 ∧
    G.splittingGraph.adjMatrix ℤ (.inl 0) (.inr 1) = 1 ∧
    G.splittingGraph.degMatrix ℤ (.inl 0) (.inl 0) = 2 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
  · rw [degree_splittingGraph_inl]; decide
  · rw [degree_splittingGraph_inr]; decide
  · rw [adjMatrix_splittingGraph]; decide
  · rw [degMatrix_splittingGraph]; decide

/-- Concrete nontriviality witness for `SimpleGraph.vertexGlue` gluing `K_2` at `0` to `K_3` at `0`:
the glued vertex has degree `1 + 2 = 3`, non-glued vertices in `K_2` and `K_3` keep degrees `1` and
`2`, and cross-edges occur only from the glued vertex `Sum.inl 0`. -/
theorem vertexGlue_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : SimpleGraph (Fin 3) := ⊤
    let y₁ : {y : Fin 3 // y ≠ 0} := ⟨1, by decide⟩
    (G.vertexGlue 0 H 0).Adj (.inl 0) (.inr y₁) ∧
    ¬ (G.vertexGlue 0 H 0).Adj (.inl 1) (.inr y₁) ∧
    (G.vertexGlue 0 H 0).degree (.inl 0) = 3 ∧
    (G.vertexGlue 0 H 0).degree (.inl 1) = 1 ∧
    (G.vertexGlue 0 H 0).degree (.inr y₁) = 2 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [degree_vertexGlue_inl_self]; decide
  · rw [degree_vertexGlue_inl_of_ne _ (by decide : (1 : Fin 2) ≠ 0)]; decide
  · rw [degree_vertexGlue_inr]; decide

/-- Concrete nontriviality witness for `SimpleGraph.tensorProd` of `K_2` and `K_3`: `(0, 0)` is
adjacent to `(1, 1)` but not `(0, 1)`, has degree `1 * 2 = 2`, and its adjacency/degree matrix
entries agree with the Kronecker product formulas. -/
theorem tensorProd_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : SimpleGraph (Fin 3) := ⊤
    (G.tensorProd H).Adj (0, 0) (1, 1) ∧
    ¬ (G.tensorProd H).Adj (0, 0) (0, 1) ∧
    (G.tensorProd H).degree (0, 0) = 2 ∧
    (G.tensorProd H).adjMatrix ℤ (0, 0) (1, 1) = 1 ∧
    (G.tensorProd H).degMatrix ℤ (0, 0) (0, 0) = 2 := by
  dsimp only
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · rw [degree_tensorProd]; decide
  · rw [adjMatrix_tensorProd]; decide
  · rw [degMatrix_tensorProd]; decide

/-- Concrete nontriviality witness for `PaperLib.GrundyDomination.strongProd` of `K_2` and `K_3`:
`(0, 0)` is adjacent to `(0, 1)` and `(1, 1)` (while non-adjacent to itself), has degree
`1 * 2 + 1 + 2 = 5`, and its adjacency/degree matrix entries agree with the strong-product
Kronecker formulas. -/
theorem strongProd_fin_two_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let H : SimpleGraph (Fin 3) := ⊤
    (G ⊠ H).Adj (0, 0) (0, 1) ∧
    (G ⊠ H).Adj (0, 0) (1, 1) ∧
    ¬ (G ⊠ H).Adj (0, 0) (0, 0) ∧
    (G ⊠ H).degree (0, 0) = 5 ∧
    (G ⊠ H).adjMatrix ℤ (0, 0) (1, 1) = 1 ∧
    (G ⊠ H).degMatrix ℤ (0, 0) (0, 0) = 5 := by
  dsimp only
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [degree_strongProd]; decide
  · rw [adjMatrix_strongProd]; decide
  · rw [degMatrix_strongProd]; decide

end Witnesses

end SimpleGraph
