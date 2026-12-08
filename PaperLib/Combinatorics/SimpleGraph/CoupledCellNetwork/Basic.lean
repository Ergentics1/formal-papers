/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Coupled Cell Networks, Admissible Maps, and Synchrony Subspaces

Foundational theory of coupled cell networks in the formalism of Stewart, Golubitsky, and Pivato
(2003) and Golubitsky, Stewart, and Török (2005): directed loopless cell networks with cell and
edge equivalence relations, bidirectedness and adjacency matrices, input sets and input-type
preserving bijections, homogeneous and regular networks, admissible maps, polydiagonal subspaces,
balanced equivalence relations, and the Stewart–Golubitsky–Török characterization of synchrony
subspaces under standard Lean axioms.

## Main declarations

- **Networks, edges, bidirectedness, and adjacency matrices**: `SimpleGraph.CoupledCellNetwork`,
  `SimpleGraph.CoupledCellNetwork.Edge`, `SimpleGraph.CoupledCellNetwork.Edge.tail`,
  `SimpleGraph.CoupledCellNetwork.Edge.head`, `SimpleGraph.CoupledCellNetwork.IsBidirected`,
  `SimpleGraph.CoupledCellNetwork.toSimpleGraph`, `SimpleGraph.CoupledCellNetwork.adjMatrix`,
  `SimpleGraph.CoupledCellNetwork.weightedAdjMatrix`,
  `SimpleGraph.CoupledCellNetwork.totalAdjMatrix`.
- **Input sets, input bijections, homogeneous and regular networks**:
  `SimpleGraph.CoupledCellNetwork.InputSet`, `SimpleGraph.CoupledCellNetwork.inputSetEquiv`,
  `SimpleGraph.CoupledCellNetwork.InputEquiv`, `SimpleGraph.CoupledCellNetwork.inputEquivRel`,
  `SimpleGraph.CoupledCellNetwork.IsHomogeneous`, `SimpleGraph.CoupledCellNetwork.IsRegular`,
  `SimpleGraph.CoupledCellNetwork.IsHomogeneous.exists_inputEquiv_eq_of_edgeRel`,
  `SimpleGraph.CoupledCellNetwork.ofSimpleGraph`, `SimpleGraph.CoupledCellNetwork.ofEdgeColoring`.
- **Admissible maps**: `SimpleGraph.CoupledCellNetwork.IsAdmissible`,
  `SimpleGraph.CoupledCellNetwork.isAdmissible_iff_exists_component`,
  `SimpleGraph.CoupledCellNetwork.admissibleSubmodule`,
  `SimpleGraph.CoupledCellNetwork.isAdmissible_adjMatrix_mulVec`,
  `SimpleGraph.CoupledCellNetwork.isAdmissible_totalAdjMatrix_mulVec`.
- **Polydiagonals, balanced relations, and synchrony subspaces**:
  `SimpleGraph.CoupledCellNetwork.polydiagonal`,
  `SimpleGraph.CoupledCellNetwork.polydiagonalSubmodule`,
  `SimpleGraph.CoupledCellNetwork.IsBalanced`,
  `SimpleGraph.CoupledCellNetwork.IsRobustlyPolysynchronous`,
  `SimpleGraph.CoupledCellNetwork.IsSynchronySubspace`,
  `SimpleGraph.CoupledCellNetwork.isBalanced_iff_adjMatrix_invariant`,
  `SimpleGraph.CoupledCellNetwork.isBalanced_iff_isRobustlyPolysynchronous`,
  `SimpleGraph.CoupledCellNetwork.isBalanced_ofEdgeColoring_iff`,
  `SimpleGraph.CoupledCellNetwork.isHomogeneous_ofEdgeColoring_iff`.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-- A coupled cell network on cell type `C`, consisting of a loopless directed edge relation,
equivalence relations on cells and edges, and endpoint compatibility of edge equivalence. -/
structure CoupledCellNetwork (C : Type u) where
  /-- Directed edge relation `edge c d` representing an arrow from tail `c` to head `d`. -/
  edge : C → C → Prop
  /-- Networks contain no self-loops `(c, c)`. -/
  loopless : ∀ c, ¬ edge c c
  /-- Equivalence relation on the set of cells. -/
  cellRel : Setoid C
  /-- Equivalence relation on the set of directed edges. -/
  edgeRel : Setoid {e : C × C // edge e.1 e.2}
  /-- Equivalent edges have equivalent tails and equivalent heads. -/
  compat : ∀ e₁ e₂, edgeRel.r e₁ e₂ → cellRel.r e₁.1.1 e₂.1.1 ∧ cellRel.r e₁.1.2 e₂.1.2

namespace CoupledCellNetwork

section NetworkBasics

variable {C : Type u}

/-- Extensionality for coupled cell networks with equal edge, cell, and edge-type relations. -/
@[ext]
theorem ext {G₁ G₂ : CoupledCellNetwork C}
    (hedge : ∀ c d, G₁.edge c d ↔ G₂.edge c d) (hcell : ∀ c d, G₁.cellRel.r c d ↔ G₂.cellRel.r c d)
    (hedgerel : ∀ (c₁ d₁ c₂ d₂ : C) (h₁ : G₁.edge c₁ d₁) (h₂ : G₁.edge c₂ d₂)
      (h₁' : G₂.edge c₁ d₁) (h₂' : G₂.edge c₂ d₂),
      G₁.edgeRel.r ⟨(c₁, d₁), h₁⟩ ⟨(c₂, d₂), h₂⟩ ↔
      G₂.edgeRel.r ⟨(c₁, d₁), h₁'⟩ ⟨(c₂, d₂), h₂'⟩) : G₁ = G₂ := by
  have he : G₁.edge = G₂.edge := funext fun c ↦ funext fun d ↦ propext (hedge c d)
  have hc : G₁.cellRel = G₂.cellRel := Setoid.ext fun c d ↦ hcell c d
  rcases G₁ with ⟨_, _, _, _, _⟩; rcases G₂ with ⟨_, _, _, _, _⟩
  dsimp only at he hc; subst he hc; congr 1
  exact Setoid.ext fun ⟨⟨a₁, b₁⟩, h₁⟩ ⟨⟨a₂, b₂⟩, h₂⟩ ↦ hedgerel a₁ b₁ a₂ b₂ h₁ h₂ h₁ h₂

/-- The subtype of directed edges `(c, d)` of a coupled cell network `G`. -/
abbrev Edge (G : CoupledCellNetwork C) := {e : C × C // G.edge e.1 e.2}

/-- The tail (source cell) of a directed edge `e`. -/
def Edge.tail {G : CoupledCellNetwork C} (e : G.Edge) : C := e.1.1

/-- The head (target cell) of a directed edge `e`. -/
def Edge.head {G : CoupledCellNetwork C} (e : G.Edge) : C := e.1.2

theorem Edge.tail_def {G : CoupledCellNetwork C} (e : G.Edge) : e.tail = e.1.1 := rfl

theorem Edge.head_def {G : CoupledCellNetwork C} (e : G.Edge) : e.head = e.1.2 := rfl

@[simp, grind =]
theorem Edge.tail_mk {G : CoupledCellNetwork C} (c d : C) (h : G.edge c d) :
    Edge.tail (G := G) ⟨(c, d), h⟩ = c := rfl

@[simp, grind =]
theorem Edge.head_mk {G : CoupledCellNetwork C} (c d : C) (h : G.edge c d) :
    Edge.head (G := G) ⟨(c, d), h⟩ = d := rfl

/-- Two edges are equal when their tails and heads coincide. -/
@[ext]
theorem Edge.ext {G : CoupledCellNetwork C} {e₁ e₂ : G.Edge}
    (ht : e₁.tail = e₂.tail) (hh : e₁.head = e₂.head) : e₁ = e₂ :=
  Subtype.ext (Prod.ext (by simpa [Edge.tail_def] using ht) (by simpa [Edge.head_def] using hh))

/-- The tail and head of any edge are distinct by looplessness. -/
theorem Edge.tail_ne_head {G : CoupledCellNetwork C} (e : G.Edge) : e.tail ≠ e.head := by
  intro h; rw [Edge.tail_def, Edge.head_def] at h; exact G.loopless e.1.2 (h ▸ e.2)

/-- Equivalent edges have equivalent tails and equivalent heads. -/
theorem Edge.compat {G : CoupledCellNetwork C} {e₁ e₂ : G.Edge} (h : G.edgeRel.r e₁ e₂) :
    G.cellRel.r e₁.tail e₂.tail ∧ G.cellRel.r e₁.head e₂.head := G.compat e₁ e₂ h

variable (G : CoupledCellNetwork C)

/-- A coupled cell network is bidirected if every edge `(c, d)` has a reversed edge `(d, c)`
in the same edge-equivalence class. -/
def IsBidirected : Prop :=
  ∀ c d, (G.edge c d ↔ G.edge d c) ∧
    ∀ (h₁ : G.edge c d) (h₂ : G.edge d c), G.edgeRel.r ⟨(c, d), h₁⟩ ⟨(d, c), h₂⟩

@[simp, grind =]
theorem isBidirected_iff :
    G.IsBidirected ↔ ∀ c d, (G.edge c d ↔ G.edge d c) ∧
      ∀ (h₁ : G.edge c d) (h₂ : G.edge d c), G.edgeRel.r ⟨(c, d), h₁⟩ ⟨(d, c), h₂⟩ := Iff.rfl

variable {G} in
theorem IsBidirected.edge_comm (hbi : G.IsBidirected) (c d : C) : G.edge c d ↔ G.edge d c :=
  (hbi c d).1

variable {G} in
theorem IsBidirected.edge_symm (hbi : G.IsBidirected) {c d : C} (h : G.edge c d) : G.edge d c :=
  (hbi c d).1.mp h

variable {G} in
theorem IsBidirected.edgeRel_swap (hbi : G.IsBidirected) {c d : C}
    (h₁ : G.edge c d) (h₂ : G.edge d c) :
    G.edgeRel.r ⟨(c, d), h₁⟩ ⟨(d, c), h₂⟩ := (hbi c d).2 h₁ h₂

/-- The underlying `SimpleGraph` associated to a bidirected coupled cell network. -/
def toSimpleGraph (hbi : G.IsBidirected) : SimpleGraph C where
  Adj c d := G.edge c d
  symm := ⟨fun _ _ h ↦ hbi.edge_symm h⟩
  loopless := ⟨G.loopless⟩

@[simp, grind =]
theorem toSimpleGraph_adj (hbi : G.IsBidirected) (c d : C) :
    (G.toSimpleGraph hbi).Adj c d ↔ G.edge c d := Iff.rfl

/-- The adjacency matrix `A^ξ` associated to an edge-equivalence class `ξ ∈ E / ~_E`, where
`(A^ξ)_{ij} = 1` when `(j, i) ∈ ξ` and `0` otherwise. -/
noncomputable def adjMatrix (ξ : Quotient G.edgeRel) : Matrix C C ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if h : G.edge j i then if Quotient.mk G.edgeRel ⟨(j, i), h⟩ = ξ then 1 else 0 else 0

theorem adjMatrix_def (ξ : Quotient G.edgeRel) :
    G.adjMatrix ξ = Matrix.of (fun i j ↦ by
      classical
      exact if h : G.edge j i then
        if Quotient.mk G.edgeRel ⟨(j, i), h⟩ = ξ then 1 else 0 else 0) := rfl

@[simp]
theorem adjMatrix_apply_of_edge_of_eq {ξ : Quotient G.edgeRel} {i j : C}
    (h : G.edge j i) (hξ : Quotient.mk G.edgeRel ⟨(j, i), h⟩ = ξ) :
    G.adjMatrix ξ i j = 1 := by classical rw [adjMatrix]; simp [h, hξ]

@[simp]
theorem adjMatrix_apply_of_edge_of_ne {ξ : Quotient G.edgeRel} {i j : C}
    (h : G.edge j i) (hξ : Quotient.mk G.edgeRel ⟨(j, i), h⟩ ≠ ξ) :
    G.adjMatrix ξ i j = 0 := by classical rw [adjMatrix]; simp [h, hξ]

@[simp]
theorem adjMatrix_apply_of_not_edge {ξ : Quotient G.edgeRel} {i j : C} (h : ¬ G.edge j i) :
    G.adjMatrix ξ i j = 0 := by classical rw [adjMatrix]; simp [h]

@[simp]
theorem adjMatrix_diag (ξ : Quotient G.edgeRel) (i : C) : G.adjMatrix ξ i i = 0 :=
  adjMatrix_apply_of_not_edge G (G.loopless i)

variable {G} in
/-- Every class adjacency matrix of a bidirected network is symmetric. -/
theorem IsBidirected.isSymm_adjMatrix (hbi : G.IsBidirected) (ξ : Quotient G.edgeRel) :
    (G.adjMatrix ξ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : G.edge i j
  · have hji : G.edge j i := hbi.edge_symm hij
    have hq : Quotient.mk G.edgeRel ⟨(i, j), hij⟩ = Quotient.mk G.edgeRel ⟨(j, i), hji⟩ :=
      Quotient.sound (hbi.edgeRel_swap hij hji)
    by_cases hξ : Quotient.mk G.edgeRel ⟨(i, j), hij⟩ = ξ
    · rw [adjMatrix_apply_of_edge_of_eq G hij hξ,
        adjMatrix_apply_of_edge_of_eq G hji (hq.symm.trans hξ)]
    · rw [adjMatrix_apply_of_edge_of_ne G hij hξ,
        adjMatrix_apply_of_edge_of_ne G hji fun h ↦ hξ (hq.trans h)]
  · rw [adjMatrix_apply_of_not_edge G hij,
      adjMatrix_apply_of_not_edge G fun h ↦ hij (hbi.edge_symm h)]

/-- The weighted adjacency matrix associated to edge-class weights `w : Quotient G.edgeRel → ℝ`,
with `(i, j)` entry `w ⟦(j, i)⟧` when `G.edge j i` and `0` otherwise. -/
noncomputable def weightedAdjMatrix (w : Quotient G.edgeRel → ℝ) : Matrix C C ℝ := by
  classical
  exact Matrix.of fun i j ↦ if h : G.edge j i then w (Quotient.mk G.edgeRel ⟨(j, i), h⟩) else 0

theorem weightedAdjMatrix_def (w : Quotient G.edgeRel → ℝ) :
    G.weightedAdjMatrix w = Matrix.of (fun i j ↦ by
      classical
      exact if h : G.edge j i then w (Quotient.mk G.edgeRel ⟨(j, i), h⟩) else 0) := rfl

@[simp]
theorem weightedAdjMatrix_apply_of_edge (w : Quotient G.edgeRel → ℝ) {i j : C}
    (h : G.edge j i) :
    G.weightedAdjMatrix w i j = w (Quotient.mk G.edgeRel ⟨(j, i), h⟩) := by
  classical rw [weightedAdjMatrix]; simp [h]

@[simp]
theorem weightedAdjMatrix_apply_of_not_edge (w : Quotient G.edgeRel → ℝ) {i j : C}
    (h : ¬ G.edge j i) : G.weightedAdjMatrix w i j = 0 := by
  classical rw [weightedAdjMatrix]; simp [h]

variable {G} in
/-- The weighted adjacency matrix of a bidirected network is symmetric. -/
theorem IsBidirected.isSymm_weightedAdjMatrix (hbi : G.IsBidirected)
    (w : Quotient G.edgeRel → ℝ) : (G.weightedAdjMatrix w).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : G.edge i j
  · have hji : G.edge j i := hbi.edge_symm hij
    rw [weightedAdjMatrix_apply_of_edge G w hij, weightedAdjMatrix_apply_of_edge G w hji,
      Quotient.sound (hbi.edgeRel_swap hij hji)]
  · rw [weightedAdjMatrix_apply_of_not_edge G w hij,
      weightedAdjMatrix_apply_of_not_edge G w fun h ↦ hij (hbi.edge_symm h)]

/-- The total adjacency matrix of `G`, with `(i, j)` entry `1` if `G.edge j i` and `0` otherwise. -/
noncomputable def totalAdjMatrix : Matrix C C ℝ := by
  classical exact Matrix.of fun i j ↦ if G.edge j i then 1 else 0

theorem totalAdjMatrix_def :
    G.totalAdjMatrix = Matrix.of (fun i j ↦ by
      classical exact if G.edge j i then 1 else 0) := rfl

@[simp]
theorem totalAdjMatrix_apply_of_edge {i j : C} (h : G.edge j i) : G.totalAdjMatrix i j = 1 := by
  classical rw [totalAdjMatrix]; simp [h]

@[simp]
theorem totalAdjMatrix_apply_of_not_edge {i j : C} (h : ¬ G.edge j i) :
    G.totalAdjMatrix i j = 0 := by classical rw [totalAdjMatrix]; simp [h]

@[simp]
theorem totalAdjMatrix_diag (i : C) : G.totalAdjMatrix i i = 0 :=
  totalAdjMatrix_apply_of_not_edge G (G.loopless i)

variable {G} in
/-- When all edges of `G` belong to a single equivalence class `ξ`, `totalAdjMatrix` agrees with
`adjMatrix ξ`. -/
theorem totalAdjMatrix_eq_adjMatrix_of_edgeRel_all
    (hall : ∀ e₁ e₂ : G.Edge, G.edgeRel.r e₁ e₂) (e₀ : G.Edge) :
    G.totalAdjMatrix = G.adjMatrix (Quotient.mk G.edgeRel e₀) := by
  ext i j
  by_cases h : G.edge j i
  · rw [totalAdjMatrix_apply_of_edge G h,
      adjMatrix_apply_of_edge_of_eq G h (Quotient.sound (hall ⟨(j, i), h⟩ e₀))]
  · rw [totalAdjMatrix_apply_of_not_edge G h, adjMatrix_apply_of_not_edge G h]

variable {G} in
/-- The total adjacency matrix of a bidirected network is symmetric. -/
theorem IsBidirected.isSymm_totalAdjMatrix (hbi : G.IsBidirected) : G.totalAdjMatrix.IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : G.edge i j
  · rw [totalAdjMatrix_apply_of_edge G hij, totalAdjMatrix_apply_of_edge G (hbi.edge_symm hij)]
  · rw [totalAdjMatrix_apply_of_not_edge G hij,
      totalAdjMatrix_apply_of_not_edge G fun h ↦ hij (hbi.edge_symm h)]

end NetworkBasics

section InputSetsAndRegularity

variable {C : Type u}

/-- The input set `I(c)` of a cell `c`, consisting of all directed edges with head `c`. -/
abbrev InputSet (G : CoupledCellNetwork C) (c : C) := {e : G.Edge // e.1.2 = c}

/-- Canonical bijection between `I(c)` and `{d : C // G.edge d c}`. -/
def inputSetEquiv (G : CoupledCellNetwork C) (c : C) : G.InputSet c ≃ {d : C // G.edge d c} where
  toFun e := ⟨e.1.1.1, by have h := e.1.2; rw [e.2] at h; exact h⟩
  invFun d := ⟨⟨(d.1, c), d.2⟩, rfl⟩
  left_inv e := by rcases e with ⟨⟨⟨u, v⟩, huv⟩, rfl⟩; rfl
  right_inv d := by rcases d with ⟨u, hu⟩; rfl

@[simp]
theorem inputSetEquiv_apply (G : CoupledCellNetwork C) (c : C) (e : G.InputSet c) :
    (G.inputSetEquiv c e : C) = e.1.1.1 := rfl

@[simp]
theorem inputSetEquiv_symm_apply (G : CoupledCellNetwork C) (c : C) (d : {d : C // G.edge d c}) :
    ((G.inputSetEquiv c).symm d).1.1.1 = d.1 := rfl

/-- An input isomorphism `β ∈ B(c, d)` between cell-equivalent cells `c` and `d`, consisting of
a bijection `I(c) ≃ I(d)` preserving arrow types together with `G.cellRel.r c d`. -/
@[ext]
structure InputEquiv (G : CoupledCellNetwork C) (c d : C) where
  /-- Underlying bijection between input sets `I(c)` and `I(d)`. -/
  toEquiv : G.InputSet c ≃ G.InputSet d
  /-- The target cells `c` and `d` are cell-equivalent (`c ~_C d`). -/
  rel_cell : G.cellRel.r c d
  /-- Each input edge `a ∈ I(c)` is edge-equivalent to `toEquiv a ∈ I(d)`. -/
  rel_edge : ∀ a : G.InputSet c, G.edgeRel.r (toEquiv a).1 a.1

/-- Coercion of an input isomorphism `β ∈ B(c, d)` to a function `I(c) → I(d)`. -/
instance instCoeFunInputEquiv (G : CoupledCellNetwork C) (c d : C) :
    CoeFun (G.InputEquiv c d) (fun _ ↦ G.InputSet c → G.InputSet d) where coe β := β.toEquiv

/-- The identity input isomorphism on `I(c)`. -/
def InputEquiv.refl (G : CoupledCellNetwork C) (c : C) : G.InputEquiv c c where
  toEquiv := Equiv.refl _
  rel_cell := G.cellRel.iseqv.refl c
  rel_edge a := G.edgeRel.iseqv.refl a.1

/-- The inverse of an input isomorphism `β ∈ B(c, d)`, lying in `B(d, c)`. -/
def InputEquiv.symm {G : CoupledCellNetwork C} {c d : C} (β : G.InputEquiv c d) :
    G.InputEquiv d c where
  toEquiv := β.toEquiv.symm
  rel_cell := G.cellRel.iseqv.symm β.rel_cell
  rel_edge b := by
    have h := β.rel_edge (β.toEquiv.symm b); rw [Equiv.apply_symm_apply] at h
    exact G.edgeRel.iseqv.symm h

/-- Composition of input isomorphisms `β₁ ∈ B(c, d)` and `β₂ ∈ B(d, e)`. -/
def InputEquiv.trans {G : CoupledCellNetwork C} {c d e : C}
    (β₁ : G.InputEquiv c d) (β₂ : G.InputEquiv d e) : G.InputEquiv c e where
  toEquiv := β₁.toEquiv.trans β₂.toEquiv
  rel_cell := G.cellRel.iseqv.trans β₁.rel_cell β₂.rel_cell
  rel_edge a := G.edgeRel.iseqv.trans (β₂.rel_edge (β₁ a)) (β₁.rel_edge a)

@[simp] theorem InputEquiv.refl_apply (G : CoupledCellNetwork C) (c : C) (a : G.InputSet c) :
    InputEquiv.refl G c a = a := rfl

@[simp] theorem InputEquiv.symm_apply_apply {G : CoupledCellNetwork C} {c d : C}
    (β : G.InputEquiv c d) (a : G.InputSet c) : β.symm (β a) = a := β.toEquiv.symm_apply_apply a

@[simp] theorem InputEquiv.apply_symm_apply {G : CoupledCellNetwork C} {c d : C}
    (β : G.InputEquiv c d) (b : G.InputSet d) : β (β.symm b) = b :=
  β.toEquiv.apply_symm_apply b

@[simp] theorem InputEquiv.trans_apply {G : CoupledCellNetwork C} {c d e : C}
    (β₁ : G.InputEquiv c d) (β₂ : G.InputEquiv d e) (a : G.InputSet c) :
    (β₁.trans β₂) a = β₂ (β₁ a) := rfl

/-- Input equivalence relation `~_I` on cells: `c ~_I d` iff `B(c, d)` is nonempty. -/
def inputEquivRel (G : CoupledCellNetwork C) : Setoid C where
  r c d := Nonempty (G.InputEquiv c d)
  iseqv := ⟨fun c ↦ ⟨InputEquiv.refl G c⟩, fun ⟨β⟩ ↦ ⟨β.symm⟩, fun ⟨β₁⟩ ⟨β₂⟩ ↦ ⟨β₁.trans β₂⟩⟩

@[simp] theorem inputEquivRel_iff (G : CoupledCellNetwork C) (c d : C) :
    G.inputEquivRel.r c d ↔ Nonempty (G.InputEquiv c d) := Iff.rfl

/-- Input equivalence refines cell equivalence (`~_I ≤ ~_C`). -/
theorem inputEquivRel_le_cellRel (G : CoupledCellNetwork C) :
    G.inputEquivRel ≤ G.cellRel := fun _ _ ⟨β⟩ ↦ β.rel_cell

/-- A coupled cell network is homogeneous if every pair of cells is input equivalent. -/
def IsHomogeneous (G : CoupledCellNetwork C) : Prop := ∀ c d : C, Nonempty (G.InputEquiv c d)

@[simp, grind =] theorem isHomogeneous_iff (G : CoupledCellNetwork C) :
    G.IsHomogeneous ↔ ∀ c d : C, Nonempty (G.InputEquiv c d) := Iff.rfl

/-- All cells of a homogeneous coupled cell network are cell-equivalent. -/
theorem IsHomogeneous.cellRel {G : CoupledCellNetwork C} (hhom : G.IsHomogeneous) (c d : C) :
    G.cellRel.r c d := (hhom c d).elim InputEquiv.rel_cell

/-- In a homogeneous network, any two edge-equivalent input arrows `e₁ ∈ I(c)` and `e₂ ∈ I(d)`
are related by an input isomorphism `β ∈ B(c, d)` satisfying `β e₁ = e₂`. -/
theorem IsHomogeneous.exists_inputEquiv_eq_of_edgeRel {G : CoupledCellNetwork C}
    (hhom : G.IsHomogeneous) {c d : C} (e₁ : G.InputSet c) (e₂ : G.InputSet d)
    (hrel : G.edgeRel.r e₁.1 e₂.1) : ∃ β : G.InputEquiv c d, β e₁ = e₂ := by
  classical
  obtain ⟨β₀⟩ := hhom c d
  have hb : G.edgeRel.r (β₀ e₁).1 e₂.1 := G.edgeRel.iseqv.trans (β₀.rel_edge e₁) hrel
  let τ : G.InputEquiv d d :=
    { toEquiv := Equiv.swap (β₀ e₁) e₂
      rel_cell := G.cellRel.iseqv.refl d
      rel_edge := fun a ↦ by
        by_cases h1 : a = β₀ e₁
        · subst h1; rw [Equiv.swap_apply_left]; exact G.edgeRel.iseqv.symm hb
        · by_cases h2 : a = e₂
          · subst h2; rw [Equiv.swap_apply_right]; exact hb
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] }
  exact ⟨β₀.trans τ, Equiv.swap_apply_left (β₀ e₁) e₂⟩

/-- A coupled cell network is regular if it is homogeneous and has a single edge type. -/
def IsRegular (G : CoupledCellNetwork C) : Prop :=
  G.IsHomogeneous ∧ ∀ e₁ e₂ : G.Edge, G.edgeRel.r e₁ e₂

@[simp, grind =] theorem isRegular_iff (G : CoupledCellNetwork C) :
    G.IsRegular ↔ G.IsHomogeneous ∧ ∀ e₁ e₂ : G.Edge, G.edgeRel.r e₁ e₂ := Iff.rfl

theorem IsRegular.isHomogeneous {G : CoupledCellNetwork C} (h : G.IsRegular) :
    G.IsHomogeneous := h.1

theorem IsRegular.edgeRel_all {G : CoupledCellNetwork C} (h : G.IsRegular) (e₁ e₂ : G.Edge) :
    G.edgeRel.r e₁ e₂ := h.2 e₁ e₂

/-- Construct a coupled cell network from a `SimpleGraph` with one cell class and one
edge class. -/
def ofSimpleGraph (S : SimpleGraph C) : CoupledCellNetwork C where
  edge c d := S.Adj c d
  loopless c h := S.loopless.irrefl c h
  cellRel := ⊤
  edgeRel := ⊤
  compat _ _ _ := ⟨trivial, trivial⟩

@[simp, grind =] theorem ofSimpleGraph_edge (S : SimpleGraph C) (c d : C) :
    (ofSimpleGraph S).edge c d ↔ S.Adj c d := Iff.rfl

@[simp] theorem ofSimpleGraph_cellRel (S : SimpleGraph C) (c d : C) :
    (ofSimpleGraph S).cellRel.r c d := trivial

@[simp] theorem ofSimpleGraph_edgeRel (S : SimpleGraph C) (e₁ e₂ : (ofSimpleGraph S).Edge) :
    (ofSimpleGraph S).edgeRel.r e₁ e₂ := trivial

/-- Every network induced by a `SimpleGraph` is bidirected. -/
theorem isBidirected_ofSimpleGraph (S : SimpleGraph C) : (ofSimpleGraph S).IsBidirected :=
  fun c d ↦ ⟨S.adj_comm c d, fun _ _ ↦ trivial⟩

/-- The underlying `SimpleGraph` of `ofSimpleGraph S` recovers `S`. -/
@[simp] theorem toSimpleGraph_ofSimpleGraph (S : SimpleGraph C) :
    (ofSimpleGraph S).toSimpleGraph (isBidirected_ofSimpleGraph S) = S := by
  ext c d; simp

/-- The total adjacency matrix of `ofSimpleGraph S` equals `S.adjMatrix ℝ`. -/
theorem totalAdjMatrix_ofSimpleGraph (S : SimpleGraph C) [DecidableRel S.Adj] :
    (ofSimpleGraph S).totalAdjMatrix = S.adjMatrix ℝ := by
  ext i j
  by_cases h : S.Adj i j
  · have hji : (ofSimpleGraph S).edge j i := h.symm
    rw [totalAdjMatrix_apply_of_edge _ hji]; simp [SimpleGraph.adjMatrix_apply, h]
  · have hji : ¬ (ofSimpleGraph S).edge j i := fun h' ↦ h h'.symm
    rw [totalAdjMatrix_apply_of_not_edge _ hji]; simp [SimpleGraph.adjMatrix_apply, h]

/-- On a finite vertex type, `ofSimpleGraph S` is regular iff all vertices have equal degree. -/
theorem isRegular_ofSimpleGraph_iff (S : SimpleGraph C) [Fintype C] [DecidableRel S.Adj] :
    (ofSimpleGraph S).IsRegular ↔ ∀ c d : C, S.degree c = S.degree d := by
  have heq : ∀ c : C, (ofSimpleGraph S).InputSet c ≃ S.neighborSet c := fun c ↦
    ((ofSimpleGraph S).inputSetEquiv c).trans
      { toFun := fun d ↦ ⟨d.1, d.2.symm⟩, invFun := fun d ↦ ⟨d.1, d.2.symm⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  constructor
  · intro hreg c d; obtain ⟨β⟩ := hreg.isHomogeneous c d
    rw [← S.card_neighborSet_eq_degree c, ← S.card_neighborSet_eq_degree d]
    exact Fintype.card_congr ((heq c).symm.trans (β.toEquiv.trans (heq d)))
  · intro hdeg; refine ⟨fun c d ↦ ?_, fun _ _ ↦ trivial⟩
    have hc : Fintype.card (S.neighborSet c) = Fintype.card (S.neighborSet d) := by
      rw [S.card_neighborSet_eq_degree c, S.card_neighborSet_eq_degree d, hdeg c d]
    obtain ⟨e⟩ := Fintype.card_eq.mp hc
    exact ⟨⟨(heq c).trans (e.trans (heq d).symm), trivial, fun _ ↦ trivial⟩⟩

/-- Construct a coupled cell network with identical cells from a loopless edge coloring
`color : C → C → Option κ` (`none` encodes absence of an edge). -/
def ofEdgeColoring {κ : Type*} (color : C → C → Option κ)
    (loopless : ∀ c, color c c = none) : CoupledCellNetwork C where
  edge c d := (color c d).isSome
  loopless c h := by simp [loopless c] at h
  cellRel := ⊤
  edgeRel := Setoid.ker fun e ↦ color e.1.1 e.1.2
  compat _ _ _ := ⟨trivial, trivial⟩

@[simp, grind =] theorem ofEdgeColoring_edge {κ : Type*} (color : C → C → Option κ)
    (loopless : ∀ c, color c c = none) (c d : C) :
    (ofEdgeColoring color loopless).edge c d ↔ (color c d).isSome := Iff.rfl

@[simp] theorem ofEdgeColoring_cellRel {κ : Type*} (color : C → C → Option κ)
    (loopless : ∀ c, color c c = none) (c d : C) :
    (ofEdgeColoring color loopless).cellRel.r c d := trivial

@[simp, grind =] theorem ofEdgeColoring_edgeRel {κ : Type*} (color : C → C → Option κ)
    (loopless : ∀ c, color c c = none) (e₁ e₂ : (ofEdgeColoring color loopless).Edge) :
    (ofEdgeColoring color loopless).edgeRel.r e₁ e₂ ↔
      color e₁.1.1 e₁.1.2 = color e₂.1.1 e₂.1.2 := Iff.rfl

/-- An `ofEdgeColoring` network with symmetric coloring is bidirected. -/
theorem isBidirected_ofEdgeColoring {κ : Type*} (color : C → C → Option κ)
    (symm : ∀ c d, color c d = color d c) (loopless : ∀ c, color c c = none) :
    (ofEdgeColoring color loopless).IsBidirected := fun c d ↦
  ⟨by simp [ofEdgeColoring_edge, symm c d], fun _ _ ↦ by simp [ofEdgeColoring_edgeRel, symm c d]⟩

end InputSetsAndRegularity

section AdmissibleMaps

variable {C : Type u} (G : CoupledCellNetwork C)

/-- A map `f : (C → P) → (C → P)` is `G`-admissible if each component `f x c` depends only on
`x c` and `x_{I(c)}` (domain condition), and input-equivalent cells satisfy the pullback
symmetry condition for every `β ∈ B(c, d)`. -/
def IsAdmissible {P : Type*} (f : (C → P) → (C → P)) : Prop :=
  (∀ c (x y : C → P),
    x c = y c → (∀ e : G.InputSet c, x e.1.1.1 = y e.1.1.1) → f x c = f y c) ∧
  (∀ c d (β : G.InputEquiv c d) (x y : C → P),
    x c = y d → (∀ e : G.InputSet c, x e.1.1.1 = y (β e).1.1.1) → f x c = f y d)

@[simp, grind =]
theorem isAdmissible_iff {P : Type*} (f : (C → P) → (C → P)) :
    G.IsAdmissible f ↔
      (∀ c (x y : C → P),
        x c = y c → (∀ e : G.InputSet c, x e.1.1.1 = y e.1.1.1) → f x c = f y c) ∧
      (∀ c d (β : G.InputEquiv c d) (x y : C → P),
        x c = y d → (∀ e : G.InputSet c, x e.1.1.1 = y (β e).1.1.1) → f x c = f y d) := Iff.rfl

variable {G} in
theorem IsAdmissible.domain {P : Type*} {f : (C → P) → (C → P)} (hf : G.IsAdmissible f)
    {c : C} {x y : C → P} (hc : x c = y c) (hin : ∀ e : G.InputSet c, x e.1.1.1 = y e.1.1.1) :
    f x c = f y c := hf.1 c x y hc hin

variable {G} in
theorem IsAdmissible.pullback {P : Type*} {f : (C → P) → (C → P)} (hf : G.IsAdmissible f)
    {c d : C} (β : G.InputEquiv c d) {x y : C → P} (hcd : x c = y d)
    (hin : ∀ e : G.InputSet c, x e.1.1.1 = y (β e).1.1.1) :
    f x c = f y d := hf.2 c d β x y hcd hin

/-- The `ℝ`-submodule `ℳ(G, P)` of `G`-admissible maps on `C → P` for a real vector space `P`. -/
def admissibleSubmodule (P : Type*) [AddCommGroup P] [Module ℝ P] :
    Submodule ℝ ((C → P) → (C → P)) where
  carrier := {f | G.IsAdmissible f}
  zero_mem' := ⟨fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩
  add_mem' {f g} hf hg :=
    ⟨fun c x y hc hin ↦ by simp [hf.domain hc hin, hg.domain hc hin],
     fun c d β x y hcd hin ↦ by simp [hf.pullback β hcd hin, hg.pullback β hcd hin]⟩
  smul_mem' r {f} hf :=
    ⟨fun c x y hc hin ↦ by simp [hf.domain hc hin],
     fun c d β x y hcd hin ↦ by simp [hf.pullback β hcd hin]⟩

@[simp, grind =]
theorem mem_admissibleSubmodule_iff {P : Type*} [AddCommGroup P] [Module ℝ P]
    (f : (C → P) → (C → P)) : f ∈ G.admissibleSubmodule P ↔ G.IsAdmissible f := Iff.rfl

private noncomputable def liftInput {C : Type u} (G : CoupledCellNetwork C) {P : Type*}
    (c : C) (u : P) (z : G.InputSet c → P) : C → P := by
  classical exact fun j ↦ if j = c then u else if h : G.edge j c then z ⟨⟨(j, c), h⟩, rfl⟩ else u

private lemma liftInput_self {C : Type u} (G : CoupledCellNetwork C) {P : Type*}
    (c : C) (u : P) (z : G.InputSet c → P) : liftInput G c u z c = u := by
  classical simp [liftInput]

private lemma liftInput_input {C : Type u} (G : CoupledCellNetwork C) {P : Type*}
    (c : C) (u : P) (z : G.InputSet c → P) (e : G.InputSet c) :
    liftInput G c u z e.1.1.1 = z e := by
  classical
  have hedge : G.edge e.1.1.1 c := (G.inputSetEquiv c e).2
  have hne : e.1.1.1 ≠ c := fun h ↦ by rw [h] at hedge; exact G.loopless c hedge
  have heq : (⟨⟨(e.1.1.1, c), hedge⟩, rfl⟩ : G.InputSet c) = e := by
    rcases e with ⟨⟨⟨a, b⟩, hab⟩, rfl⟩; rfl
  simp [liftInput, hne, hedge, heq]

/-- A map `f : (C → P) → (C → P)` is `G`-admissible if and only if each component `f_c`
factors through a map `fHat c : P × (G.InputSet c → P) → P` satisfying pullback equivariance. -/
theorem isAdmissible_iff_exists_component {P : Type*} (f : (C → P) → (C → P)) :
    G.IsAdmissible f ↔
      ∃ fHat : ∀ c : C, P × (G.InputSet c → P) → P,
        (∀ c (x : C → P), f x c = fHat c (x c, fun e ↦ x e.1.1.1)) ∧
        (∀ c d (β : G.InputEquiv c d) (u : P) (z : G.InputSet d → P),
          fHat d (u, z) = fHat c (u, z ∘ β)) := by
  classical
  constructor
  · intro hf; refine ⟨fun c p ↦ f (liftInput G c p.1 p.2) c, ?_, ?_⟩
    · intro c x
      exact (hf.domain (liftInput_self G c (x c) (fun e ↦ x e.1.1.1))
        fun e ↦ liftInput_input G c (x c) (fun e ↦ x e.1.1.1) e).symm
    · intro c d β u z
      exact (hf.pullback β (by rw [liftInput_self, liftInput_self])
        (fun e ↦ by rw [liftInput_input, liftInput_input]; rfl)).symm
  · rintro ⟨fHat, hdom, hpull⟩
    refine ⟨fun c x y hc hin ↦ ?_, fun c d β x y hcd hin ↦ ?_⟩
    · rw [hdom c x, hdom c y]; congr 1; exact Prod.ext hc (funext hin)
    · rw [hdom d y, hpull c d β (y d) (fun e' ↦ y e'.1.1.1), hdom c x]
      congr 1; exact Prod.ext hcd (funext fun e ↦ hin e)

private lemma isAdmissible_edgeWeight_mulVec {C : Type u} (G : CoupledCellNetwork C) [Fintype C]
    (M : Matrix C C ℝ) (w : G.Edge → ℝ) (hw : ∀ e₁ e₂, G.edgeRel.r e₁ e₂ → w e₁ = w e₂)
    (hM_edge : ∀ (i j : C) (h : G.edge j i), M i j = w ⟨(j, i), h⟩)
    (hM_not : ∀ (i j : C), ¬ G.edge j i → M i j = 0) :
    G.IsAdmissible M.mulVec := by
  classical
  refine ⟨fun c x y _ hin ↦ ?_, fun c d β x y _ hin ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hjc : G.edge j c
    · have hj := hin ⟨⟨(j, c), hjc⟩, rfl⟩; dsimp only at hj; rw [hj]
    · rw [hM_not c j hjc, zero_mul, zero_mul]
  · let _ : Fintype (G.InputSet c) := Fintype.ofEquiv _ (G.inputSetEquiv c).symm
    let _ : Fintype (G.InputSet d) := Fintype.ofEquiv _ (G.inputSetEquiv d).symm
    have hsum : ∀ (u : C) (z : C → ℝ) [Fintype (G.InputSet u)],
        (M.mulVec z) u = ∑ e : G.InputSet u, w e.1 * z e.1.1.1 := by
      intro u z _
      let g : C → ℝ := fun j ↦ if hj : G.edge j u then w ⟨(j, u), hj⟩ * z j else 0
      have h0 : (M.mulVec z) u = ∑ j : C, g j := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : G.edge j u
        · simp [g, hM_edge u j hj, hj]
        · simp [g, hM_not u j hj, hj]
      have h1 : ∑ j : C, g j = ∑ j ∈ Finset.univ.filter (G.edge · u), g j := by
        rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : G.edge j u <;> simp [g, hj]
      have h2 : ∑ j ∈ Finset.univ.filter (G.edge · u), g j = ∑ j : {j : C // G.edge j u}, g j.1 :=
        Finset.sum_subtype (Finset.univ.filter (G.edge · u)) (by simp) g
      have h3 : (∑ j : {j : C // G.edge j u}, g j.1) = ∑ e : G.InputSet u, w e.1 * z e.1.1.1 :=
        Fintype.sum_equiv (G.inputSetEquiv u).symm _ _ fun j ↦ by
          simp only [g, j.2, ↓reduceDIte]; congr 1
      exact h0.trans (h1.trans (h2.trans h3))
    rw [hsum c x, hsum d y]
    refine Fintype.sum_equiv β.toEquiv _ _ fun e ↦ ?_
    rw [hw _ _ (β.rel_edge e), hin e]

/-- Multiplication by any class adjacency matrix `G.adjMatrix ξ` is `G`-admissible. -/
theorem isAdmissible_adjMatrix_mulVec [Fintype C] (ξ : Quotient G.edgeRel) :
    G.IsAdmissible (G.adjMatrix ξ).mulVec := by
  classical
  refine isAdmissible_edgeWeight_mulVec G (G.adjMatrix ξ)
    (fun e ↦ if Quotient.mk G.edgeRel e = ξ then 1 else 0)
    (fun e₁ e₂ h ↦ by simp [Quotient.sound h]) (fun i j h ↦ ?_) (fun i j h ↦ by simp [h])
  by_cases hξ : Quotient.mk G.edgeRel ⟨(j, i), h⟩ = ξ <;> simp [h, hξ]

/-- Multiplication by the total adjacency matrix `G.totalAdjMatrix` is `G`-admissible. -/
theorem isAdmissible_totalAdjMatrix_mulVec [Fintype C] :
    G.IsAdmissible G.totalAdjMatrix.mulVec :=
  isAdmissible_edgeWeight_mulVec G G.totalAdjMatrix (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
    (fun _ _ h ↦ totalAdjMatrix_apply_of_edge G h)
    (fun _ _ h ↦ totalAdjMatrix_apply_of_not_edge G h)

end AdmissibleMaps

section SynchronyAndBalanced

variable {C : Type u}

/-- The polydiagonal set `Δ_R(P) = {x : C → P | ∀ c d, R.r c d → x c = x d}` associated to an
equivalence relation `R` on cells. -/
def polydiagonal (R : Setoid C) (P : Type*) : Set (C → P) := {x | ∀ c d, R.r c d → x c = x d}

theorem polydiagonal_def (R : Setoid C) (P : Type*) :
    polydiagonal R P = {x | ∀ c d, R.r c d → x c = x d} := rfl

@[simp, grind =] theorem mem_polydiagonal_iff (R : Setoid C) {P : Type*} (x : C → P) :
    x ∈ polydiagonal R P ↔ ∀ c d, R.r c d → x c = x d := Iff.rfl

theorem const_mem_polydiagonal (R : Setoid C) {P : Type*} (a : P) :
    (fun _ ↦ a) ∈ polydiagonal R P := fun _ _ _ ↦ rfl

theorem polydiagonal_antitone {P : Type*} : Antitone (fun R : Setoid C ↦ polydiagonal R P) :=
  fun _ _ hle _ hx c d hcd ↦ hx c d (hle hcd)

/-- The polydiagonal synchrony subspace `Δ_R(P) ⊆ (C → P)` as an `ℝ`-submodule for any real
vector space `P`. -/
def polydiagonalSubmodule (R : Setoid C) (P : Type*) [AddCommGroup P] [Module ℝ P] :
    Submodule ℝ (C → P) where
  carrier := polydiagonal R P
  zero_mem' _ _ _ := rfl
  add_mem' hx hy c d hcd := by simp [hx c d hcd, hy c d hcd]
  smul_mem' a _ hx c d hcd := by simp [hx c d hcd]

@[simp] theorem coe_polydiagonalSubmodule (R : Setoid C) (P : Type*) [AddCommGroup P] [Module ℝ P] :
    (polydiagonalSubmodule R P : Set (C → P)) = polydiagonal R P := rfl

@[simp, grind =] theorem mem_polydiagonalSubmodule_iff (R : Setoid C) {P : Type*}
    [AddCommGroup P] [Module ℝ P] (x : C → P) :
    x ∈ polydiagonalSubmodule R P ↔ x ∈ polydiagonal R P := Iff.rfl

variable (G : CoupledCellNetwork C)

/-- An equivalence relation `R` on cells is balanced for `G` if `R.r c d` implies the existence
of an input isomorphism `β ∈ B(c, d)` (in particular `c ~_C d`) matching `R`-classes of input
tails. -/
def IsBalanced (R : Setoid C) : Prop :=
  ∀ c d, R.r c d → ∃ β : G.InputEquiv c d, ∀ e : G.InputSet c, R.r e.1.1.1 (β e).1.1.1

@[simp, grind =] theorem isBalanced_iff (R : Setoid C) :
    G.IsBalanced R ↔
      ∀ c d, R.r c d → ∃ β : G.InputEquiv c d, ∀ e : G.InputSet c, R.r e.1.1.1 (β e).1.1.1 :=
  Iff.rfl

/-- Every balanced equivalence relation refines cell equivalence (`R ≤ ~_C`). -/
theorem IsBalanced.le_cellRel {G : CoupledCellNetwork C} {R : Setoid C}
    (hbal : G.IsBalanced R) : R ≤ G.cellRel :=
  fun c d hcd ↦ (hbal c d hcd).elim fun β _ ↦ β.rel_cell

/-- A subset `S ⊆ C → P` is a synchrony subspace of `G` if `S = polydiagonal R P` for some
balanced equivalence relation `R` on `C`. -/
def IsSynchronySubspace {P : Type*} (S : Set (C → P)) : Prop :=
  ∃ R : Setoid C, G.IsBalanced R ∧ S = polydiagonal R P

@[simp, grind =] theorem isSynchronySubspace_iff {P : Type*} (S : Set (C → P)) :
    G.IsSynchronySubspace S ↔ ∃ R : Setoid C, G.IsBalanced R ∧ S = polydiagonal R P := Iff.rfl

/-- An equivalence relation `R` is robustly polysynchronous for `G` if every `G`-admissible
map on any phase space `C → P` leaves `polydiagonal R P` invariant. -/
def IsRobustlyPolysynchronous (R : Setoid C) : Prop :=
  ∀ (P : Type) (f : (C → P) → (C → P)),
    G.IsAdmissible f → Set.MapsTo f (polydiagonal R P) (polydiagonal R P)

@[simp, grind =] theorem isRobustlyPolysynchronous_iff (R : Setoid C) :
    G.IsRobustlyPolysynchronous R ↔
      ∀ (P : Type) (f : (C → P) → (C → P)),
        G.IsAdmissible f → Set.MapsTo f (polydiagonal R P) (polydiagonal R P) := Iff.rfl

/-- If `R` is balanced for `G`, every `G`-admissible map on `C → P` leaves
`polydiagonal R P` invariant. -/
theorem IsBalanced.mapsTo_of_isAdmissible {G : CoupledCellNetwork C} {R : Setoid C}
    (hbal : G.IsBalanced R) {P : Type*} {f : (C → P) → (C → P)} (hf : G.IsAdmissible f) :
    Set.MapsTo f (polydiagonal R P) (polydiagonal R P) := by
  intro x hx c d hcd; obtain ⟨β, hβ⟩ := hbal c d hcd
  exact hf.pullback β (hx c d hcd) fun e ↦ hx _ _ (hβ e)

/-- The discrete equivalence relation `⊥` is always balanced. -/
theorem isBalanced_bot : G.IsBalanced ⊥ := by
  intro c d hcd; rcases hcd with rfl; exact ⟨InputEquiv.refl G c, fun _ ↦ rfl⟩

/-- If `G` is homogeneous, the total-synchrony equivalence relation `⊤` is balanced. -/
theorem isBalanced_top_of_isHomogeneous (hhom : G.IsHomogeneous) : G.IsBalanced ⊤ := by
  intro c d _; obtain ⟨β⟩ := hhom c d; exact ⟨β, fun _ ↦ trivial⟩

private lemma adjMatrix_mulVec_indicator_card {C : Type u} (G : CoupledCellNetwork C) [Fintype C]
    (R : Setoid C) (ξ : Quotient G.edgeRel) (K : Quotient R) (c : C) :
    let x : C → ℝ := fun j ↦ by classical exact if Quotient.mk R j = K then 1 else 0
    ((G.adjMatrix ξ).mulVec x) c = by
      classical
      exact ((Finset.univ.filter fun j : C ↦ ∃ h : G.edge j c,
        Quotient.mk G.edgeRel ⟨(j, c), h⟩ = ξ ∧ Quotient.mk R j = K).card : ℝ) := by
  classical
  dsimp only; simp only [Matrix.mulVec, dotProduct]
  have hsum :
      (∑ j : C, G.adjMatrix ξ c j * (if Quotient.mk R j = K then (1 : ℝ) else 0)) =
        ∑ j : C,
          if ∃ h : G.edge j c, Quotient.mk G.edgeRel ⟨(j, c), h⟩ = ξ ∧ Quotient.mk R j = K
          then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : G.edge j c
    · by_cases hξ : Quotient.mk G.edgeRel ⟨(j, c), hj⟩ = ξ <;>
        by_cases hK : Quotient.mk R j = K <;> simp [hj, hξ, hK]
    · simp [hj]
  rw [hsum, Finset.sum_boole]

/-- Stewart–Golubitsky–Török characterization: an equivalence relation `R` is balanced for `G`
if and only if `R` refines `G.cellRel` and every class adjacency matrix `G.adjMatrix ξ` leaves
`polydiagonal R ℝ` invariant. -/
theorem isBalanced_iff_adjMatrix_invariant [Fintype C] (R : Setoid C) :
    G.IsBalanced R ↔
      R ≤ G.cellRel ∧
        ∀ ξ : Quotient G.edgeRel,
          Set.MapsTo (G.adjMatrix ξ).mulVec (polydiagonal R ℝ) (polydiagonal R ℝ) := by
  constructor
  · intro hbal
    exact ⟨hbal.le_cellRel,
      fun ξ ↦ hbal.mapsTo_of_isAdmissible (G.isAdmissible_adjMatrix_mulVec ξ)⟩
  · rintro ⟨hR, hinv⟩ c d hcd
    classical
    let φ : ∀ x : C, G.InputSet x → Quotient G.edgeRel × Quotient R :=
      fun _ e ↦ (Quotient.mk G.edgeRel e.1, Quotient.mk R e.1.1.1)
    have hfib : ∀ z : Quotient G.edgeRel × Quotient R,
        Nonempty ({a : G.InputSet c // φ c a = z} ≃ {b : G.InputSet d // φ d b = z}) := by
      rintro ⟨ξ, K⟩
      let indK : C → ℝ := fun j ↦ if Quotient.mk R j = K then 1 else 0
      have hindK : indK ∈ polydiagonal R ℝ := fun u v huv ↦ by simp only [indK, Quotient.sound huv]
      have heqVal := hinv ξ hindK c d hcd
      have hcardEq :
          (Finset.univ.filter fun j : C ↦ ∃ h : G.edge j c,
            Quotient.mk G.edgeRel ⟨(j, c), h⟩ = ξ ∧ Quotient.mk R j = K).card =
          (Finset.univ.filter fun j : C ↦ ∃ h : G.edge j d,
            Quotient.mk G.edgeRel ⟨(j, d), h⟩ = ξ ∧ Quotient.mk R j = K).card :=
        Nat.cast_injective ((adjMatrix_mulVec_indicator_card G R ξ K c).symm.trans
          (heqVal.trans (adjMatrix_mulVec_indicator_card G R ξ K d)))
      have heqSub : ∀ x : C, {a : G.InputSet x // φ x a = (ξ, K)} ≃
          {j : C // ∃ h : G.edge j x,
            Quotient.mk G.edgeRel ⟨(j, x), h⟩ = ξ ∧ Quotient.mk R j = K} := fun x ↦
        { toFun := fun ⟨⟨⟨⟨j, _⟩, hj⟩, rfl⟩, ha⟩ ↦
            ⟨j, hj, (Prod.ext_iff.mp ha).1, (Prod.ext_iff.mp ha).2⟩
          invFun := fun j ↦
            ⟨⟨⟨(j.1, x), j.2.choose⟩, rfl⟩, Prod.ext j.2.choose_spec.1 j.2.choose_spec.2⟩
          left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, _⟩ ↦ rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      have hfc : Fintype.card {j : C // ∃ h : G.edge j c,
            Quotient.mk G.edgeRel ⟨(j, c), h⟩ = ξ ∧ Quotient.mk R j = K} =
          Fintype.card {j : C // ∃ h : G.edge j d,
            Quotient.mk G.edgeRel ⟨(j, d), h⟩ = ξ ∧ Quotient.mk R j = K} := by
        simpa [Fintype.card_subtype] using hcardEq
      obtain ⟨ecd⟩ := Fintype.card_eq.mp hfc
      exact ⟨(heqSub c).trans (ecd.trans (heqSub d).symm)⟩
    let ψ := fun z ↦ (hfib z).some
    let eEquiv : G.InputSet c ≃ G.InputSet d := Equiv.ofFiberEquiv ψ
    refine ⟨⟨eEquiv, hR hcd,
      fun a ↦ Quotient.exact (congrArg Prod.fst (Equiv.ofFiberEquiv_map ψ a))⟩,
      fun a ↦ R.iseqv.symm (Quotient.exact (congrArg Prod.snd (Equiv.ofFiberEquiv_map ψ a)))⟩

/-- Stewart–Golubitsky–Török equivalence: on a finite cell type, `R` is balanced for `G`
if and only if `R` is robustly polysynchronous for `G`. -/
theorem isBalanced_iff_isRobustlyPolysynchronous [Finite C] (R : Setoid C) :
    G.IsBalanced R ↔ G.IsRobustlyPolysynchronous R := by
  have : Fintype C := Fintype.ofFinite C
  refine ⟨fun h P f hf ↦ h.mapsTo_of_isAdmissible hf, fun h ↦ ?_⟩
  rw [G.isBalanced_iff_adjMatrix_invariant R]
  refine ⟨fun c d hcd ↦ ?_,
    fun ξ ↦ h ℝ (G.adjMatrix ξ).mulVec (G.isAdmissible_adjMatrix_mulVec ξ)⟩
  classical
  let f : (C → Bool) → (C → Bool) := fun _ u ↦ decide (G.cellRel.r c u)
  have hf : G.IsAdmissible f :=
    ⟨fun _ _ _ _ _ ↦ rfl, fun u v β _ _ _ _ ↦ by
      simp only [f, decide_eq_decide]
      exact ⟨fun hcu ↦ G.cellRel.iseqv.trans hcu β.rel_cell,
        fun hcv ↦ G.cellRel.iseqv.trans hcv (G.cellRel.iseqv.symm β.rel_cell)⟩⟩
  have hmap := h Bool f hf (const_mem_polydiagonal R false) c d hcd
  have htrue : decide (G.cellRel.r c c) = true := decide_eq_true (G.cellRel.iseqv.refl c)
  exact of_decide_eq_true (hmap.symm.trans htrue)

/-- Balancedness criterion for finite `ofEdgeColoring` networks in terms of color-and-class
input counts. -/
theorem isBalanced_ofEdgeColoring_iff {κ : Type*} [Fintype C] [DecidableEq κ]
    (color : C → C → Option κ) (loopless : ∀ c, color c c = none)
    (R : Setoid C) [DecidableRel R.r] :
    (ofEdgeColoring color loopless).IsBalanced R ↔
      ∀ c d, R.r c d → ∀ (k : κ) (u : C),
        (Finset.univ.filter fun v : C ↦ color v c = some k ∧ R.r v u).card =
        (Finset.univ.filter fun v : C ↦ color v d = some k ∧ R.r v u).card := by
  let G := ofEdgeColoring color loopless
  refine ⟨fun hbal c d hcd k u ↦ ?_, fun hcard c d hcd ↦ ?_⟩
  · obtain ⟨β, hβ⟩ := hbal c d hcd
    let fw (x y : C) (γ : G.InputEquiv x y) (hγ : ∀ e : G.InputSet x, R.r e.1.1.1 (γ e).1.1.1)
        (v : {w : C // color w x = some k ∧ R.r w u}) : {w : C // color w y = some k ∧ R.r w u} :=
      let e : G.InputSet x := (G.inputSetEquiv x).symm ⟨v.1, by simp [G, v.2.1]⟩
      ⟨(γ e).1.1.1, by
        have hrel := γ.rel_edge e
        change color (γ e).1.1.1 (γ e).1.1.2 = color e.1.1.1 e.1.1.2 at hrel
        rw [(γ e).2, e.2] at hrel; exact hrel.trans v.2.1,
        R.iseqv.trans (R.iseqv.symm (hγ e)) v.2.2⟩
    have hβ' : ∀ e : G.InputSet d, R.r e.1.1.1 (β.symm e).1.1.1 := fun e ↦ by
      have h := hβ (β.symm e); rw [β.apply_symm_apply] at h; exact R.iseqv.symm h
    have heq : {v : C // color v c = some k ∧ R.r v u} ≃
        {v : C // color v d = some k ∧ R.r v u} :=
      { toFun := fw c d β hβ, invFun := fw d c β.symm hβ'
        left_inv := fun v ↦ Subtype.ext <| by
          have hsub : (G.inputSetEquiv d).symm ⟨(fw c d β hβ v).1,
              by simp [G, (fw c d β hβ v).2.1]⟩ =
              β ((G.inputSetEquiv c).symm ⟨v.1, by simp [G, v.2.1]⟩) :=
            Subtype.ext (Subtype.ext (Prod.ext rfl (β _).2.symm))
          dsimp only [fw]; rw [hsub, β.symm_apply_apply]; rfl
        right_inv := fun v ↦ Subtype.ext <| by
          have hsub : (G.inputSetEquiv c).symm ⟨(fw d c β.symm hβ' v).1,
              by simp [G, (fw d c β.symm hβ' v).2.1]⟩ =
              β.symm ((G.inputSetEquiv d).symm ⟨v.1, by simp [G, v.2.1]⟩) :=
            Subtype.ext (Subtype.ext (Prod.ext rfl (β.symm _).2.symm))
          dsimp only [fw]; rw [hsub, β.apply_symm_apply]; rfl }
    simpa [Fintype.card_subtype] using Fintype.card_congr heq
  · classical
    let φ : ∀ x : C, G.InputSet x → Option κ × Quotient R :=
      fun x e ↦ (color e.1.1.1 x, Quotient.mk R e.1.1.1)
    have hfib : ∀ z : Option κ × Quotient R,
        Nonempty ({a : G.InputSet c // φ c a = z} ≃ {b : G.InputSet d // φ d b = z}) := by
      rintro ⟨_ | k, K⟩
      · have hnone : ∀ x : C, IsEmpty {a : G.InputSet x // φ x a = (none, K)} := fun x ↦
          ⟨fun ⟨a, ha⟩ ↦ by
            have ha' : (color a.1.1.1 x).isSome := (G.inputSetEquiv x a).2
            have hna : color a.1.1.1 x = none := (Prod.ext_iff.mp ha).1
            simp [hna] at ha'⟩
        have := hnone c; have := hnone d; exact ⟨Equiv.equivOfIsEmpty _ _⟩
      · obtain ⟨u, rfl⟩ := Quotient.exists_rep K
        have hfc : ∀ x : C, {a : G.InputSet x // φ x a = (some k, Quotient.mk R u)} ≃
            {v : C // color v x = some k ∧ R.r v u} := fun x ↦
          { toFun := fun a ↦
              ⟨a.1.1.1.1, (Prod.ext_iff.mp a.2).1, Quotient.exact (Prod.ext_iff.mp a.2).2⟩
            invFun := fun v ↦
              ⟨⟨⟨(v.1, x), by simp [G, v.2.1]⟩, rfl⟩, Prod.ext v.2.1 (Quotient.sound v.2.2)⟩
            left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, rfl⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        have hcd' : Fintype.card {v : C // color v c = some k ∧ R.r v u} =
            Fintype.card {v : C // color v d = some k ∧ R.r v u} := by
          simpa [Fintype.card_subtype] using hcard c d hcd k u
        obtain ⟨ecd⟩ := Fintype.card_eq.mp hcd'
        exact ⟨(hfc c).trans (ecd.trans (hfc d).symm)⟩
    let ψ := fun z ↦ (hfib z).some
    let eEquiv : G.InputSet c ≃ G.InputSet d := Equiv.ofFiberEquiv ψ
    refine ⟨⟨eEquiv, trivial, fun a ↦ ?_⟩, fun a ↦ ?_⟩
    · have hmap := congrArg Prod.fst (Equiv.ofFiberEquiv_map ψ a)
      change color (eEquiv a).1.1.1 (eEquiv a).1.1.2 = color a.1.1.1 a.1.1.2
      rw [(eEquiv a).2, a.2]; exact hmap
    · exact R.iseqv.symm (Quotient.exact (congrArg Prod.snd (Equiv.ofFiberEquiv_map ψ a)))

/-- On a finite cell type, `ofEdgeColoring` is homogeneous iff every cell receives the same
number of edges of each color `k`. -/
theorem isHomogeneous_ofEdgeColoring_iff {κ : Type*} [Fintype C] [DecidableEq κ]
    (color : C → C → Option κ) (loopless : ∀ c, color c c = none) :
    (ofEdgeColoring color loopless).IsHomogeneous ↔
      ∀ c d : C, ∀ k : κ,
        (Finset.univ.filter fun u : C ↦ color u c = some k).card =
        (Finset.univ.filter fun v : C ↦ color v d = some k).card := by
  let _ : DecidableRel (⊤ : Setoid C).r := fun _ _ ↦ isTrue trivial
  have hbal : (ofEdgeColoring color loopless).IsHomogeneous ↔
      (ofEdgeColoring color loopless).IsBalanced ⊤ :=
    ⟨fun h ↦ isBalanced_top_of_isHomogeneous _ h, fun h c d ↦ ⟨(h c d trivial).choose⟩⟩
  rw [hbal, isBalanced_ofEdgeColoring_iff]
  exact ⟨fun h c d k ↦ by simpa [Setoid.top_def] using h c d trivial k c,
    fun h c d _ k _ ↦ by simpa [Setoid.top_def] using h c d k⟩

end SynchronyAndBalanced

end CoupledCellNetwork

end SimpleGraph
