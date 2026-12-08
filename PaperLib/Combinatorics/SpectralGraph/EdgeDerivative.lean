/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace

/-!
# Directional Edge Derivatives of the Normalized Graph Laplacian

This module develops the directional derivative matrix and eigenspace-averaged edge derivative of
eigenvalues of Fan Chung's normalized graph Laplacian with respect to adding unit weight along a
finite set of vertex pairs, following Aksoy, Purvine, and Young (2021), *Directional Laplacian
Centrality for Cyber Situational Awareness*, Digital Threats: Research and Practice 2(4), and
Albright, Hadaway, Holcombe Pomerance, Jeffries, Lorenzen, and Nix (2022), *On the Edge Derivative
of the Normalized Laplacian with Applications to Kemeny's Constant*.

All results in this module hold unconditionally under standard Lean axioms, together with the
canonical open extremal conjecture `SimpleGraph.MaxNormLapEdgeDerivConjecture` formulated as a
`Prop` definition.

## Main declarations

- **Incidence increment matrices**: `SimpleGraph.pairAdjMatrix`, `SimpleGraph.pairAdjMatrix_def`,
  `SimpleGraph.pairAdjMatrix_apply`, `SimpleGraph.isSymm_pairAdjMatrix`, `SimpleGraph.pairDeg`,
  `SimpleGraph.pairDeg_def`, `SimpleGraph.pairDeg_singleton_of_ne`,
  `SimpleGraph.pairDeg_singleton_diag`, `SimpleGraph.pairDegMatrix`,
  `SimpleGraph.pairDegMatrix_def`, `SimpleGraph.pairDegMatrix_apply_self`,
  `SimpleGraph.pairDegMatrix_apply_of_ne`, `SimpleGraph.invDegMatrix`,
  `SimpleGraph.invDegMatrix_def`, `SimpleGraph.invDegMatrix_apply_self`,
  `SimpleGraph.invDegMatrix_apply_of_ne`.
- **Normalized Laplacian derivative matrix and edge derivative**: `SimpleGraph.normLapDeriv`,
  `SimpleGraph.normLapDeriv_def`, `SimpleGraph.normLapDeriv_apply`,
  `SimpleGraph.normLapDeriv_apply_self`, `SimpleGraph.isSymm_normLapDeriv`,
  `SimpleGraph.isHermitian_normLapDeriv`, `SimpleGraph.trace_normLapDeriv`,
  `SimpleGraph.normLapEdgeDerivTerm`, `SimpleGraph.normLapEdgeDerivTerm_def`,
  `SimpleGraph.normLapEdgeDerivTerm_mk`, `SimpleGraph.normLapEdgeDerivTerm_sq_diff`,
  `SimpleGraph.normLapEdgeDerivTerm_sq_add`, `SimpleGraph.normLapEdgeDeriv`,
  `SimpleGraph.normLapEdgeDeriv_def`, `SimpleGraph.normLapEdgeDeriv_of_finrank_eq_zero`,
  `SimpleGraph.normLapEdgeDeriv_singleton_diag`,
  `SimpleGraph.normLapEdgeDeriv_eq_orthonormalBasis`, `SimpleGraph.normLapEdgeDeriv_eq_simple`,
  `SimpleGraph.normLapEdgeDeriv_eq_sum_singleton`, `SimpleGraph.Iso.normLapEdgeDeriv_singleton`.
- **Concrete benchmarks and extremal conjecture**:
  `SimpleGraph.normLapEdgeDeriv_top_fin_two_zero`,
  `SimpleGraph.finrank_eigenspace_normLapMatrix_pathGraph_three_one`,
  `SimpleGraph.eigenspace_normLapMatrix_pathGraph_three_one_ne_bot`,
  `SimpleGraph.normLapEdgeDeriv_pathGraph_three_one`,
  `SimpleGraph.MaxNormLapEdgeDerivConjecture`, `SimpleGraph.maxNormLapEdgeDerivConjecture_def`,
  `SimpleGraph.maxNormLapEdgeDerivConjecture_iff`,
  `SimpleGraph.MaxNormLapEdgeDerivConjecture.normLapEdgeDeriv_le_one`.
-/

public section

open Finset Matrix
open scoped InnerProductSpace

namespace SimpleGraph

/-! ### 1. Incidence Increment Matrices for Vertex Pairs -/

section PairAdj

variable {V : Type*} [DecidableEq V]

/-- Symmetric adjacency-increment matrix associated with a finite set `E_C : Finset (Sym2 V)` of
vertex pairs (ignoring diagonal pairs `s(u, u)`), with `(u, v)`-entry `1` when
`u ≠ v ∧ s(u, v) ∈ E_C` and `0` otherwise. -/
def pairAdjMatrix (E_C : Finset (Sym2 V)) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if u ≠ v ∧ s(u, v) ∈ E_C then 1 else 0

/-- Definitional unfolding of `SimpleGraph.pairAdjMatrix`. -/
theorem pairAdjMatrix_def (E_C : Finset (Sym2 V)) :
    pairAdjMatrix E_C = Matrix.of fun u v ↦ if u ≠ v ∧ s(u, v) ∈ E_C then 1 else 0 := by
  rfl

@[simp, grind =]
theorem pairAdjMatrix_apply (E_C : Finset (Sym2 V)) (u v : V) :
    pairAdjMatrix E_C u v = if u ≠ v ∧ s(u, v) ∈ E_C then 1 else 0 := by
  rfl

/-- The adjacency-increment matrix `SimpleGraph.pairAdjMatrix` is symmetric. -/
theorem isSymm_pairAdjMatrix (E_C : Finset (Sym2 V)) : (pairAdjMatrix E_C).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, pairAdjMatrix_apply, Sym2.eq_swap]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv, Ne.symm huv]

end PairAdj

section PairDeg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree-increment count `pairDeg E_C u` equal to the number of vertices `v ≠ u` with
`s(u, v) ∈ E_C`. -/
def pairDeg (E_C : Finset (Sym2 V)) (u : V) : ℕ :=
  (Finset.univ.filter fun v : V ↦ u ≠ v ∧ s(u, v) ∈ E_C).card

/-- Definitional unfolding of `SimpleGraph.pairDeg`. -/
theorem pairDeg_def (E_C : Finset (Sym2 V)) (u : V) :
    pairDeg E_C u = (Finset.univ.filter fun v : V ↦ u ≠ v ∧ s(u, v) ∈ E_C).card := by
  rfl

@[simp, grind =]
theorem pairDeg_singleton_diag (x u : V) : pairDeg {s(x, x)} u = 0 := by
  rw [pairDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ ⟨huv, hv⟩
  rw [Finset.mem_singleton] at hv
  rcases Sym2.eq_iff.mp hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl

/-- For a singleton non-diagonal pair `{s(x, y)}` (`x ≠ y`), `pairDeg {s(x, y)} u` equals `1` at
`u = x` and `u = y`, and `0` elsewhere. -/
theorem pairDeg_singleton_of_ne {x y u : V} (hxy : x ≠ y) :
    pairDeg {s(x, y)} u = if u = x ∨ u = y then 1 else 0 := by
  rw [pairDeg_def]
  by_cases hux : u = x
  · subst hux
    have hset : (Finset.univ.filter fun v : V ↦ u ≠ v ∧ s(u, v) ∈ ({s(u, y)} : Finset (Sym2 V))) =
        {y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨huv, hmem⟩
        rcases Sym2.eq_iff.mp hmem with ⟨_, rfl⟩ | ⟨_, h2⟩
        · rfl
        · exact absurd h2.symm huv
      · rintro rfl
        exact ⟨hxy, rfl⟩
    rw [hset, Finset.card_singleton]
    simp
  · by_cases huy : u = y
    · subst huy
      have hset :
          (Finset.univ.filter fun v : V ↦ u ≠ v ∧ s(u, v) ∈ ({s(x, u)} : Finset (Sym2 V))) =
            {x} := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨huv, hmem⟩
          rcases Sym2.eq_iff.mp hmem with ⟨_, h2⟩ | ⟨_, rfl⟩
          · exact absurd h2.symm huv
          · rfl
        · rintro rfl
          exact ⟨hxy.symm, Sym2.eq_swap⟩
      rw [hset, Finset.card_singleton]
      simp
    · have hset :
          (Finset.univ.filter fun v : V ↦ u ≠ v ∧ s(u, v) ∈ ({s(x, y)} : Finset (Sym2 V))) =
            ∅ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        intro _ hmem
        rcases Sym2.eq_iff.mp hmem with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hux h1
        · exact huy h1
      rw [hset, Finset.card_empty]
      simp [hux, huy]

/-- Diagonal degree-increment matrix associated with `E_C : Finset (Sym2 V)`. -/
def pairDegMatrix (E_C : Finset (Sym2 V)) : Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ (pairDeg E_C u : ℝ)

/-- Definitional unfolding of `SimpleGraph.pairDegMatrix`. -/
theorem pairDegMatrix_def (E_C : Finset (Sym2 V)) :
    pairDegMatrix E_C = Matrix.diagonal fun u ↦ (pairDeg E_C u : ℝ) := by
  rfl

@[simp, grind =]
theorem pairDegMatrix_apply_self (E_C : Finset (Sym2 V)) (u : V) :
    pairDegMatrix E_C u u = (pairDeg E_C u : ℝ) := by
  simp [pairDegMatrix]

@[simp, grind =]
theorem pairDegMatrix_apply_of_ne (E_C : Finset (Sym2 V)) {u v : V} (h : u ≠ v) :
    pairDegMatrix E_C u v = 0 := by
  simp [pairDegMatrix, h]

/-- Diagonal Moore–Penrose inverse degree matrix of `G`, using `0⁻¹ = 0` at isolated vertices. -/
noncomputable def invDegMatrix (G : SimpleGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.diagonal fun u ↦ (G.degree u : ℝ)⁻¹

/-- Definitional unfolding of `SimpleGraph.invDegMatrix`. -/
theorem invDegMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.invDegMatrix = Matrix.diagonal fun u ↦ (G.degree u : ℝ)⁻¹ := by
  rfl

@[simp, grind =]
theorem invDegMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.invDegMatrix u u = (G.degree u : ℝ)⁻¹ := by
  simp [invDegMatrix]

@[simp, grind =]
theorem invDegMatrix_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : u ≠ v) :
    G.invDegMatrix u v = 0 := by
  simp [invDegMatrix, h]

end PairDeg

/-! ### 2. Directional Normalized Laplacian Derivative Matrix and Edge Derivative -/

noncomputable section

section NormLapDeriv

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Directional derivative matrix of the normalized Laplacian of `G` with respect to adding unit
weight along `E_C : Finset (Sym2 V)`:
`(1 / 2) • (D⁻¹ D_C (I - ℒ) + (I - ℒ) D_C D⁻¹) - D⁻¹/² A_C D⁻¹/²`. -/
def normLapDeriv (E_C : Finset (Sym2 V)) : Matrix V V ℝ :=
  (1 / 2 : ℝ) •
      (G.invDegMatrix * pairDegMatrix E_C * (1 - G.normLapMatrix) +
        (1 - G.normLapMatrix) * pairDegMatrix E_C * G.invDegMatrix) -
    G.invSqrtDegMatrix * pairAdjMatrix E_C * G.invSqrtDegMatrix

/-- Definitional unfolding of `SimpleGraph.normLapDeriv`. -/
theorem normLapDeriv_def (E_C : Finset (Sym2 V)) :
    G.normLapDeriv E_C =
      (1 / 2 : ℝ) •
          (G.invDegMatrix * pairDegMatrix E_C * (1 - G.normLapMatrix) +
            (1 - G.normLapMatrix) * pairDegMatrix E_C * G.invDegMatrix) -
        G.invSqrtDegMatrix * pairAdjMatrix E_C * G.invSqrtDegMatrix := by
  rfl

/-- Explicit entrywise formula for `SimpleGraph.normLapDeriv`: zero on the diagonal, and
`(1/2) * (pairDeg u / deg u + pairDeg v / deg v) * (adj u v / (√deg u * √deg v)) -
pairAdjMatrix u v / (√deg u * √deg v)` off the diagonal. -/
theorem normLapDeriv_apply (E_C : Finset (Sym2 V)) (u v : V) :
    G.normLapDeriv E_C u v =
      if u = v then 0 else
        (1 / 2 : ℝ) *
          ((pairDeg E_C u : ℝ) / (G.degree u : ℝ) + (pairDeg E_C v : ℝ) / (G.degree v : ℝ)) *
          ((if G.Adj u v then (1 : ℝ) else 0) /
            (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))) -
        pairAdjMatrix E_C u v / (Real.sqrt (G.degree u) * Real.sqrt (G.degree v)) := by
  have hL : ∀ a b : V, (1 - G.normLapMatrix) a b =
      if a = b then (if G.degree a = 0 then 1 else 0)
      else (if G.Adj a b then (Real.sqrt (G.degree a) * Real.sqrt (G.degree b))⁻¹ else 0) := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp [SimpleGraph.normLapMatrix_apply_self]
      split_ifs <;> norm_num
    · by_cases hadj : G.Adj a b
      · simp [hab, hadj]
      · simp [hab, hadj]
  have hm1 : (G.invDegMatrix * pairDegMatrix E_C * (1 - G.normLapMatrix)) u v =
      (G.degree u : ℝ)⁻¹ * (pairDeg E_C u : ℝ) * (1 - G.normLapMatrix) u v := by
    have hdiag : G.invDegMatrix * pairDegMatrix E_C =
        Matrix.diagonal fun w ↦ (G.degree w : ℝ)⁻¹ * (pairDeg E_C w : ℝ) := by
      rw [invDegMatrix_def, pairDegMatrix_def, Matrix.diagonal_mul_diagonal]
    rw [hdiag, Matrix.diagonal_mul, mul_assoc]
  have hm2 : ((1 - G.normLapMatrix) * pairDegMatrix E_C * G.invDegMatrix) u v =
      (1 - G.normLapMatrix) u v * (pairDeg E_C v : ℝ) * (G.degree v : ℝ)⁻¹ := by
    have hdiag : pairDegMatrix E_C * G.invDegMatrix =
        Matrix.diagonal fun w ↦ (pairDeg E_C w : ℝ) * (G.degree w : ℝ)⁻¹ := by
      rw [pairDegMatrix_def, invDegMatrix_def, Matrix.diagonal_mul_diagonal]
    rw [Matrix.mul_assoc, hdiag, Matrix.mul_diagonal, mul_assoc]
  have hm3 : (G.invSqrtDegMatrix * pairAdjMatrix E_C * G.invSqrtDegMatrix) u v =
      (Real.sqrt (G.degree u))⁻¹ * pairAdjMatrix E_C u v * (Real.sqrt (G.degree v))⁻¹ := by
    rw [G.invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [normLapDeriv_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    hm1, hm2, hm3, hL u v]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, pairAdjMatrix_apply, ne_eq, not_true_eq_false, false_and, mul_zero,
      zero_mul, sub_zero]
    by_cases hdeg : G.degree u = 0 <;> simp [hdeg]
  · simp only [huv, ↓reduceIte, div_eq_mul_inv, mul_inv]
    by_cases hadj : G.Adj u v
    · simp only [hadj, ↓reduceIte, one_mul]; ring
    · simp only [hadj, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_sub]; ring

@[simp, grind =]
theorem normLapDeriv_apply_self (E_C : Finset (Sym2 V)) (u : V) :
    G.normLapDeriv E_C u u = 0 := by
  simp [G.normLapDeriv_apply]

/-- The directional derivative matrix `G.normLapDeriv E_C` is symmetric. -/
theorem isSymm_normLapDeriv (E_C : Finset (Sym2 V)) : (G.normLapDeriv E_C).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, G.normLapDeriv_apply]
  by_cases huv : u = v
  · subst huv; rfl
  · have hA := congrArg (fun M : Matrix V V ℝ ↦ M u v) (isSymm_pairAdjMatrix E_C).eq
    simp only [Matrix.transpose_apply] at hA
    simp only [huv, Ne.symm huv, ↓reduceIte, G.adj_comm, ← hA]
    ring

/-- The directional derivative matrix `G.normLapDeriv E_C` is Hermitian. -/
theorem isHermitian_normLapDeriv (E_C : Finset (Sym2 V)) : (G.normLapDeriv E_C).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact G.isSymm_normLapDeriv E_C

/-- The trace of `G.normLapDeriv E_C` vanishes identically. -/
theorem trace_normLapDeriv (E_C : Finset (Sym2 V)) : (G.normLapDeriv E_C).trace = 0 := by
  simp [Matrix.trace]

end NormLapDeriv

section EdgeDerivTerm

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Single-pair, single-vector quadratic contribution to the normalized Laplacian edge derivative
at spectral parameter `μ`:
`(1 - μ) * (v_x^2 / d_x + v_y^2 / d_y) - 2 * v_x * v_y / √(d_x * d_y)`. -/
def normLapEdgeDerivTerm (v : V → ℝ) (μ : ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun x y ↦
    (1 - μ) * (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) -
      2 * (v x * v y) / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)),
    fun x y ↦ by
      dsimp only
      rw [add_comm (v x ^ 2 / _), mul_comm (v x) (v y), mul_comm (G.degree x : ℝ)]⟩

/-- Definitional unfolding of `SimpleGraph.normLapEdgeDerivTerm`. -/
theorem normLapEdgeDerivTerm_def (v : V → ℝ) (μ : ℝ) :
    G.normLapEdgeDerivTerm v μ =
      Sym2.lift ⟨fun x y ↦
        (1 - μ) * (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) -
          2 * (v x * v y) / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)),
        fun x y ↦ by
          dsimp only
          rw [add_comm (v x ^ 2 / _), mul_comm (v x) (v y), mul_comm (G.degree x : ℝ)]⟩ := by
  rfl

@[simp, grind =]
theorem normLapEdgeDerivTerm_mk (v : V → ℝ) (μ : ℝ) (x y : V) :
    G.normLapEdgeDerivTerm v μ s(x, y) =
      (1 - μ) * (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) -
        2 * (v x * v y) / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
  rfl

/-- Difference-of-squares identity for `SimpleGraph.normLapEdgeDerivTerm` isolating `-μ`. -/
theorem normLapEdgeDerivTerm_sq_diff (v : V → ℝ) (μ : ℝ) (x y : V) :
    G.normLapEdgeDerivTerm v μ s(x, y) =
      (v x / Real.sqrt (G.degree x) - v y / Real.sqrt (G.degree y)) ^ 2 -
        μ * (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) := by
  rw [normLapEdgeDerivTerm_mk, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 : (v x / Real.sqrt (G.degree x) - v y / Real.sqrt (G.degree y)) ^ 2 =
      (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) -
        2 * (v x * v y) / (Real.sqrt (G.degree x) * Real.sqrt (G.degree y)) := by
    rw [sub_sq, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [h1]
  ring

/-- Sum-of-squares identity for `SimpleGraph.normLapEdgeDerivTerm` isolating `2 - μ`. -/
theorem normLapEdgeDerivTerm_sq_add (v : V → ℝ) (μ : ℝ) (x y : V) :
    G.normLapEdgeDerivTerm v μ s(x, y) =
      (2 - μ) * (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) -
        (v x / Real.sqrt (G.degree x) + v y / Real.sqrt (G.degree y)) ^ 2 := by
  rw [normLapEdgeDerivTerm_mk, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h1 : (v x / Real.sqrt (G.degree x) + v y / Real.sqrt (G.degree y)) ^ 2 =
      (v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ)) +
        2 * (v x * v y) / (Real.sqrt (G.degree x) * Real.sqrt (G.degree y)) := by
    rw [add_sq, div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [h1]
  ring

end EdgeDerivTerm

section EdgeDeriv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Eigenspace-averaged directional edge derivative of the normalized Laplacian at spectral
parameter `μ` along `E_C : Finset (Sym2 V)`, defined basis-independently via the restricted trace
`(finrank ℝ E_μ)⁻¹ * tr(E_μ.subtype.adjoint ∘ₗ L'.toEuclideanLin ∘ₗ E_μ.subtype)` on the
`μ`-eigenspace `E_μ` of `G.normLapMatrix.toEuclideanLin` (with `0⁻¹ = 0` off the spectrum). -/
def normLapEdgeDeriv (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (μ : ℝ) : ℝ :=
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  (Module.finrank ℝ E_μ : ℝ)⁻¹ *
    LinearMap.trace ℝ E_μ
      ((LinearMap.adjoint E_μ.subtype).comp
        ((G.normLapDeriv E_C).toEuclideanLin.comp E_μ.subtype))

/-- Definitional unfolding of `SimpleGraph.normLapEdgeDeriv`. -/
theorem normLapEdgeDeriv_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (μ : ℝ) :
    G.normLapEdgeDeriv E_C μ =
      let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
      (Module.finrank ℝ E_μ : ℝ)⁻¹ *
        LinearMap.trace ℝ E_μ
          ((LinearMap.adjoint E_μ.subtype).comp
            ((G.normLapDeriv E_C).toEuclideanLin.comp E_μ.subtype)) := by
  rfl

/-- When the `μ`-eigenspace of `G.normLapMatrix.toEuclideanLin` has dimension zero,
`G.normLapEdgeDeriv E_C μ = 0`. -/
theorem normLapEdgeDeriv_of_finrank_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) {μ : ℝ}
    (h : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 0) :
    G.normLapEdgeDeriv E_C μ = 0 := by
  simp [normLapEdgeDeriv_def, h]

/-- At a singleton diagonal pair `{s(x, x)}`, `G.normLapEdgeDeriv {s(x, x)} μ = 0`. -/
@[simp, grind =]
theorem normLapEdgeDeriv_singleton_diag (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V) (μ : ℝ) :
    G.normLapEdgeDeriv {s(x, x)} μ = 0 := by
  have hM : G.normLapDeriv {s(x, x)} = 0 := by
    ext u v
    rw [G.normLapDeriv_apply]
    by_cases huv : u = v
    · simp [huv]
    · have hnotmem : s(u, v) ∉ ({s(x, x)} : Finset (Sym2 V)) := by
        rw [Finset.mem_singleton]
        intro hm
        rcases Sym2.eq_iff.mp hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
      simp [huv, hnotmem]
  simp [normLapEdgeDeriv_def, hM]

private lemma toEuclideanLin_sub_local (A B : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_add_local (A B : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_smul_local (c : ℝ) (A : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_mul_local (A B : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  apply WithLp.ofLp_injective 2
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_normLapDeriv_self_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) {μ : ℝ} {v : EuclideanSpace ℝ V}
    (hv : G.normLapMatrix.toEuclideanLin v = μ • v) :
    ⟪v, (G.normLapDeriv E_C).toEuclideanLin v⟫_ℝ =
      (1 - μ) * ∑ u : V, (pairDeg E_C u : ℝ) / (G.degree u : ℝ) * v u ^ 2 -
        ∑ u : V, ∑ w : V,
          pairAdjMatrix E_C u w * (v u * v w) /
            Real.sqrt ((G.degree u : ℝ) * (G.degree w : ℝ)) := by
  have hIL : (1 - G.normLapMatrix).toEuclideanLin v = (1 - μ) • v := by
    rw [toEuclideanLin_sub_local, show (1 : Matrix V V ℝ).toEuclideanLin v = v by
      apply WithLp.ofLp_injective 2; simp, hv, sub_smul, one_smul]
  have h1 : ⟪v, (G.invDegMatrix * pairDegMatrix E_C * (1 - G.normLapMatrix)).toEuclideanLin v⟫_ℝ =
      (1 - μ) * ∑ u : V, (pairDeg E_C u : ℝ) / (G.degree u : ℝ) * v u ^ 2 := by
    rw [toEuclideanLin_mul_local, hIL, LinearMap.map_smul, inner_smul_right,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    have hdiag : G.invDegMatrix * pairDegMatrix E_C =
        Matrix.diagonal fun u ↦ (pairDeg E_C u : ℝ) / (G.degree u : ℝ) := by
      rw [invDegMatrix_def, pairDegMatrix_def, Matrix.diagonal_mul_diagonal]
      congr 1; funext u; ring
    rw [hdiag, WithLp.ofLp_toLp]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ by ring
  have h2 : ⟪v, ((1 - G.normLapMatrix) * pairDegMatrix E_C * G.invDegMatrix).toEuclideanLin v⟫_ℝ =
      (1 - μ) * ∑ u : V, (pairDeg E_C u : ℝ) / (G.degree u : ℝ) * v u ^ 2 := by
    have hsymm_IL : (1 - G.normLapMatrix).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact Matrix.IsSymm.sub Matrix.isSymm_one G.isSymm_normLapMatrix
    have hsymm_op := Matrix.isSymmetric_toEuclideanLin_iff.mpr hsymm_IL
    rw [Matrix.mul_assoc, toEuclideanLin_mul_local, ← hsymm_op v _, hIL, inner_smul_left,
      starRingEnd_apply, star_trivial, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hdiag : pairDegMatrix E_C * G.invDegMatrix =
        Matrix.diagonal fun u ↦ (pairDeg E_C u : ℝ) / (G.degree u : ℝ) := by
      rw [pairDegMatrix_def, invDegMatrix_def, Matrix.diagonal_mul_diagonal]; rfl
    rw [Matrix.toLpLin_apply, hdiag]
    simp only [dotProduct, Matrix.mulVec_diagonal, mul_assoc, ← sq]
  have h3 :
      ⟪v, (G.invSqrtDegMatrix * pairAdjMatrix E_C * G.invSqrtDegMatrix).toEuclideanLin v⟫_ℝ =
        ∑ u : V, ∑ w : V,
          pairAdjMatrix E_C u w * (v u * v w) /
            Real.sqrt ((G.degree u : ℝ) * (G.degree w : ℝ)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply]
    simp only [dotProduct, Matrix.mulVec, G.invSqrtDegMatrix_def, Matrix.mul_diagonal,
      Matrix.diagonal_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hA : pairAdjMatrix E_C w u = pairAdjMatrix E_C u w :=
      congrFun (congrFun (isSymm_pairAdjMatrix E_C).eq u) w
    rw [Real.sqrt_mul (Nat.cast_nonneg _), div_eq_mul_inv, mul_inv, hA]
    ring
  rw [normLapDeriv_def, toEuclideanLin_sub_local, toEuclideanLin_smul_local,
    toEuclideanLin_add_local, inner_sub_right, inner_smul_right, inner_add_right, h1, h2, h3]
  ring

private lemma inner_normLapDeriv_sum_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) {μ : ℝ} {v : EuclideanSpace ℝ V}
    (hv : G.normLapMatrix.toEuclideanLin v = μ • v) :
    ⟪v, (G.normLapDeriv E_C).toEuclideanLin v⟫_ℝ =
      ∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e := by
  rw [inner_normLapDeriv_self_eq G E_C hv]
  have hdeg_sum :
      ∑ u : V, (pairDeg E_C u : ℝ) / (G.degree u : ℝ) * v u ^ 2 =
        ∑ e ∈ E_C, Sym2.lift ⟨fun x y ↦ v x ^ 2 / (G.degree x : ℝ) + v y ^ 2 / (G.degree y : ℝ),
          fun x y ↦ add_comm _ _⟩ e := by
    have hpair : ∀ u : V, (pairDeg E_C u : ℝ) =
        ∑ e ∈ E_C, if u ∈ e then (1 : ℝ) else 0 := fun u ↦ by
      rw [pairDeg_def]
      have hbij : (Finset.univ.filter fun w : V ↦ u ≠ w ∧ s(u, w) ∈ E_C).card =
          (E_C.filter fun e ↦ u ∈ e).card := by
        refine Finset.card_bij (fun w _ ↦ s(u, w)) ?_ ?_ ?_
        · intro w hw
          rw [Finset.mem_filter] at hw
          exact Finset.mem_filter.mpr ⟨hw.2.2, Sym2.mem_mk_left u w⟩
        · intro w₁ hw₁ w₂ _ h
          rw [Finset.mem_filter] at hw₁
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, h2⟩
          · rfl
          · exact absurd h2.symm hw₁.2.1
        · intro e he
          rw [Finset.mem_filter] at he
          rcases Sym2.mem_iff_exists.mp he.2 with ⟨w, hw⟩
          have hne : u ≠ w := by
            rintro rfl
            exact hEC e he.1 (by simp [hw])
          exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hw ▸ he.1⟩, hw.symm⟩
      rw [hbij, Finset.card_filter, Nat.cast_sum]
      simp
    simp_rw [hpair, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    have hxy : x ≠ y := fun h ↦ hEC s(x, y) he (by simpa [Sym2.mk_isDiag_iff] using h)
    have hite : ∀ u : V, (if u ∈ s(x, y) then (1 : ℝ) else 0) / (G.degree u : ℝ) * v u ^ 2 =
        if u ∈ s(x, y) then (1 : ℝ) / (G.degree u : ℝ) * v u ^ 2 else 0 := fun u ↦ by
      split_ifs <;> simp
    have hset : ∑ u : V, (if u ∈ s(x, y) then (1 : ℝ) else 0) / (G.degree u : ℝ) * v u ^ 2 =
        ∑ u ∈ ({x, y} : Finset V), (1 : ℝ) / (G.degree u : ℝ) * v u ^ 2 := by
      simp_rw [hite, ← Finset.sum_filter]
      refine Finset.sum_bij (fun u _ ↦ u) ?_ ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
          Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        exact hu
      · intro _ _ _ _ h; exact h
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        exact ⟨u, by simpa [Sym2.mem_iff] using hu, rfl⟩
      · intro _ _; rfl
    rw [hset, Finset.sum_pair hxy]
    simp [div_eq_mul_inv]; ring
  have hadj_sum :
      ∑ u : V, ∑ w : V,
          pairAdjMatrix E_C u w * (v u * v w) / Real.sqrt ((G.degree u : ℝ) * (G.degree w : ℝ)) =
        ∑ e ∈ E_C, Sym2.lift ⟨fun x y ↦
          2 * (v x * v y) / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)),
          fun x y ↦ by
            dsimp only
            rw [mul_comm (v x) (v y), mul_comm (G.degree x : ℝ)]⟩ e := by
    let g : Sym2 V → ℝ := Sym2.lift ⟨fun x y ↦
      (v x * v y) / Real.sqrt ((G.degree x : ℝ) * (G.degree y : ℝ)),
      fun x y ↦ by
        dsimp only
        rw [mul_comm (v x) (v y), mul_comm (G.degree x : ℝ)]⟩
    have hlhs :
        ∑ u : V, ∑ w : V, pairAdjMatrix E_C u w * (v u * v w) /
            Real.sqrt ((G.degree u : ℝ) * (G.degree w : ℝ)) =
          ∑ u : V, ∑ w : V, if u ≠ w ∧ s(u, w) ∈ E_C then g s(u, w) else 0 := by
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [pairAdjMatrix_apply, g, Sym2.lift_mk]
      split_ifs <;> ring
    rw [hlhs, ← Fintype.sum_prod_type', ← Finset.sum_filter]
    have hfib :
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_C), g s(p.1, p.2) =
          ∑ e ∈ E_C, 2 * g e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V ↦ s(p.1, p.2)) (t := E_C)
        (fun p hp ↦ (Finset.mem_filter.mp hp).2.2)]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ x y =>
      have hxy : x ≠ y := fun h ↦ hEC s(x, y) he (by simpa [Sym2.mk_isDiag_iff] using h)
      have hset : (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_C).filter
          (fun p : V × V ↦ s(p.1, p.2) = s(x, y)) = {(x, y), (y, x)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨hxy, he⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hxy.symm, Sym2.eq_swap ▸ he⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.sum_pair (by intro h; exact hxy (congrArg Prod.fst h))]
      simp [g, Sym2.eq_swap]; ring
    rw [hfib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    simp [g]; ring
  rw [hdeg_sum, hadj_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y =>
  simp

/-- **Orthonormal-basis formula for the normalized Laplacian edge derivative** (Aksoy, Purvine,
and Young, 2021): for any finite set `E_C` of non-diagonal vertex pairs and any orthonormal basis
`b` of the `μ`-eigenspace of `G.normLapMatrix.toEuclideanLin`,
`G.normLapEdgeDeriv E_C μ = (card ι)⁻¹ * ∑ i, ∑ e ∈ E_C, G.normLapEdgeDerivTerm (b i) μ e`. -/
theorem normLapEdgeDeriv_eq_orthonormalBasis (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) (μ : ℝ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ)) :
    G.normLapEdgeDeriv E_C μ = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ∑ e ∈ E_C, G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ e := by
  classical
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  have hfin : Module.finrank ℝ E_μ = Fintype.card ι := Module.finrank_eq_card_basis b.toBasis
  let T : E_μ →ₗ[ℝ] E_μ :=
    (LinearMap.adjoint E_μ.subtype).comp
      ((G.normLapDeriv E_C).toEuclideanLin.comp E_μ.subtype)
  have htr : LinearMap.trace ℝ E_μ T =
      ∑ i : ι, ⟪(b i : EuclideanSpace ℝ V),
        (G.normLapDeriv E_C).toEuclideanLin (b i : EuclideanSpace ℝ V)⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.repr_apply_apply]
    change ⟪b i, T (b i)⟫_ℝ = _
    dsimp only [T]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  rw [normLapEdgeDeriv_def]
  change (Module.finrank ℝ E_μ : ℝ)⁻¹ * LinearMap.trace ℝ E_μ T = _
  rw [hfin, htr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmem : (b i : EuclideanSpace ℝ V) ∈ E_μ := (b i).2
  rw [Module.End.mem_eigenspace_iff] at hmem
  exact inner_normLapDeriv_sum_eq G E_C hEC hmem

/-- **Simple-eigenvalue formula for the normalized Laplacian edge derivative** (Aksoy, Purvine,
and Young, 2021): if `μ` is a simple eigenvalue of `G.normLapMatrix.toEuclideanLin` with unit
eigenvector `v`, then for every finite set `E_C` of non-diagonal vertex pairs,
`G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e`. -/
theorem normLapEdgeDeriv_eq_simple (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) {μ : ℝ} {v : EuclideanSpace ℝ V}
    (hv : G.normLapMatrix.toEuclideanLin v = μ • v) (hnorm : ‖v‖ = 1)
    (hsimple : Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ) = 1) :
    G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDerivTerm v μ e := by
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  have hv_mem : v ∈ E_μ := Module.End.mem_eigenspace_iff.mpr hv
  let v₀ : E_μ := ⟨v, hv_mem⟩
  have hv₀_norm : ‖v₀‖ = 1 := hnorm
  have hspan : Submodule.span ℝ {v₀} = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hv₀_ne : v₀ ≠ 0 := fun h ↦ by simp [h] at hv₀_norm
    rw [finrank_span_singleton hv₀_ne, hsimple]
  let f : Fin 1 → E_μ := fun _ ↦ v₀
  have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    fin_cases i; fin_cases j
    simp [f, hv₀_norm]
  have hf_span : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rw [show Set.range f = {v₀} by ext x; simp [f]]
    exact le_of_eq hspan.symm
  let b : OrthonormalBasis (Fin 1) ℝ E_μ := OrthonormalBasis.mk hf_orth hf_span
  rw [normLapEdgeDeriv_eq_orthonormalBasis G E_C hEC μ b]
  simp [b, OrthonormalBasis.coe_mk, f, v₀]

/-- **Additivity over non-diagonal vertex pairs**: for any finite set `E_C` of non-diagonal vertex
pairs, `G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDeriv {e} μ`. -/
theorem normLapEdgeDeriv_eq_sum_singleton (G : SimpleGraph V) [DecidableRel G.Adj]
    (E_C : Finset (Sym2 V)) (hEC : ∀ e ∈ E_C, ¬ e.IsDiag) (μ : ℝ) :
    G.normLapEdgeDeriv E_C μ = ∑ e ∈ E_C, G.normLapEdgeDeriv {e} μ := by
  classical
  let E_μ := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  by_cases hdim : Module.finrank ℝ E_μ = 0
  · simp [normLapEdgeDeriv_of_finrank_eq_zero G _ hdim]
  · let b : OrthonormalBasis (Fin (Module.finrank ℝ E_μ)) ℝ E_μ := stdOrthonormalBasis ℝ E_μ
    rw [normLapEdgeDeriv_eq_orthonormalBasis G E_C hEC μ b]
    have hsingle : ∀ e ∈ E_C, G.normLapEdgeDeriv {e} μ =
        (Module.finrank ℝ E_μ : ℝ)⁻¹ *
          ∑ i : Fin (Module.finrank ℝ E_μ),
            G.normLapEdgeDerivTerm (b i : EuclideanSpace ℝ V) μ e := by
      intro e he
      rw [normLapEdgeDeriv_eq_orthonormalBasis G {e} (fun e' he' ↦ by
        rw [Finset.mem_singleton] at he'; exact he' ▸ hEC e he) μ b]
      simp
    rw [Finset.sum_congr rfl hsingle, ← Finset.mul_sum, Finset.sum_comm]
    simp only [Fintype.card_fin]

private def isoEigenspaceLinearIsometryEquiv {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (μ : ℝ) :
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≃ₗᵢ[ℝ]
      Module.End.eigenspace H.normLapMatrix.toEuclideanLin μ := by
  let U : EuclideanSpace ℝ V ≃ₗᵢ[ℝ] EuclideanSpace ℝ W :=
    { toFun := fun v ↦ WithLp.toLp 2 fun w ↦ v (e.symm w)
      invFun := fun v ↦ WithLp.toLp 2 fun u ↦ v (e u)
      map_add' := fun a b ↦ by ext w; simp
      map_smul' := fun c a ↦ by ext w; simp
      left_inv := fun v ↦ by ext u; simp
      right_inv := fun v ↦ by ext w; simp
      norm_map' := fun v ↦ by
        refine le_antisymm ?_ ?_
        all_goals
          refine le_of_sq_le_sq ?_ (norm_nonneg _)
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine le_of_eq ?_
          have heq := Fintype.sum_equiv e.toEquiv (fun u ↦ ‖v u‖ ^ 2)
            (fun w ↦ ‖(WithLp.toLp 2 fun z ↦ v (e.symm z)) w‖ ^ 2) fun u ↦ by simp
          first | exact heq | exact heq.symm }
  have hUL : ∀ v : EuclideanSpace ℝ V,
      H.normLapMatrix.toEuclideanLin (U v) = U (G.normLapMatrix.toEuclideanLin v) := fun v ↦ by
    apply WithLp.ofLp_injective 2
    change H.normLapMatrix *ᵥ (fun w ↦ v (e.symm w)) =
      fun w ↦ (G.normLapMatrix *ᵥ v) (e.symm w)
    rw [e.normLapMatrix_reindex]
    ext w
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e.toEquiv
      (fun u ↦ G.normLapMatrix (e.symm w) u * v u)
      (fun w' ↦ G.normLapMatrix (e.symm w) (e.symm w') * v (e.symm w'))
      fun _ ↦ by simp).symm
  have hmapG : ∀ v ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ,
      U v ∈ Module.End.eigenspace H.normLapMatrix.toEuclideanLin μ := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    rw [hUL v, hv, U.map_smul]
  have hmapH : ∀ v ∈ Module.End.eigenspace H.normLapMatrix.toEuclideanLin μ,
      U.symm v ∈ Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ := fun v hv ↦ by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    apply U.injective
    have happ : U (U.symm v) = v := U.apply_symm_apply v
    rw [← hUL (U.symm v), happ, hv, U.map_smul, happ]
  exact
    { toFun := fun v ↦ ⟨U v.1, hmapG v.1 v.2⟩
      invFun := fun v ↦ ⟨U.symm v.1, hmapH v.1 v.2⟩
      map_add' := fun a b ↦ Subtype.ext (U.map_add a.1 b.1)
      map_smul' := fun c a ↦ Subtype.ext (U.map_smul c a.1)
      left_inv := fun a ↦ Subtype.ext (U.left_inv a.1)
      right_inv := fun a ↦ Subtype.ext (U.right_inv a.1)
      norm_map' := fun a ↦ U.norm_map a.1 }

/-- Graph isomorphisms preserve the singleton normalized Laplacian edge derivative:
`H.normLapEdgeDeriv {s(e x, e y)} μ = G.normLapEdgeDeriv {s(x, y)} μ`. -/
theorem Iso.normLapEdgeDeriv_singleton {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (x y : V) (μ : ℝ) :
    H.normLapEdgeDeriv {s(e x, e y)} μ = G.normLapEdgeDeriv {s(x, y)} μ := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp
  have hexy : e x ≠ e y := fun h ↦ hxy (e.injective h)
  let EG := Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ
  let EH := Module.End.eigenspace H.normLapMatrix.toEuclideanLin μ
  let equivE : EG ≃ₗᵢ[ℝ] EH := isoEigenspaceLinearIsometryEquiv e μ
  by_cases hdim : Module.finrank ℝ EG = 0
  · have hdimH : Module.finrank ℝ EH = 0 := by rw [← equivE.toLinearEquiv.finrank_eq, hdim]
    rw [normLapEdgeDeriv_of_finrank_eq_zero H _ hdimH,
      normLapEdgeDeriv_of_finrank_eq_zero G _ hdim]
  let bG : OrthonormalBasis (Fin (Module.finrank ℝ EG)) ℝ EG := stdOrthonormalBasis ℝ EG
  let bH : OrthonormalBasis (Fin (Module.finrank ℝ EG)) ℝ EH := bG.map equivE
  have hECG : ∀ e' ∈ ({s(x, y)} : Finset (Sym2 V)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hxy
  have hECH : ∀ e' ∈ ({s(e x, e y)} : Finset (Sym2 W)), ¬ e'.IsDiag := fun e' he' ↦ by
    rw [Finset.mem_singleton] at he'; subst he'; simpa [Sym2.mk_isDiag_iff] using hexy
  rw [normLapEdgeDeriv_eq_orthonormalBasis H {s(e x, e y)} hECH μ bH,
    normLapEdgeDeriv_eq_orthonormalBasis G {s(x, y)} hECG μ bG]
  simp only [Finset.sum_singleton]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdegx : H.degree (e x) = G.degree x := e.degree_eq x
  have hdegy : H.degree (e y) = G.degree y := e.degree_eq y
  have hbH_x : (bH i : EuclideanSpace ℝ W) (e x) = (bG i : EuclideanSpace ℝ V) x := by
    change (equivE (bG i) : EuclideanSpace ℝ W) (e x) = _
    simp [equivE, isoEigenspaceLinearIsometryEquiv]
  have hbH_y : (bH i : EuclideanSpace ℝ W) (e y) = (bG i : EuclideanSpace ℝ V) y := by
    change (equivE (bG i) : EuclideanSpace ℝ W) (e y) = _
    simp [equivE, isoEigenspaceLinearIsometryEquiv]
  rw [normLapEdgeDerivTerm_mk, normLapEdgeDerivTerm_mk, hdegx, hdegy, hbH_x, hbH_y]

end EdgeDeriv

/-! ### 3. Concrete Benchmarks and Canonical Open Extremal Conjecture -/

section BenchmarksAndConjecture

/-- On the complete graph `K₂ = (⊤ : SimpleGraph (Fin 2))`, the edge derivative of the eigenvalue
`μ = 0` at `{s(0, 1)}` vanishes. -/
theorem normLapEdgeDeriv_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).normLapEdgeDeriv {s(0, 1)} 0 = 0 := by
  have hM : (⊤ : SimpleGraph (Fin 2)).normLapDeriv {s(0, 1)} = 0 := by
    ext u v
    rw [(⊤ : SimpleGraph (Fin 2)).normLapDeriv_apply]
    fin_cases u <;> fin_cases v
    · simp
    · have hd0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
      have hd1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
      have hp0 : pairDeg ({s(0, 1)} : Finset (Sym2 (Fin 2))) 0 = 1 := by
        rw [pairDeg_singleton_of_ne (by decide)]; simp
      have hp1 : pairDeg ({s(0, 1)} : Finset (Sym2 (Fin 2))) 1 = 1 := by
        rw [pairDeg_singleton_of_ne (by decide)]; simp
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
      simp [hd0, hd1, hp0, hp1, hadj]
      norm_num
    · have hd0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
      have hd1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
      have hp0 : pairDeg ({s(0, 1)} : Finset (Sym2 (Fin 2))) 0 = 1 := by
        rw [pairDeg_singleton_of_ne (by decide)]; simp
      have hp1 : pairDeg ({s(0, 1)} : Finset (Sym2 (Fin 2))) 1 = 1 := by
        rw [pairDeg_singleton_of_ne (by decide)]; simp
      have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
      simp [hd0, hd1, hp0, hp1, hadj, Sym2.eq_swap]
      norm_num
    · simp
  simp [normLapEdgeDeriv_def, hM]

private lemma degree_pathGraph_three :
    (pathGraph 3).degree 0 = 1 ∧ (pathGraph 3).degree 1 = 2 ∧ (pathGraph 3).degree 2 = 1 := by
  decide

private lemma connected_pathGraph_three : (pathGraph 3).Connected := by
  have h01 : (pathGraph 3).Adj 0 1 := by decide
  have h12 : (pathGraph 3).Adj 1 2 := by decide
  refine ⟨fun u v ↦ ?_⟩
  have hr0 : ∀ w : Fin 3, (pathGraph 3).Reachable 0 w := fun w ↦ by
    fin_cases w
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (hr0 u).symm.trans (hr0 v)

private lemma mem_eigenspace_normLapMatrix_pathGraph_three_one_iff
    (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ Module.End.eigenspace (pathGraph 3).normLapMatrix.toEuclideanLin 1 ↔
      v 1 = 0 ∧ v 2 = -v 0 := by
  obtain ⟨hd0, hd1, hd2⟩ := degree_pathGraph_three
  have ha01 : (pathGraph 3).Adj 0 1 := by decide
  have ha12 : (pathGraph 3).Adj 1 2 := by decide
  have hn02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  rw [Module.End.mem_eigenspace_iff, one_smul]
  constructor
  · intro hv
    have hc := fun i : Fin 3 ↦ congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x i) hv
    have hc0 : ((pathGraph 3).normLapMatrix *ᵥ v) 0 = v 0 := hc 0
    have hc1 : ((pathGraph 3).normLapMatrix *ᵥ v) 1 = v 1 := hc 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue] at hc0 hc1
    rw [(pathGraph 3).normLapMatrix_apply_self 0,
      (pathGraph 3).normLapMatrix_apply_of_adj ha01,
      (pathGraph 3).normLapMatrix_apply_of_ne_not_adj (by decide) hn02, hd0, hd1] at hc0
    rw [(pathGraph 3).normLapMatrix_apply_of_adj ha01.symm,
      (pathGraph 3).normLapMatrix_apply_self 1,
      (pathGraph 3).normLapMatrix_apply_of_adj ha12, hd0, hd1, hd2] at hc1
    norm_num at hc0 hc1
    have hv1 : v 1 = 0 := hc0
    have hv2 : v 2 = -v 0 := by
      rw [hv1] at hc1
      have hsub : -(Real.sqrt 2)⁻¹ * (v 0 + v 2) = 0 := by linarith
      have hadd : v 0 + v 2 = 0 := by simpa [hs2] using hsub
      linarith
    exact ⟨hv1, hv2⟩
  · rintro ⟨hv1, hv2⟩
    apply WithLp.ofLp_injective 2
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]
    ext i
    fin_cases i
    · change ((pathGraph 3).normLapMatrix *ᵥ v.ofLp) 0 = v.ofLp 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
      rw [(pathGraph 3).normLapMatrix_apply_self 0,
        (pathGraph 3).normLapMatrix_apply_of_adj ha01,
        (pathGraph 3).normLapMatrix_apply_of_ne_not_adj (by decide) hn02, hd0, hd1, hv1]
      norm_num
    · change ((pathGraph 3).normLapMatrix *ᵥ v.ofLp) 1 = v.ofLp 1
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
      rw [(pathGraph 3).normLapMatrix_apply_of_adj ha01.symm,
        (pathGraph 3).normLapMatrix_apply_self 1,
        (pathGraph 3).normLapMatrix_apply_of_adj ha12, hd0, hd1, hd2, hv1, hv2]
      norm_num
    · change ((pathGraph 3).normLapMatrix *ᵥ v.ofLp) 2 = v.ofLp 2
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue]
      rw [(pathGraph 3).normLapMatrix_apply_of_ne_not_adj (by decide) (fun h ↦ hn02 h.symm),
        (pathGraph 3).normLapMatrix_apply_of_adj ha12.symm,
        (pathGraph 3).normLapMatrix_apply_self 2, hd1, hd2, hv1, hv2]
      norm_num

private def pathGraphThreeUnitEigvec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i ↦ if i = 0 then (Real.sqrt 2)⁻¹ else if i = 1 then 0 else -(Real.sqrt 2)⁻¹

private lemma pathGraphThreeUnitEigvec_mem_and_norm :
    pathGraphThreeUnitEigvec ∈
        Module.End.eigenspace (pathGraph 3).normLapMatrix.toEuclideanLin 1 ∧
      ‖pathGraphThreeUnitEigvec‖ = 1 := by
  have hmem : pathGraphThreeUnitEigvec ∈
      Module.End.eigenspace (pathGraph 3).normLapMatrix.toEuclideanLin 1 := by
    rw [mem_eigenspace_normLapMatrix_pathGraph_three_one_iff]
    simp [pathGraphThreeUnitEigvec]
  have hnorm_sq : ‖pathGraphThreeUnitEigvec‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [pathGraphThreeUnitEigvec, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 1), Real.norm_eq_abs, sq_abs]
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
    field_simp [hs2]
    linarith
  have hnorm : ‖pathGraphThreeUnitEigvec‖ = 1 := by
    nlinarith [norm_nonneg pathGraphThreeUnitEigvec]
  exact ⟨hmem, hnorm⟩

/-- On the `3`-vertex path graph `pathGraph 3`, the eigenvalue `μ = 1` of
`(pathGraph 3).normLapMatrix` is simple (`finrank = 1`). -/
theorem finrank_eigenspace_normLapMatrix_pathGraph_three_one :
    Module.finrank ℝ
      (Module.End.eigenspace (pathGraph 3).normLapMatrix.toEuclideanLin 1) = 1 := by
  let E := Module.End.eigenspace (pathGraph 3).normLapMatrix.toEuclideanLin 1
  obtain ⟨hmem, hnorm⟩ := pathGraphThreeUnitEigvec_mem_and_norm
  let v₀ : E := ⟨pathGraphThreeUnitEigvec, hmem⟩
  have hv₀_ne : v₀ ≠ 0 := fun h ↦ by
    have : ‖v₀‖ = 0 := by simp [h]
    change ‖pathGraphThreeUnitEigvec‖ = 0 at this
    linarith
  have htop : Submodule.span ℝ ({v₀} : Set E) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ _
    rw [mem_eigenspace_normLapMatrix_pathGraph_three_one_iff] at hw
    rw [Submodule.mem_span_singleton]
    refine ⟨Real.sqrt 2 * w 0, Subtype.ext ?_⟩
    ext i
    fin_cases i
    · change Real.sqrt 2 * w 0 * pathGraphThreeUnitEigvec 0 = w 0
      simp only [pathGraphThreeUnitEigvec, WithLp.ofLp_toLp, ↓reduceIte]
      have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [hs2]
    · change Real.sqrt 2 * w 0 * pathGraphThreeUnitEigvec 1 = w 1
      simp [pathGraphThreeUnitEigvec, hw.1]
    · change Real.sqrt 2 * w 0 * pathGraphThreeUnitEigvec 2 = w 2
      simp only [pathGraphThreeUnitEigvec, WithLp.ofLp_toLp, Fin.isValue,
        (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), ↓reduceIte, hw.2]
      have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
      field_simp [hs2]
  rw [← finrank_top ℝ E, ← htop, finrank_span_singleton hv₀_ne]

/-- On `pathGraph 3`, `μ = 1` has nontrivial eigenspace for `(pathGraph 3).normLapMatrix`. -/
theorem eigenspace_normLapMatrix_pathGraph_three_one_ne_bot :
    Module.End.eigenspace (pathGraph 3).normLapMatrix.toEuclideanLin 1 ≠ ⊥ := by
  intro hbot
  have hfin := finrank_eigenspace_normLapMatrix_pathGraph_three_one
  rw [hbot, finrank_bot] at hfin
  omega

/-- On `pathGraph 3`, adding the non-edge `{0, 2}` between the two leaf vertices gives directional
normalized Laplacian edge derivative `1` at the simple eigenvalue `μ = 1`. -/
theorem normLapEdgeDeriv_pathGraph_three_one :
    (pathGraph 3).normLapEdgeDeriv {s(0, 2)} 1 = 1 := by
  obtain ⟨hmem, hnorm⟩ := pathGraphThreeUnitEigvec_mem_and_norm
  have hv : (pathGraph 3).normLapMatrix.toEuclideanLin pathGraphThreeUnitEigvec =
      (1 : ℝ) • pathGraphThreeUnitEigvec :=
    Module.End.mem_eigenspace_iff.mp hmem
  have hEC : ∀ e ∈ ({s(0, 2)} : Finset (Sym2 (Fin 3))), ¬ e.IsDiag := by
    intro e he
    rw [Finset.mem_singleton] at he
    subst he
    decide
  rw [normLapEdgeDeriv_eq_simple (pathGraph 3) {s(0, 2)} hEC hv hnorm
    finrank_eigenspace_normLapMatrix_pathGraph_three_one, Finset.sum_singleton,
    normLapEdgeDerivTerm_mk]
  obtain ⟨hd0, _, hd2⟩ := degree_pathGraph_three
  rw [hd0, hd2]
  simp only [pathGraphThreeUnitEigvec, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
    (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), Nat.cast_one, mul_one,
    Real.sqrt_one, div_one, sub_self, zero_mul, zero_sub]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  field_simp [hs2]
  linarith

/-- **Maximum Normalized Laplacian Edge Derivative Conjecture** (Albright, Hadaway, Holcombe
Pomerance, Jeffries, Lorenzen, and Nix, 2022): over all finite connected simple graphs `G`, all
distinct vertex pairs `x ≠ y`, and all eigenvalues `μ` of `G.normLapMatrix`, the directional edge
derivative `G.normLapEdgeDeriv {s(x, y)} μ` is at most `1`, and this bound `1` is attained. -/
def MaxNormLapEdgeDerivConjecture : Prop :=
  (∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) (μ : ℝ),
    G.Connected → x ≠ y →
    Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≠ ⊥ →
    G.normLapEdgeDeriv {s(x, y)} μ ≤ 1) ∧
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj) (x y : Fin n) (μ : ℝ),
    G.Connected ∧ x ≠ y ∧
    Module.End.eigenspace (@normLapMatrix _ _ G inst _).toEuclideanLin μ ≠ ⊥ ∧
    @normLapEdgeDeriv _ _ _ G inst {s(x, y)} μ = 1

/-- Definitional unfolding of `SimpleGraph.MaxNormLapEdgeDerivConjecture`. -/
theorem maxNormLapEdgeDerivConjecture_def :
    MaxNormLapEdgeDerivConjecture =
      ((∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) (μ : ℝ),
        G.Connected → x ≠ y →
        Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≠ ⊥ →
        G.normLapEdgeDeriv {s(x, y)} μ ≤ 1) ∧
      ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (inst : DecidableRel G.Adj) (x y : Fin n) (μ : ℝ),
        G.Connected ∧ x ≠ y ∧
        Module.End.eigenspace (@normLapMatrix _ _ G inst _).toEuclideanLin μ ≠ ⊥ ∧
        @normLapEdgeDeriv _ _ _ G inst {s(x, y)} μ = 1) := by
  rfl

/-- Since `pathGraph 3` unconditionally attains `(pathGraph 3).normLapEdgeDeriv {s(0, 2)} 1 = 1`,
`SimpleGraph.MaxNormLapEdgeDerivConjecture` is equivalent to its universal upper-bound clause. -/
@[simp, grind =]
theorem maxNormLapEdgeDerivConjecture_iff :
    MaxNormLapEdgeDerivConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x y : Fin n) (μ : ℝ),
        G.Connected → x ≠ y →
        Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≠ ⊥ →
        G.normLapEdgeDeriv {s(x, y)} μ ≤ 1 := by
  rw [maxNormLapEdgeDerivConjecture_def]
  exact and_iff_left ⟨3, pathGraph 3, inferInstance, 0, 2, 1, connected_pathGraph_three,
    by decide, eigenspace_normLapMatrix_pathGraph_three_one_ne_bot,
    normLapEdgeDeriv_pathGraph_three_one⟩

/-- Universe-polymorphic instantiation of `SimpleGraph.MaxNormLapEdgeDerivConjecture`: on any
finite connected simple graph `G` over `[Fintype V] [DecidableEq V]`, any distinct vertices
`x ≠ y`, and any eigenvalue `μ` of `G.normLapMatrix`, `G.normLapEdgeDeriv {s(x, y)} μ ≤ 1`. -/
theorem MaxNormLapEdgeDerivConjecture.normLapEdgeDeriv_le_one
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconj : MaxNormLapEdgeDerivConjecture) (hconn : G.Connected) {x y : V} (hxy : x ≠ y)
    {μ : ℝ} (heig : Module.End.eigenspace G.normLapMatrix.toEuclideanLin μ ≠ ⊥) :
    G.normLapEdgeDeriv {s(x, y)} μ ≤ 1 := by
  classical
  let e := Fintype.equivFin V
  let H : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
  let iso : G ≃g H :=
    { toEquiv := e
      map_rel_iff' := by simp [H] }
  have hHconn : H.Connected := iso.connected_iff.mp hconn
  have hHxy : iso x ≠ iso y := fun h ↦ hxy (iso.injective h)
  have hHeig : Module.End.eigenspace H.normLapMatrix.toEuclideanLin μ ≠ ⊥ := by
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot heig
    let equivE := isoEigenspaceLinearIsometryEquiv iso μ
    intro hbot
    have hmem0 : (equivE ⟨v, hv_mem⟩).1 ∈
        (⊥ : Submodule ℝ (EuclideanSpace ℝ (Fin (Fintype.card V)))) :=
      hbot ▸ (equivE ⟨v, hv_mem⟩).2
    rw [Submodule.mem_bot] at hmem0
    have hzero : equivE ⟨v, hv_mem⟩ = 0 := Subtype.ext hmem0
    exact hv_ne (congrArg Subtype.val (equivE.injective (hzero.trans (map_zero equivE).symm)))
  rw [← iso.normLapEdgeDeriv_singleton x y μ]
  exact hconj.1 (Fintype.card V) H (iso x) (iso y) μ hHconn hHxy hHeig

end BenchmarksAndConjecture

end

end SimpleGraph
