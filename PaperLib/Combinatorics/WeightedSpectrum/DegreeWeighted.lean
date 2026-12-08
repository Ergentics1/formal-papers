/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy
public import PaperLib.Combinatorics.WeightedSpectrum.Weights

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Degree-Based Weighted Adjacency Matrices, Weighted Spectra, Energy, and Twin Multiplicity

This module develops general edge-weighted adjacency matrices and energies, degree-based
topological indices $\phi(G)$, degree-based weighted adjacency matrices $\dot{A}_\phi(G)$ with
entries $\phi(\deg u, \deg v)$ on adjacent pairs, their ordered real eigenvalues, weighted spectral
radius, weighted graph energy, weighted spectral integrality, isomorphism invariance, regular-graph
scaling, and the zero-sum subspace and twin eigenvalue multiplicity theorems (for false twins and
true twins, without connectedness assumptions).

## Main declarations

- **Edge-weighted adjacency matrices and energy**: `SimpleGraph.edgeWeightedAdjMatrix`,
  `SimpleGraph.isSymm_edgeWeightedAdjMatrix`, `SimpleGraph.isHermitian_edgeWeightedAdjMatrix`,
  `SimpleGraph.edgeWeightedAdjMatrix_const_one_eq_adjMatrix`, `SimpleGraph.edgeWeightedEnergy`,
  `SimpleGraph.edgeWeightedEnergy_nonneg`, `SimpleGraph.edgeWeightedEnergy_eq_energy_of_symm`,
  `SimpleGraph.edgeWeightedEnergy_const_one_eq_energy` (with `_def`, `_apply`, `_self`, `_bot`).
- **Degree-based topological index $\phi(G)$**: `SimpleGraph.degreeTopologicalIndex`,
  `SimpleGraph.degreeTopologicalIndex_eq_sum_edgeFinset`,
  `SimpleGraph.degreeTopologicalIndex_adjWeight_eq_card_edgeFinset`,
  `SimpleGraph.degreeTopologicalIndex_eq_card_edgeFinset_mul_of_isRegularOfDegree`.
- **Degree-based weighted adjacency matrix, spectrum, energy, and integrality**:
  `SimpleGraph.degreeWeightedAdjMatrix`, `SimpleGraph.weightedAdjEigenvalues`,
  `SimpleGraph.weightedSpectralRadius`, `SimpleGraph.degreeWeightedEnergy`,
  `SimpleGraph.IsWeightedIntegral`,
  `SimpleGraph.abs_weightedAdjEigenvalues_le_weightedSpectralRadius`,
  regular-graph scaling (`SimpleGraph.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree`,
  `SimpleGraph.weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree`), isomorphism invariance
  (`SimpleGraph.Iso.weightedAdjMatrix_reindex`, `SimpleGraph.Iso.charpoly_weightedAdjMatrix_eq`,
  `SimpleGraph.Iso.weightedEnergy_eq`, `SimpleGraph.Iso.weightedAdjEigenvalues_eq`,
  `SimpleGraph.Iso.weightedSpectralRadius_eq`, `SimpleGraph.Iso.isWeightedIntegral_iff`), and
  `Fin 2` witnesses (`SimpleGraph.isWeightedIntegral_top_fin_two_adjWeight`,
  `SimpleGraph.not_isWeightedIntegral_top_fin_two_somborWeight`).
- **Zero-sum subspaces and twin eigenvalue multiplicity theorems**:
  `SimpleGraph.zeroSumSubspace`, `SimpleGraph.zeroSumEquivErase`,
  `SimpleGraph.finrank_zeroSumSubspace`, `SimpleGraph.degree_eq_of_neighborFinset_eq`,
  `SimpleGraph.not_adj_of_neighborFinset_eq`, `SimpleGraph.degree_eq_of_trueTwins`,
  `SimpleGraph.weightedAdjMatrix_mulVec_eq_zero_of_falseTwins`,
  `SimpleGraph.zeroSumSubspace_le_ker_weightedAdjMatrix_of_falseTwins`,
  `SimpleGraph.card_sub_one_le_finrank_ker_weightedAdjMatrix_of_falseTwins`,
  `SimpleGraph.le_rootMultiplicity_zero_charpoly_weightedAdjMatrix_of_falseTwins`,
  `SimpleGraph.X_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_falseTwins`,
  `SimpleGraph.X_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_neighborFinset_eq`,
  `SimpleGraph.weightedAdjMatrix_mulVec_eq_neg_smul_of_trueTwins`,
  `SimpleGraph.zeroSumSubspace_le_eigenspace_weightedAdjMatrix_of_trueTwins`,
  `SimpleGraph.card_sub_one_le_finrank_eigenspace_weightedAdjMatrix_of_trueTwins`,
  `SimpleGraph.le_rootMultiplicity_neg_charpoly_weightedAdjMatrix_of_trueTwins`,
  `SimpleGraph.X_add_C_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_trueTwins`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Edge-Weighted Adjacency Matrices and Energy -/

section EdgeWeighted

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **edge-weighted adjacency matrix** of a simple graph `G` with weight function
`w : V → V → ℝ`, having `(u, v)`-entry `w u v` when `G.Adj u v` and `0` otherwise. -/
def edgeWeightedAdjMatrix (w : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then w u v else 0

theorem edgeWeightedAdjMatrix_def (w : V → V → ℝ) :
    G.edgeWeightedAdjMatrix w = Matrix.of fun u v ↦ if G.Adj u v then w u v else 0 := rfl

@[simp, grind =]
theorem edgeWeightedAdjMatrix_apply (w : V → V → ℝ) (u v : V) :
    G.edgeWeightedAdjMatrix w u v = if G.Adj u v then w u v else 0 := rfl

theorem edgeWeightedAdjMatrix_apply_self (w : V → V → ℝ) (u : V) :
    G.edgeWeightedAdjMatrix w u u = 0 := by
  simp [edgeWeightedAdjMatrix_apply]

@[simp]
theorem trace_edgeWeightedAdjMatrix [Fintype V] (w : V → V → ℝ) :
    (G.edgeWeightedAdjMatrix w).trace = 0 := by
  simp [Matrix.trace]

/-- If `w` is symmetric (`w u v = w v u`), then `G.edgeWeightedAdjMatrix w` is symmetric. -/
theorem isSymm_edgeWeightedAdjMatrix (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (G.edgeWeightedAdjMatrix w).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, edgeWeightedAdjMatrix_apply, G.adj_comm, hw v u]

/-- If `w` is symmetric, then `G.edgeWeightedAdjMatrix w` is real Hermitian. -/
theorem isHermitian_edgeWeightedAdjMatrix (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    (G.edgeWeightedAdjMatrix w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_edgeWeightedAdjMatrix w hw)

/-- With constant weight `1`, `G.edgeWeightedAdjMatrix` coincides with `G.adjMatrix ℝ`. -/
theorem edgeWeightedAdjMatrix_const_one_eq_adjMatrix :
    G.edgeWeightedAdjMatrix (fun _ _ ↦ 1) = G.adjMatrix ℝ := by
  ext u v; simp [adjMatrix_apply]

/-- The **edge-weighted energy** of a finite simple graph `G` with weight function `w : V → V → ℝ`,
defined as the characteristic-polynomial energy `(G.edgeWeightedAdjMatrix w).charpolyEnergy`. -/
noncomputable def edgeWeightedEnergy [Fintype V] [DecidableEq V] (w : V → V → ℝ) : ℝ :=
  (G.edgeWeightedAdjMatrix w).charpolyEnergy

theorem edgeWeightedEnergy_def [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    G.edgeWeightedEnergy w = (G.edgeWeightedAdjMatrix w).charpolyEnergy := rfl

/-- The edge-weighted energy of any finite simple graph is nonnegative. -/
theorem edgeWeightedEnergy_nonneg [Fintype V] [DecidableEq V] (w : V → V → ℝ) :
    0 ≤ G.edgeWeightedEnergy w :=
  (G.edgeWeightedAdjMatrix w).charpolyEnergy_nonneg

/-- For a symmetric edge weight `w`, `G.edgeWeightedEnergy w` equals the Hermitian matrix energy of
`G.edgeWeightedAdjMatrix w`. -/
theorem edgeWeightedEnergy_eq_energy_of_symm [Fintype V] [DecidableEq V] (w : V → V → ℝ)
    (hw : ∀ u v, w u v = w v u) :
    G.edgeWeightedEnergy w = (G.isHermitian_edgeWeightedAdjMatrix w hw).energy :=
  (G.isHermitian_edgeWeightedAdjMatrix w hw).energy_eq_charpolyEnergy.symm

/-- With constant weight `1`, `G.edgeWeightedEnergy` recovers the ordinary graph energy `G.energy`.
-/
theorem edgeWeightedEnergy_const_one_eq_energy [Fintype V] [DecidableEq V] :
    G.edgeWeightedEnergy (fun _ _ ↦ 1) = G.energy := by
  rw [edgeWeightedEnergy_def, edgeWeightedAdjMatrix_const_one_eq_adjMatrix,
    G.energy_eq_charpolyEnergy]

end EdgeWeighted

section EdgeWeightedBot

variable {V : Type*}

@[simp]
theorem edgeWeightedAdjMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (w : V → V → ℝ) :
    (⊥ : SimpleGraph V).edgeWeightedAdjMatrix w = 0 := by
  ext u v; simp

@[simp]
theorem edgeWeightedEnergy_bot [Fintype V] [DecidableEq V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    (w : V → V → ℝ) :
    (⊥ : SimpleGraph V).edgeWeightedEnergy w = 0 := by
  rw [edgeWeightedEnergy_def, edgeWeightedAdjMatrix_bot, Matrix.charpolyEnergy_zero]

end EdgeWeightedBot

/-! ### 2. Degree-Based Topological Index $\phi(G)$ -/

section DegreeTopologicalIndex

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **degree-based topological index** $\phi(G) = \frac{1}{2} \sum_{u \sim v}
\phi(\deg u, \deg v)$ of a finite simple graph `G` with degree weight function
`φ : ℝ → ℝ → ℝ`. -/
noncomputable def degreeTopologicalIndex (φ : ℝ → ℝ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then φ (G.degree u) (G.degree v) else 0

theorem degreeTopologicalIndex_def (φ : ℝ → ℝ → ℝ) :
    G.degreeTopologicalIndex φ =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then φ (G.degree u) (G.degree v) else 0 := rfl

/-- For a symmetric degree weight `φ`, `G.degreeTopologicalIndex φ` equals the sum over unordered
edges `e ∈ G.edgeFinset` of `φ (G.degree u) (G.degree v)`. -/
theorem degreeTopologicalIndex_eq_sum_edgeFinset (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.degreeTopologicalIndex φ =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ φ (G.degree u) (G.degree v), fun _ _ ↦ hφ _ _⟩ e := by
  classical
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ φ (G.degree u) (G.degree v), fun _ _ ↦ hφ _ _⟩
  have hdouble :
      ∑ u : V, ∑ v : V, (if G.Adj u v then φ (G.degree u) (G.degree v) else 0) =
        ∑ d : G.Dart, f d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : G.Dart, f d.edge = 2 * ∑ e ∈ G.edgeFinset, f e := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := Dart.edge) (t := G.edgeFinset) (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hconst :
        ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f d.edge =
          ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), f e :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hconst, Finset.sum_const, G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he), nsmul_eq_mul,
      Nat.cast_ofNat]
  rw [degreeTopologicalIndex_def, hdouble, hfiber]
  ring

/-- For the constant adjacency weight `adjWeight`, `G.degreeTopologicalIndex adjWeight` counts the
edges of `G`. -/
theorem degreeTopologicalIndex_adjWeight_eq_card_edgeFinset :
    G.degreeTopologicalIndex adjWeight = (G.edgeFinset.card : ℝ) := by
  rw [degreeTopologicalIndex_eq_sum_edgeFinset G adjWeight adjWeight_comm]
  have hterm :
      ∀ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ adjWeight (G.degree u) (G.degree v),
          fun _ _ ↦ adjWeight_comm _ _⟩ e = (1 : ℝ) := fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- On a `d`-regular finite simple graph, `G.degreeTopologicalIndex φ` equals
`#G.edgeFinset * φ d d`. -/
theorem degreeTopologicalIndex_eq_card_edgeFinset_mul_of_isRegularOfDegree (φ : ℝ → ℝ → ℝ)
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.degreeTopologicalIndex φ = (G.edgeFinset.card : ℝ) * φ d d := by
  rw [degreeTopologicalIndex_def]
  have hsum :
      ∑ u : V, ∑ v : V, (if G.Adj u v then φ (G.degree u) (G.degree v) else 0) =
        (∑ u : V, (G.degree u : ℝ)) * φ d d := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hrow :
        ∑ v : V, (if G.Adj u v then φ (G.degree u) (G.degree v) else 0) =
          ∑ v : V, (if G.Adj u v then φ d d else 0) :=
      Finset.sum_congr rfl fun v _ ↦ by rw [hreg u, hreg v]
    rw [hrow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rw [hsum, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]
  ring

end DegreeTopologicalIndex

@[simp]
theorem degreeTopologicalIndex_bot {V : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    (φ : ℝ → ℝ → ℝ) :
    (⊥ : SimpleGraph V).degreeTopologicalIndex φ = 0 := by
  simp [degreeTopologicalIndex_def]

/-! ### 3. Degree-Based Weighted Adjacency Matrix, Spectrum, Energy, and Integrality -/

section WeightedAdjMatrix

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **degree-based weighted adjacency matrix** $\dot{A}_\phi(G)$ of a finite simple graph `G`
with degree weight function `φ : ℝ → ℝ → ℝ`, having `(u, v)`-entry `φ (G.degree u) (G.degree v)`
when `G.Adj u v` and `0` otherwise. -/
def degreeWeightedAdjMatrix (φ : ℝ → ℝ → ℝ) : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then φ (G.degree u) (G.degree v) else 0

theorem weightedAdjMatrix_def (φ : ℝ → ℝ → ℝ) :
    G.degreeWeightedAdjMatrix φ =
      Matrix.of fun u v ↦ if G.Adj u v then φ (G.degree u) (G.degree v) else 0 := rfl

@[simp, grind =]
theorem degreeWeightedAdjMatrix_apply (φ : ℝ → ℝ → ℝ) (u v : V) :
    G.degreeWeightedAdjMatrix φ u v = if G.Adj u v then φ (G.degree u) (G.degree v) else 0 := rfl

theorem weightedAdjMatrix_apply_self (φ : ℝ → ℝ → ℝ) (u : V) :
    G.degreeWeightedAdjMatrix φ u u = 0 := by
  simp [degreeWeightedAdjMatrix_apply]

@[simp]
theorem trace_weightedAdjMatrix (φ : ℝ → ℝ → ℝ) : (G.degreeWeightedAdjMatrix φ).trace = 0 := by
  simp [Matrix.trace]

/-- `G.degreeWeightedAdjMatrix φ` is the specialization of `G.edgeWeightedAdjMatrix` to the
degree-based weight `fun u v ↦ φ (G.degree u) (G.degree v)`. -/
theorem weightedAdjMatrix_eq_edgeWeightedAdjMatrix (φ : ℝ → ℝ → ℝ) :
    G.degreeWeightedAdjMatrix φ =
      G.edgeWeightedAdjMatrix fun u v ↦ φ (G.degree u) (G.degree v) := rfl

/-- If `φ` is symmetric (`φ x y = φ y x`), then `G.degreeWeightedAdjMatrix φ` is symmetric. -/
theorem isSymm_weightedAdjMatrix (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    (G.degreeWeightedAdjMatrix φ).IsSymm :=
  G.isSymm_edgeWeightedAdjMatrix (fun u v ↦ φ (G.degree u) (G.degree v)) fun _ _ ↦ hφ _ _

/-- If `φ` is symmetric, then `G.degreeWeightedAdjMatrix φ` is real Hermitian. -/
theorem isHermitian_weightedAdjMatrix (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    (G.degreeWeightedAdjMatrix φ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (G.isSymm_weightedAdjMatrix φ hφ)

/-- When `φ` evaluates to `1` on every adjacent pair of vertex degrees,
`G.degreeWeightedAdjMatrix φ` equals `G.adjMatrix ℝ`. -/
theorem weightedAdjMatrix_eq_adjMatrix_of_eq_one (φ : ℝ → ℝ → ℝ)
    (h1 : ∀ u v, G.Adj u v → φ (G.degree u) (G.degree v) = 1) :
    G.degreeWeightedAdjMatrix φ = G.adjMatrix ℝ := by
  ext u v; by_cases huv : G.Adj u v <;> simp [huv, adjMatrix_apply, h1]

/-- For the constant adjacency weight `adjWeight`, `G.degreeWeightedAdjMatrix adjWeight` equals
`G.adjMatrix ℝ`. -/
theorem weightedAdjMatrix_adjWeight_eq_adjMatrix :
    G.degreeWeightedAdjMatrix adjWeight = G.adjMatrix ℝ :=
  G.weightedAdjMatrix_eq_adjMatrix_of_eq_one adjWeight fun _ _ _ ↦ rfl

/-- On a `d`-regular finite simple graph, `G.degreeWeightedAdjMatrix φ` is the scalar multiple
`φ d d • G.adjMatrix ℝ`. -/
theorem weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree (φ : ℝ → ℝ → ℝ) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.degreeWeightedAdjMatrix φ = φ d d • G.adjMatrix ℝ := by
  ext u v; by_cases huv : G.Adj u v <;> simp [huv, hreg u, hreg v, adjMatrix_apply]

end WeightedAdjMatrix

@[simp]
theorem weightedAdjMatrix_bot {V : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    (φ : ℝ → ℝ → ℝ) :
    (⊥ : SimpleGraph V).degreeWeightedAdjMatrix φ = 0 := by
  ext u v; simp

/-- Reindexing `G.degreeWeightedAdjMatrix φ` along a graph isomorphism `e : G ≃g H` yields
`H.degreeWeightedAdjMatrix φ`. -/
theorem Iso.weightedAdjMatrix_reindex {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (φ : ℝ → ℝ → ℝ) :
    Matrix.reindex e.toEquiv e.toEquiv (G.degreeWeightedAdjMatrix φ) =
      H.degreeWeightedAdjMatrix φ := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, degreeWeightedAdjMatrix_apply]
  have hadj : G.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) ↔ H.Adj u v := e.symm.map_adj_iff
  have hdeg : ∀ w : W, G.degree (e.toEquiv.symm w) = H.degree w := fun w ↦ by
    have h := (e.degree_eq (e.symm w)).symm
    rwa [e.apply_symm_apply] at h
  simp only [hadj, hdeg u, hdeg v]

section WeightedSpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The ordered real eigenvalues of `G.degreeWeightedAdjMatrix φ` for a symmetric degree weight `φ`,
indexed in nonincreasing order by `Fin (Fintype.card V)`. -/
noncomputable def weightedAdjEigenvalues (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    Fin (Fintype.card V) → ℝ :=
  (G.isHermitian_weightedAdjMatrix φ hφ).eigenvalues₀

theorem weightedAdjEigenvalues_def (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.weightedAdjEigenvalues φ hφ = (G.isHermitian_weightedAdjMatrix φ hφ).eigenvalues₀ := rfl

/-- The ordered weighted adjacency eigenvalues `G.weightedAdjEigenvalues φ hφ` are antitone
(nonincreasing). -/
theorem weightedAdjEigenvalues_antitone (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    Antitone (G.weightedAdjEigenvalues φ hφ) :=
  (G.isHermitian_weightedAdjMatrix φ hφ).eigenvalues₀_antitone

/-- The multiset of real roots of `(G.degreeWeightedAdjMatrix φ).charpoly` coincides with the
multiset of entries of `G.weightedAdjEigenvalues φ hφ`. -/
theorem roots_charpoly_weightedAdjMatrix (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    (G.degreeWeightedAdjMatrix φ).charpoly.roots =
      Multiset.map (G.weightedAdjEigenvalues φ hφ) Finset.univ.val := by
  simpa [weightedAdjEigenvalues_def] using
    (G.isHermitian_weightedAdjMatrix φ hφ).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(G.degreeWeightedAdjMatrix φ).charpoly` over `ℝ` into its ordered
weighted eigenvalues. -/
theorem charpoly_weightedAdjMatrix_eq_prod (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    (G.degreeWeightedAdjMatrix φ).charpoly =
      ∏ i : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (G.weightedAdjEigenvalues φ hφ i)) := by
  rw [(G.isHermitian_weightedAdjMatrix φ hφ).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- The sum of the weighted adjacency eigenvalues of any finite simple graph is `0`. -/
theorem sum_weightedAdjEigenvalues_eq_zero (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    ∑ i : Fin (Fintype.card V), G.weightedAdjEigenvalues φ hφ i = 0 := by
  have hsum :
      ∑ i : Fin (Fintype.card V), G.weightedAdjEigenvalues φ hφ i =
        ∑ v : V, (G.isHermitian_weightedAdjMatrix φ hφ).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa [G.trace_weightedAdjMatrix φ] using
    (G.isHermitian_weightedAdjMatrix φ hφ).trace_eq_sum_eigenvalues.symm

/-- The **weighted spectral radius** (largest weighted eigenvalue) of a finite simple graph `G` on
a nonempty vertex set for a symmetric degree weight `φ`. -/
noncomputable def weightedSpectralRadius [Nonempty V] (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) : ℝ :=
  G.weightedAdjEigenvalues φ hφ ⟨0, Fintype.card_pos⟩

theorem weightedSpectralRadius_def [Nonempty V] (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.weightedSpectralRadius φ hφ = G.weightedAdjEigenvalues φ hφ ⟨0, Fintype.card_pos⟩ := rfl

/-- Every weighted adjacency eigenvalue is bounded above by `G.weightedSpectralRadius φ hφ`. -/
theorem weightedAdjEigenvalues_le_weightedSpectralRadius [Nonempty V] (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) (i : Fin (Fintype.card V)) :
    G.weightedAdjEigenvalues φ hφ i ≤ G.weightedSpectralRadius φ hφ :=
  G.weightedAdjEigenvalues_antitone φ hφ (Fin.zero_le i)

/-- The weighted spectral radius of any finite simple graph on a nonempty vertex set is
nonnegative (because the eigenvalues sum to `0`). -/
theorem weightedSpectralRadius_nonneg [Nonempty V] (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    0 ≤ G.weightedSpectralRadius φ hφ := by
  have hsum : (0 : ℝ) ≤ (Fintype.card V : ℝ) * G.weightedSpectralRadius φ hφ := by
    calc
      (0 : ℝ) = ∑ i : Fin (Fintype.card V), G.weightedAdjEigenvalues φ hφ i :=
        (G.sum_weightedAdjEigenvalues_eq_zero φ hφ).symm
      _ ≤ ∑ _i : Fin (Fintype.card V), G.weightedSpectralRadius φ hφ :=
        Finset.sum_le_sum fun i _ ↦ G.weightedAdjEigenvalues_le_weightedSpectralRadius φ hφ i
      _ = (Fintype.card V : ℝ) * G.weightedSpectralRadius φ hφ := by simp [nsmul_eq_mul]
  exact nonneg_of_mul_nonneg_right hsum (Nat.cast_pos.mpr Fintype.card_pos)

/-- For a symmetric degree weight `φ` that is nonnegative on all edges of `G`, every weighted
eigenvalue satisfies `|λᵢ| ≤ G.weightedSpectralRadius φ hφ`. -/
theorem abs_weightedAdjEigenvalues_le_weightedSpectralRadius [Nonempty V] (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) (hnn : ∀ u v, G.Adj u v → 0 ≤ φ (G.degree u) (G.degree v))
    (i : Fin (Fintype.card V)) :
    |G.weightedAdjEigenvalues φ hφ i| ≤ G.weightedSpectralRadius φ hφ := by
  set A := G.degreeWeightedAdjMatrix φ
  set hH : A.IsHermitian := G.isHermitian_weightedAdjMatrix φ hφ
  set e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  set b := hH.eigenvectorBasis
  set v : EuclideanSpace ℝ V := b (e i)
  set w : EuclideanSpace ℝ V := WithLp.toLp 2 (fun u : V ↦ |v.ofLp u|)
  have hv_norm : ∑ u : V, (v.ofLp u) ^ 2 = 1 := by
    have h1 := congrArg (· ^ 2) (b.norm_eq_one (e i))
    simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, one_pow] using h1
  have hw_norm_sq : ‖w‖ ^ 2 = 1 := by
    simpa only [EuclideanSpace.norm_sq_eq, w, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] using
      hv_norm
  have hinner_v : inner ℝ v (A.toEuclideanLin v) = G.weightedAdjEigenvalues φ hφ i := by
    have hmulv : A *ᵥ v.ofLp = (G.weightedAdjEigenvalues φ hφ i) • v.ofLp := by
      have h := hH.mulVec_eigenvectorBasis (e i)
      rwa [hH.eigenvalues_apply_equivOfCardEq, ← weightedAdjEigenvalues_def] at h
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, hmulv, smul_dotProduct, smul_eq_mul, dotProduct,
      show ∑ u : V, v.ofLp u * v.ofLp u = 1 by simpa only [sq] using hv_norm, mul_one]
  have hquad_apply (y : EuclideanSpace ℝ V) :
      inner ℝ y (A.toEuclideanLin y) = ∑ u : V, ∑ x : V, A u x * (y.ofLp u * y.ofLp x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct_comm]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  have hle_w : |inner ℝ v (A.toEuclideanLin v)| ≤ inner ℝ w (A.toEuclideanLin w) := by
    rw [hquad_apply v, hquad_apply w]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    have hA_nn : 0 ≤ A u x := by by_cases hux : G.Adj u x <;> simp [A, hux, hnn]
    simp only [w, abs_mul, abs_of_nonneg hA_nn]; exact le_rfl
  have hw_rayleigh : inner ℝ w (A.toEuclideanLin w) ≤ G.weightedSpectralRadius φ hφ := by
    let c : V → ℝ := fun u ↦ inner ℝ (b u) w
    have hquad : inner ℝ w (A.toEuclideanLin w) = ∑ u : V, hH.eigenvalues u * c u ^ 2 := by
      conv_lhs => rw [← b.sum_repr' w]
      simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.norm_eq_abs, sq_abs] using
        hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
    have hc_sum : ∑ u : V, c u ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) (b.repr.norm_map w)
      rw [hw_norm_sq, EuclideanSpace.norm_sq_eq] at h1
      simpa only [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, c] using h1
    rw [hquad]
    calc
      ∑ u : V, hH.eigenvalues u * c u ^ 2
          ≤ ∑ u : V, G.weightedSpectralRadius φ hφ * c u ^ 2 := by
            refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [show hH.eigenvalues u = G.weightedAdjEigenvalues φ hφ (e.symm u) by
              rw [weightedAdjEigenvalues_def, ← hH.eigenvalues_apply_equivOfCardEq,
                Equiv.apply_symm_apply]]
            exact G.weightedAdjEigenvalues_le_weightedSpectralRadius φ hφ (e.symm u)
      _ = G.weightedSpectralRadius φ hφ * ∑ u : V, c u ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = G.weightedSpectralRadius φ hφ := by rw [hc_sum, mul_one]
  rw [← hinner_v]
  exact hle_w.trans hw_rayleigh

/-- The **degree-based weighted energy** of a finite simple graph `G` with degree weight function
`φ : ℝ → ℝ → ℝ`, defined as `(G.degreeWeightedAdjMatrix φ).charpolyEnergy`. -/
noncomputable def degreeWeightedEnergy (φ : ℝ → ℝ → ℝ) : ℝ :=
  (G.degreeWeightedAdjMatrix φ).charpolyEnergy

theorem degreeWeightedEnergy_def (φ : ℝ → ℝ → ℝ) :
    G.degreeWeightedEnergy φ = (G.degreeWeightedAdjMatrix φ).charpolyEnergy := rfl

/-- The degree-based weighted energy of any finite simple graph is nonnegative. -/
theorem degreeWeightedEnergy_nonneg (φ : ℝ → ℝ → ℝ) : 0 ≤ G.degreeWeightedEnergy φ :=
  (G.degreeWeightedAdjMatrix φ).charpolyEnergy_nonneg

/-- For a symmetric degree weight `φ`, `G.degreeWeightedEnergy φ` equals the Hermitian matrix
energy of `G.degreeWeightedAdjMatrix φ`. -/
theorem weightedEnergy_eq_energy_of_symm (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.degreeWeightedEnergy φ = (G.isHermitian_weightedAdjMatrix φ hφ).energy :=
  (G.isHermitian_weightedAdjMatrix φ hφ).energy_eq_charpolyEnergy.symm

/-- For a symmetric degree weight `φ`, `G.degreeWeightedEnergy φ` equals the sum of absolute
values of the ordered weighted eigenvalues `G.weightedAdjEigenvalues φ hφ`. -/
theorem weightedEnergy_eq_sum_weightedAdjEigenvalues (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    G.degreeWeightedEnergy φ = ∑ i : Fin (Fintype.card V), |G.weightedAdjEigenvalues φ hφ i| := by
  rw [G.weightedEnergy_eq_energy_of_symm φ hφ,
    (G.isHermitian_weightedAdjMatrix φ hφ).energy_eq_sum_eigenvalues₀,
    weightedAdjEigenvalues_def]

/-- When `φ` evaluates to `1` on every adjacent pair of vertex degrees, `G.degreeWeightedEnergy φ`
recovers the ordinary graph energy `G.energy`. -/
theorem weightedEnergy_eq_energy_of_eq_one (φ : ℝ → ℝ → ℝ)
    (h1 : ∀ u v, G.Adj u v → φ (G.degree u) (G.degree v) = 1) :
    G.degreeWeightedEnergy φ = G.energy := by
  rw [degreeWeightedEnergy_def, G.weightedAdjMatrix_eq_adjMatrix_of_eq_one φ h1,
    G.energy_eq_charpolyEnergy]

/-- For the constant adjacency weight `adjWeight`, `G.degreeWeightedEnergy adjWeight` recovers the
ordinary graph energy `G.energy`. -/
theorem weightedEnergy_adjWeight_eq_energy : G.degreeWeightedEnergy adjWeight = G.energy :=
  G.weightedEnergy_eq_energy_of_eq_one adjWeight fun _ _ _ ↦ rfl

/-- On a `d`-regular finite simple graph, `G.degreeWeightedEnergy φ` equals `|φ d d| * G.energy`. -/
theorem weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree (φ : ℝ → ℝ → ℝ) {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.degreeWeightedEnergy φ = |φ d d| * G.energy := by
  rw [degreeWeightedEnergy_def, G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree φ hreg,
    ← (G.isHermitian_adjMatrix_real.smul (IsSelfAdjoint.all (φ d d))).energy_eq_charpolyEnergy,
    G.isHermitian_adjMatrix_real.energy_smul (φ d d), G.energy_eq_isHermitian_energy]

/-- A finite simple graph `G` is **$\phi$-integral** (`G.IsWeightedIntegral φ`) if every real root
of `(G.degreeWeightedAdjMatrix φ).charpoly` is an integer. -/
def IsWeightedIntegral (φ : ℝ → ℝ → ℝ) : Prop :=
  (G.degreeWeightedAdjMatrix φ).HasIntegralSpectrum

theorem isWeightedIntegral_def (φ : ℝ → ℝ → ℝ) :
    G.IsWeightedIntegral φ ↔ (G.degreeWeightedAdjMatrix φ).HasIntegralSpectrum := Iff.rfl

@[simp]
theorem isWeightedIntegral_iff (φ : ℝ → ℝ → ℝ) :
    G.IsWeightedIntegral φ ↔
      ∀ r ∈ (G.degreeWeightedAdjMatrix φ).charpoly.roots, ∃ k : ℤ, r = (k : ℝ) := Iff.rfl

/-- For a symmetric degree weight `φ`, `G` is `φ`-integral if and only if every ordered weighted
eigenvalue `G.weightedAdjEigenvalues φ hφ i` is an integer. -/
theorem isWeightedIntegral_iff_forall_weightedAdjEigenvalues (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    G.IsWeightedIntegral φ ↔
      ∀ i : Fin (Fintype.card V), ∃ k : ℤ, G.weightedAdjEigenvalues φ hφ i = (k : ℝ) := by
  rw [isWeightedIntegral_iff, G.roots_charpoly_weightedAdjMatrix φ hφ]; simp

/-- For the constant adjacency weight `adjWeight`, `G.IsWeightedIntegral adjWeight` is equivalent
to ordinary spectral integrality `G.IsIntegral`. -/
theorem isWeightedIntegral_adjWeight_iff : G.IsWeightedIntegral adjWeight ↔ G.IsIntegral := by
  rw [isWeightedIntegral_def, isIntegral_def, weightedAdjMatrix_adjWeight_eq_adjMatrix]

end WeightedSpectrumAndEnergy

@[simp]
theorem degreeWeightedEnergy_bot {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] (φ : ℝ → ℝ → ℝ) :
    (⊥ : SimpleGraph V).degreeWeightedEnergy φ = 0 := by
  rw [degreeWeightedEnergy_def, weightedAdjMatrix_bot, Matrix.charpolyEnergy_zero]

section IsoInvariance

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- Isomorphic finite simple graphs have equal weighted adjacency characteristic polynomials. -/
theorem Iso.charpoly_weightedAdjMatrix_eq (e : G ≃g H) (φ : ℝ → ℝ → ℝ) :
    (G.degreeWeightedAdjMatrix φ).charpoly = (H.degreeWeightedAdjMatrix φ).charpoly := by
  rw [← e.weightedAdjMatrix_reindex φ, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have equal degree-based weighted energies. -/
theorem Iso.weightedEnergy_eq (e : G ≃g H) (φ : ℝ → ℝ → ℝ) :
    G.degreeWeightedEnergy φ = H.degreeWeightedEnergy φ :=
  Matrix.charpolyEnergy_eq_of_charpoly_eq (e.charpoly_weightedAdjMatrix_eq φ)

/-- Isomorphic finite simple graphs have equal ordered weighted adjacency eigenvalues (up to
`finCongr` along the cardinality equivalence). -/
theorem Iso.weightedAdjEigenvalues_eq (e : G ≃g H) (φ : ℝ → ℝ → ℝ) (hφ : ∀ x y, φ x y = φ y x) :
    G.weightedAdjEigenvalues φ hφ =
      H.weightedAdjEigenvalues φ hφ ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist :
      List.ofFn (G.weightedAdjEigenvalues φ hφ) = List.ofFn (H.weightedAdjEigenvalues φ hφ) := by
    rw [weightedAdjEigenvalues_def, weightedAdjEigenvalues_def,
      ← (G.isHermitian_weightedAdjMatrix φ hφ).sort_roots_charpoly_eq_eigenvalues₀,
      ← (H.isHermitian_weightedAdjMatrix φ hφ).sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_weightedAdjMatrix_eq φ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (H.weightedAdjEigenvalues φ hφ) (Fin.ext rfl))

/-- Isomorphic finite simple graphs on nonempty vertex sets have equal weighted spectral radii. -/
theorem Iso.weightedSpectralRadius_eq [Nonempty V] [Nonempty W] (e : G ≃g H) (φ : ℝ → ℝ → ℝ)
    (hφ : ∀ x y, φ x y = φ y x) :
    G.weightedSpectralRadius φ hφ = H.weightedSpectralRadius φ hφ := by
  rw [weightedSpectralRadius_def, weightedSpectralRadius_def, e.weightedAdjEigenvalues_eq φ hφ]
  rfl

/-- Isomorphic finite simple graphs agree on `SimpleGraph.IsWeightedIntegral`. -/
theorem Iso.isWeightedIntegral_iff (e : G ≃g H) (φ : ℝ → ℝ → ℝ) :
    G.IsWeightedIntegral φ ↔ H.IsWeightedIntegral φ :=
  Matrix.hasIntegralSpectrum_iff_of_charpoly_eq (e.charpoly_weightedAdjMatrix_eq φ)

end IsoInvariance

/-- Positive non-vacuity witness on `Fin 2`: the complete graph `K₂` with `adjWeight` is
weighted-integral (eigenvalues `1` and `-1`). -/
theorem isWeightedIntegral_top_fin_two_adjWeight :
    (⊤ : SimpleGraph (Fin 2)).IsWeightedIntegral adjWeight :=
  (isWeightedIntegral_adjWeight_iff (⊤ : SimpleGraph (Fin 2))).mpr isIntegral_top_fin_two

/-- Negative witness on `Fin 2`: the complete graph `K₂` with `somborWeight` has weighted
eigenvalues `√2` and `-√2`, hence is not weighted-integral. -/
theorem not_isWeightedIntegral_top_fin_two_somborWeight :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsWeightedIntegral somborWeight := by
  have hcp :
      ((⊤ : SimpleGraph (Fin 2)).degreeWeightedAdjMatrix somborWeight).charpoly =
        Polynomial.X ^ 2 - Polynomial.C (2 : ℝ) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      degreeWeightedAdjMatrix_apply, top_adj, ne_eq, not_true_eq_false, ↓reduceIte,
      zero_ne_one, not_false_eq_true, one_ne_zero, hdeg0, hdeg1, Nat.cast_one,
      somborWeight_self zero_le_one, mul_one, map_zero, sub_zero]
    rw [neg_mul_neg, ← map_mul, Real.mul_self_sqrt (by norm_num)]
    ring
  intro h
  have hmem :
      Real.sqrt 2 ∈
        ((⊤ : SimpleGraph (Fin 2)).degreeWeightedAdjMatrix somborWeight).charpoly.roots := by
    rw [Polynomial.mem_roots
      ((⊤ : SimpleGraph (Fin 2)).degreeWeightedAdjMatrix somborWeight).charpoly_monic.ne_zero,
      Polynomial.IsRoot, hcp]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨k, hk⟩ := h (Real.sqrt 2) hmem
  exact irrational_sqrt_two.ne_int k hk

/-! ### 4. Zero-Sum Subspaces and Twin Eigenvalue Multiplicity Theorems -/

section ZeroSumSubspace

variable {V : Type*}

/-- The **zero-sum subspace** supported on a finite vertex subset `S : Finset V`, consisting of all
functions `x : V → ℝ` vanishing outside `S` and satisfying `∑ v ∈ S, x v = 0`. -/
def zeroSumSubspace (S : Finset V) : Submodule ℝ (V → ℝ) where
  carrier := {x : V → ℝ | (∀ v ∉ S, x v = 0) ∧ ∑ v ∈ S, x v = 0}
  add_mem' {x y} hx hy := by
    refine ⟨fun v hv ↦ by simp [hx.1 v hv, hy.1 v hv], ?_⟩
    rw [Finset.sum_congr rfl fun v _ ↦ Pi.add_apply x y v, Finset.sum_add_distrib, hx.2, hy.2,
      add_zero]
  zero_mem' := ⟨fun _ _ ↦ rfl, Finset.sum_const_zero⟩
  smul_mem' c {x} hx := by
    refine ⟨fun v hv ↦ by simp [hx.1 v hv], ?_⟩
    rw [Finset.sum_congr rfl fun v _ ↦ Pi.smul_apply c x v, ← Finset.smul_sum, hx.2, smul_zero]

@[simp]
theorem mem_zeroSumSubspace_iff (S : Finset V) (x : V → ℝ) :
    x ∈ zeroSumSubspace S ↔ (∀ v ∉ S, x v = 0) ∧ ∑ v ∈ S, x v = 0 := Iff.rfl

@[simp]
theorem zeroSumSubspace_empty : zeroSumSubspace (∅ : Finset V) = ⊥ := by
  ext x
  simp only [mem_zeroSumSubspace_iff, Finset.notMem_empty, not_false_eq_true, forall_const,
    Finset.sum_empty, and_true, Submodule.mem_bot, funext_iff, Pi.zero_apply]

section ZeroSumEquiv

variable [DecidableEq V] (S : Finset V) {u₀ : V} (hu₀ : u₀ ∈ S)

/-- Explicit linear equivalence between `S.erase u₀ → ℝ` and `zeroSumSubspace S` for any chosen
basepoint `u₀ ∈ S`, setting the `u₀`-coordinate to the negated sum of the remaining coordinates. -/
def zeroSumEquivErase : (S.erase u₀ → ℝ) ≃ₗ[ℝ] zeroSumSubspace S where
  toFun f :=
    ⟨fun v ↦ if hv : v ∈ S.erase u₀ then f ⟨v, hv⟩
      else if v = u₀ then -(∑ w : S.erase u₀, f w) else 0, by
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · have hv1 : v ∉ S.erase u₀ := fun h ↦ hv (Finset.mem_of_mem_erase h)
        have hv2 : v ≠ u₀ := fun h ↦ hv (h ▸ hu₀)
        simp only [hv1, hv2, ↓reduceDIte, ↓reduceIte]
      · rw [← Finset.add_sum_erase _ _ hu₀]
        have hrest : ∑ v ∈ S.erase u₀, (if hv : v ∈ S.erase u₀ then f ⟨v, hv⟩
            else if v = u₀ then -(∑ w : S.erase u₀, f w) else 0) = ∑ w : S.erase u₀, f w := by
          rw [← Finset.sum_attach (S.erase u₀)]
          exact Finset.sum_congr rfl fun w _ ↦ by simp only [w.2, ↓reduceDIte]
        rw [hrest, dite_eq_right_iff.mpr fun h ↦ absurd h (Finset.notMem_erase _ _)]
        simp only [↓reduceIte, neg_add_cancel]⟩
  invFun x w := (x : V → ℝ) w.1
  map_add' f g := by
    apply Subtype.ext; funext v; dsimp only [Submodule.coe_add, Pi.add_apply]
    by_cases hv : v ∈ S.erase u₀
    · simp only [hv, ↓reduceDIte]
    · by_cases hvu : v = u₀
      · rw [hvu]; simp only [Finset.notMem_erase, ↓reduceDIte, ↓reduceIte,
          Finset.sum_add_distrib]; ring
      · simp only [hv, hvu, ↓reduceDIte, ↓reduceIte, add_zero]
  map_smul' c f := by
    apply Subtype.ext; funext v
    dsimp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    by_cases hv : v ∈ S.erase u₀
    · simp only [hv, ↓reduceDIte]
    · by_cases hvu : v = u₀
      · rw [hvu]; simp only [Finset.notMem_erase, ↓reduceDIte, ↓reduceIte, ← Finset.mul_sum,
          mul_neg]
      · simp only [hv, hvu, ↓reduceDIte, ↓reduceIte, mul_zero]
  left_inv f := funext fun w ↦ by dsimp only; simp only [w.2, ↓reduceDIte]
  right_inv x := by
    apply Subtype.ext; funext v; dsimp only
    by_cases hv : v ∈ S.erase u₀
    · simp only [hv, ↓reduceDIte]
    · by_cases hvu : v = u₀
      · rw [hvu]; simp only [Finset.notMem_erase, ↓reduceDIte, ↓reduceIte]
        have hsum : (x : V → ℝ) u₀ + ∑ w ∈ S.erase u₀, (x : V → ℝ) w = 0 := by
          rw [Finset.add_sum_erase _ _ hu₀]; exact x.2.2
        have hcoe : ∑ w : S.erase u₀, (x : V → ℝ) w.1 = ∑ w ∈ S.erase u₀, (x : V → ℝ) w :=
          Finset.sum_coe_sort (S.erase u₀) (fun w ↦ (x : V → ℝ) w)
        linarith
      · have hvS : v ∉ S := fun h ↦ hv (Finset.mem_erase.mpr ⟨hvu, h⟩)
        simp only [hv, hvu, ↓reduceDIte, ↓reduceIte, x.2.1 v hvS]

@[simp]
theorem zeroSumEquivErase_apply_mem_erase (f : S.erase u₀ → ℝ) {v : V} (hv : v ∈ S.erase u₀) :
    (zeroSumEquivErase S hu₀ f : V → ℝ) v = f ⟨v, hv⟩ := by
  dsimp only [zeroSumEquivErase, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hv, ↓reduceDIte]

@[simp]
theorem zeroSumEquivErase_apply_self (f : S.erase u₀ → ℝ) :
    (zeroSumEquivErase S hu₀ f : V → ℝ) u₀ = -(∑ w : S.erase u₀, f w) := by
  dsimp only [zeroSumEquivErase, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [Finset.notMem_erase, ↓reduceDIte, ↓reduceIte]

@[simp]
theorem zeroSumEquivErase_apply_not_mem (f : S.erase u₀ → ℝ) {v : V} (hv : v ∉ S) :
    (zeroSumEquivErase S hu₀ f : V → ℝ) v = 0 :=
  (zeroSumEquivErase S hu₀ f).2.1 v hv

@[simp]
theorem zeroSumEquivErase_symm_apply (x : zeroSumSubspace S) (w : S.erase u₀) :
    (zeroSumEquivErase S hu₀).symm x w = (x : V → ℝ) w.1 := rfl

end ZeroSumEquiv

/-- The real vector space dimension of `zeroSumSubspace S` is `S.card - 1`. -/
theorem finrank_zeroSumSubspace (S : Finset V) :
    Module.finrank ℝ (zeroSumSubspace S) = S.card - 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · rw [zeroSumSubspace_empty, finrank_bot, Finset.card_empty]
  · rw [← (zeroSumEquivErase S hu₀).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, Module.finrank_self,
      smul_eq_mul, mul_one, Finset.card_erase_of_mem hu₀]

end ZeroSumSubspace

section TwinEigenvalues

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma weightedAdjMatrix_mulVec_apply_of_mem_zeroSumSubspace (φ : ℝ → ℝ → ℝ)
    {S : Finset V} {x : V → ℝ} (hx : x ∈ zeroSumSubspace S) (w : V) :
    (G.degreeWeightedAdjMatrix φ *ᵥ x) w =
      ∑ v ∈ S, (if G.Adj w v then φ (G.degree w) (G.degree v) else 0) * x v := by
  simp only [Matrix.mulVec, dotProduct, degreeWeightedAdjMatrix_apply]
  refine (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_).symm
  simp [hx.1 v hv]

/-- Vertices with equal neighbor finsets have equal degrees. -/
theorem degree_eq_of_neighborFinset_eq {u v : V} (h : G.neighborFinset u = G.neighborFinset v) :
    G.degree u = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree, h]

/-- Vertices with equal neighbor finsets are non-adjacent (false twins). -/
theorem not_adj_of_neighborFinset_eq {u v : V} (h : G.neighborFinset u = G.neighborFinset v) :
    ¬ G.Adj u v := by
  intro huv
  have hv : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  rw [h] at hv
  exact G.notMem_neighborFinset_self v hv

/-- **False-twin eigenvector lemma**: if all vertices in `S : Finset V` share the same neighbor
finset in `G`, then every vector `x ∈ zeroSumSubspace S` lies in the kernel of
`G.degreeWeightedAdjMatrix φ` (for any weight function `φ`, without connectedness). -/
theorem weightedAdjMatrix_mulVec_eq_zero_of_falseTwins (φ : ℝ → ℝ → ℝ) {S : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v)
    {x : V → ℝ} (hx : x ∈ zeroSumSubspace S) :
    G.degreeWeightedAdjMatrix φ *ᵥ x = 0 := by
  ext w
  rw [Pi.zero_apply, G.weightedAdjMatrix_mulVec_apply_of_mem_zeroSumSubspace φ hx w]
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  · have hconst :
        ∀ v ∈ S,
          (if G.Adj w v then φ (G.degree w) (G.degree v) else 0) * x v =
            (if G.Adj w u₀ then φ (G.degree w) (G.degree u₀) else 0) * x v := by
      intro v hv
      have hnbr := hS v hv u₀ hu₀
      have hdeg := G.degree_eq_of_neighborFinset_eq hnbr
      have hadj : G.Adj w v ↔ G.Adj w u₀ := by
        rw [G.adj_comm w v, G.adj_comm w u₀, ← G.mem_neighborFinset v w,
          ← G.mem_neighborFinset u₀ w, hnbr]
      simp [hadj, hdeg]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hx.2, mul_zero]

section FalseTwinsCharpoly

variable [DecidableEq V] (φ : ℝ → ℝ → ℝ) {S : Finset V}

/-- If all vertices in `S : Finset V` are pairwise false twins, then `zeroSumSubspace S` is
contained in the kernel of `Matrix.toLin' (G.degreeWeightedAdjMatrix φ)`. -/
theorem zeroSumSubspace_le_ker_weightedAdjMatrix_of_falseTwins
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    zeroSumSubspace S ≤ LinearMap.ker (Matrix.toLin' (G.degreeWeightedAdjMatrix φ)) := by
  intro x hx
  rw [LinearMap.mem_ker, Matrix.toLin'_apply]
  exact G.weightedAdjMatrix_mulVec_eq_zero_of_falseTwins φ hS hx

/-- **False-twin nullity lower bound**: if all vertices in `S : Finset V` are pairwise false twins,
then `S.card - 1 ≤ finrank (ker (toLin' (G.degreeWeightedAdjMatrix φ)))`. -/
theorem card_sub_one_le_finrank_ker_weightedAdjMatrix_of_falseTwins
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    S.card - 1 ≤
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.degreeWeightedAdjMatrix φ))) := by
  rw [← finrank_zeroSumSubspace S]
  exact Submodule.finrank_mono (G.zeroSumSubspace_le_ker_weightedAdjMatrix_of_falseTwins φ hS)

/-- **False-twin algebraic multiplicity lower bound**: if all vertices in `S : Finset V` are
pairwise false twins, then `0` is a root of `(G.degreeWeightedAdjMatrix φ).charpoly` of
multiplicity at least `S.card - 1`. -/
theorem le_rootMultiplicity_zero_charpoly_weightedAdjMatrix_of_falseTwins
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    S.card - 1 ≤ (G.degreeWeightedAdjMatrix φ).charpoly.rootMultiplicity 0 := by
  have hle := LinearMap.finrank_eigenspace_le (Matrix.toLin' (G.degreeWeightedAdjMatrix φ)) 0
  rw [Module.End.eigenspace_zero, Matrix.charpoly_toLin'] at hle
  exact (G.card_sub_one_le_finrank_ker_weightedAdjMatrix_of_falseTwins φ hS).trans hle

/-- **False-twin characteristic polynomial divisibility**: if all vertices in `S : Finset V` are
pairwise false twins, then `X ^ (S.card - 1)` divides `(G.degreeWeightedAdjMatrix φ).charpoly`. -/
theorem X_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_falseTwins
    (hS : ∀ u ∈ S, ∀ v ∈ S, G.neighborFinset u = G.neighborFinset v) :
    Polynomial.X ^ (S.card - 1) ∣ (G.degreeWeightedAdjMatrix φ).charpoly := by
  have hdvd := (Polynomial.le_rootMultiplicity_iff
    (G.degreeWeightedAdjMatrix φ).charpoly_monic.ne_zero).mp
    (G.le_rootMultiplicity_zero_charpoly_weightedAdjMatrix_of_falseTwins φ hS)
  simpa only [map_zero, sub_zero] using hdvd

/-- Convenience form of false-twin characteristic polynomial divisibility when every vertex of `S`
has a specified common neighbor finset `N`. -/
theorem X_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_neighborFinset_eq {N : Finset V}
    (hS : ∀ u ∈ S, G.neighborFinset u = N) :
    Polynomial.X ^ (S.card - 1) ∣ (G.degreeWeightedAdjMatrix φ).charpoly :=
  G.X_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_falseTwins φ fun u hu v hv ↦
    (hS u hu).trans (hS v hv).symm

end FalseTwinsCharpoly

section TrueTwins

variable [DecidableEq V]

/-- In a clique `S` of pairwise true twins (`N(u) \ {v} = N(v) \ {u}` for all distinct `u, v ∈ S`),
all vertices in `S` have equal degree. -/
theorem degree_eq_of_trueTwins {S : Finset V}
    (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
    (htwin : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.neighborFinset u \ {v} = G.neighborFinset v \ {u})
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) :
    G.degree u = G.degree v := by
  by_cases huv : u = v
  · rw [huv]
  · have hadj : G.Adj u v := hclique u hu v hv huv
    have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr hadj
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
    have hcard := congrArg Finset.card (htwin u hu v hv huv)
    rw [Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem,
      G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at hcard
    have hdu : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
    have hdv : 1 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hu_mem⟩
    omega

variable (φ : ℝ → ℝ → ℝ) {S : Finset V} {u₀ : V} (hu₀ : u₀ ∈ S)
  (hclique : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v)
  (htwin : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.neighborFinset u \ {v} = G.neighborFinset v \ {u})

include hu₀ hclique htwin

/-- **True-twin eigenvector lemma**: if `S : Finset V` is a clique of pairwise true twins with
basepoint `u₀ ∈ S`, then `G.degreeWeightedAdjMatrix φ` acts on `zeroSumSubspace S` as scalar
multiplication by `-φ (G.degree u₀) (G.degree u₀)` (without connectedness). -/
theorem weightedAdjMatrix_mulVec_eq_neg_smul_of_trueTwins {x : V → ℝ}
    (hx : x ∈ zeroSumSubspace S) :
    G.degreeWeightedAdjMatrix φ *ᵥ x = (-φ (G.degree u₀) (G.degree u₀)) • x := by
  ext w
  rw [Pi.smul_apply, smul_eq_mul, G.weightedAdjMatrix_mulVec_apply_of_mem_zeroSumSubspace φ hx w]
  by_cases hw : w ∈ S
  · have hdeg_w : G.degree w = G.degree u₀ := G.degree_eq_of_trueTwins hclique htwin hw hu₀
    have hterm :
        ∀ v ∈ S,
          (if G.Adj w v then φ (G.degree w) (G.degree v) else 0) * x v =
            if v = w then 0 else φ (G.degree u₀) (G.degree u₀) * x v := fun v hv ↦ by
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, hclique w hw v hv (Ne.symm hvw), hdeg_w,
          G.degree_eq_of_trueTwins hclique htwin hv hu₀]
    rw [Finset.sum_congr rfl hterm, ← Finset.add_sum_erase _ _ hw]
    simp only [↓reduceIte, zero_add]
    have herase :
        ∑ v ∈ S.erase w, (if v = w then 0 else φ (G.degree u₀) (G.degree u₀) * x v) =
          φ (G.degree u₀) (G.degree u₀) * ∑ v ∈ S.erase w, x v := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
    have hsum_erase : ∑ v ∈ S.erase w, x v = -x w := by
      have htot := hx.2; rw [← Finset.add_sum_erase _ _ hw] at htot; linarith
    rw [herase, hsum_erase]; ring
  · have hconst :
        ∀ v ∈ S,
          (if G.Adj w v then φ (G.degree w) (G.degree v) else 0) * x v =
            (if G.Adj w u₀ then φ (G.degree w) (G.degree u₀) else 0) * x v := fun v hv ↦ by
      have hadj : G.Adj w v ↔ G.Adj w u₀ := by
        by_cases hvu : v = u₀
        · rw [hvu]
        · have hwv : w ≠ v := fun h ↦ hw (h ▸ hv)
          have hwu : w ≠ u₀ := fun h ↦ hw (h ▸ hu₀)
          have hmem : w ∈ G.neighborFinset v \ {u₀} ↔ w ∈ G.neighborFinset u₀ \ {v} := by
            rw [htwin v hv u₀ hu₀ hvu]
          simp only [Finset.mem_sdiff, Finset.mem_singleton, hwu, hwv, not_false_eq_true,
            and_true, mem_neighborFinset] at hmem
          simpa only [G.adj_comm w v, G.adj_comm w u₀] using hmem
      simp [hadj, G.degree_eq_of_trueTwins hclique htwin hv hu₀]
    rw [Finset.sum_congr rfl hconst, ← Finset.mul_sum, hx.2, mul_zero, hx.1 w hw, mul_zero]

/-- If `S : Finset V` is a clique of pairwise true twins with `u₀ ∈ S`, then `zeroSumSubspace S`
lies inside the `(-φ (G.degree u₀) (G.degree u₀))`-eigenspace of
`Matrix.toLin' (G.degreeWeightedAdjMatrix φ)`. -/
theorem zeroSumSubspace_le_eigenspace_weightedAdjMatrix_of_trueTwins :
    zeroSumSubspace S ≤
      Module.End.eigenspace (Matrix.toLin' (G.degreeWeightedAdjMatrix φ))
        (-φ (G.degree u₀) (G.degree u₀)) := fun _ hx ↦ by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
  exact G.weightedAdjMatrix_mulVec_eq_neg_smul_of_trueTwins φ hu₀ hclique htwin hx

/-- **True-twin geometric multiplicity lower bound**: if `S : Finset V` is a clique of pairwise
true twins with `u₀ ∈ S`, then the geometric multiplicity of `-φ (G.degree u₀) (G.degree u₀)` in
`G.degreeWeightedAdjMatrix φ` is at least `S.card - 1`. -/
theorem card_sub_one_le_finrank_eigenspace_weightedAdjMatrix_of_trueTwins :
    S.card - 1 ≤
      Module.finrank ℝ
        (Module.End.eigenspace (Matrix.toLin' (G.degreeWeightedAdjMatrix φ))
          (-φ (G.degree u₀) (G.degree u₀))) := by
  rw [← finrank_zeroSumSubspace S]
  exact Submodule.finrank_mono
    (G.zeroSumSubspace_le_eigenspace_weightedAdjMatrix_of_trueTwins φ hu₀ hclique htwin)

/-- **True-twin algebraic multiplicity lower bound**: if `S : Finset V` is a clique of pairwise
true twins with `u₀ ∈ S`, then `-φ (G.degree u₀) (G.degree u₀)` is a root of
`(G.degreeWeightedAdjMatrix φ).charpoly` of multiplicity at least `S.card - 1`. -/
theorem le_rootMultiplicity_neg_charpoly_weightedAdjMatrix_of_trueTwins :
    S.card - 1 ≤
      (G.degreeWeightedAdjMatrix φ).charpoly.rootMultiplicity (-φ (G.degree u₀) (G.degree u₀)) := by
  have hle := LinearMap.finrank_eigenspace_le (Matrix.toLin' (G.degreeWeightedAdjMatrix φ))
    (-φ (G.degree u₀) (G.degree u₀))
  rw [Matrix.charpoly_toLin'] at hle
  exact (G.card_sub_one_le_finrank_eigenspace_weightedAdjMatrix_of_trueTwins φ hu₀ hclique
    htwin).trans hle

/-- **True-twin characteristic polynomial divisibility**: if `S : Finset V` is a clique of pairwise
true twins with `u₀ ∈ S`, then `(X + C (φ (G.degree u₀) (G.degree u₀))) ^ (S.card - 1)` divides
`(G.degreeWeightedAdjMatrix φ).charpoly`. -/
theorem X_add_C_pow_sub_one_dvd_charpoly_weightedAdjMatrix_of_trueTwins :
    (Polynomial.X + Polynomial.C (φ (G.degree u₀) (G.degree u₀))) ^ (S.card - 1) ∣
      (G.degreeWeightedAdjMatrix φ).charpoly := by
  have hdvd := (Polynomial.le_rootMultiplicity_iff
    (G.degreeWeightedAdjMatrix φ).charpoly_monic.ne_zero).mp
    (G.le_rootMultiplicity_neg_charpoly_weightedAdjMatrix_of_trueTwins φ hu₀ hclique htwin)
  simpa only [map_neg, sub_neg_eq_add] using hdvd

end TrueTwins

end TwinEigenvalues

end SimpleGraph
