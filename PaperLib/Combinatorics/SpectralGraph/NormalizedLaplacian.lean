/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# The Normalized Graph Laplacian

This module develops Fan Chung's normalized Laplacian matrix `SimpleGraph.normLapMatrix`
(imported from `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger`, with the
Moore–Penrose diagonal convention at isolated vertices), together with the degree square-root
scaling matrices `SimpleGraph.sqrtDegMatrix` and `SimpleGraph.invSqrtDegMatrix`, unconditional
algebraic factorizations connecting the normalized and combinatorial Laplacians, edge-sum
quadratic-form identities, the universal spectral enclosure `[0, 2]`, isomorphism invariance, and
concrete sharpness witnesses.

## Main declarations

- **Degree square-root scaling matrices**: `SimpleGraph.sqrtDegMatrix`,
  `SimpleGraph.sqrtDegMatrix_def`, `SimpleGraph.invSqrtDegMatrix`,
  `SimpleGraph.invSqrtDegMatrix_def`, `SimpleGraph.sqrtDegMatrix_mul_invSqrtDegMatrix`,
  `SimpleGraph.invSqrtDegMatrix_mul_sqrtDegMatrix`.
- **Normalized Laplacian entry API and trace** (extending `SimpleGraph.normLapMatrix`,
  `SimpleGraph.normLapMatrix_def`, `SimpleGraph.isSymm_normLapMatrix`,
  `SimpleGraph.isHermitian_normLapMatrix`, and `SimpleGraph.posSemidef_normLapMatrix` from
  `CslibFrontier.Foundations.Combinatorics.SimpleGraph.Cheeger`):
  `SimpleGraph.normLapMatrix_apply_self`,
  `SimpleGraph.normLapMatrix_apply_self_of_degree_eq_zero`,
  `SimpleGraph.normLapMatrix_apply_self_of_degree_pos`, `SimpleGraph.normLapMatrix_apply_of_adj`,
  `SimpleGraph.normLapMatrix_apply_of_adj_eq_inv_mul`,
  `SimpleGraph.normLapMatrix_apply_of_ne_not_adj`, `SimpleGraph.normLapMatrix_bot`,
  `SimpleGraph.trace_normLapMatrix`.
- **Unconditional factorizations and nullspace**:
  `SimpleGraph.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul`,
  `SimpleGraph.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix`,
  `SimpleGraph.normLapMatrix_mulVec_sqrtDeg_eq_zero`,
  `SimpleGraph.dotProduct_normLapMatrix_mulVec_sqrtDeg`.
- **Quadratic forms and spectral enclosure `[0, 2]`**:
  `SimpleGraph.dotProduct_lapMatrix_mulVec_eq_half_sum`,
  `SimpleGraph.dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset`,
  `SimpleGraph.dotProduct_normLapMatrix_mulVec_eq_half_sum`,
  `SimpleGraph.dotProduct_normLapMatrix_mulVec_eq_sum_edgeFinset`,
  `SimpleGraph.dotProduct_normLapMatrix_mulVec_eq_zero_iff`,
  `SimpleGraph.normLapMatrix_mulVec_eq_zero_iff`,
  `SimpleGraph.dotProduct_normLapMatrix_mulVec_le_two_mul`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_nonneg`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_le_two`.
- **Isomorphism invariance**: `SimpleGraph.Iso.normLapMatrix_reindex`,
  `SimpleGraph.Iso.charpoly_normLapMatrix_eq`, `SimpleGraph.Iso.eigenvalues₀_normLapMatrix_eq`.
- **Concrete witnesses**: `SimpleGraph.normLapMatrix_bot_fin_one`,
  `SimpleGraph.exists_normLapMatrix_eq_zero_fin_one`, `SimpleGraph.normLapMatrix_top_fin_two`,
  `SimpleGraph.normLapMatrix_top_fin_two_mulVec_one`,
  `SimpleGraph.normLapMatrix_top_fin_two_mulVec_alt`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_two_zero`,
  `SimpleGraph.eigenvalues₀_normLapMatrix_top_fin_two_one`,
  `SimpleGraph.normLapMatrix_top_fin_two_ne_zero`.
-/

@[expose] public section

open Finset Matrix

namespace SimpleGraph

/-! ### 1. Degree Square-Root Scaling Matrices -/

section ScalingMatrices

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The diagonal matrix `D^{1/2}` whose `(v, v)`-entry is `√(deg_G(v))`. -/
noncomputable def sqrtDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ Real.sqrt (G.degree v)

/-- Definitional expansion of `SimpleGraph.sqrtDegMatrix`. -/
theorem sqrtDegMatrix_def :
    G.sqrtDegMatrix = Matrix.diagonal fun v ↦ Real.sqrt (G.degree v) :=
  rfl

@[simp, grind =]
theorem sqrtDegMatrix_apply_self (u : V) :
    G.sqrtDegMatrix u u = Real.sqrt (G.degree u) := by
  simp [sqrtDegMatrix_def]

@[simp, grind =]
theorem sqrtDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    G.sqrtDegMatrix u v = 0 := by
  simp [sqrtDegMatrix_def, h]

@[simp, grind =]
theorem sqrtDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (G.sqrtDegMatrix *ᵥ x) v = Real.sqrt (G.degree v) * x v := by
  rw [sqrtDegMatrix_def, Matrix.mulVec_diagonal]

/-- The degree square-root matrix `G.sqrtDegMatrix` is symmetric. -/
theorem isSymm_sqrtDegMatrix : G.sqrtDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

/-- The degree square-root matrix `G.sqrtDegMatrix` is Hermitian. -/
theorem isHermitian_sqrtDegMatrix : G.sqrtDegMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

@[simp]
theorem sqrtDegMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).sqrtDegMatrix = 0 := by
  ext u v
  by_cases h : u = v <;> simp [h]

/-- The Moore–Penrose inverse square-root degree matrix `D^{-1/2}`, whose `(v, v)`-entry is
`(√(deg_G(v)))⁻¹` (which evaluates to `0` at isolated vertices `deg_G(v) = 0`). -/
noncomputable def invSqrtDegMatrix : Matrix V V ℝ :=
  Matrix.diagonal fun v ↦ (Real.sqrt (G.degree v))⁻¹

/-- Definitional expansion of `SimpleGraph.invSqrtDegMatrix`. -/
theorem invSqrtDegMatrix_def :
    G.invSqrtDegMatrix = Matrix.diagonal fun v ↦ (Real.sqrt (G.degree v))⁻¹ :=
  rfl

@[simp, grind =]
theorem invSqrtDegMatrix_apply_self (u : V) :
    G.invSqrtDegMatrix u u = (Real.sqrt (G.degree u))⁻¹ := by
  simp [invSqrtDegMatrix_def]

@[simp, grind =]
theorem invSqrtDegMatrix_apply_of_ne {u v : V} (h : u ≠ v) :
    G.invSqrtDegMatrix u v = 0 := by
  simp [invSqrtDegMatrix_def, h]

@[simp, grind =]
theorem invSqrtDegMatrix_mulVec_apply (x : V → ℝ) (v : V) :
    (G.invSqrtDegMatrix *ᵥ x) v = (Real.sqrt (G.degree v))⁻¹ * x v := by
  rw [invSqrtDegMatrix_def, Matrix.mulVec_diagonal]

/-- The inverse square-root degree matrix `G.invSqrtDegMatrix` is symmetric. -/
theorem isSymm_invSqrtDegMatrix : G.invSqrtDegMatrix.IsSymm :=
  Matrix.isSymm_diagonal _

/-- The inverse square-root degree matrix `G.invSqrtDegMatrix` is Hermitian. -/
theorem isHermitian_invSqrtDegMatrix : G.invSqrtDegMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _

@[simp]
theorem invSqrtDegMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).invSqrtDegMatrix = 0 := by
  ext u v
  by_cases h : u = v <;> simp [h]

/-- Multiplying `D^{1/2}` by `D^{-1/2}` yields the orthogonal projection onto non-isolated
vertices. -/
theorem sqrtDegMatrix_mul_invSqrtDegMatrix :
    G.sqrtDegMatrix * G.invSqrtDegMatrix =
      Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1 := by
  rw [sqrtDegMatrix_def, invSqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  by_cases hv : G.degree v = 0 <;> simp [hv]

/-- Multiplying `D^{-1/2}` by `D^{1/2}` yields the orthogonal projection onto non-isolated
vertices. -/
theorem invSqrtDegMatrix_mul_sqrtDegMatrix :
    G.invSqrtDegMatrix * G.sqrtDegMatrix =
      Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1 := by
  rw [invSqrtDegMatrix_def, sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  funext v
  by_cases hv : G.degree v = 0 <;> simp [hv]

end ScalingMatrices

/-! ### 2. Normalized Laplacian Matrix and Entry API -/

section NormLapMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp, grind =]
theorem normLapMatrix_apply_self (u : V) :
    G.normLapMatrix u u = if G.degree u = 0 then 0 else 1 := by
  simp [G.normLapMatrix_apply]

/-- At an isolated vertex (`deg_G(u) = 0`), the diagonal entry of `G.normLapMatrix` is `0`. -/
theorem normLapMatrix_apply_self_of_degree_eq_zero {u : V} (h : G.degree u = 0) :
    G.normLapMatrix u u = 0 := by
  simp [h]

/-- At a non-isolated vertex (`0 < deg_G(u)`), the diagonal entry of `G.normLapMatrix` is `1`. -/
theorem normLapMatrix_apply_self_of_degree_pos {u : V} (h : 0 < G.degree u) :
    G.normLapMatrix u u = 1 := by
  simp [h.ne']

@[simp, grind =]
theorem normLapMatrix_apply_of_adj {u v : V} (h : G.Adj u v) :
    G.normLapMatrix u v = -(Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by
  simp [G.normLapMatrix_apply, h.ne, h]

/-- Equivalent factored form of an adjacent off-diagonal entry of `G.normLapMatrix`. -/
theorem normLapMatrix_apply_of_adj_eq_inv_mul {u v : V} (h : G.Adj u v) :
    G.normLapMatrix u v = -(Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ := by
  rw [normLapMatrix_apply_of_adj G h, Real.sqrt_mul (Nat.cast_nonneg _)]

@[simp, grind =]
theorem normLapMatrix_apply_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.normLapMatrix u v = 0 := by
  simp [G.normLapMatrix_apply, hne, hnadj]

@[simp]
theorem normLapMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).normLapMatrix = 0 := by
  ext u v
  by_cases h : u = v
  · subst h; simp
  · simp [h]

/-- The trace of `G.normLapMatrix` counts the number of non-isolated vertices of `G`. -/
theorem trace_normLapMatrix :
    G.normLapMatrix.trace = ∑ v : V, if G.degree v = 0 then (0 : ℝ) else 1 := by
  simp [Matrix.trace]

end NormLapMatrix

/-! ### 3. Unconditional Algebraic Factorizations and Nullspace Vector -/

section Factorization

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma degree_pos_of_adj {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Unconditional congruence factorization `ℒ(G) = D^{-1/2} L(G) D^{-1/2}`, valid even in the
presence of isolated vertices under the Moore–Penrose convention `0⁻¹ = 0`. -/
theorem normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul :
    G.normLapMatrix = G.invSqrtDegMatrix * G.lapMatrix ℝ * G.invSqrtDegMatrix := by
  rw [G.normLapMatrix_def, G.degInvSqrtMatrix_def, G.invSqrtDegMatrix_def]

/-- Unconditional inverse congruence factorization `D^{1/2} ℒ(G) D^{1/2} = L(G)`, valid even when
`G` has isolated vertices. -/
theorem sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix :
    G.sqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix = G.lapMatrix ℝ := by
  ext u v
  rw [sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    simp only [normLapMatrix_apply_self, lapMatrix, Matrix.sub_apply, degMatrix,
      Matrix.diagonal_apply_eq, adjMatrix_apply, G.loopless.irrefl u, ↓reduceIte, sub_zero]
    by_cases hdeg : G.degree u = 0
    · simp [hdeg]
    · simp only [hdeg, ↓reduceIte, mul_one]
      exact Real.mul_self_sqrt (Nat.cast_nonneg _)
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj]
      simp only [lapMatrix, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ huv,
        adjMatrix_apply, hadj, ↓reduceIte, zero_sub]
      have hu : Real.sqrt (G.degree u) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj))).ne'
      have hv : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (G.degree_pos_of_adj hadj.symm))).ne'
      field_simp [hu, hv]
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv hadj]
      simp [lapMatrix, degMatrix, huv, adjMatrix_apply, hadj]

/-- The vector `v ↦ √(deg_G(v))` always lies in the kernel of `G.normLapMatrix`. -/
theorem normLapMatrix_mulVec_sqrtDeg_eq_zero :
    G.normLapMatrix *ᵥ (fun v ↦ Real.sqrt (G.degree v)) = 0 := by
  let c : V → ℝ := fun v ↦ if G.degree v = 0 then 0 else 1
  have hinv : G.invSqrtDegMatrix *ᵥ (fun v ↦ Real.sqrt (G.degree v)) = c := by
    ext v
    rw [invSqrtDegMatrix_mulVec_apply]
    by_cases hv : G.degree v = 0 <;> simp [c, hv]
  have hlap : G.lapMatrix ℝ *ᵥ c = 0 := by
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    intro u v hadj
    have hu : G.degree u ≠ 0 := (G.degree_pos_of_adj hadj).ne'
    have hv : G.degree v ≠ 0 := (G.degree_pos_of_adj hadj.symm).ne'
    simp [c, hu, hv]
  rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hinv, hlap, Matrix.mulVec_zero]

/-- Change-of-variables identity equating the normalized Laplacian quadratic form at `D^{1/2} x`
with the combinatorial Laplacian quadratic form at `x`. -/
theorem dotProduct_normLapMatrix_mulVec_sqrtDeg (x : V → ℝ) :
    dotProduct (G.sqrtDegMatrix *ᵥ x) (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ x)) =
      dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
  calc dotProduct (G.sqrtDegMatrix *ᵥ x) (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ x))
      = dotProduct (x ᵥ* G.sqrtDegMatrixᵀ) (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ x)) := by
        rw [Matrix.vecMul_transpose]
    _ = dotProduct (x ᵥ* G.sqrtDegMatrix) (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ x)) := by
        rw [G.isSymm_sqrtDegMatrix.eq]
    _ = dotProduct x (G.sqrtDegMatrix *ᵥ (G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ x))) := by
        rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct x ((G.sqrtDegMatrix * G.normLapMatrix * G.sqrtDegMatrix) *ᵥ x) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct x (G.lapMatrix ℝ *ᵥ x) := by
        rw [G.sqrtDegMatrix_mul_normLapMatrix_mul_sqrtDegMatrix_eq_lapMatrix]

end Factorization

/-! ### 4. Quadratic Forms, Positive Semidefiniteness, and Spectral Bounds -/

section QuadraticAndSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] in
private lemma sum_ite_adj_eq_two_nsmul_sum_edgeFinset {M : Type*} [AddCommMonoid M]
    (g : Sym2 V → M) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) =
      2 • ∑ e ∈ G.edgeFinset, g e := by
  classical
  have hpair :
      ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) =
        ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd)) ?_ ?_ ?_ ?_
    · intro d _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩
    · intro d₁ _ d₂ _ h
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h
    · intro p hp
      exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
    · intro d _
      rfl
  rw [hpair, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
    (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge
      = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e :=
        Finset.sum_congr rfl fun d hd ↦ congrArg g (Finset.mem_filter.mp hd).2
    _ = #(Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)) • g e := Finset.sum_const _
    _ = 2 • g e := by rw [G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]

/-- Half-sum quadratic-form identity for the combinatorial Laplacian `G.lapMatrix R` over any
characteristic-zero field `R`. -/
theorem dotProduct_lapMatrix_mulVec_eq_half_sum {R : Type*} [Field R] [CharZero R] (x : V → R) :
    dotProduct x (G.lapMatrix R *ᵥ x) =
      2⁻¹ * ∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0 := by
  have h := G.lapMatrix_toLinearMap₂' R x
  rw [Matrix.toLinearMap₂'_apply', div_eq_inv_mul] at h
  exact h

/-- Edge-sum quadratic-form identity for the combinatorial Laplacian `G.lapMatrix R` over any
characteristic-zero field `R`. -/
theorem dotProduct_lapMatrix_mulVec_eq_sum_edgeFinset {R : Type*} [Field R] [CharZero R]
    (x : V → R) :
    dotProduct x (G.lapMatrix R *ᵥ x) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩ e := by
  let g : Sym2 V → R := Sym2.lift ⟨fun u v ↦ (x u - x v) ^ 2, fun u v ↦ by ring⟩
  have hsum :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (x u - x v) ^ 2 else 0) =
        2 • ∑ e ∈ G.edgeFinset, g e :=
    G.sum_ite_adj_eq_two_nsmul_sum_edgeFinset g
  rw [G.dotProduct_lapMatrix_mulVec_eq_half_sum x, hsum, nsmul_eq_mul, Nat.cast_ofNat,
    inv_mul_cancel_left₀ two_ne_zero]

/-- Half-sum quadratic-form identity for the normalized Laplacian `G.normLapMatrix`. -/
theorem dotProduct_normLapMatrix_mulVec_eq_half_sum (y : V → ℝ) :
    dotProduct y (G.normLapMatrix *ᵥ y) =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2
        else 0 := by
  have hquad :
      dotProduct y (G.normLapMatrix *ᵥ y) =
        dotProduct (G.invSqrtDegMatrix *ᵥ y) (G.lapMatrix ℝ *ᵥ (G.invSqrtDegMatrix *ᵥ y)) := by
    rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      show y ᵥ* G.invSqrtDegMatrix = G.invSqrtDegMatrix *ᵥ y by
        rw [← Matrix.vecMul_transpose, G.isSymm_invSqrtDegMatrix.eq]]
  rw [hquad, G.dotProduct_lapMatrix_mulVec_eq_half_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [invSqrtDegMatrix_mulVec_apply, div_eq_inv_mul]

/-- Edge-sum quadratic-form identity for the normalized Laplacian `G.normLapMatrix`. -/
theorem dotProduct_normLapMatrix_mulVec_eq_sum_edgeFinset (y : V → ℝ) :
    dotProduct y (G.normLapMatrix *ᵥ y) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2,
          fun u v ↦ by ring⟩ e := by
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2,
      fun u v ↦ by ring⟩
  have hsum :
      ∑ u : V, ∑ v : V,
          (if G.Adj u v then (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2
            else 0) =
        2 • ∑ e ∈ G.edgeFinset, g e :=
    G.sum_ite_adj_eq_two_nsmul_sum_edgeFinset g
  rw [G.dotProduct_normLapMatrix_mulVec_eq_half_sum y, hsum, nsmul_eq_mul, Nat.cast_ofNat,
    inv_mul_cancel_left₀ two_ne_zero]

/-- The normalized Laplacian quadratic form vanishes at `y` if and only if
`v ↦ y v / √(deg_G(v))` is constant along every edge of `G`. -/
theorem dotProduct_normLapMatrix_mulVec_eq_zero_iff (y : V → ℝ) :
    dotProduct y (G.normLapMatrix *ᵥ y) = 0 ↔
      ∀ u v : V, G.Adj u v → y u / Real.sqrt (G.degree u) = y v / Real.sqrt (G.degree v) := by
  rw [G.dotProduct_normLapMatrix_mulVec_eq_half_sum]
  simp (disch := intros; positivity) [Finset.sum_eq_zero_iff_of_nonneg, sub_eq_zero]

/-- A vector `y` lies in the kernel of `G.normLapMatrix` if and only if `v ↦ y v / √(deg_G(v))`
is constant along every edge of `G`. -/
theorem normLapMatrix_mulVec_eq_zero_iff (y : V → ℝ) :
    G.normLapMatrix *ᵥ y = 0 ↔
      ∀ u v : V, G.Adj u v → y u / Real.sqrt (G.degree u) = y v / Real.sqrt (G.degree v) := by
  rw [← G.posSemidef_normLapMatrix.toLinearMap₂'_zero_iff, star_trivial,
    Matrix.toLinearMap₂'_apply', G.dotProduct_normLapMatrix_mulVec_eq_zero_iff]

/-- Universal Rayleigh upper bound `yᵀ ℒ(G) y ≤ 2 yᵀ y` for the normalized Laplacian. -/
theorem dotProduct_normLapMatrix_mulVec_le_two_mul (y : V → ℝ) :
    dotProduct y (G.normLapMatrix *ᵥ y) ≤ 2 * dotProduct y y := by
  rw [G.dotProduct_normLapMatrix_mulVec_eq_half_sum]
  let f : V → ℝ := fun u ↦ y u / Real.sqrt (G.degree u)
  have hterm :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) ≤
        ∑ u : V, ∑ v : V, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) := by
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    split_ifs
    · nlinarith [sq_nonneg (f u + f v)]
    · exact le_rfl
  have hsplit :
      ∑ u : V, ∑ v : V, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) =
        2 * ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) +
          2 * ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  have hsymm :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [G.adj_comm]
  have hsingle :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) ≤ dotProduct y y := by
    simp only [dotProduct]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hinner :
        ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) = (G.degree u : ℝ) * f u ^ 2 := by
      rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      split_ifs <;> simp
    rw [hinner]
    by_cases hdeg : G.degree u = 0
    · simp only [hdeg, Nat.cast_zero, zero_mul]
      exact mul_self_nonneg (y u)
    · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      have hsq : (Real.sqrt (G.degree u)) ^ 2 = G.degree u := Real.sq_sqrt hpos.le
      simp only [f, div_pow, hsq]
      rw [mul_div_cancel₀ _ hpos.ne', sq]
  calc 2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0)
      ≤ 2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then 2 * f u ^ 2 + 2 * f v ^ 2 else 0) :=
        mul_le_mul_of_nonneg_left hterm (by norm_num)
    _ = 2 * ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) := by
        rw [hsplit, hsymm]; ring
    _ ≤ 2 * dotProduct y y := mul_le_mul_of_nonneg_left hsingle (by norm_num)

/-- Every sorted eigenvalue of `G.normLapMatrix` is nonnegative. -/
theorem eigenvalues₀_normLapMatrix_nonneg (i : Fin (Fintype.card V)) :
    0 ≤ G.isHermitian_normLapMatrix.eigenvalues₀ i :=
  G.posSemidef_normLapMatrix.eigenvalues₀_nonneg i

/-- Every sorted eigenvalue of `G.normLapMatrix` is at most `2`. -/
theorem eigenvalues₀_normLapMatrix_le_two (i : Fin (Fintype.card V)) :
    G.isHermitian_normLapMatrix.eigenvalues₀ i ≤ 2 := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := G.isHermitian_normLapMatrix.eigenvectorBasis
  have hre : G.isHermitian_normLapMatrix.eigenvalues₀ i =
      dotProduct (⇑(b j)) (G.normLapMatrix *ᵥ ⇑(b j)) := by
    have heq := G.isHermitian_normLapMatrix.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at heq
    rw [← G.isHermitian_normLapMatrix.eigenvalues_apply_equivOfCardEq i]
    exact heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  calc G.isHermitian_normLapMatrix.eigenvalues₀ i
      = dotProduct (⇑(b j)) (G.normLapMatrix *ᵥ ⇑(b j)) := hre
    _ ≤ 2 * dotProduct (⇑(b j)) (⇑(b j)) := G.dotProduct_normLapMatrix_mulVec_le_two_mul _
    _ = 2 := by rw [hnorm, mul_one]

end QuadraticAndSpectrum

/-! ### 5. Graph Isomorphism Invariance -/

section Isomorphism

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_degree_eq (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v :=
  e.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦ ⟨e.symm w, e.apply_symm_apply w⟩

/-- A graph isomorphism `e : G ≃g H` conjugates `G.normLapMatrix` to `H.normLapMatrix` via
`Matrix.reindex`. -/
theorem Iso.normLapMatrix_reindex (e : G ≃g H) :
    H.normLapMatrix = G.normLapMatrix.reindex e e := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  let u' : V := (e : V ≃ W).symm u
  let v' : V := (e : V ≃ W).symm v
  have hu' : e u' = u := (e : V ≃ W).apply_symm_apply u
  have hv' : e v' = v := (e : V ≃ W).apply_symm_apply v
  have hu : H.degree u = G.degree u' := by rw [← hu', iso_degree_eq]
  have hv : H.degree v = G.degree v' := by rw [← hv', iso_degree_eq]
  change H.normLapMatrix u v = G.normLapMatrix u' v'
  by_cases huv : u = v
  · subst huv
    have heq : u' = v' := rfl
    rw [heq, H.normLapMatrix_apply_self, G.normLapMatrix_apply_self, hv]
  · have huv' : u' ≠ v' := fun h ↦ huv (by rw [← hu', ← hv', h])
    by_cases hadj : H.Adj u v
    · have hadj' : G.Adj u' v' := by rwa [← hu', ← hv', e.map_rel_iff] at hadj
      rw [H.normLapMatrix_apply_of_adj hadj, G.normLapMatrix_apply_of_adj hadj', hu, hv]
    · have hadj' : ¬ G.Adj u' v' := fun h ↦ hadj (by rw [← hu', ← hv']; exact e.map_rel_iff.mpr h)
      rw [H.normLapMatrix_apply_of_ne_not_adj huv hadj,
        G.normLapMatrix_apply_of_ne_not_adj huv' hadj']

/-- Isomorphic finite simple graphs have equal normalized Laplacian characteristic polynomials. -/
theorem Iso.charpoly_normLapMatrix_eq (e : G ≃g H) :
    G.normLapMatrix.charpoly = H.normLapMatrix.charpoly := by
  rw [e.normLapMatrix_reindex, Matrix.charpoly_reindex]

/-- Isomorphic finite simple graphs have identical sorted normalized Laplacian eigenvalues up to
`finCongr`. -/
theorem Iso.eigenvalues₀_normLapMatrix_eq (e : G ≃g H) :
    H.isHermitian_normLapMatrix.eigenvalues₀ =
      G.isHermitian_normLapMatrix.eigenvalues₀ ∘ finCongr (Fintype.card_congr e.toEquiv).symm := by
  have hlist :
      List.ofFn H.isHermitian_normLapMatrix.eigenvalues₀ =
        List.ofFn G.isHermitian_normLapMatrix.eigenvalues₀ := by
    rw [← H.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      ← G.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
      e.charpoly_normLapMatrix_eq]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiV : i.val < Fintype.card V := (Fintype.card_congr e.toEquiv).symm ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiV, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.ext rfl))

end Isomorphism

/-! ### 6. Concrete Witnesses and Sharpness of the `[0, 2]` Spectral Enclosure -/

section Witnesses

/-- On `Fin 1`, the edgeless graph has zero normalized Laplacian under the Moore–Penrose
isolated-vertex convention. -/
theorem normLapMatrix_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).normLapMatrix = 0 :=
  normLapMatrix_bot

/-- Existence witness on `Fin 1` for the Moore–Penrose isolated-vertex convention. -/
theorem exists_normLapMatrix_eq_zero_fin_one :
    ∃ G : SimpleGraph (Fin 1), ∀ [DecidableRel G.Adj], G.normLapMatrix = 0 :=
  ⟨⊥, fun {_} ↦ normLapMatrix_bot⟩

/-- The normalized Laplacian of the complete graph `K₂ = (⊤ : SimpleGraph (Fin 2))` equals
`![![1, -1], ![-1, 1]]`. -/
theorem normLapMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).normLapMatrix = Matrix.of ![![(1 : ℝ), -1], ![-1, 1]] := by
  have hdeg : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree i = 1 :=
    fun i ↦ IsRegularOfDegree.top.degree_eq i
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hdeg]

/-- The vector `![1, 1]` is an eigenvector of `ℒ(K₂)` with eigenvalue `0`. -/
theorem normLapMatrix_top_fin_two_mulVec_one :
    (⊤ : SimpleGraph (Fin 2)).normLapMatrix *ᵥ ![(1 : ℝ), 1] = 0 := by
  rw [normLapMatrix_top_fin_two]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The vector `![1, -1]` is an eigenvector of `ℒ(K₂)` with eigenvalue `2`. -/
theorem normLapMatrix_top_fin_two_mulVec_alt :
    (⊤ : SimpleGraph (Fin 2)).normLapMatrix *ᵥ ![(1 : ℝ), -1] = (2 : ℝ) • ![(1 : ℝ), -1] := by
  rw [normLapMatrix_top_fin_two]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

private lemma trace_and_det_normLapMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).normLapMatrix.trace = 2 ∧
      (⊤ : SimpleGraph (Fin 2)).normLapMatrix.det = 0 := by
  rw [normLapMatrix_top_fin_two]
  constructor
  · simp [Matrix.trace, Fin.sum_univ_two]; norm_num
  · simp [Matrix.det_fin_two]

private lemma sum_eigenvalues₀_normLapMatrix_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ 0 +
      (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ 1 = 2 := by
  let hH := (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix
  let c : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  let e : Fin 2 ≃ Fin 2 :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm.trans c.symm
  have hsum := hH.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hsum
  rw [trace_and_det_normLapMatrix_top_fin_two.1,
    Fintype.sum_equiv e (fun x ↦ hH.eigenvalues x) (fun i ↦ hH.eigenvalues₀ (c i))
      (fun x ↦ by simp [Matrix.IsHermitian.eigenvalues, e]),
    Fin.sum_univ_two] at hsum
  exact hsum.symm

/-- The largest normalized Laplacian eigenvalue of `K₂` attains the sharp upper bound `2`. -/
theorem eigenvalues₀_normLapMatrix_top_fin_two_zero :
    (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ 0 = 2 := by
  let hH := (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix
  let c : Fin 2 ≃ Fin (Fintype.card (Fin 2)) := finCongr (Fintype.card_fin 2).symm
  let e : Fin 2 ≃ Fin 2 :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 2)))).symm.trans c.symm
  have htr : hH.eigenvalues₀ 0 + hH.eigenvalues₀ 1 = 2 :=
    sum_eigenvalues₀_normLapMatrix_top_fin_two
  have hdet : hH.eigenvalues₀ 0 * hH.eigenvalues₀ 1 = 0 := by
    have hprod := hH.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hprod
    rw [trace_and_det_normLapMatrix_top_fin_two.2,
      Fintype.prod_equiv e (fun x ↦ hH.eigenvalues x) (fun i ↦ hH.eigenvalues₀ (c i))
        (fun x ↦ by simp [Matrix.IsHermitian.eigenvalues, e]),
      Fin.prod_univ_two] at hprod
    exact hprod.symm
  have hanti : hH.eigenvalues₀ 1 ≤ hH.eigenvalues₀ 0 :=
    hH.eigenvalues₀_antitone (by decide : (0 : Fin 2) ≤ 1)
  rcases mul_eq_zero.mp hdet with h0 | h1 <;> linarith

/-- The smallest normalized Laplacian eigenvalue of `K₂` attains the sharp lower bound `0`. -/
theorem eigenvalues₀_normLapMatrix_top_fin_two_one :
    (⊤ : SimpleGraph (Fin 2)).isHermitian_normLapMatrix.eigenvalues₀ 1 = 0 := by
  have htr := sum_eigenvalues₀_normLapMatrix_top_fin_two
  have h0 := eigenvalues₀_normLapMatrix_top_fin_two_zero
  linarith

/-- On the nontrivial vertex type `Fin 2`, `K₂` has a nonzero normalized Laplacian, separating it
from `(⊥ : SimpleGraph (Fin 2)).normLapMatrix = 0`. -/
theorem normLapMatrix_top_fin_two_ne_zero :
    (⊤ : SimpleGraph (Fin 2)).normLapMatrix ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  rw [normLapMatrix_top_fin_two] at h00
  simp at h00

end Witnesses

end SimpleGraph
