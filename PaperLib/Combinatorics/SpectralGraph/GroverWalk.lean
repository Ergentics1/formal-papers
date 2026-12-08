/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.RotationMap
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralCutBounds
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Normal

/-!
# Discrete-Time Grover Walks, Symmetric Adjacency Normalization, and Periodicity

Develops the spectral and unitary operator framework for discrete-time Grover walks on finite simple
graphs `G : SimpleGraph V`:
1. `SimpleGraph.symNormAdjMatrix` (`T(G) = D^{-1/2} A(G) D^{-1/2}`): symmetry, relation to
   `normAdjMatrix` and `normLapMatrix`, trace formulas, `1 ± T(G)` positive semidefiniteness and
   `[-1, 1]` enclosure, `±1`-eigenspaces on connected graphs (`2 ≤ Fintype.card V`), rational
   `charpoly` on regular graphs, and isomorphism invariance.
2. Dart coin/shift factorization (`SimpleGraph.dartIncidence`, `SimpleGraph.dartReversal`,
   `Dᵀ * S * D = T(G)`) and the orthogonal/unitary Grover matrices `SimpleGraph.groverRealMatrix`
   and `SimpleGraph.groverMatrix`.
3. `SimpleGraph.IsGroverPeriodic`, minimal period `SimpleGraph.IsGroverPeriodicWith`, divisibility,
   isomorphism invariance via `SimpleGraph.Iso.dartEquiv`, and the SMT eigenvalue criterion
   `G.groverMatrix ^ τ = 1 ↔ ∀ μ ∈ G.groverMatrix.charpoly.roots, μ ^ τ = 1`.
4. Exact minimal periods on `cycleGraph n` (`3 ≤ n`), `K₁`, `K₂`, `K₃`, and `Fin 1` sharpness.

## Main declarations

- `SimpleGraph.symNormAdjMatrix` (with `_def`, `_apply`, `_apply_self`, `_bot`, `isSymm_`,
  `isHermitian_`, `trace_`, `_eq_normAdjMatrix`, `normLapMatrix_add_symNormAdjMatrix`,
  `_eq_one_sub_normLapMatrix`, `trace_symNormAdjMatrix_sq_eq` / `_of_regular` / `_zero`,
  `posSemidef_one_sub_` / `posSemidef_one_add_`, `abs_eigenvalues₀_symNormAdjMatrix_le_one`,
  `eigenvalues₀_symNormAdjMatrix_eq_one_sub_normLapMatrix`,
  `Connected.degree_pos_of_two_le_card`, `Connected.symNormAdjMatrix_mulVec_one_iff`,
  `Connected.ker_one_sub_symNormAdjMatrix_eq_span_sqrtDeg`,
  `Connected.finrank_ker_symNormAdjMatrix_sub_id_eq_one`,
  `Connected.count_roots_charpoly_symNormAdjMatrix_one_eq_one`,
  `Connected.finrank_ker_symNormAdjMatrix_add_id`,
  `Connected.count_roots_charpoly_symNormAdjMatrix_neg_one`,
  `charpoly_symNormAdjMatrix_of_regular`, `exists_rat_charpoly_symNormAdjMatrix_of_regular`,
  `Iso.symNormAdjMatrix_reindex`, `Iso.charpoly_symNormAdjMatrix_eq`).
- `SimpleGraph.dartIncidence`, `SimpleGraph.dartReversal`, `SimpleGraph.groverRealMatrix`,
  `SimpleGraph.groverMatrix` (with `_def`, `_apply`, involutivity/orthogonality/unitarity,
  `dartIncidence_transpose_mul_dartReversal_mul_dartIncidence`, `groverMatrix_mem_unitaryGroup`,
  `isStarNormal_groverMatrix`).
- `SimpleGraph.IsGroverPeriodic`, `SimpleGraph.IsGroverPeriodicWith` (with `dvd_of_pow_eq_one`,
  `exists_isGroverPeriodicWith`, `Iso.dartEquiv_apply`, `Iso.groverMatrix_reindex`,
  `Iso.isGroverPeriodic_iff`, `Iso.isGroverPeriodicWith_iff`,
  `groverMatrix_pow_eq_one_iff_forall_roots`,
  `isGroverPeriodic_iff_exists_forall_roots_pow_eq_one`,
  `norm_eq_one_of_mem_roots_charpoly_groverMatrix`).
- `isGroverPeriodicWith_cycleGraph`, `isGroverPeriodic_cycleGraph`,
  `isGroverPeriodicWith_bot_fin_one`, `isGroverPeriodicWith_top_fin_two`,
  `isGroverPeriodicWith_top_fin_three`, `symNormAdjMatrix_bot_fin_one`,
  `ker_symNormAdjMatrix_sub_id_bot_fin_one`.
-/

@[expose] public section

open Finset Matrix Polynomial

namespace SimpleGraph

/-! ### 1. Private Helpers -/

section Helpers

private lemma finrank_ker_toEuclideanLin_sub_smul_eq_count_roots {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (θ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin A - θ • LinearMap.id)) =
      A.charpoly.roots.count θ := by
  have heq : LinearMap.ker (Matrix.toEuclideanLin A - θ • LinearMap.id) =
      Module.End.eigenspace (Matrix.toEuclideanLin A) θ := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, Module.End.mem_eigenspace_iff]
  rw [heq,
    ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
      finrank_euclideanSpace θ,
    hA.roots_charpoly_eq_eigenvalues₀, Multiset.count_map]
  simp only [Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, Function.id_comp,
    Finset.card_def, Finset.filter_val, id_eq]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

private lemma degree_pos_of_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma iso_degree_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (v : V) :
    H.degree (e v) = G.degree v :=
  e.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦ ⟨e.symm w, e.apply_symm_apply w⟩

private lemma sum_ite_adj_sq_div_deg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y : V → ℝ) :
    ∑ u : V, ∑ v : V, (if G.Adj u v then (y u / Real.sqrt (G.degree u)) ^ 2 else 0) =
      ∑ u : V, if G.degree u = 0 then 0 else y u ^ 2 := by
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinner :
      ∑ v : V, (if G.Adj u v then (y u / Real.sqrt (G.degree u)) ^ 2 else 0) =
        (G.degree u : ℝ) * (y u / Real.sqrt (G.degree u)) ^ 2 := by
    rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  rw [hinner]
  by_cases hdeg : G.degree u = 0
  · simp [hdeg]
  · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    simp [hdeg, div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne']

end Helpers

/-! ### 2. Symmetric Normalized Adjacency Matrix `SimpleGraph.symNormAdjMatrix` -/

section SymNormAdjMatrix

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The symmetric normalized adjacency matrix `T(G) = D^{-1/2} A(G) D^{-1/2}` using the
Moore–Penrose inverse square-root degree matrix `G.invSqrtDegMatrix`. -/
noncomputable def symNormAdjMatrix : Matrix V V ℝ :=
  G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix

/-- Definitional expansion of `SimpleGraph.symNormAdjMatrix`. -/
theorem symNormAdjMatrix_def :
    G.symNormAdjMatrix = G.invSqrtDegMatrix * G.adjMatrix ℝ * G.invSqrtDegMatrix :=
  rfl

/-- Entrywise characterization of `SimpleGraph.symNormAdjMatrix`. -/
@[simp, grind =]
theorem symNormAdjMatrix_apply (u v : V) :
    G.symNormAdjMatrix u v =
      if G.Adj u v then (Real.sqrt (G.degree u) * Real.sqrt (G.degree v))⁻¹ else 0 := by
  rw [symNormAdjMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : G.Adj u v
  · simp [huv, adjMatrix_apply]
    ring
  · simp [huv, adjMatrix_apply]

/-- Alternative entrywise formula combining the square roots under a single radical. -/
theorem symNormAdjMatrix_apply_of_adj {u v : V} (huv : G.Adj u v) :
    G.symNormAdjMatrix u v = (Real.sqrt ((G.degree u : ℝ) * G.degree v))⁻¹ := by
  simp only [symNormAdjMatrix_apply, huv, ↓reduceIte, Real.sqrt_mul (Nat.cast_nonneg _)]

/-- Every diagonal entry of `G.symNormAdjMatrix` vanishes. -/
theorem symNormAdjMatrix_apply_self (u : V) : G.symNormAdjMatrix u u = 0 := by
  simp

/-- The symmetric normalized adjacency matrix of the edgeless graph `⊥` is `0`. -/
@[simp]
theorem symNormAdjMatrix_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).symNormAdjMatrix = 0 := by
  ext u v
  simp

/-- `G.symNormAdjMatrix` is symmetric. -/
theorem isSymm_symNormAdjMatrix : G.symNormAdjMatrix.IsSymm := by
  ext u v
  by_cases huv : G.Adj u v
  · have hvu : G.Adj v u := huv.symm
    simp [Matrix.transpose_apply, huv, hvu]
    ring
  · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
    simp [Matrix.transpose_apply, huv, hvu]

/-- `G.symNormAdjMatrix` is Hermitian. -/
theorem isHermitian_symNormAdjMatrix : G.symNormAdjMatrix.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_symNormAdjMatrix

/-- The trace of `G.symNormAdjMatrix` is `0`. -/
@[simp]
theorem trace_symNormAdjMatrix : G.symNormAdjMatrix.trace = 0 := by
  simp [Matrix.trace]

/-- For a `k`-regular graph, `G.symNormAdjMatrix` coincides with `G.normAdjMatrix k`. -/
theorem symNormAdjMatrix_eq_normAdjMatrix {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.symNormAdjMatrix = G.normAdjMatrix k := by
  ext u v
  rw [G.symNormAdjMatrix_apply, G.normAdjMatrix_apply]
  by_cases huv : G.Adj u v
  · have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp [huv, hreg.degree_eq u, hreg.degree_eq v, Real.mul_self_sqrt hk, one_div]
  · simp [huv]

/-- Unconditional complementarity `G.normLapMatrix + G.symNormAdjMatrix = diag(deg ≠ 0)`. -/
theorem normLapMatrix_add_symNormAdjMatrix :
    G.normLapMatrix + G.symNormAdjMatrix =
      Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1 := by
  ext u v
  rw [Matrix.add_apply]
  by_cases huv_eq : u = v
  · subst huv_eq
    simp
  · by_cases hadj : G.Adj u v
    · rw [G.normLapMatrix_apply_of_adj_eq_inv_mul hadj, G.symNormAdjMatrix_apply,
        Matrix.diagonal_apply_ne _ huv_eq]
      simp [hadj]
    · rw [G.normLapMatrix_apply_of_ne_not_adj huv_eq hadj, G.symNormAdjMatrix_apply,
        Matrix.diagonal_apply_ne _ huv_eq]
      simp [hadj]

/-- On a graph with no isolated vertices (`∀ v, 0 < G.degree v`), `T(G) = I - ℒ(G)`. -/
theorem symNormAdjMatrix_eq_one_sub_normLapMatrix (hdeg : ∀ v, 0 < G.degree v) :
    G.symNormAdjMatrix = 1 - G.normLapMatrix := by
  have hdiag : (Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1) = 1 := by
    ext u v
    by_cases huv : u = v <;> simp [Matrix.one_apply, huv, (hdeg _).ne']
  exact eq_sub_of_add_eq' (G.normLapMatrix_add_symNormAdjMatrix.trans hdiag)

/-- On a graph with no isolated vertices (`∀ v, 0 < G.degree v`), `ℒ(G) = I - T(G)`. -/
theorem one_sub_symNormAdjMatrix_eq_normLapMatrix (hdeg : ∀ v, 0 < G.degree v) :
    1 - G.symNormAdjMatrix = G.normLapMatrix := by
  rw [G.symNormAdjMatrix_eq_one_sub_normLapMatrix hdeg, sub_sub_cancel]

/-- Trace of the square of `G.symNormAdjMatrix`:
`tr(T(G)^2) = ∑ u, ∑ v, if G.Adj u v then ((G.degree u : ℝ) * G.degree v)⁻¹ else 0`. -/
theorem trace_symNormAdjMatrix_sq_eq :
    (G.symNormAdjMatrix ^ 2).trace =
      ∑ u : V, ∑ v : V, if G.Adj u v then ((G.degree u : ℝ) * G.degree v)⁻¹ else 0 := by
  rw [sq]
  dsimp only [Matrix.trace, Matrix.diag]
  simp_rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [G.isSymm_symNormAdjMatrix.apply u v]
  by_cases huv : G.Adj u v
  · rw [G.symNormAdjMatrix_apply_of_adj huv, ← sq, inv_pow,
      Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
    simp [huv]
  · simp [huv]

/-- Handshaking trace formula for `k`-regular graphs (`0 < k`): `tr(T(G)^2) = |V| / k`. -/
theorem trace_symNormAdjMatrix_sq_of_regular {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 0 < k) :
    (G.symNormAdjMatrix ^ 2).trace = (Fintype.card V : ℝ) / (k : ℝ) := by
  rw [G.trace_symNormAdjMatrix_sq_eq]
  have hinner (u : V) :
      (∑ v : V, if G.Adj u v then ((G.degree u : ℝ) * G.degree v)⁻¹ else 0) = (k : ℝ)⁻¹ := by
    have hfilt : (Finset.univ.filter fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
      ext v; simp [mem_neighborFinset]
    simp_rw [hreg.degree_eq, ← Finset.sum_filter, hfilt, Finset.sum_const,
      G.card_neighborFinset_eq_degree, hreg.degree_eq u, nsmul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk_ne]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]

/-- Sharpness check at `k = 0`: a `0`-regular graph has `tr(T(G)^2) = 0`. -/
theorem trace_symNormAdjMatrix_sq_of_regular_zero (hreg : G.IsRegularOfDegree 0) :
    (G.symNormAdjMatrix ^ 2).trace = 0 := by
  rw [G.trace_symNormAdjMatrix_sq_eq]
  refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases huv : G.Adj u v
  · have hpos := degree_pos_of_adj huv
    rw [hreg.degree_eq u] at hpos
    omega
  · simp [huv]

private lemma dotProduct_one_add_smul_symNormAdjMatrix_mulVec_eq {ε : ℝ} (hε : ε ^ 2 = 1)
    (y : V → ℝ) :
    dotProduct y ((1 + ε • G.symNormAdjMatrix) *ᵥ y) =
      (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
        2⁻¹ * ∑ u : V, ∑ v : V,
          if G.Adj u v then (y u / Real.sqrt (G.degree u) + ε * (y v / Real.sqrt (G.degree v))) ^ 2
          else 0 := by
  let f : V → ℝ := fun u ↦ y u / Real.sqrt (G.degree u)
  have hsum_sq := G.sum_ite_adj_sq_div_deg y
  have hsymm :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by simp [G.adj_comm]
  have hmul : dotProduct y (G.symNormAdjMatrix *ᵥ y) =
      ∑ u : V, ∑ v : V, if G.Adj u v then f u * f v else 0 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · simp only [huv, ↓reduceIte, symNormAdjMatrix_apply, f]; ring
    · simp [huv]
  have hsplit :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (f u + ε * f v) ^ 2 else 0) =
        (∑ u : V, ∑ v : V, if G.Adj u v then f u ^ 2 else 0) +
          (∑ u : V, ∑ v : V, if G.Adj u v then f v ^ 2 else 0) +
          2 * ε * ∑ u : V, ∑ v : V, if G.Adj u v then f u * f v else 0 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs
    · calc (f u + ε * f v) ^ 2 = f u ^ 2 + ε ^ 2 * f v ^ 2 + 2 * ε * (f u * f v) := by ring
        _ = f u ^ 2 + f v ^ 2 + 2 * ε * (f u * f v) := by rw [hε, one_mul]
    · ring
  have hdot : dotProduct y y =
      (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
        ∑ u : V, if G.degree u = 0 then 0 else y u ^ 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by split_ifs <;> simp [sq]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, hdot, hmul, hsplit, hsymm]
  dsimp only [f]
  rw [← hsum_sq]
  ring

/-- Half-sum quadratic-form identity for `1 - G.symNormAdjMatrix`. -/
theorem dotProduct_one_sub_symNormAdjMatrix_mulVec_eq_half_sum (y : V → ℝ) :
    dotProduct y ((1 - G.symNormAdjMatrix) *ᵥ y) =
      (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
        2⁻¹ * ∑ u : V, ∑ v : V,
          if G.Adj u v then (y u / Real.sqrt (G.degree u) - y v / Real.sqrt (G.degree v)) ^ 2
          else 0 := by
  have h := G.dotProduct_one_add_smul_symNormAdjMatrix_mulVec_eq (ε := -1) (by norm_num) y
  simpa [sub_eq_add_neg, neg_one_smul] using h

/-- Half-sum quadratic-form identity for `1 + G.symNormAdjMatrix`. -/
theorem dotProduct_one_add_symNormAdjMatrix_mulVec_eq_half_sum (y : V → ℝ) :
    dotProduct y ((1 + G.symNormAdjMatrix) *ᵥ y) =
      (∑ u : V, if G.degree u = 0 then y u ^ 2 else 0) +
        2⁻¹ * ∑ u : V, ∑ v : V,
          if G.Adj u v then (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2
          else 0 := by
  have h := G.dotProduct_one_add_smul_symNormAdjMatrix_mulVec_eq (ε := 1) (by norm_num) y
  simpa using h

/-- `1 - G.symNormAdjMatrix` is positive semidefinite for every finite simple graph `G`. -/
theorem posSemidef_one_sub_symNormAdjMatrix : (1 - G.symNormAdjMatrix).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.sub G.isHermitian_symNormAdjMatrix) fun y ↦ ?_
  rw [star_trivial, G.dotProduct_one_sub_symNormAdjMatrix_mulVec_eq_half_sum]
  positivity

/-- `1 + G.symNormAdjMatrix` is positive semidefinite for every finite simple graph `G`. -/
theorem posSemidef_one_add_symNormAdjMatrix : (1 + G.symNormAdjMatrix).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_one.add G.isHermitian_symNormAdjMatrix) fun y ↦ ?_
  rw [star_trivial, G.dotProduct_one_add_symNormAdjMatrix_mulVec_eq_half_sum]
  positivity

/-- Every sorted eigenvalue of `G.symNormAdjMatrix` lies in `[-1, 1]`. -/
theorem abs_eigenvalues₀_symNormAdjMatrix_le_one (i : Fin (Fintype.card V)) :
    |G.isHermitian_symNormAdjMatrix.eigenvalues₀ i| ≤ 1 := by
  let j : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) i
  let b := G.isHermitian_symNormAdjMatrix.eigenvectorBasis
  have hre : G.isHermitian_symNormAdjMatrix.eigenvalues₀ i =
      dotProduct (⇑(b j)) (G.symNormAdjMatrix *ᵥ ⇑(b j)) := by
    have heq := G.isHermitian_symNormAdjMatrix.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial, Matrix.IsHermitian.eigenvalues, j,
      Equiv.symm_apply_apply] at heq
    exact heq
  have hnorm : dotProduct (⇑(b j)) (⇑(b j)) = 1 := by
    have hinner : inner ℝ (b j) (b j) = dotProduct (⇑(b j)) (⇑(b j)) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    rw [← hinner, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
  have hsub_nn : 0 ≤ dotProduct (⇑(b j)) ((1 - G.symNormAdjMatrix) *ᵥ ⇑(b j)) := by
    simpa [star_trivial] using
      G.posSemidef_one_sub_symNormAdjMatrix.dotProduct_mulVec_nonneg (⇑(b j))
  have hadd_nn : 0 ≤ dotProduct (⇑(b j)) ((1 + G.symNormAdjMatrix) *ᵥ ⇑(b j)) := by
    simpa [star_trivial] using
      G.posSemidef_one_add_symNormAdjMatrix.dotProduct_mulVec_nonneg (⇑(b j))
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hnorm, ← hre] at hsub_nn
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hnorm, ← hre] at hadd_nn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- On a graph without isolated vertices, the sorted eigenvalues of `G.symNormAdjMatrix` satisfy
`λ_i(T(G)) = 1 - λ_{n-1-i}(ℒ(G))`. -/
theorem eigenvalues₀_symNormAdjMatrix_eq_one_sub_normLapMatrix (hdeg : ∀ v, 0 < G.degree v)
    (i : Fin (Fintype.card V)) :
    G.isHermitian_symNormAdjMatrix.eigenvalues₀ i =
      1 - G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.rev i) := by
  let hT := G.isHermitian_symNormAdjMatrix
  let hL := G.isHermitian_normLapMatrix
  let U : Matrix V V ℝ := ↑hL.eigenvectorUnitary
  have hT_eq : G.symNormAdjMatrix =
      U * Matrix.diagonal (fun j ↦ 1 - hL.eigenvalues j) * star U := by
    rw [G.symNormAdjMatrix_eq_one_sub_normLapMatrix hdeg]
    conv_lhs =>
      rhs
      rw [hL.spectral_theorem, Unitary.conjStarAlgAut_apply]
    have h1 : (1 : Matrix V V ℝ) = U * 1 * star U := by
      simp [U]
    conv_lhs => lhs; rw [h1]
    dsimp only [U]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hchar : G.symNormAdjMatrix.charpoly =
      ∏ j : Fin (Fintype.card V),
        (Polynomial.X - Polynomial.C (1 - hL.eigenvalues₀ (Fin.rev j))) := by
    rw [hT_eq, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
      Unitary.coe_star_mul_self hL.eigenvectorUnitary, Matrix.one_mul, Matrix.charpoly_diagonal]
    have hprod1 :
        (∏ j : V, (Polynomial.X - Polynomial.C (1 - hL.eigenvalues j))) =
          ∏ j : Fin (Fintype.card V),
            (Polynomial.X - Polynomial.C (1 - hL.eigenvalues₀ j)) :=
      Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun j ↦ by
        simp [Matrix.IsHermitian.eigenvalues]
    rw [hprod1]
    exact Fintype.prod_equiv Fin.revPerm _ _ fun _ ↦ by simp
  have hroots : G.symNormAdjMatrix.charpoly.roots =
      Multiset.map (fun j : Fin (Fintype.card V) ↦ 1 - hL.eigenvalues₀ (Fin.rev j))
        Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hanti : Antitone (fun j : Fin (Fintype.card V) ↦ 1 - hL.eigenvalues₀ (Fin.rev j)) :=
    fun _ _ hab ↦ sub_le_sub_left (hL.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hab)) 1
  have hsort :
      (G.symNormAdjMatrix.charpoly.roots.map RCLike.re).sort (· ≥ ·) =
        List.ofFn (fun j : Fin (Fintype.card V) ↦ 1 - hL.eigenvalues₀ (Fin.rev j)) := by
    rw [hroots]
    simp only [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
      RCLike.re_to_real, Multiset.coe_sort]
    apply List.mergeSort_of_pairwise
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hanti.sortedGE_ofFn
  exact congrFun (List.ofFn_inj.mp
    (hT.sort_roots_charpoly_eq_eigenvalues₀.symm.trans hsort)) i

/-- On a graph without isolated vertices, `(T(G) + I) x = 0` iff
`x u / √(deg u) + x v / √(deg v) = 0` along every edge. -/
theorem one_add_symNormAdjMatrix_mulVec_eq_zero_iff_of_degree_pos (hdeg : ∀ v, 0 < G.degree v)
    (x : V → ℝ) :
    (G.symNormAdjMatrix + 1) *ᵥ x = 0 ↔
      ∀ u v : V, G.Adj u v → x u / Real.sqrt (G.degree u) + x v / Real.sqrt (G.degree v) = 0 := by
  rw [add_comm, ← G.posSemidef_one_add_symNormAdjMatrix.toLinearMap₂'_zero_iff, star_trivial,
    Matrix.toLinearMap₂'_apply', G.dotProduct_one_add_symNormAdjMatrix_mulVec_eq_half_sum]
  have h0 : (∑ u : V, if G.degree u = 0 then x u ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ by simp [(hdeg u).ne']
  rw [h0, zero_add]
  simp (disch := intros; positivity) [Finset.sum_eq_zero_iff_of_nonneg]

/-- Explicit rational characteristic polynomial for `G.symNormAdjMatrix` on a `k`-regular graph. -/
theorem charpoly_symNormAdjMatrix_of_regular {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.symNormAdjMatrix.charpoly =
      (((k : ℚ)⁻¹ • G.adjMatrix ℚ).charpoly).map (algebraMap ℚ ℝ) := by
  rw [G.symNormAdjMatrix_eq_normAdjMatrix hreg, ← Matrix.charpoly_map]
  congr 1
  ext u v
  rw [G.normAdjMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    map_natCast]
  by_cases huv : G.Adj u v <;> simp [huv, adjMatrix_apply, one_div]

/-- The characteristic polynomial of `G.symNormAdjMatrix` on a regular graph is the cast of a
polynomial in `ℚ[X]`. -/
theorem exists_rat_charpoly_symNormAdjMatrix_of_regular {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    ∃ p : ℚ[X], G.symNormAdjMatrix.charpoly = p.map (algebraMap ℚ ℝ) :=
  ⟨((k : ℚ)⁻¹ • G.adjMatrix ℚ).charpoly, G.charpoly_symNormAdjMatrix_of_regular hreg⟩

end SymNormAdjMatrix

section ConnectedNoDecEq

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A connected finite simple graph on at least `2` vertices has positive degree at every vertex. -/
theorem Connected.degree_pos_of_two_le_card
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (v : V) : 0 < G.degree v := by
  have ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card h2 v
  obtain ⟨p⟩ := hconn v w
  cases p with
  | nil => exact absurd rfl hw.symm
  | cons hadj _ => exact degree_pos_of_adj hadj

end ConnectedNoDecEq

section Connected

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- On a connected graph with `2 ≤ |V|`, `T(G) x = x` iff `x` is a scalar multiple of
`v ↦ √(deg_G(v))`. -/
theorem Connected.symNormAdjMatrix_mulVec_one_iff
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (x : V → ℝ) :
    G.symNormAdjMatrix *ᵥ x = x ↔ ∃ c : ℝ, ∀ v : V, x v = c * Real.sqrt (G.degree v) := by
  have hdeg := hconn.degree_pos_of_two_le_card h2
  have hiff : G.symNormAdjMatrix *ᵥ x = x ↔ G.normLapMatrix *ᵥ x = 0 := by
    rw [← sub_eq_zero, show G.symNormAdjMatrix *ᵥ x - x = (G.symNormAdjMatrix - 1) *ᵥ x by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec],
      ← neg_sub (1 : Matrix V V ℝ) G.symNormAdjMatrix, Matrix.neg_mulVec,
      G.one_sub_symNormAdjMatrix_eq_normLapMatrix hdeg, neg_eq_zero]
  rw [hiff, G.normLapMatrix_mulVec_eq_zero_iff]
  constructor
  · intro hadj
    obtain ⟨v₀⟩ := hconn.nonempty
    refine ⟨x v₀ / Real.sqrt (G.degree v₀), fun v ↦ ?_⟩
    obtain ⟨p⟩ := hconn v₀ v
    have hwalk : ∀ {a b : V} (q : G.Walk a b),
        x a / Real.sqrt (G.degree a) = x b / Real.sqrt (G.degree b) := by
      intro a b q
      induction q with
      | nil => rfl
      | cons h _ ih => exact (hadj _ _ h).trans ih
    have hsqrt : Real.sqrt (G.degree v) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    rw [hwalk p, div_mul_cancel₀ _ hsqrt]
  · rintro ⟨c, hc⟩ u v _
    have hu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
    have hv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    rw [hc u, hc v, mul_div_cancel_right₀ _ hu, mul_div_cancel_right₀ _ hv]

/-- On a connected graph with `2 ≤ |V|`, `ker (I - T(G))` is spanned by `v ↦ √(deg_G(v))`. -/
theorem Connected.ker_one_sub_symNormAdjMatrix_eq_span_sqrtDeg
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    LinearMap.ker (LinearMap.id - Matrix.toEuclideanLin G.symNormAdjMatrix) =
      Submodule.span ℝ {WithLp.toLp 2 (fun v ↦ Real.sqrt (G.degree v))} := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    Matrix.toLpLin_apply, Submodule.mem_span_singleton]
  have hvec : x = WithLp.toLp 2 (G.symNormAdjMatrix *ᵥ x.ofLp) ↔
      G.symNormAdjMatrix *ᵥ x.ofLp = x.ofLp :=
    ⟨fun h ↦ funext fun v ↦ (congrArg (fun z : EuclideanSpace ℝ V ↦ z v) h).symm,
     fun h ↦ by ext v; exact (congrFun h v).symm⟩
  rw [hvec, hconn.symNormAdjMatrix_mulVec_one_iff h2]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, by ext v; simp [hc v]⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun v ↦ by simpa using (congrArg (fun z : EuclideanSpace ℝ V ↦ z v) hc).symm⟩

/-- On a connected graph with `2 ≤ |V|`, `ker (T(G) - I)` is spanned by `v ↦ √(deg_G(v))`. -/
theorem Connected.ker_symNormAdjMatrix_sub_id_eq_span_sqrtDeg
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix - LinearMap.id) =
      Submodule.span ℝ {WithLp.toLp 2 (fun v ↦ Real.sqrt (G.degree v))} := by
  rw [← hconn.ker_one_sub_symNormAdjMatrix_eq_span_sqrtDeg h2]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, sub_eq_zero, eq_comm]

/-- On a connected graph with `2 ≤ |V|`, the `1`-eigenspace of `T(G)` has dimension `1`. -/
theorem Connected.finrank_ker_symNormAdjMatrix_sub_id_eq_one
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix - LinearMap.id)) =
      1 := by
  rw [hconn.ker_symNormAdjMatrix_sub_id_eq_span_sqrtDeg h2, finrank_span_singleton]
  obtain ⟨v₀⟩ := hconn.nonempty
  intro h0
  have hv0 := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
  have hpos := hconn.degree_pos_of_two_le_card h2 v₀
  simp [Nat.cast_nonneg] at hv0
  omega

/-- On a connected graph with `2 ≤ |V|`, `1` is a simple root of `G.symNormAdjMatrix.charpoly`. -/
theorem Connected.count_roots_charpoly_symNormAdjMatrix_one_eq_one
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    G.symNormAdjMatrix.charpoly.roots.count 1 = 1 := by
  rw [← finrank_ker_toEuclideanLin_sub_smul_eq_count_roots G.isHermitian_symNormAdjMatrix 1,
    one_smul]
  exact hconn.finrank_ker_symNormAdjMatrix_sub_id_eq_one h2

/-- On a connected graph with `2 ≤ |V|`, `(T(G) + I) x = 0` iff
`x u / √(deg u) + x v / √(deg v) = 0` along every edge. -/
theorem Connected.symNormAdjMatrix_add_one_mulVec_eq_zero_iff
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (x : V → ℝ) :
    (G.symNormAdjMatrix + 1) *ᵥ x = 0 ↔
      ∀ u v : V, G.Adj u v → x u / Real.sqrt (G.degree u) + x v / Real.sqrt (G.degree v) = 0 :=
  G.one_add_symNormAdjMatrix_mulVec_eq_zero_iff_of_degree_pos
    (hconn.degree_pos_of_two_le_card h2) x

/-- On a connected graph with `2 ≤ |V|`, `dim ker(T(G) + I)` is `1` if `G` is bipartite and `0`
otherwise. -/
theorem Connected.finrank_ker_symNormAdjMatrix_add_id [Decidable G.IsBipartite]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id)) =
      if G.IsBipartite then 1 else 0 := by
  have hdeg := hconn.degree_pos_of_two_le_card h2
  have hker_iff (x : EuclideanSpace ℝ V) :
      x ∈ LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id) ↔
        ∀ u v : V, G.Adj u v →
          x u / Real.sqrt (G.degree u) + x v / Real.sqrt (G.degree v) = 0 := by
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, Matrix.toLpLin_apply,
      ← hconn.symNormAdjMatrix_add_one_mulVec_eq_zero_iff h2 (⇑x), Matrix.add_mulVec,
      Matrix.one_mulVec]
    exact ⟨fun h ↦ by ext v; exact congrArg (fun z : EuclideanSpace ℝ V ↦ z v) h,
      fun h ↦ by ext v; exact congrFun h v⟩
  by_cases hbip : G.IsBipartite
  · simp only [hbip, ↓reduceIte]
    obtain ⟨c⟩ := hbip
    let s : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    have hs_sq (v : V) : s v * s v = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hs_adj {u v : V} (hadj : G.Adj u v) : s v = -s u := by
      have hne := c.valid hadj
      dsimp only [s]
      by_cases hu : c u = 0 <;> by_cases hv : c v = 0 <;> simp [hu, hv] <;> omega
    let w : EuclideanSpace ℝ V := WithLp.toLp 2 fun v ↦ s v * Real.sqrt (G.degree v)
    have hker_eq : LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id) =
        Submodule.span ℝ {w} := by
      ext x
      rw [hker_iff, Submodule.mem_span_singleton]
      constructor
      · intro hadj
        obtain ⟨v₀⟩ := hconn.nonempty
        let c₀ : ℝ := s v₀ * (x v₀ / Real.sqrt (G.degree v₀))
        have hconst : ∀ {a b : V} (q : G.Walk a b),
            s a * (x a / Real.sqrt (G.degree a)) = s b * (x b / Real.sqrt (G.degree b)) := by
          intro a b q
          induction q with
          | nil => rfl
          | cons h _ ih =>
            have h1 := eq_neg_of_add_eq_zero_left (hadj _ _ h)
            have h2' := hs_adj h.symm
            rw [h2', h1, neg_mul_neg, ih]
        refine ⟨c₀, ?_⟩
        ext v
        obtain ⟨p⟩ := hconn v₀ v
        have hsqrt : Real.sqrt (G.degree v) ≠ 0 :=
          (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
        have hp := (hconst p).symm
        simp only [PiLp.smul_apply, smul_eq_mul, w, c₀] at hp ⊢
        rw [← hp]
        calc s v * (x.ofLp v / Real.sqrt (G.degree v)) * (s v * Real.sqrt (G.degree v))
            = (s v * s v) * ((x.ofLp v / Real.sqrt (G.degree v)) * Real.sqrt (G.degree v)) := by
                ring
          _ = x.ofLp v := by rw [hs_sq v, one_mul, div_mul_cancel₀ _ hsqrt]
      · rintro ⟨a, rfl⟩ u v hadj
        have hu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
        have hv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
        simp only [PiLp.smul_apply, smul_eq_mul, w]
        rw [← mul_assoc, mul_div_cancel_right₀ _ hu, ← mul_assoc, mul_div_cancel_right₀ _ hv,
          hs_adj hadj]
        ring
    rw [hker_eq, finrank_span_singleton]
    obtain ⟨v₀⟩ := hconn.nonempty
    intro h0
    have hv0 := congrArg (fun z : EuclideanSpace ℝ V ↦ z v₀) h0
    have hsqrt_ne : Real.sqrt (G.degree v₀) ≠ 0 :=
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v₀))).ne'
    have hs_ne : s v₀ ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
    simp [w, mul_eq_zero, hsqrt_ne, hs_ne] at hv0
  · simp only [hbip, ↓reduceIte, Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
    intro x hx
    rw [hker_iff] at hx
    by_contra hx_ne
    have ⟨v₀, hv₀⟩ : ∃ v₀ : V, x v₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx_ne (by ext v; exact h v)
    let f : V → ℝ := fun v ↦ x v / Real.sqrt (G.degree v)
    have hwalk_abs : ∀ {a b : V} (q : G.Walk a b), |f a| = |f b| := by
      intro a b q
      induction q with
      | nil => rfl
      | cons h _ ih =>
        have h1 := eq_neg_of_add_eq_zero_left (hx _ _ h)
        dsimp only [f] at ih ⊢
        rw [← ih, h1, abs_neg]
    have hf_ne : ∀ v : V, f v ≠ 0 := fun v ↦ by
      obtain ⟨p⟩ := hconn v₀ v
      have hsqrt_ne : Real.sqrt (G.degree v₀) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v₀))).ne'
      exact abs_ne_zero.mp
        ((hwalk_abs p).symm.trans_ne (abs_ne_zero.mpr (div_ne_zero hv₀ hsqrt_ne)))
    refine hbip ⟨⟨fun v ↦ if 0 < f v then 0 else 1, fun {u v} hadj ↦ ?_⟩⟩
    have hsum : f u + f v = 0 := hx u v hadj
    split_ifs with hu hv
    · linarith
    · decide
    · decide
    · have : f u = 0 := by linarith
      exact absurd this (hf_ne u)

/-- Bipartite specialization: `dim ker(T(G) + I) = 1`. -/
theorem Connected.finrank_ker_symNormAdjMatrix_add_id_eq_one
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (hbip : G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id)) =
      1 := by
  classical
  simpa [hbip] using hconn.finrank_ker_symNormAdjMatrix_add_id h2

/-- Non-bipartite specialization: `dim ker(T(G) + I) = 0`. -/
theorem Connected.finrank_ker_symNormAdjMatrix_add_id_eq_zero
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) (hnb : ¬ G.IsBipartite) :
    Module.finrank ℝ (LinearMap.ker (Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id)) =
      0 := by
  classical
  simpa [hnb] using hconn.finrank_ker_symNormAdjMatrix_add_id h2

/-- On a connected graph with `2 ≤ |V|`, the multiplicity of `-1` as a root of
`G.symNormAdjMatrix.charpoly` is `1` if `G` is bipartite and `0` otherwise. -/
theorem Connected.count_roots_charpoly_symNormAdjMatrix_neg_one [Decidable G.IsBipartite]
    (hconn : G.Connected) (h2 : 2 ≤ Fintype.card V) :
    G.symNormAdjMatrix.charpoly.roots.count (-1) = if G.IsBipartite then 1 else 0 := by
  have hsub : Matrix.toEuclideanLin G.symNormAdjMatrix - (-1 : ℝ) • LinearMap.id =
      Matrix.toEuclideanLin G.symNormAdjMatrix + LinearMap.id := by
    rw [neg_one_smul, sub_neg_eq_add]
  rw [← finrank_ker_toEuclideanLin_sub_smul_eq_count_roots G.isHermitian_symNormAdjMatrix (-1),
    hsub]
  exact hconn.finrank_ker_symNormAdjMatrix_add_id h2

end Connected

section SymNormAdjIso

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A graph isomorphism `e : G ≃g H` conjugates `G.symNormAdjMatrix` to `H.symNormAdjMatrix`. -/
theorem Iso.symNormAdjMatrix_reindex (e : G ≃g H) :
    H.symNormAdjMatrix = G.symNormAdjMatrix.reindex e e := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, H.symNormAdjMatrix_apply,
    G.symNormAdjMatrix_apply]
  have hu : H.degree u = G.degree (e.symm u) := by
    conv_lhs => rw [← e.apply_symm_apply u]
    exact iso_degree_eq e (e.symm u)
  have hv : H.degree v = G.degree (e.symm v) := by
    conv_lhs => rw [← e.apply_symm_apply v]
    exact iso_degree_eq e (e.symm v)
  have hadj : H.Adj u v ↔ G.Adj (e.symm u) (e.symm v) :=
    (e.symm.map_rel_iff (a := u) (b := v)).symm
  simp only [hadj, hu, hv]; rfl

/-- Isomorphic graphs have equal `symNormAdjMatrix` characteristic polynomials. -/
theorem Iso.charpoly_symNormAdjMatrix_eq (e : G ≃g H) :
    G.symNormAdjMatrix.charpoly = H.symNormAdjMatrix.charpoly := by
  rw [e.symNormAdjMatrix_reindex, Matrix.charpoly_reindex]

end SymNormAdjIso

/-! ### 3. Dart Incidence, Dart Reversal, and the Grover Walk Matrix -/

section GroverMatrices

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The dart reversal involution matrix `S` indexed by `G.Dart`, with `(a, b) ↦ 1` if `a = b.symm`
and `0` otherwise. -/
def dartReversal : Matrix G.Dart G.Dart ℝ := Matrix.of fun a b ↦ if a = b.symm then 1 else 0

/-- Definitional expansion of `SimpleGraph.dartReversal`. -/
theorem dartReversal_def :
    G.dartReversal = Matrix.of fun a b ↦ if a = b.symm then 1 else 0 := rfl

/-- Entrywise characterization of `SimpleGraph.dartReversal`. -/
@[simp, grind =]
theorem dartReversal_apply (a b : G.Dart) :
    G.dartReversal a b = if a = b.symm then 1 else 0 := rfl

/-- `G.dartReversal` is symmetric. -/
theorem isSymm_dartReversal : G.dartReversal.IsSymm := by
  ext a b
  have hiff : b = a.symm ↔ a = b.symm := ⟨fun h ↦ by simp [h], fun h ↦ by simp [h]⟩
  simp [Matrix.transpose_apply, hiff]

/-- `G.dartReversal` is Hermitian. -/
theorem isHermitian_dartReversal : G.dartReversal.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr G.isSymm_dartReversal

variable [Fintype V] [DecidableRel G.Adj]

/-- `G.dartReversal` squares to the identity matrix. -/
theorem dartReversal_mul_dartReversal : G.dartReversal * G.dartReversal = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum : (∑ c : G.Dart, G.dartReversal a c * G.dartReversal c b) =
      G.dartReversal a a.symm * G.dartReversal a.symm b :=
    Finset.sum_eq_single a.symm (fun c _ hc ↦ by
      have hne : a ≠ c.symm := fun h ↦ hc (by simp [h])
      simp [hne]) (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  have heq : a.symm = b.symm ↔ a = b :=
    ⟨fun h ↦ by simpa using congrArg Dart.symm h, fun h ↦ congrArg Dart.symm h⟩
  simp [heq]

/-- The normalized dart-to-vertex incidence matrix `D : Matrix G.Dart V ℝ` sending `(a, v)` to
`(√(deg_G(v)))⁻¹` when `a.fst = v` and `0` otherwise. -/
noncomputable def dartIncidence : Matrix G.Dart V ℝ :=
  Matrix.of fun a v ↦ if a.fst = v then (Real.sqrt (G.degree v))⁻¹ else 0

/-- Definitional expansion of `SimpleGraph.dartIncidence`. -/
theorem dartIncidence_def :
    G.dartIncidence = Matrix.of fun a v ↦ if a.fst = v then (Real.sqrt (G.degree v))⁻¹ else 0 :=
  rfl

/-- Entrywise characterization of `SimpleGraph.dartIncidence`. -/
@[simp, grind =]
theorem dartIncidence_apply (a : G.Dart) (v : V) :
    G.dartIncidence a v = if a.fst = v then (Real.sqrt (G.degree v))⁻¹ else 0 := rfl

/-- `Dᵀ * D` is the diagonal orthogonal projection onto non-isolated vertices. -/
theorem dartIncidence_transpose_mul_dartIncidence :
    G.dartIncidenceᵀ * G.dartIncidence =
      Matrix.diagonal fun v ↦ if G.degree v = 0 then (0 : ℝ) else 1 := by
  ext u v; rw [Matrix.mul_apply]
  by_cases huv : u = v
  · subst huv; rw [Matrix.diagonal_apply_eq]
    have hsum : (∑ a : G.Dart, G.dartIncidenceᵀ u a * G.dartIncidence a u) =
        ∑ a ∈ Finset.univ.filter (fun a : G.Dart ↦ a.fst = u),
          ((Real.sqrt (G.degree u))⁻¹) ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases ha : a.fst = u <;> simp [Matrix.transpose_apply, ha, sq]
    have hcard : (Finset.univ.filter fun a : G.Dart ↦ a.fst = u).card = G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun a _ ↦ a.snd) (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_)
        (fun w hw ↦ ⟨⟨(u, w), (G.mem_neighborFinset u w).mp hw⟩, by simp, rfl⟩)
      · rw [Finset.mem_filter] at ha; rw [G.mem_neighborFinset, ← ha.2]; exact a.adj
      · rw [Finset.mem_filter] at ha₁ ha₂
        exact Dart.ext _ _ (Prod.ext (ha₁.2.trans ha₂.2.symm) h)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, hcard]
    by_cases hdeg : G.degree u = 0
    · simp [hdeg]
    · have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
      simp [hdeg, inv_pow, Real.sq_sqrt hpos.le]
  · rw [Matrix.diagonal_apply_ne _ huv]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : a.fst = u <;> simp [Matrix.transpose_apply, ha, huv]

/-- When `G` has no isolated vertices, `Dᵀ * D = 1`. -/
theorem dartIncidence_transpose_mul_dartIncidence_of_degree_pos (hdeg : ∀ v, 0 < G.degree v) :
    G.dartIncidenceᵀ * G.dartIncidence = 1 := by
  rw [G.dartIncidence_transpose_mul_dartIncidence]; ext u v
  by_cases huv : u = v <;> simp [Matrix.one_apply, huv, (hdeg _).ne']

/-- Unconditional identity `D * (Dᵀ * D) = D` (holds even with isolated vertices). -/
theorem dartIncidence_mul_dartIncidence_transpose_mul_dartIncidence :
    G.dartIncidence * (G.dartIncidenceᵀ * G.dartIncidence) = G.dartIncidence := by
  rw [G.dartIncidence_transpose_mul_dartIncidence]; ext a v; rw [Matrix.mul_diagonal]
  by_cases ha : a.fst = v
  · have hpos : 0 < G.degree v := ha ▸ degree_pos_of_adj a.adj
    simp [ha, hpos.ne']
  · simp [ha]

/-- Entrywise formula for the coin projection `D * Dᵀ`. -/
theorem dartIncidence_mul_dartIncidence_transpose_apply (a b : G.Dart) :
    (G.dartIncidence * G.dartIncidenceᵀ) a b =
      if a.fst = b.fst then (G.degree a.fst : ℝ)⁻¹ else 0 := by
  rw [Matrix.mul_apply]
  have hsum : (∑ v : V, G.dartIncidence a v * G.dartIncidenceᵀ v b) =
      G.dartIncidence a a.fst * G.dartIncidenceᵀ a.fst b :=
    Finset.sum_eq_single a.fst (fun v _ hv ↦ by simp [Ne.symm hv])
      (fun h ↦ absurd (Finset.mem_univ _) h)
  rw [hsum]
  by_cases hab : a.fst = b.fst
  · simp only [hab, ↓reduceIte, Matrix.transpose_apply, G.dartIncidence_apply]
    rw [← hab, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  · simp [Matrix.transpose_apply, hab, Ne.symm hab]

/-- Fundamental factorization `Dᵀ * S * D = T(G)`. -/
theorem dartIncidence_transpose_mul_dartReversal_mul_dartIncidence :
    G.dartIncidenceᵀ * G.dartReversal * G.dartIncidence = G.symNormAdjMatrix := by
  ext u v; rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, G.dartReversal_apply]
  have hrow (a : G.Dart) :
      (∑ b : G.Dart, (if a = b.symm then (1 : ℝ) else 0) * G.dartIncidence b v) =
        G.dartIncidence a.symm v := by
    rw [Finset.sum_eq_single a.symm (fun b _ hne ↦ by
      have h1 : a ≠ b.symm := fun h ↦ hne (by simp [h]); simp [h1])
      (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  simp_rw [hrow]; rw [G.symNormAdjMatrix_apply]
  by_cases huv : G.Adj u v
  · let d₀ : G.Dart := ⟨(u, v), huv⟩
    rw [Finset.sum_eq_single d₀ (fun a _ ha ↦ by
      by_cases ha1 : a.fst = u
      · have ha2 : a.snd ≠ v := fun h2 ↦ ha (Dart.ext _ _ (Prod.ext ha1 h2))
        simp [ha1, ha2]
      · simp [ha1]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [d₀, huv, mul_comm]
  · simp only [huv, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha1 : a.fst = u
    · have ha2 : a.snd ≠ v := fun h2 ↦ huv (ha1 ▸ h2 ▸ a.adj)
      simp [ha1, ha2]
    · simp [ha1]

/-- The real Grover time evolution matrix `U_ℝ(G) = (2 D Dᵀ - I) S` on `G.Dart`. -/
noncomputable def groverRealMatrix : Matrix G.Dart G.Dart ℝ :=
  ((2 : ℝ) • (G.dartIncidence * G.dartIncidenceᵀ) - 1) * G.dartReversal

/-- Definitional expansion of `SimpleGraph.groverRealMatrix`. -/
theorem groverRealMatrix_def :
    G.groverRealMatrix = ((2 : ℝ) • (G.dartIncidence * G.dartIncidenceᵀ) - 1) * G.dartReversal :=
  rfl

/-- Explicit entrywise formula for `G.groverRealMatrix`. -/
@[simp, grind =]
theorem groverRealMatrix_apply (a b : G.Dart) :
    G.groverRealMatrix a b =
      if a = b.symm then 2 / (G.degree b.snd : ℝ) - 1
      else if b.snd = a.fst then 2 / (G.degree b.snd : ℝ)
      else 0 := by
  rw [groverRealMatrix_def, Matrix.mul_apply]
  have hsum : (∑ c : G.Dart,
        (((2 : ℝ) • (G.dartIncidence * G.dartIncidenceᵀ) -
          (1 : Matrix G.Dart G.Dart ℝ)) a c) * G.dartReversal c b) =
      ((2 : ℝ) • (G.dartIncidence * G.dartIncidenceᵀ) -
        (1 : Matrix G.Dart G.Dart ℝ)) a b.symm := by
    rw [Finset.sum_eq_single b.symm (fun c _ hne ↦ by simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [hsum, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    G.dartIncidence_mul_dartIncidence_transpose_apply, Dart.fst_symm]
  by_cases h1 : a = b.symm
  · have h2 : a.fst = b.snd := by rw [h1]; rfl
    rw [h2]
    simp [Matrix.one_apply, h1, div_eq_mul_inv]
  · by_cases h2 : b.snd = a.fst
    · have h2' : a.fst = b.snd := h2.symm
      rw [h2']
      simp [h1, div_eq_mul_inv]
    · have hne : a.fst ≠ b.snd := fun h ↦ h2 h.symm
      simp [h1, h2, hne]

/-- Entry of `G.groverRealMatrix` at `(b.symm, b)`. -/
theorem groverRealMatrix_apply_symm (b : G.Dart) :
    G.groverRealMatrix b.symm b = 2 / (G.degree b.snd : ℝ) - 1 := by
  simp

/-- Entry of `G.groverRealMatrix` when `b.snd = a.fst` and `a ≠ b.symm`. -/
theorem groverRealMatrix_apply_of_snd_eq_fst_of_ne_symm {a b : G.Dart}
    (hsnd : b.snd = a.fst) (hne : a ≠ b.symm) :
    G.groverRealMatrix a b = 2 / (G.degree b.snd : ℝ) := by
  simp [hne, hsnd]

/-- Entry of `G.groverRealMatrix` when `b.snd ≠ a.fst`. -/
theorem groverRealMatrix_apply_of_snd_ne_fst {a b : G.Dart} (hsnd : b.snd ≠ a.fst) :
    G.groverRealMatrix a b = 0 := by
  have hne : a ≠ b.symm := fun h ↦ hsnd (by rw [h]; rfl)
  simp [hne, hsnd]

private lemma coin_mul_coin_eq_one :
    let C : Matrix G.Dart G.Dart ℝ := (2 : ℝ) • (G.dartIncidence * G.dartIncidenceᵀ) - 1
    C * C = 1 := by
  intro C
  set P : Matrix G.Dart G.Dart ℝ := G.dartIncidence * G.dartIncidenceᵀ
  have hP2 : P * P = P := by
    calc P * P = G.dartIncidence * (G.dartIncidenceᵀ * G.dartIncidence) * G.dartIncidenceᵀ := by
          simp only [P, Matrix.mul_assoc]
      _ = G.dartIncidence * G.dartIncidenceᵀ := by
          rw [G.dartIncidence_mul_dartIncidence_transpose_mul_dartIncidence]
  rw [show C = (2 : ℝ) • P - 1 from rfl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP2]
  ext a b
  simp
  ring

private lemma coin_isSymm :
    ((2 : ℝ) • (G.dartIncidence * G.dartIncidenceᵀ) - 1 : Matrix G.Dart G.Dart ℝ).IsSymm := by
  have hP : (G.dartIncidence * G.dartIncidenceᵀ).IsSymm := by
    ext a b
    rw [Matrix.transpose_apply, G.dartIncidence_mul_dartIncidence_transpose_apply,
      G.dartIncidence_mul_dartIncidence_transpose_apply]
    by_cases h : a.fst = b.fst
    · rw [h]
    · simp [h, Ne.symm h]
  ext a b; simp [Matrix.transpose_apply, hP.apply, Matrix.one_apply, eq_comm]

/-- Right orthogonality of the real Grover matrix: `U_ℝ(G) * U_ℝ(G)ᵀ = 1`. -/
theorem groverRealMatrix_mul_transpose : G.groverRealMatrix * G.groverRealMatrixᵀ = 1 := by
  rw [groverRealMatrix_def, Matrix.transpose_mul, G.isSymm_dartReversal.eq, G.coin_isSymm.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc G.dartReversal G.dartReversal,
    G.dartReversal_mul_dartReversal, Matrix.one_mul, G.coin_mul_coin_eq_one]

/-- Left orthogonality of the real Grover matrix: `U_ℝ(G)ᵀ * U_ℝ(G) = 1`. -/
theorem transpose_mul_groverRealMatrix : G.groverRealMatrixᵀ * G.groverRealMatrix = 1 := by
  rw [groverRealMatrix_def, Matrix.transpose_mul, G.isSymm_dartReversal.eq, G.coin_isSymm.eq,
    Matrix.mul_assoc, ← Matrix.mul_assoc _ _ G.dartReversal, G.coin_mul_coin_eq_one,
    Matrix.one_mul, G.dartReversal_mul_dartReversal]

/-- The complex Grover time evolution matrix `U(G) ∈ M_{A(G)}(ℂ)`, obtained by coercing
`G.groverRealMatrix` into `ℂ`. -/
noncomputable def groverMatrix : Matrix G.Dart G.Dart ℂ :=
  G.groverRealMatrix.map Complex.ofRealHom

/-- Definitional expansion of `SimpleGraph.groverMatrix`. -/
theorem groverMatrix_def : G.groverMatrix = G.groverRealMatrix.map Complex.ofRealHom := rfl

/-- Entrywise coercion formula for `SimpleGraph.groverMatrix`. -/
@[simp, grind =]
theorem groverMatrix_apply (a b : G.Dart) : G.groverMatrix a b = (G.groverRealMatrix a b : ℂ) := rfl

/-- Explicit piecewise entrywise formula for `G.groverMatrix`. -/
theorem groverMatrix_apply_eq_ite (a b : G.Dart) :
    G.groverMatrix a b =
      if a = b.symm then (2 / (G.degree b.snd : ℂ) - 1)
      else if b.snd = a.fst then 2 / (G.degree b.snd : ℂ)
      else 0 := by
  rw [G.groverMatrix_apply, G.groverRealMatrix_apply]; split_ifs <;> simp

private lemma star_groverMatrix_eq_map :
    star G.groverMatrix = G.groverRealMatrixᵀ.map Complex.ofRealHom := by
  ext a b; simp [Matrix.star_apply, Matrix.transpose_apply]

/-- Right unitarity of `G.groverMatrix`: `U(G) * U(G)ᴴ = 1`. -/
theorem groverMatrix_mul_star : G.groverMatrix * star G.groverMatrix = 1 := by
  rw [G.star_groverMatrix_eq_map, G.groverMatrix_def, ← Matrix.map_mul,
    G.groverRealMatrix_mul_transpose, Matrix.map_one Complex.ofRealHom rfl rfl]

/-- Left unitarity of `G.groverMatrix`: `U(G)ᴴ * U(G) = 1`. -/
theorem star_mul_groverMatrix : star G.groverMatrix * G.groverMatrix = 1 := by
  rw [G.star_groverMatrix_eq_map, G.groverMatrix_def, ← Matrix.map_mul,
    G.transpose_mul_groverRealMatrix, Matrix.map_one Complex.ofRealHom rfl rfl]

/-- `G.groverMatrix` lies in the complex unitary group `U(A(G))`. -/
theorem groverMatrix_mem_unitaryGroup : G.groverMatrix ∈ Matrix.unitaryGroup G.Dart ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr G.groverMatrix_mul_star

/-- `G.groverMatrix` is normal (`star U * U = U * star U`). -/
theorem isStarNormal_groverMatrix : IsStarNormal G.groverMatrix :=
  ⟨G.star_mul_groverMatrix.trans G.groverMatrix_mul_star.symm⟩

end GroverMatrices

/-! ### 4. Grover Periodicity and the SMT Eigenvalue Criterion -/

section Periodicity

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite simple graph `G` is **Grover-periodic** if `G.groverMatrix ^ τ = 1` for some
positive integer `τ`. -/
def IsGroverPeriodic : Prop := ∃ τ : ℕ, 0 < τ ∧ G.groverMatrix ^ τ = 1

/-- Definitional expansion of `SimpleGraph.IsGroverPeriodic`. -/
theorem isGroverPeriodic_def :
    G.IsGroverPeriodic ↔ ∃ τ : ℕ, 0 < τ ∧ G.groverMatrix ^ τ = 1 := Iff.rfl

/-- Characterization of `SimpleGraph.IsGroverPeriodic`. -/
theorem isGroverPeriodic_iff :
    G.IsGroverPeriodic ↔ ∃ τ : ℕ, 0 < τ ∧ G.groverMatrix ^ τ = 1 := Iff.rfl

/-- `G.IsGroverPeriodicWith τ` holds if `τ > 0` is the minimal period of `G.groverMatrix`. -/
def IsGroverPeriodicWith (τ : ℕ) : Prop :=
  0 < τ ∧ G.groverMatrix ^ τ = 1 ∧ ∀ t : ℕ, 0 < t → G.groverMatrix ^ t = 1 → τ ≤ t

/-- Definitional expansion of `SimpleGraph.IsGroverPeriodicWith`. -/
theorem isGroverPeriodicWith_def (τ : ℕ) :
    G.IsGroverPeriodicWith τ ↔
      0 < τ ∧ G.groverMatrix ^ τ = 1 ∧ ∀ t : ℕ, 0 < t → G.groverMatrix ^ t = 1 → τ ≤ t := Iff.rfl

/-- Characterization of `SimpleGraph.IsGroverPeriodicWith`. -/
theorem isGroverPeriodicWith_iff (τ : ℕ) :
    G.IsGroverPeriodicWith τ ↔
      0 < τ ∧ G.groverMatrix ^ τ = 1 ∧ ∀ t : ℕ, 0 < t → G.groverMatrix ^ t = 1 → τ ≤ t := Iff.rfl

variable {G}

/-- A minimal Grover period is strictly positive. -/
theorem IsGroverPeriodicWith.pos {τ : ℕ} (h : G.IsGroverPeriodicWith τ) : 0 < τ := h.1

/-- At its minimal period `τ`, `G.groverMatrix ^ τ = 1`. -/
theorem IsGroverPeriodicWith.pow_eq_one {τ : ℕ} (h : G.IsGroverPeriodicWith τ) :
    G.groverMatrix ^ τ = 1 := h.2.1

/-- Any positive time `t` with `G.groverMatrix ^ t = 1` satisfies `τ ≤ t`. -/
theorem IsGroverPeriodicWith.le_of_pow_eq_one {τ : ℕ} (h : G.IsGroverPeriodicWith τ)
    {t : ℕ} (ht : 0 < t) (hpow : G.groverMatrix ^ t = 1) : τ ≤ t := h.2.2 t ht hpow

/-- A graph with a minimal Grover period is Grover-periodic. -/
theorem IsGroverPeriodicWith.isGroverPeriodic {τ : ℕ} (h : G.IsGroverPeriodicWith τ) :
    G.IsGroverPeriodic := ⟨τ, h.pos, h.pow_eq_one⟩

/-- The minimal Grover period is unique. -/
theorem IsGroverPeriodicWith.unique {τ₁ τ₂ : ℕ} (h₁ : G.IsGroverPeriodicWith τ₁)
    (h₂ : G.IsGroverPeriodicWith τ₂) : τ₁ = τ₂ :=
  le_antisymm (h₁.le_of_pow_eq_one h₂.pos h₂.pow_eq_one)
    (h₂.le_of_pow_eq_one h₁.pos h₁.pow_eq_one)

/-- Every `t : ℕ` with `G.groverMatrix ^ t = 1` is divisible by the minimal Grover period `τ`. -/
theorem IsGroverPeriodicWith.dvd_of_pow_eq_one {τ : ℕ} (h : G.IsGroverPeriodicWith τ)
    {t : ℕ} (hpow : G.groverMatrix ^ t = 1) : τ ∣ t := by
  have hmod_lt : t % τ < τ := Nat.mod_lt t h.pos
  have hrem_pow : G.groverMatrix ^ (t % τ) = 1 := by
    have hmul : G.groverMatrix ^ (τ * (t / τ)) * G.groverMatrix ^ (t % τ) =
        G.groverMatrix ^ t := by rw [← pow_add, Nat.div_add_mod t τ]
    rw [pow_mul, h.pow_eq_one, one_pow, one_mul] at hmul; exact hmul.trans hpow
  by_cases hr : t % τ = 0
  · exact Nat.dvd_of_mod_eq_zero hr
  · exact absurd (h.le_of_pow_eq_one (Nat.pos_of_ne_zero hr) hrem_pow) (not_le_of_gt hmod_lt)

/-- Every Grover-periodic graph has a unique minimal period. -/
theorem IsGroverPeriodic.exists_isGroverPeriodicWith (h : G.IsGroverPeriodic) :
    ∃ τ : ℕ, G.IsGroverPeriodicWith τ := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun t ht hpow ↦
    Nat.find_min' h ⟨ht, hpow⟩⟩

/-- Equivalence between `IsGroverPeriodic` and existence of a minimal period. -/
theorem isGroverPeriodic_iff_exists_isGroverPeriodicWith :
    G.IsGroverPeriodic ↔ ∃ τ : ℕ, G.IsGroverPeriodicWith τ :=
  ⟨IsGroverPeriodic.exists_isGroverPeriodicWith, fun ⟨_, h⟩ ↦ h.isGroverPeriodic⟩

private lemma exists_unitary_diag_groverMatrix :
    ∃ (U : Matrix G.Dart G.Dart ℂ) (d : G.Dart → ℂ),
      U ∈ Matrix.unitaryGroup G.Dart ℂ ∧
      star U * G.groverMatrix * U = Matrix.diagonal d ∧
      (∀ k : ℕ, G.groverMatrix ^ k = U * Matrix.diagonal (fun a ↦ d a ^ k) * star U) ∧
      G.groverMatrix.charpoly.roots = Multiset.map d Finset.univ.val := by
  obtain ⟨U, hU, d, hd⟩ :=
    @Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal _ _ _ G.groverMatrix
      G.isStarNormal_groverMatrix
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hconj : G.groverMatrix = U * Matrix.diagonal d * star U := by
    calc G.groverMatrix = (U * star U) * G.groverMatrix * (U * star U) := by
          rw [hU1, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * G.groverMatrix * U) * star U := by simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * star U := by rw [hd]
  refine ⟨U, d, hU, hd, fun k ↦ ?_, ?_⟩
  · induction k with
    | zero => simp [hU1]
    | succ k ih =>
      rw [pow_succ, ih, hconj]
      have hd_eq : Matrix.diagonal (fun a ↦ d a ^ k) * Matrix.diagonal d =
          Matrix.diagonal (fun a ↦ d a ^ (k + 1)) := by
        rw [Matrix.diagonal_mul_diagonal]
        simp_rw [pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U), hU2, Matrix.one_mul,
        ← Matrix.mul_assoc (Matrix.diagonal _), hd_eq, ← Matrix.mul_assoc U]
  · have hchar : G.groverMatrix.charpoly =
        ∏ a : G.Dart, (Polynomial.X - Polynomial.C (d a)) := by
      conv_lhs => rw [hconj, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU2, Matrix.one_mul,
        Matrix.charpoly_diagonal]
    rw [hchar, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      Polynomial.X_sub_C_ne_zero _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- **SMT eigenvalue criterion (`thm:SMT`)**: `G.groverMatrix ^ τ = 1` if and only if every root
`μ` of `G.groverMatrix.charpoly` satisfies `μ ^ τ = 1`. -/
theorem groverMatrix_pow_eq_one_iff_forall_roots (τ : ℕ) :
    G.groverMatrix ^ τ = 1 ↔ ∀ μ ∈ G.groverMatrix.charpoly.roots, μ ^ τ = 1 := by
  obtain ⟨U, d, hU, _, hpow, hroots⟩ := exists_unitary_diag_groverMatrix (G := G)
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [hpow τ, hroots]
  constructor
  · intro h1 x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    have hdiag : Matrix.diagonal (fun b ↦ d b ^ τ) = 1 := by
      calc Matrix.diagonal (fun b ↦ d b ^ τ)
          = (star U * U) * Matrix.diagonal (fun b ↦ d b ^ τ) * (star U * U) := by
              rw [hU2, Matrix.one_mul, Matrix.mul_one]
        _ = star U * (U * Matrix.diagonal (fun b ↦ d b ^ τ) * star U) * U := by
              simp only [Matrix.mul_assoc]
        _ = star U * 1 * U := by rw [h1]
        _ = 1 := by rw [Matrix.mul_one, hU2]
    simpa using congrFun (congrFun hdiag a) a
  · intro hforall
    have hdiag : Matrix.diagonal (fun a ↦ d a ^ τ) = 1 := by
      ext a b
      by_cases hab : a = b
      · subst hab
        simpa using hforall (d a) (Multiset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      · simp [hab]
    rw [hdiag, Matrix.mul_one, hU1]

/-- Spectral characterization of Grover periodicity: `G.IsGroverPeriodic` iff there exists
`τ > 0` such that `μ ^ τ = 1` for every eigenvalue `μ` of `G.groverMatrix`. -/
theorem isGroverPeriodic_iff_exists_forall_roots_pow_eq_one :
    G.IsGroverPeriodic ↔ ∃ τ : ℕ, 0 < τ ∧ ∀ μ ∈ G.groverMatrix.charpoly.roots, μ ^ τ = 1 := by
  simp_rw [isGroverPeriodic_def, groverMatrix_pow_eq_one_iff_forall_roots]

/-- Every eigenvalue of `G.groverMatrix` has complex modulus `1`. -/
theorem norm_eq_one_of_mem_roots_charpoly_groverMatrix {μ : ℂ}
    (hμ : μ ∈ G.groverMatrix.charpoly.roots) : ‖μ‖ = 1 := by
  obtain ⟨U, d, hU, hd, _, hroots⟩ := exists_unitary_diag_groverMatrix (G := G)
  rw [hroots, Multiset.mem_map] at hμ
  obtain ⟨a, _, rfl⟩ := hμ
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hU2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hdiag_mul : Matrix.diagonal d * star (Matrix.diagonal d) = 1 := by
    calc Matrix.diagonal d * star (Matrix.diagonal d)
        = (star U * G.groverMatrix * U) * star (star U * G.groverMatrix * U) := by rw [hd]
      _ = star U * G.groverMatrix * (U * star U) * star G.groverMatrix * U := by
            simp only [star_mul, star_star, Matrix.mul_assoc]
      _ = star U * (G.groverMatrix * star G.groverMatrix) * U := by
            rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [G.groverMatrix_mul_star, Matrix.mul_one, hU2]
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal] at hdiag_mul
  have ha : d a * star (d a) = 1 := by simpa using congrFun (congrFun hdiag_mul a) a
  have hre := congrArg Complex.re ha
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.one_re,
    Complex.normSq_eq_norm_sq] at hre
  nlinarith [norm_nonneg (d a)]

end Periodicity

section PeriodicityCongr

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- `IsGroverPeriodic` is independent of the choice of `DecidableRel` instance. -/
theorem isGroverPeriodic_congr (d₁ d₂ : DecidableRel G.Adj) :
    @IsGroverPeriodic V _ _ G d₁ ↔ @IsGroverPeriodic V _ _ G d₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst hd; rfl

/-- `IsGroverPeriodicWith` is independent of the choice of `DecidableRel` instance. -/
theorem isGroverPeriodicWith_congr (d₁ d₂ : DecidableRel G.Adj) (τ : ℕ) :
    @IsGroverPeriodicWith V _ _ G d₁ τ ↔ @IsGroverPeriodicWith V _ _ G d₂ τ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _; subst hd; rfl

end PeriodicityCongr

section GroverIso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

@[grind =]
theorem Iso.dartEquiv_apply (e : G ≃g H) (d : G.Dart) : e.dartEquiv d = e.toHom.mapDart d := rfl

@[simp, grind =]
theorem Iso.dartEquiv_symm_apply (e : G ≃g H) (d : H.Dart) :
    e.dartEquiv.symm d = e.symm.toHom.mapDart d := rfl

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- A graph isomorphism `e : G ≃g H` conjugates `G.groverRealMatrix` to `H.groverRealMatrix`. -/
theorem Iso.groverRealMatrix_reindex (e : G ≃g H) :
    H.groverRealMatrix = G.groverRealMatrix.reindex e.dartEquiv e.dartEquiv := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, H.groverRealMatrix_apply,
    G.groverRealMatrix_apply]
  let a' := e.dartEquiv.symm a
  let b' := e.dartEquiv.symm b
  have hsnd_deg : H.degree b.snd = G.degree b'.snd := by
    have hb : b.snd = e b'.snd := (e.apply_symm_apply b.snd).symm
    rw [hb, iso_degree_eq e b'.snd]
  have hsymm : a = b.symm ↔ a' = b'.symm :=
    ⟨fun h ↦ Dart.ext _ _ (Prod.ext (congrArg (fun d : H.Dart ↦ e.symm d.fst) h)
      (congrArg (fun d : H.Dart ↦ e.symm d.snd) h)),
     fun h ↦ Dart.ext _ _ (Prod.ext (by simpa [a', b'] using congrArg (fun d : G.Dart ↦ e d.fst) h)
      (by simpa [a', b'] using congrArg (fun d : G.Dart ↦ e d.snd) h))⟩
  have hsnd_fst : b.snd = a.fst ↔ b'.snd = a'.fst :=
    ⟨fun h ↦ by simpa [a', b'] using congrArg e.symm h,
     fun h ↦ by simpa [a', b'] using congrArg e h⟩
  simp only [hsymm, hsnd_fst, hsnd_deg, a', b']

/-- A graph isomorphism `e : G ≃g H` conjugates `G.groverMatrix` to `H.groverMatrix`. -/
theorem Iso.groverMatrix_reindex (e : G ≃g H) :
    H.groverMatrix = G.groverMatrix.reindex e.dartEquiv e.dartEquiv := by
  ext a b
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, H.groverMatrix_apply, G.groverMatrix_apply,
    e.groverRealMatrix_reindex, Matrix.reindex_apply, Matrix.submatrix_apply]

private lemma iso_groverMatrix_pow_eq_one_iff (e : G ≃g H) (t : ℕ) :
    H.groverMatrix ^ t = 1 ↔ G.groverMatrix ^ t = 1 := by
  let Φ := Matrix.reindexAlgEquiv ℂ ℂ e.dartEquiv
  have hpow : H.groverMatrix ^ t = Φ (G.groverMatrix ^ t) := by
    rw [map_pow]; exact congrArg (· ^ t) e.groverMatrix_reindex
  rw [hpow, ← map_one Φ]; exact Φ.injective.eq_iff

/-- Graph isomorphisms preserve `SimpleGraph.IsGroverPeriodic`. -/
theorem Iso.isGroverPeriodic_iff (e : G ≃g H) : G.IsGroverPeriodic ↔ H.IsGroverPeriodic := by
  simp only [isGroverPeriodic_def, iso_groverMatrix_pow_eq_one_iff e]

/-- Graph isomorphisms preserve minimal Grover periods `SimpleGraph.IsGroverPeriodicWith`. -/
theorem Iso.isGroverPeriodicWith_iff (e : G ≃g H) (τ : ℕ) :
    G.IsGroverPeriodicWith τ ↔ H.IsGroverPeriodicWith τ := by
  simp only [isGroverPeriodicWith_def, iso_groverMatrix_pow_eq_one_iff e]

end GroverIso

/-! ### 5. Canonical Graph Grover Periods and Sharpness Witnesses -/

section CanonicalPeriods

section CyclePeriods

open Fin.CommRing

private def cycNext (m : ℕ) (b : (cycleGraph (m + 2)).Dart) : (cycleGraph (m + 2)).Dart :=
  ⟨(b.snd, b.snd + (b.snd - b.fst)), by
    have hadj : (cycleGraph (m + 2)).Adj b.fst b.snd := b.adj
    rw [cycleGraph_adj] at hadj ⊢; dsimp only
    rcases hadj with h | h
    · left; rw [show b.snd - (b.snd + (b.snd - b.fst)) = b.fst - b.snd by ring, h]
    · right; rw [show b.snd + (b.snd - b.fst) - b.snd = b.snd - b.fst by ring, h]⟩

private lemma cycNext_iter (m t : ℕ) (b : (cycleGraph (m + 2)).Dart) :
    ((cycNext m)^[t] b).toProd =
      (b.fst + (Nat.cast t : Fin (m + 2)) * (b.snd - b.fst),
       b.snd + (Nat.cast t : Fin (m + 2)) * (b.snd - b.fst)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', cycNext]
    have hfst := congrArg Prod.fst ih
    have hsnd := congrArg Prod.snd ih
    have hdiff : ((cycNext m)^[t] b).snd - ((cycNext m)^[t] b).fst = b.snd - b.fst := by
      rw [hsnd, hfst]; ring
    refine Prod.ext ?_ ?_
    · dsimp; rw [hsnd, Nat.cast_succ]; ring
    · dsimp; rw [hdiff, hsnd, Nat.cast_succ]; ring

private lemma groverMatrix_cycleGraph_apply (k : ℕ) (a b : (cycleGraph (k + 1 + 2)).Dart) :
    (cycleGraph (k + 1 + 2)).groverMatrix a b = if a = cycNext (k + 1) b then 1 else 0 := by
  have hdeg : ((cycleGraph (k + 1 + 2)).degree b.snd : ℂ) = 2 := by
    exact_mod_cast (cycleGraph_degree_three_le (n := k) (v := b.snd))
  rw [(cycleGraph (k + 1 + 2)).groverMatrix_apply_eq_ite, hdeg]
  have hne_two : (2 : Fin (k + 1 + 2)) ≠ 0 := by
    intro h0
    have hval := congrArg Fin.val h0
    have hmod : 2 % (k + 1 + 2) = 2 := Nat.mod_eq_of_lt (by omega)
    simp [hmod] at hval
  have hstep : b.snd - b.fst = 1 ∨ b.snd - b.fst = -1 := by
    rcases cycleGraph_adj.mp b.adj with h | h
    · right; rw [← h]; ring
    · left; exact h
  have hc_ne_symm : cycNext (k + 1) b ≠ b.symm := fun h ↦ by
    have hsnd : b.snd + (b.snd - b.fst) = b.fst :=
      congrArg (fun d : (cycleGraph (k + 1 + 2)).Dart ↦ d.snd) h
    have h2 : 2 * (b.snd - b.fst) = 0 := by
      calc 2 * (b.snd - b.fst) = (b.snd + (b.snd - b.fst)) - b.fst := by ring
        _ = 0 := by rw [hsnd, sub_self]
    rcases hstep with hs | hs
    · exact hne_two (by rwa [hs, mul_one] at h2)
    · exact hne_two (by simpa [hs] using h2)
  by_cases ha : a = cycNext (k + 1) b
  · have ha_fst : b.snd = a.fst := by rw [ha]; rfl
    simp [ha, hc_ne_symm, ha_fst]
  · simp only [ha, ↓reduceIte]
    by_cases ha_symm : a = b.symm
    · simp [ha_symm]
    · by_cases ha_fst : b.snd = a.fst
      · exfalso; apply ha; refine Dart.ext _ _ (Prod.ext ha_fst.symm ?_)
        have ha' : (cycleGraph (k + 1 + 2)).Adj b.snd a.snd := ha_fst ▸ a.adj
        have hadj_a : a.snd - b.snd = 1 ∨ a.snd - b.snd = -1 := by
          rcases cycleGraph_adj.mp ha' with h | h
          · right; rw [← h]; ring
          · left; exact h
        have hne_snd : a.snd ≠ b.fst := fun h ↦ ha_symm (Dart.ext _ _ (Prod.ext ha_fst.symm h))
        rcases hstep with hb | hb <;> rcases hadj_a with ha1 | ha1
        · dsimp [cycNext]; rw [hb, ← ha1]; ring
        · exact absurd (by calc a.snd = (a.snd - b.snd) + b.snd := by ring
            _ = b.snd - (b.snd - b.fst) := by rw [ha1, hb]; ring
            _ = b.fst := by ring) hne_snd
        · exact absurd (by calc a.snd = (a.snd - b.snd) + b.snd := by ring
            _ = b.snd - (b.snd - b.fst) := by rw [ha1, hb]; ring
            _ = b.fst := by ring) hne_snd
        · dsimp [cycNext]; rw [hb, ← ha1]; ring
      · simp [ha_symm, ha_fst]

private lemma groverMatrix_cycleGraph_pow_apply (k t : ℕ)
    (a b : (cycleGraph (k + 1 + 2)).Dart) :
    ((cycleGraph (k + 1 + 2)).groverMatrix ^ t) a b =
      if a = (cycNext (k + 1))^[t] b then 1 else 0 := by
  induction t generalizing a b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    by_cases h : a = b <;> simp [h]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hsum :
        (∑ c : (cycleGraph (k + 1 + 2)).Dart,
            ((cycleGraph (k + 1 + 2)).groverMatrix ^ t) a c *
              (cycleGraph (k + 1 + 2)).groverMatrix c b) =
          ((cycleGraph (k + 1 + 2)).groverMatrix ^ t) a (cycNext (k + 1) b) *
            (cycleGraph (k + 1 + 2)).groverMatrix (cycNext (k + 1) b) b := by
      refine Finset.sum_eq_single (cycNext (k + 1) b) (fun c _ hc ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      rw [groverMatrix_cycleGraph_apply k c b]; simp [hc]
    rw [hsum, ih, groverMatrix_cycleGraph_apply k (cycNext (k + 1) b) b]
    simp only [↓reduceIte, mul_one, Function.iterate_succ_apply]
    by_cases h : a = (cycNext (k + 1))^[t] (cycNext (k + 1) b) <;> simp [h]

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) has minimal Grover period `n`. -/
theorem isGroverPeriodicWith_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsGroverPeriodicWith n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change (cycleGraph (k + 1 + 2)).IsGroverPeriodicWith (k + 1 + 2)
  refine ⟨by omega, ?_, fun t ht hpow ↦ ?_⟩
  · ext a b
    rw [groverMatrix_cycleGraph_pow_apply k (k + 1 + 2) a b, Matrix.one_apply]
    have hfix : (cycNext (k + 1))^[k + 1 + 2] b = b := Dart.ext _ _ (by
      rw [cycNext_iter (k + 1) (k + 1 + 2) b, Fin.natCast_self, zero_mul, add_zero, add_zero])
    rw [hfix]
  · let b₀ : (cycleGraph (k + 1 + 2)).Dart := ⟨(0, 1), by rw [cycleGraph_adj]; right; simp⟩
    have h1 := congrFun (congrFun hpow b₀) b₀
    rw [groverMatrix_cycleGraph_pow_apply k t b₀ b₀, Matrix.one_apply_eq] at h1
    have hfix : b₀ = (cycNext (k + 1))^[t] b₀ := by by_contra hne; simp [hne] at h1
    have hfst := congrArg (fun d : (cycleGraph (k + 1 + 2)).Dart ↦ d.fst) hfix
    have hiter := congrArg Prod.fst (cycNext_iter (k + 1) t b₀)
    dsimp [b₀] at hfst hiter; rw [hiter] at hfst
    have ht_zero : (Nat.cast t : Fin (k + 1 + 2)) = 0 := by simpa using hfst.symm
    exact Nat.le_of_dvd ht (Nat.dvd_of_mod_eq_zero (by
      simpa [Fin.val_natCast] using congrArg Fin.val ht_zero))

/-- Every cycle graph `cycleGraph n` (`3 ≤ n`) is Grover-periodic. -/
theorem isGroverPeriodic_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsGroverPeriodic :=
  (isGroverPeriodicWith_cycleGraph hn).isGroverPeriodic

end CyclePeriods

/-- Concrete witness: `K₁ = (⊥ : SimpleGraph (Fin 1))` has minimal Grover period `1`. -/
theorem isGroverPeriodicWith_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).IsGroverPeriodicWith 1 :=
  ⟨Nat.one_pos, by ext a _; exact absurd a.adj (by simp), fun _ ht _ ↦ ht⟩

/-- Concrete witness: `K₂ = (⊤ : SimpleGraph (Fin 2))` (`1`-regular) has minimal Grover
period `2`. -/
theorem isGroverPeriodicWith_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).IsGroverPeriodicWith 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hdeg : ∀ v : Fin 2, G.degree v = 1 := fun v ↦ IsRegularOfDegree.top.degree_eq v
  have hmat (a b : G.Dart) : G.groverMatrix a b = if a = b.symm then 1 else 0 := by
    rw [G.groverMatrix_apply_eq_ite, hdeg b.snd]
    by_cases h1 : a = b.symm
    · simp [h1]; norm_num
    · have h2 : b.snd ≠ a.fst := fun heq ↦ h1 <| Dart.ext _ _ (Prod.ext heq.symm (by
        change a.snd = b.fst
        have ha := Fin.val_ne_of_ne a.snd_ne_fst; have hb := Fin.val_ne_of_ne b.fst_ne_snd
        have hq := congrArg Fin.val heq
        have := a.fst.isLt; have := a.snd.isLt; have := b.fst.isLt; have := b.snd.isLt
        exact Fin.ext (by omega)))
      simp [h1, h2]
  have hsq : G.groverMatrix ^ 2 = 1 := by
    rw [sq]; ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single b.symm
      (fun c _ hc ↦ by rw [hmat c b]; simp [hc]) (fun h ↦ absurd (Finset.mem_univ _) h),
      hmat a b.symm, hmat b.symm b]
    simp [Dart.symm_symm]
  refine ⟨by decide, hsq, fun t ht hpow ↦ ?_⟩
  by_contra! hlt
  have ht1 : t = 1 := by omega
  subst ht1; rw [pow_one] at hpow
  let d₀ : G.Dart := ⟨(0, 1), by decide⟩
  have h00 := congrFun (congrFun hpow d₀) d₀
  rw [hmat d₀ d₀] at h00; simp [d₀.symm_ne.symm] at h00

/-- Concrete witness: `K₃ = (⊤ : SimpleGraph (Fin 3))` (`2`-regular) has minimal Grover
period `3`. -/
theorem isGroverPeriodicWith_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsGroverPeriodicWith 3 := by
  let e : (cycleGraph 3) ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := fun {a b} ↦ by simp [cycleGraph_three_eq_top] }
  exact (SimpleGraph.Iso.isGroverPeriodicWith_iff e 3).mp
    (isGroverPeriodicWith_cycleGraph (n := 3) le_rfl)

/-- Sharpness witness for `2 ≤ Fintype.card V`: on `K₁ = (⊥ : SimpleGraph (Fin 1))`,
`symNormAdjMatrix` is `0`. -/
theorem symNormAdjMatrix_bot_fin_one :
    (⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix = 0 :=
  symNormAdjMatrix_bot

/-- Sharpness witness for `2 ≤ Fintype.card V`: on connected bipartite `K₁`, the `1`-eigenspace
of `T(K₁)` is `⊥` (dimension `0 ≠ 1`). -/
theorem ker_symNormAdjMatrix_sub_id_bot_fin_one :
    LinearMap.ker (Matrix.toEuclideanLin (⊥ : SimpleGraph (Fin 1)).symNormAdjMatrix -
      LinearMap.id) = ⊥ := by
  ext x; simp

end CanonicalPeriods

end SimpleGraph
