/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Normalized Laplacian Spectrum, Random-Walk Conjugation, Chung's Bounds, and Bipartite Rigidity

This module develops the spectral theory of Fan Chung's normalized graph Laplacian
`SimpleGraph.normLapMatrix` (with the Moore–Penrose convention at isolated vertices) and the
random-walk normalized Laplace operator `SimpleGraph.rwNormLap` on finite simple graphs, following
Fan Chung, *Spectral Graph Theory* (AMS, 1997, Chapter 1, Lemma 1.7) and Bauer–Jost (2013):

1. **Ascending spectrum (`SimpleGraph.ascNormLapEigenvalue`)**: monotone nondecreasing enumeration
   in `[0, 2]`, isomorphism invariance, orthonormal-basis uniqueness, and eigenvector range.
2. **Random-walk normalized Laplacian (`SimpleGraph.rwNormLap`)**: unconditional intertwining
   `D^{1/2} (Δ f) = ℒ (D^{1/2} f)` and spectral equivalence under positive degrees.
3. **Trace and nullspace**: sum of eigenvalues equal to the count of non-isolated vertices,
   orthogonal connected-component basis of `ker ℒ(G)` giving `dim ker ℒ(G) = #{i | λᵢ = 0} =
   Fintype.card G.ConnectedComponent`, `λ₀ = 0`, `0 < λ₁ ↔ G.Connected`, and cospectral invariance.
4. **Complete-graph spectrum and Chung's bounds**: `ℒ(Kₙ) = (n / (n - 1)) • Matrix.centeringProj V`,
   spectrum `(0, n/(n-1), …, n/(n-1))`, `λ₁ ≤ 1` when `G ≠ ⊤`, and `λ₁ ≤ n / (n - 1)` with
   connected equality rigidity `G = ⊤`.
5. **Dual quadratic form and bipartiteness**: edge-sum identity for `2 (y ⬝ᵥ y) - y ⬝ᵥ (ℒ y)` under
   positive degrees and `λ_{n-1} = 2 ↔ G.IsBipartite` for connected nontrivial graphs.
6. **Regular bridge, component union, and witnesses**: `ℒ = 1 - d⁻¹ • A` for `d`-regular graphs
   (`0 < d`), componentwise spectrum decomposition, and order-3 witnesses on `K₃` and `pathGraph 3`.

## Main declarations

- **Ascending spectrum**: `SimpleGraph.ascNormLapEigenvalue`,
  `SimpleGraph.ascNormLapEigenvalue_def`, `SimpleGraph.ascNormLapEigenvalue_apply`,
  `SimpleGraph.ascNormLapEigenvalue_mono`,
  `SimpleGraph.ascNormLapEigenvalue_nonneg`, `SimpleGraph.ascNormLapEigenvalue_le_two`,
  `SimpleGraph.Iso.ascNormLapEigenvalue_eq`,
  `SimpleGraph.ascNormLapEigenvalue_eq_of_orthonormalBasis`,
  `SimpleGraph.mem_range_ascNormLapEigenvalue_iff`.
- **Random-walk operator**: `SimpleGraph.rwNormLap`, `SimpleGraph.rwNormLap_def`,
  `SimpleGraph.rwNormLap_apply`, `SimpleGraph.rwNormLap_apply_of_degree_pos`,
  `SimpleGraph.rwNormLap_apply_of_degree_eq_zero`, `SimpleGraph.sqrtDegMatrix_mulVec_rwNormLap`,
  `SimpleGraph.rwNormLap_eq_smul_iff_normLapMatrix`,
  `SimpleGraph.mem_range_ascNormLapEigenvalue_iff_exists_rwNormLap`.
- **Trace and kernel**: `SimpleGraph.sum_ascNormLapEigenvalue`,
  `SimpleGraph.sum_ascNormLapEigenvalue_of_degree_pos`,
  `SimpleGraph.Connected.sum_ascNormLapEigenvalue`, `SimpleGraph.ascNormLapEigenvalue_zero`,
  `SimpleGraph.finrank_ker_toLin'_normLapMatrix`, `SimpleGraph.card_ascNormLapEigenvalue_eq_zero`,
  `SimpleGraph.ascNormLapEigenvalue_one_pos_iff_connected`,
  `SimpleGraph.connected_of_charpoly_normLapMatrix_eq`.
- **Complete graph and Chung's bounds**: `SimpleGraph.normLapMatrix_top`,
  `SimpleGraph.ascNormLapEigenvalue_top_of_ne_zero`,
  `SimpleGraph.ascNormLapEigenvalue_one_le_one_of_ne_top`,
  `SimpleGraph.Connected.ascNormLapEigenvalue_one_le`,
  `SimpleGraph.Connected.ascNormLapEigenvalue_one_eq_div_iff_eq_top`,
  `SimpleGraph.Connected.forall_ascNormLapEigenvalue_eq_div_iff_eq_top`.
- **Dual form, regular bridge, components, and witnesses**:
  `SimpleGraph.two_mul_dotProduct_sub_normLapMatrix_mulVec`,
  `SimpleGraph.two_mul_dotProduct_sub_normLapMatrix_mulVec_eq_sum_edgeFinset`,
  `SimpleGraph.Connected.ascNormLapEigenvalue_last_eq_two_iff_isBipartite`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.normLapMatrix_eq`,
  `SimpleGraph.IsRegularOfDegree.mem_range_ascNormLapEigenvalue_iff_charpoly`,
  `SimpleGraph.mem_range_ascNormLapEigenvalue_iff_exists_connectedComponent`,
  `SimpleGraph.ascNormLapEigenvalue_top_fin_three_zero`,
  `SimpleGraph.ascNormLapEigenvalue_top_fin_three_one`,
  `SimpleGraph.ascNormLapEigenvalue_top_fin_three_two`,
  `SimpleGraph.ascNormLapEigenvalue_pathGraph_three_zero`,
  `SimpleGraph.ascNormLapEigenvalue_pathGraph_three_one`,
  `SimpleGraph.ascNormLapEigenvalue_pathGraph_three_two`.
-/

public section

open Finset Matrix
open scoped InnerProductSpace Polynomial

namespace SimpleGraph

/-! ### 1. Ascending Normalized Laplacian Spectrum -/

section AscNormLapEigenvalue

variable {V : Type*} [Fintype V]

/-- The ascending eigenvalues $0 \le \lambda_0 \le \dots \le \lambda_{|V|-1} \le 2$ of the
normalized graph Laplacian `G.normLapMatrix`, indexed by `Fin (Fintype.card V)` and obtained by
reversing the decreasing Hermitian spectrum `Matrix.IsHermitian.eigenvalues₀`. -/
noncomputable def ascNormLapEigenvalue (G : SimpleGraph V) : Fin (Fintype.card V) → ℝ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  fun i ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i.rev

/-- Definitional expansion of `SimpleGraph.ascNormLapEigenvalue`. -/
theorem ascNormLapEigenvalue_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.ascNormLapEigenvalue = fun i ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i.rev := by
  unfold ascNormLapEigenvalue; congr!

@[simp, grind =]
theorem ascNormLapEigenvalue_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    G.ascNormLapEigenvalue i = G.isHermitian_normLapMatrix.eigenvalues₀ i.rev :=
  congr_fun (ascNormLapEigenvalue_def G) i

/-- The ascending normalized Laplacian eigenvalues `G.ascNormLapEigenvalue` are monotone
nondecreasing. -/
theorem ascNormLapEigenvalue_mono (G : SimpleGraph V) : Monotone G.ascNormLapEigenvalue := by
  classical
  intro i j hij
  rw [ascNormLapEigenvalue_apply, ascNormLapEigenvalue_apply]
  exact G.isHermitian_normLapMatrix.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij)

/-- Every ascending normalized Laplacian eigenvalue of a finite simple graph is nonnegative. -/
theorem ascNormLapEigenvalue_nonneg (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    0 ≤ G.ascNormLapEigenvalue i := by
  classical
  rw [ascNormLapEigenvalue_apply]
  exact G.eigenvalues₀_normLapMatrix_nonneg i.rev

/-- Every ascending normalized Laplacian eigenvalue of a finite simple graph is at most `2`. -/
theorem ascNormLapEigenvalue_le_two (G : SimpleGraph V) (i : Fin (Fintype.card V)) :
    G.ascNormLapEigenvalue i ≤ 2 := by
  classical
  rw [ascNormLapEigenvalue_apply]
  exact G.eigenvalues₀_normLapMatrix_le_two i.rev

/-- Graph isomorphisms preserve the ascending normalized Laplacian spectrum up to `finCongr`. -/
theorem Iso.ascNormLapEigenvalue_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    H.ascNormLapEigenvalue =
      G.ascNormLapEigenvalue ∘ finCongr (Fintype.card_congr e.toEquiv).symm := by
  classical
  funext i
  simp only [Function.comp_apply, ascNormLapEigenvalue_apply]
  have heq := congr_fun e.eigenvalues₀_normLapMatrix_eq i.rev
  simp only [Function.comp_apply] at heq
  rw [heq]
  congr 1
  ext
  simp only [finCongr_apply, Fin.val_cast, Fin.val_rev, Fintype.card_congr e.toEquiv]

private lemma isHermitian_eigenvalues₀_eq_of_orthonormalBasis [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    {μ : Fin (Fintype.card V) → ℝ} (hμ : Antitone μ)
    (hBeig : ∀ k, A *ᵥ ⇑(B k) = μ k • ⇑(B k)) :
    hA.eigenvalues₀ = μ := by
  have hS : (Matrix.toEuclideanLin A).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hw : ∀ k, Matrix.toEuclideanLin A (B k) = μ k • B k := fun k ↦ by
    ext v; simpa [Matrix.toLpLin_apply] using congr_fun (hBeig k) v
  simpa only [Matrix.IsHermitian.eigenvalues₀] using
    hS.eigenvalues_eq_of_eigenbasis finrank_euclideanSpace B hμ hw

/-- If an orthonormal basis `B` of `EuclideanSpace ℝ V` diagonalizes `G.normLapMatrix` with a
monotone eigenvalue sequence `lam`, then `G.ascNormLapEigenvalue = lam`. -/
theorem ascNormLapEigenvalue_eq_of_orthonormalBasis [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V))
    (lam : Fin (Fintype.card V) → ℝ) (hlam : Monotone lam)
    (hBeig : ∀ k, G.normLapMatrix *ᵥ ⇑(B k) = lam k • ⇑(B k)) :
    G.ascNormLapEigenvalue = lam := by
  let B' : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    B.reindex Fin.revPerm
  let μ : Fin (Fintype.card V) → ℝ := fun k ↦ lam k.rev
  have hμ : Antitone μ := fun i j hij ↦ hlam (Fin.rev_le_rev.mpr hij)
  have hB'eig : ∀ k, G.normLapMatrix *ᵥ ⇑(B' k) = μ k • ⇑(B' k) := fun k ↦ by
    simpa [B', μ] using hBeig k.rev
  have heig0 : G.isHermitian_normLapMatrix.eigenvalues₀ = μ :=
    isHermitian_eigenvalues₀_eq_of_orthonormalBasis G.isHermitian_normLapMatrix B' hμ hB'eig
  funext i
  rw [ascNormLapEigenvalue_apply, heig0]
  simp [μ]

private lemma mem_range_eigenvalues_iff_exists_mulVec [DecidableEq V] {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (hAsymm : A.IsSymm) (μ : ℝ) :
    μ ∈ Set.range hA.eigenvalues ↔ ∃ y : V → ℝ, y ≠ 0 ∧ A *ᵥ y = μ • y := by
  let b := hA.eigenvectorBasis
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨⇑(b v), fun h0 ↦ ?_, hA.mulVec_eigenvectorBasis v⟩
    have hnorm := b.orthonormal.1 v
    have hz : b v = 0 := by ext w; exact congr_fun h0 w
    simp [hz] at hnorm
  · rintro ⟨y, hy0, hy⟩
    let x : EuclideanSpace ℝ V := WithLp.toLp 2 y
    have hx0 : x ≠ 0 := fun h ↦ hy0 (by ext w; exact congr_fun (congrArg WithLp.ofLp h) w)
    have hrepr0 : b.repr x ≠ 0 := by simpa using hx0
    obtain ⟨v, hv⟩ : ∃ v : V, b.repr x v ≠ 0 := by
      by_contra! hall
      exact hrepr0 (by ext w; exact hall w)
    refine ⟨v, ?_⟩
    have h1 : inner ℝ (b v) (WithLp.toLp 2 (A *ᵥ y)) = hA.eigenvalues v * b.repr x v := by
      rw [b.repr_apply_apply]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, x]
      rw [dotProduct_comm, ← hAsymm.dotProduct_mulVec_comm, hA.mulVec_eigenvectorBasis v,
        dotProduct_smul, smul_eq_mul, dotProduct_comm]
    have h2 : inner ℝ (b v) (WithLp.toLp 2 (A *ᵥ y)) = μ * b.repr x v := by
      have hsmul : WithLp.toLp 2 (A *ᵥ y) = μ • x := by ext w; simp [x, hy]
      rw [hsmul, inner_smul_right, b.repr_apply_apply]
    exact mul_right_cancel₀ hv (h1.symm.trans h2)

/-- A real number `μ` lies in the range of `G.ascNormLapEigenvalue` if and only if `μ` is an
eigenvalue of `G.normLapMatrix` with a nonzero real eigenvector. -/
theorem mem_range_ascNormLapEigenvalue_iff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    μ ∈ Set.range G.ascNormLapEigenvalue ↔
      ∃ y : V → ℝ, y ≠ 0 ∧ G.normLapMatrix *ᵥ y = μ • y := by
  rw [← mem_range_eigenvalues_iff_exists_mulVec G.isHermitian_normLapMatrix G.isSymm_normLapMatrix]
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa [e, Matrix.IsHermitian.eigenvalues] using hi⟩,
    fun ⟨v, hv⟩ ↦ ⟨e.symm v, by simpa [e, Matrix.IsHermitian.eigenvalues] using hv⟩⟩

end AscNormLapEigenvalue

/-! ### 2. Random-Walk Normalized Laplacian and Degree Square-Root Intertwining -/

section RwNormLap

variable {V : Type*} [Fintype V]

/-- The random-walk normalized Laplace operator `Δ_G : (V → ℝ) →ₗ[ℝ] (V → ℝ)`, acting by
`0` at isolated vertices (`G.degree v = 0`) and by `f v - (G.degree v)⁻¹ * ∑ w ∈ N(v), f w`
at vertices of positive degree. -/
noncomputable def rwNormLap (G : SimpleGraph V) : (V → ℝ) →ₗ[ℝ] (V → ℝ) :=
  let _ := Classical.decRel G.Adj
  { toFun := fun f v ↦
      if G.degree v = 0 then 0
      else f v - (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w
    map_add' := fun f g ↦ by
      ext v
      by_cases hv : G.degree v = 0
      · simp [hv]
      · simp only [Pi.add_apply, hv, ↓reduceIte, Finset.sum_add_distrib]; ring
    map_smul' := fun c f ↦ by
      ext v
      by_cases hv : G.degree v = 0
      · simp [hv]
      · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hv, ↓reduceIte,
          ← Finset.mul_sum]; ring }

/-- Definitional expansion of `SimpleGraph.rwNormLap` on a function `f : V → ℝ`. -/
theorem rwNormLap_def (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) :
    G.rwNormLap f = fun v ↦
      if G.degree v = 0 then 0
      else f v - (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w := by
  unfold rwNormLap
  ext v
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  congr!

@[simp, grind =]
theorem rwNormLap_apply (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) (v : V) :
    G.rwNormLap f v =
      if G.degree v = 0 then 0
      else f v - (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w :=
  congr_fun (G.rwNormLap_def f) v

/-- Pointwise evaluation of `SimpleGraph.rwNormLap` at a non-isolated vertex (`0 < G.degree v`). -/
theorem rwNormLap_apply_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) {v : V}
    (hv : 0 < G.degree v) :
    G.rwNormLap f v = f v - (G.degree v : ℝ)⁻¹ * ∑ w ∈ G.neighborFinset v, f w := by
  simp [hv.ne']

/-- Pointwise evaluation of `SimpleGraph.rwNormLap` at an isolated vertex (`G.degree v = 0`). -/
theorem rwNormLap_apply_of_degree_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ)
    {v : V} (hv : G.degree v = 0) :
    G.rwNormLap f v = 0 := by
  simp [hv]

private lemma degree_pos_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.Adj u v) : 0 < G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

/-- Unconditional intertwining identity `D^{1/2} (Δ_G f) = ℒ_G (D^{1/2} f)`, valid even when `G`
contains isolated vertices. -/
theorem sqrtDegMatrix_mulVec_rwNormLap [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) :
    G.sqrtDegMatrix *ᵥ (G.rwNormLap f) = G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) := by
  have hfact :
      G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) =
        G.invSqrtDegMatrix *ᵥ (G.lapMatrix ℝ *ᵥ ((G.invSqrtDegMatrix * G.sqrtDegMatrix) *ᵥ f)) := by
    rw [G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec f G.invSqrtDegMatrix G.sqrtDegMatrix]
  rw [hfact, G.invSqrtDegMatrix_mul_sqrtDegMatrix]
  ext v
  rw [sqrtDegMatrix_mulVec_apply, invSqrtDegMatrix_mulVec_apply, rwNormLap_apply]
  by_cases hv : G.degree v = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    rw [G.lapMatrix_mulVec_apply']
    have hsum :
        ∑ w ∈ G.neighborFinset v,
            (Matrix.diagonal (fun u ↦ if G.degree u = 0 then (0 : ℝ) else 1) *ᵥ f) v -
          ∑ w ∈ G.neighborFinset v,
            (Matrix.diagonal (fun u ↦ if G.degree u = 0 then (0 : ℝ) else 1) *ᵥ f) w =
          (G.degree v : ℝ) * f v - ∑ w ∈ G.neighborFinset v, f w := by
      simp only [Matrix.mulVec_diagonal, hv, ↓reduceIte, one_mul, Finset.sum_const,
        G.card_neighborFinset_eq_degree, nsmul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      simp [(degree_pos_of_adj hadj.symm).ne']
    rw [Finset.sum_sub_distrib, hsum]
    have hpos : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    have hsqrt_ne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hpos.ne', hsqrt_ne]
    rw [Real.sq_sqrt hpos.le]

/-- When every vertex of `G` has positive degree, `f` is an eigenvector of `G.rwNormLap` for `μ`
if and only if `G.sqrtDegMatrix *ᵥ f` is an eigenvector of `G.normLapMatrix` for `μ`. -/
theorem rwNormLap_eq_smul_iff_normLapMatrix [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (f : V → ℝ) (μ : ℝ) :
    G.rwNormLap f = μ • f ↔
      G.normLapMatrix *ᵥ (G.sqrtDegMatrix *ᵥ f) = μ • (G.sqrtDegMatrix *ᵥ f) := by
  rw [← G.sqrtDegMatrix_mulVec_rwNormLap f, ← Matrix.mulVec_smul]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  ext v
  have hne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
  have hv := congr_fun h v
  rw [sqrtDegMatrix_mulVec_apply, sqrtDegMatrix_mulVec_apply] at hv
  exact mul_left_cancel₀ hne hv

/-- When every vertex of `G` has positive degree, the eigenvalues of `G.rwNormLap` coincide with
the ascending normalized Laplacian spectrum `Set.range G.ascNormLapEigenvalue`. -/
theorem mem_range_ascNormLapEigenvalue_iff_exists_rwNormLap {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (μ : ℝ) :
    μ ∈ Set.range G.ascNormLapEigenvalue ↔ ∃ f : V → ℝ, f ≠ 0 ∧ G.rwNormLap f = μ • f := by
  let _ := Classical.decEq V
  rw [G.mem_range_ascNormLapEigenvalue_iff μ]
  constructor
  · rintro ⟨y, hy0, hy⟩
    let f : V → ℝ := G.invSqrtDegMatrix *ᵥ y
    have hsf : G.sqrtDegMatrix *ᵥ f = y := by
      ext v
      have hne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      simp [f, mul_inv_cancel_left₀ hne]
    exact ⟨f, fun h0 ↦ hy0 (by rw [← hsf, h0, Matrix.mulVec_zero]),
      (rwNormLap_eq_smul_iff_normLapMatrix hdeg f μ).mpr (by rwa [hsf])⟩
  · rintro ⟨f, hf0, hf⟩
    refine ⟨G.sqrtDegMatrix *ᵥ f, fun h0 ↦ hf0 ?_,
      (rwNormLap_eq_smul_iff_normLapMatrix hdeg f μ).mp hf⟩
    ext v
    have hne : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    have hv := congr_fun h0 v
    rw [sqrtDegMatrix_mulVec_apply, Pi.zero_apply] at hv
    exact (mul_eq_zero.mp hv).resolve_left hne

end RwNormLap

/-! ### 3. Trace Identity and Sum of Normalized Laplacian Eigenvalues -/

section Trace

variable {V : Type*} [Fintype V]

/-- The sum of all ascending normalized Laplacian eigenvalues equals the number of non-isolated
vertices of `G`. -/
theorem sum_ascNormLapEigenvalue (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i, G.ascNormLapEigenvalue i = ∑ v : V, if G.degree v = 0 then (0 : ℝ) else 1 := by
  let _ := Classical.decEq V
  let hH := G.isHermitian_normLapMatrix
  let e : Fin (Fintype.card V) ≃ V :=
    Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)))
  have hsum : ∑ i, G.ascNormLapEigenvalue i = ∑ v : V, hH.eigenvalues v :=
    Fintype.sum_equiv e _ _ fun i ↦ by simp [e, Matrix.IsHermitian.eigenvalues]
  have htr : G.normLapMatrix.trace = ∑ v : V, hH.eigenvalues v := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hH.trace_eq_sum_eigenvalues
  rw [hsum, ← htr, G.trace_normLapMatrix]

/-- If every vertex of `G` has positive degree, the sum of all ascending normalized Laplacian
eigenvalues equals `Fintype.card V`. -/
theorem sum_ascNormLapEigenvalue_of_degree_pos {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v : V, 0 < G.degree v) :
    ∑ i, G.ascNormLapEigenvalue i = Fintype.card V := by
  rw [G.sum_ascNormLapEigenvalue]; simp [fun v ↦ (hdeg v).ne']

private lemma connected_degree_pos [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (v : V) : 0 < G.degree v := by
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | cons hadj _ => exact degree_pos_of_adj hadj

/-- On any nontrivial finite vertex set, a connected graph has normalized Laplacian eigenvalue sum
equal to `Fintype.card V`. -/
theorem Connected.sum_ascNormLapEigenvalue [Nontrivial V] {G : SimpleGraph V} (hG : G.Connected) :
    ∑ i, G.ascNormLapEigenvalue i = Fintype.card V := by
  let _ := Classical.decRel G.Adj
  exact sum_ascNormLapEigenvalue_of_degree_pos fun v ↦ connected_degree_pos hG v

end Trace

/-! ### 4. Kernel Dimension, Smallest Eigenvalue, and Spectral Connectedness Criterion -/

section KernelAndConnectedness

variable {V : Type*} [Fintype V]

/-- On any nonempty finite vertex set, the smallest ascending normalized Laplacian eigenvalue is
`0` (even when `G` has isolated vertices under the Moore–Penrose convention). -/
theorem ascNormLapEigenvalue_zero [Nonempty V] (G : SimpleGraph V) :
    G.ascNormLapEigenvalue ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  have h0_mem : (0 : ℝ) ∈ Set.range G.ascNormLapEigenvalue := by
    rw [G.mem_range_ascNormLapEigenvalue_iff]
    by_cases hiso : ∃ v₀ : V, G.degree v₀ = 0
    · obtain ⟨v₀, hv₀⟩ := hiso
      refine ⟨Pi.single v₀ 1, fun h0 ↦ by simpa using congr_fun h0 v₀, ?_⟩
      rw [zero_smul, G.normLapMatrix_mulVec_eq_zero_iff]
      intro u v hadj
      have hu : u ≠ v₀ := fun h ↦ (degree_pos_of_adj hadj).ne' (h ▸ hv₀)
      have hv : v ≠ v₀ := fun h ↦ (degree_pos_of_adj hadj.symm).ne' (h ▸ hv₀)
      simp [hu, hv]
    · push Not at hiso
      refine ⟨fun v ↦ Real.sqrt (G.degree v), ?_, ?_⟩
      · obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
        exact fun h0 ↦ (Real.sqrt_pos.mpr
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hiso v₀)))).ne' (congr_fun h0 v₀)
      · rw [zero_smul]; exact G.normLapMatrix_mulVec_sqrtDeg_eq_zero
  obtain ⟨j, hj⟩ := h0_mem
  exact le_antisymm ((G.ascNormLapEigenvalue_mono (Nat.zero_le _)).trans_eq hj)
    (G.ascNormLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩)

section ComponentKernelBasis

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Canonical positive support vector on `c : G.ConnectedComponent` spanning the component's
contribution to `ker G.normLapMatrix`. -/
private noncomputable def normLapComponentVec (c : G.ConnectedComponent) : V → ℝ :=
  fun v ↦ if v ∈ c.supp then (if G.degree v = 0 then 1 else Real.sqrt (G.degree v)) else 0

private lemma normLapComponentVec_pos_of_mem {c : G.ConnectedComponent} {v : V} (hv : v ∈ c.supp) :
    0 < normLapComponentVec G c v := by
  by_cases hd : G.degree v = 0
  · simp [normLapComponentVec, hv, hd]
  · simp only [normLapComponentVec, hv, hd, ↓reduceIte]
    exact Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd))

private lemma normLapComponentVec_eq_zero_of_not_mem {c : G.ConnectedComponent} {v : V}
    (hv : v ∉ c.supp) : normLapComponentVec G c v = 0 := by
  simp [normLapComponentVec, hv]

private lemma normLapMatrix_mulVec_normLapComponentVec (c : G.ConnectedComponent) :
    G.normLapMatrix *ᵥ normLapComponentVec G c = 0 := by
  rw [G.normLapMatrix_mulVec_eq_zero_iff]
  intro u v hadj
  have hdu_pos : 0 < G.degree u := degree_pos_of_adj hadj
  have hdv_pos : 0 < G.degree v := degree_pos_of_adj hadj.symm
  have hiff : u ∈ c.supp ↔ v ∈ c.supp := c.mem_supp_congr_adj hadj
  by_cases hu : u ∈ c.supp
  · have hv : v ∈ c.supp := hiff.mp hu
    have hsu : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdu_pos)).ne'
    have hsv : Real.sqrt (G.degree v) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hdv_pos)).ne'
    simp only [normLapComponentVec, hu, hv, hdu_pos.ne', hdv_pos.ne', ↓reduceIte]
    rw [div_self hsu, div_self hsv]
  · have hv : v ∉ c.supp := fun h ↦ hu (hiff.mpr h)
    simp [normLapComponentVec, hu, hv]

private noncomputable def normLapKerBasisVec (c : G.ConnectedComponent) :
    LinearMap.ker (Matrix.toLin' G.normLapMatrix) :=
  ⟨normLapComponentVec G c, LinearMap.mem_ker.mpr (normLapMatrix_mulVec_normLapComponentVec G c)⟩

private lemma linearIndependent_normLapKerBasisVec :
    LinearIndependent ℝ (normLapKerBasisVec G) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg c
  obtain ⟨v₀, hv₀⟩ := c.nonempty_supp
  have hval := congr_fun (congrArg Subtype.val hg) v₀
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hval
  rw [Finset.sum_eq_single c] at hval
  · exact (mul_eq_zero.mp hval).resolve_right (normLapComponentVec_pos_of_mem G hv₀).ne'
  · intro c' _ hc'
    have hnot : v₀ ∉ c'.supp := fun hv₀' ↦ hc' (ConnectedComponent.eq_of_common_vertex hv₀' hv₀)
    simp [normLapKerBasisVec, normLapComponentVec_eq_zero_of_not_mem G hnot]
  · intro hc; exact absurd (Finset.mem_univ c) hc

private lemma div_sqrt_degree_eq_of_reachable {y : V → ℝ} (hy : G.normLapMatrix *ᵥ y = 0)
    {u v : V} (hr : G.Reachable u v) :
    y u / Real.sqrt (G.degree u) = y v / Real.sqrt (G.degree v) := by
  have hadj_eq := (G.normLapMatrix_mulVec_eq_zero_iff y).mp hy
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih

omit [DecidableEq V] in
private lemma eq_of_reachable_of_degree_eq_zero {u v : V} (hr : G.Reachable u v)
    (hu : G.degree u = 0) : u = v := by
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd hu (degree_pos_of_adj hadj).ne'

private lemma top_le_span_range_normLapKerBasisVec :
    ⊤ ≤ Submodule.span ℝ (Set.range (normLapKerBasisVec G)) := by
  intro y _
  rw [Submodule.mem_span_range_iff_exists_fun]
  have hy : G.normLapMatrix *ᵥ y.1 = 0 := LinearMap.mem_ker.mp y.2
  let rep : G.ConnectedComponent → V := fun c ↦ Classical.choose c.nonempty_supp
  have hrep : ∀ c, rep c ∈ c.supp := fun c ↦ Classical.choose_spec c.nonempty_supp
  refine ⟨fun c ↦ y.1 (rep c) / normLapComponentVec G c (rep c), ?_⟩
  ext v
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  let c : G.ConnectedComponent := G.connectedComponentMk v
  have hv_mem : v ∈ c.supp := by simp [c]
  rw [Finset.sum_eq_single c]
  · change (y.1 (rep c) / normLapComponentVec G c (rep c)) * normLapComponentVec G c v = y.1 v
    have hreach : G.Reachable (rep c) v := c.reachable_of_mem_supp (hrep c) hv_mem
    by_cases hd0 : G.degree (rep c) = 0
    · rw [eq_of_reachable_of_degree_eq_zero G hreach hd0]
      exact div_mul_cancel₀ _ (normLapComponentVec_pos_of_mem G hv_mem).ne'
    · have hdv0 : G.degree v ≠ 0 :=
        fun hv0 ↦ hd0 (eq_of_reachable_of_degree_eq_zero G hreach.symm hv0 ▸ hv0)
      have hdiv := div_sqrt_degree_eq_of_reachable G hy hreach
      have h1 : normLapComponentVec G c (rep c) = Real.sqrt (G.degree (rep c)) := by
        simp [normLapComponentVec, hrep c, hd0]
      have h2 : normLapComponentVec G c v = Real.sqrt (G.degree v) := by
        simp [normLapComponentVec, hv_mem, hdv0]
      have hsv : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdv0))).ne'
      rw [h1, h2, hdiv, div_mul_cancel₀ _ hsv]
  · intro c' _ hc'
    have hnot : v ∉ c'.supp := fun hv' ↦ hc' (ConnectedComponent.eq_of_common_vertex hv' hv_mem)
    simp [normLapKerBasisVec, normLapComponentVec_eq_zero_of_not_mem G hnot]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- The dimension of the kernel of `G.normLapMatrix` equals the number of connected components of
`G` (including isolated-vertex components under the Moore–Penrose convention). -/
theorem finrank_ker_toLin'_normLapMatrix :
    Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G.normLapMatrix)) =
      Fintype.card G.ConnectedComponent := by
  let b := Module.Basis.mk (linearIndependent_normLapKerBasisVec G)
    (top_le_span_range_normLapKerBasisVec G)
  rw [Module.finrank_eq_card_basis b]

end ComponentKernelBasis

/-- The multiplicity of `0` in `G.ascNormLapEigenvalue` equals the number of connected components
`Fintype.card G.ConnectedComponent`. -/
theorem card_ascNormLapEigenvalue_eq_zero (G : SimpleGraph V) [Fintype G.ConnectedComponent] :
    #(Finset.univ.filter fun i ↦ G.ascNormLapEigenvalue i = 0) =
      Fintype.card G.ConnectedComponent := by
  classical
  have hcc : Fintype.card G.ConnectedComponent =
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' G.normLapMatrix)) := by
    rw [G.finrank_ker_toLin'_normLapMatrix]
    exact congrArg (@Fintype.card G.ConnectedComponent) (Subsingleton.elim _ _)
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' G.normLapMatrix)
  rw [Module.finrank_pi] at hrn
  have hrank : Module.finrank ℝ (LinearMap.range (Matrix.toLin' G.normLapMatrix)) =
      #(Finset.univ.filter fun i ↦ ¬ G.ascNormLapEigenvalue i = 0) := by
    change G.normLapMatrix.rank = _
    rw [G.isHermitian_normLapMatrix.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
    refine Finset.card_bij (fun i _ ↦ i.rev) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.rev_injective h)
      (fun j hj ↦ ⟨j.rev, ?_, Fin.rev_rev j⟩)
    · simpa [ascNormLapEigenvalue_apply] using hi
    · simpa [ascNormLapEigenvalue_apply] using hj
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (Fintype.card V))))
    (p := fun i ↦ G.ascNormLapEigenvalue i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  omega

/-- On any nontrivial finite vertex set, the second ascending normalized Laplacian eigenvalue is
strictly positive if and only if `G` is connected. -/
theorem ascNormLapEigenvalue_one_pos_iff_connected [Nontrivial V] (G : SimpleGraph V) :
    0 < G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ↔ G.Connected := by
  classical
  rw [← SimpleGraph.card_connectedComponent_eq_one_iff, Nat.card_eq_fintype_card,
    ← G.card_ascNormLapEigenvalue_eq_zero]
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have h0 : G.ascNormLapEigenvalue i₀ = 0 := G.ascNormLapEigenvalue_zero
  constructor
  · intro hpos
    have hfilt : (Finset.univ.filter fun i ↦ G.ascNormLapEigenvalue i = 0) = {i₀} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hi0 ↦ ?_, fun h ↦ h ▸ h0⟩
      by_contra hne
      have hle : i₁ ≤ i := by
        have : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        change 1 ≤ i.val; omega
      linarith [G.ascNormLapEigenvalue_mono hle]
    rw [hfilt, Finset.card_singleton]
  · intro hcard
    by_contra hnot
    have hi₁0 : G.ascNormLapEigenvalue i₁ = 0 :=
      le_antisymm (not_lt.mp hnot) (G.ascNormLapEigenvalue_nonneg i₁)
    have hsub : ({i₀, i₁} : Finset (Fin (Fintype.card V))) ⊆
        Finset.univ.filter fun i ↦ G.ascNormLapEigenvalue i = 0 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hx with rfl | rfl <;> assumption
    have h2 : 2 ≤ #(Finset.univ.filter fun i ↦ G.ascNormLapEigenvalue i = 0) := by
      calc 2 = #({i₀, i₁} : Finset (Fin (Fintype.card V))) := by
              rw [Finset.card_pair (by simp [i₀, i₁, Fin.ext_iff])]
        _ ≤ _ := Finset.card_le_card hsub
    omega

/-- Cospectral invariance of connectedness for the normalized Laplacian: if `G` is connected and
`H.normLapMatrix` has the same characteristic polynomial as `G.normLapMatrix`, then `H` is
connected. -/
theorem connected_of_charpoly_normLapMatrix_eq {W : Type*} [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (hG : G.Connected)
    (hchar : H.normLapMatrix.charpoly = G.normLapMatrix.charpoly) :
    H.Connected := by
  have : Nonempty V := hG.nonempty
  have hcard : Fintype.card W = Fintype.card V := by
    simpa [Matrix.charpoly_natDegree_eq_dim] using congrArg Polynomial.natDegree hchar
  have : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ Fintype.card_pos)
  rcases le_or_gt (Fintype.card V) 1 with hle1 | hgt1
  · have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (hcard ▸ hle1)
    exact ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hgt1
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (hcard ▸ hgt1)
    have hlist :
        List.ofFn H.isHermitian_normLapMatrix.eigenvalues₀ =
          List.ofFn G.isHermitian_normLapMatrix.eigenvalues₀ := by
      rw [← H.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀,
        ← G.isHermitian_normLapMatrix.sort_roots_charpoly_eq_eigenvalues₀, hchar]
    have h1_eq :
        H.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
          G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ := by
      rw [ascNormLapEigenvalue_apply, ascNormLapEigenvalue_apply]
      let kW : Fin (Fintype.card W) := (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card W)).rev
      let kV : Fin (Fintype.card V) := (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)).rev
      have hkval : kW.val = kV.val := by simp [kW, kV, hcard]
      have hget := congrArg (fun l : List ℝ ↦ l[kW.val]?) hlist
      have hkV_lt : kW.val < Fintype.card V := hkval ▸ kV.isLt
      simp only [List.getElem?_ofFn, kW.isLt, hkV_lt, ↓reduceDIte, Option.some.injEq] at hget
      exact hget.trans (congrArg G.isHermitian_normLapMatrix.eigenvalues₀ (Fin.ext hkval))
    rw [← H.ascNormLapEigenvalue_one_pos_iff_connected, h1_eq]
    exact G.ascNormLapEigenvalue_one_pos_iff_connected.mpr hG

end KernelAndConnectedness

/-! ### 5. Complete Graph Spectrum and Chung's Eigenvalue Bounds -/

section CompleteAndChung

variable {V : Type*} [Fintype V]

/-- On a nontrivial finite vertex set `V`, the normalized Laplacian of the complete graph `⊤`
equals `(|V| / (|V| - 1)) • Matrix.centeringProj V`. -/
theorem normLapMatrix_top [Nontrivial V] [DecidableEq V] :
    (⊤ : SimpleGraph V).normLapMatrix =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) • Matrix.centeringProj V := by
  have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
    linarith
  have hdeg : ∀ u : V, (⊤ : SimpleGraph V).degree u = Fintype.card V - 1 :=
    fun u ↦ IsRegularOfDegree.top.degree_eq u
  ext u v
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.centeringProj_apply]
  by_cases huv : u = v
  · subst huv
    have hd_pos : 0 < (⊤ : SimpleGraph V).degree u := by rw [hdeg u]; omega
    rw [normLapMatrix_apply_self_of_degree_pos _ hd_pos]
    simp only [↓reduceIte]
    field_simp [hn_pos.ne', hnm1_pos.ne']
  · have hadj : (⊤ : SimpleGraph V).Adj u v := by simp [huv]
    rw [normLapMatrix_apply_of_adj _ hadj, hdeg u, hdeg v]
    simp only [huv, ↓reduceIte, zero_sub]
    have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast, Real.sqrt_mul_self hnm1_pos.le]
    field_simp [hn_pos.ne', hnm1_pos.ne']

/-- Every nonzero-index ascending normalized Laplacian eigenvalue of the complete graph `⊤` on a
nontrivial finite vertex set `V` equals `|V| / (|V| - 1)`. -/
theorem ascNormLapEigenvalue_top_of_ne_zero [Nontrivial V] {i : Fin (Fintype.card V)}
    (hi : i ≠ ⟨0, Fintype.card_pos⟩) :
    (⊤ : SimpleGraph V).ascNormLapEigenvalue i =
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  classical
  let c : ℝ := (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)
  let μ : ℝ := (⊤ : SimpleGraph V).ascNormLapEigenvalue i
  have hconn : (⊤ : SimpleGraph V).Connected := ⟨fun u v ↦ by
    by_cases h : u = v
    · exact h ▸ Reachable.refl _
    · exact (show (⊤ : SimpleGraph V).Adj u v by simp [h]).reachable⟩
  have hpos1 : 0 < (⊤ : SimpleGraph V).ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
    (⊤ : SimpleGraph V).ascNormLapEigenvalue_one_pos_iff_connected.mpr hconn
  have h1le : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ i := by
    have : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    change 1 ≤ i.val; omega
  have hμ_pos : 0 < μ := hpos1.trans_le ((⊤ : SimpleGraph V).ascNormLapEigenvalue_mono h1le)
  obtain ⟨y, hy0, hy⟩ :=
    ((⊤ : SimpleGraph V).mem_range_ascNormLapEigenvalue_iff μ).mp ⟨i, rfl⟩
  rw [normLapMatrix_top] at hy
  change (c • Matrix.centeringProj V) *ᵥ y = μ • y at hy
  have hsq1 : (c • Matrix.centeringProj V) *ᵥ ((c • Matrix.centeringProj V) *ᵥ y) =
      (μ * μ) • y := by
    rw [hy, Matrix.mulVec_smul, hy, smul_smul]
  have hsq2 : (c • Matrix.centeringProj V) *ᵥ ((c • Matrix.centeringProj V) *ᵥ y) =
      (c * μ) • y := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      Matrix.centeringProj_mul_centeringProj, ← Matrix.smul_mulVec, hy, smul_smul]
  obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy0
  have hv_eq := congr_fun (hsq1.symm.trans hsq2) v₀
  simp only [Pi.smul_apply, smul_eq_mul] at hv_eq
  exact mul_right_cancel₀ hμ_pos.ne' (mul_right_cancel₀ hv₀ hv_eq)

private lemma ascNormLapEigenvalue_one_le_of_rayleigh [Nontrivial V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {φ y : V → ℝ} {c : ℝ}
    (hφ0 : φ ≠ 0) (hφker : G.normLapMatrix *ᵥ φ = 0)
    (hy0 : y ≠ 0) (horth : φ ⬝ᵥ y = 0) (hc : 0 ≤ c)
    (hray : y ⬝ᵥ (G.normLapMatrix *ᵥ y) ≤ c * (y ⬝ᵥ y)) :
    G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤ c := by
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  let T : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := Matrix.toEuclideanLin G.normLapMatrix
  have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_normLapMatrix
  have hn_eq : Module.finrank ℝ (EuclideanSpace ℝ V) = n := finrank_euclideanSpace
  let u₀ : EuclideanSpace ℝ V := WithLp.toLp 2 φ
  let u₁ : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ hφ0 (by ext v; exact congr_fun (congrArg WithLp.ofLp h) v)
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ hy0 (by ext v; exact congr_fun (congrArg WithLp.ofLp h) v)
  have hu_orth : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm, horth]
  let pair : Fin 2 → EuclideanSpace ℝ V := ![u₀, u₁]
  have hpair_li : LinearIndependent ℝ pair := by
    refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun i ↦ by fin_cases i <;> assumption) ?_
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hu_orth
    · rw [real_inner_comm]; exact hu_orth
    · exact absurd rfl hij
  let U : Submodule ℝ (EuclideanSpace ℝ V) := Submodule.span ℝ (Set.range pair)
  have hU_dim : Module.finrank ℝ U = 2 := by rw [finrank_span_eq_card hpair_li, Fintype.card_fin]
  let k : Fin n := ⟨n - 2, by omega⟩
  have hk_val : (k : ℕ) = n - 2 := rfl
  obtain ⟨W, hW_dim, hW_low⟩ := hT.exists_submodule_forall_unit_eigenvalue_le_re_inner hn_eq k
  have hinf : W ⊓ U ≠ ⊥ :=
    Submodule.inf_ne_bot_of_finrank_lt (by rw [hW_dim, hU_dim, hn_eq, hk_val]; omega)
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨hzW, hzU⟩ := Submodule.mem_inf.mp hz
  let x : EuclideanSpace ℝ V := ‖z‖⁻¹ • z
  have hx1 : ‖x‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have hxW : x ∈ W := W.smul_mem _ hzW
  have hxU : x ∈ U := U.smul_mem _ hzU
  have hx_span : x ∈ Submodule.span ℝ ({u₀, u₁} : Set (EuclideanSpace ℝ V)) := by
    have hr : Set.range pair = {u₀, u₁} := by
      ext w
      simp only [Set.mem_range, Fin.exists_fin_two, pair, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rwa [← hr]
  obtain ⟨a, b, hab_eq⟩ := Submodule.mem_span_pair.mp hx_span
  have hTu₀ : T u₀ = 0 := by ext v; simpa [T, u₀, Matrix.toLpLin_apply] using congr_fun hφker v
  have hTx_re : ⟪T x, x⟫_ℝ ≤ c := by
    rw [← hab_eq]
    have h1 : T (a • u₀ + b • u₁) = b • T u₁ := by
      rw [map_add, map_smul, map_smul, hTu₀, smul_zero, zero_add]
    have hTu₁_u₀ : ⟪T u₁, u₀⟫_ℝ = 0 := by rw [hT u₁ u₀, hTu₀, inner_zero_right]
    have hTu₁_u₁ : ⟪T u₁, u₁⟫_ℝ = y ⬝ᵥ (G.normLapMatrix *ᵥ y) := by
      rw [real_inner_comm]
      simp [T, u₁, Matrix.toLpLin_apply, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    have hquad : ⟪T (a • u₀ + b • u₁), a • u₀ + b • u₁⟫_ℝ =
        b ^ 2 * (y ⬝ᵥ (G.normLapMatrix *ᵥ y)) := by
      rw [h1, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, starRingEnd_apply, star_trivial, hTu₁_u₀, hTu₁_u₁]; ring
    have hnorm_sq : a ^ 2 * (φ ⬝ᵥ φ) + b ^ 2 * (y ⬝ᵥ y) = 1 := by
      have hsq : ‖a • u₀ + b • u₁‖ ^ 2 = 1 := by rw [hab_eq, hx1, one_pow]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right] at hsq
      have hu₁₀ : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm, hu_orth]
      have hu₀₀ : ⟪u₀, u₀⟫_ℝ = φ ⬝ᵥ φ := by rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
      have hu₁₁ : ⟪u₁, u₁⟫_ℝ = y ⬝ᵥ y := by rw [EuclideanSpace.inner_toLp_toLp, star_trivial]
      simp only [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
        hu_orth, hu₁₀, hu₀₀, hu₁₁] at hsq
      linarith
    have hφ_nn : 0 ≤ φ ⬝ᵥ φ := by
      simpa [dotProduct, sq] using Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) ↦ sq_nonneg (φ v)
    have hca_nn : 0 ≤ c * (a ^ 2 * (φ ⬝ᵥ φ)) := mul_nonneg hc (mul_nonneg (sq_nonneg a) hφ_nn)
    calc ⟪T (a • u₀ + b • u₁), a • u₀ + b • u₁⟫_ℝ
        = b ^ 2 * (y ⬝ᵥ (G.normLapMatrix *ᵥ y)) := hquad
      _ ≤ b ^ 2 * (c * (y ⬝ᵥ y)) := mul_le_mul_of_nonneg_left hray (sq_nonneg b)
      _ ≤ c * (a ^ 2 * (φ ⬝ᵥ φ) + b ^ 2 * (y ⬝ᵥ y)) := by linarith
      _ = c := by rw [hnorm_sq, mul_one]
  have hcf := hW_low x hxW hx1
  simp only [RCLike.re_to_real] at hcf
  have heig_eq : G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ = hT.eigenvalues hn_eq k := by
    rw [ascNormLapEigenvalue_apply]
    have hrev : (⟨1, Fintype.one_lt_card⟩ : Fin n).rev = k := by ext; simp [k, n]
    rw [hrev]; rfl
  linarith

private lemma connected_ascNormLapEigenvalue_one_le_one_of_ne_top [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) (hne : G ≠ ⊤) :
    G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤ 1 := by
  classical
  have hdeg : ∀ w : V, 0 < G.degree w := fun w ↦ connected_degree_pos hG w
  have hex : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra! hall
    apply hne
    ext u v
    exact ⟨fun huv ↦ by simp [huv.ne], fun huv ↦ hall u v (by simpa using huv)⟩
  obtain ⟨u, v, huv, hnadj⟩ := hex
  let φ : V → ℝ := fun w ↦ Real.sqrt (G.degree w)
  let f : V → ℝ := fun w ↦
    if w = u then (G.degree v : ℝ) else if w = v then -(G.degree u : ℝ) else 0
  let y : V → ℝ := G.sqrtDegMatrix *ᵥ f
  have hφ0 : φ ≠ 0 := fun h0 ↦
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne' (congr_fun h0 u)
  have hy0 : y ≠ 0 := by
    intro h0
    have hu := congr_fun h0 u
    simp only [y, sqrtDegMatrix_mulVec_apply, f, ↓reduceIte, Pi.zero_apply] at hu
    have hsu : 0 < Real.sqrt (G.degree u) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))
    have hdv : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr (hdeg v)
    nlinarith
  have horth : φ ⬝ᵥ y = 0 := by
    have hterm : ∀ w : V, φ w * y w = (G.degree w : ℝ) * f w := fun w ↦ by
      simp only [φ, y, sqrtDegMatrix_mulVec_apply, ← mul_assoc,
        Real.mul_self_sqrt (Nat.cast_nonneg _)]
    simp only [dotProduct, hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
    have hrest : ∑ w ∈ (Finset.univ.erase u).erase v, (G.degree w : ℝ) * f w = 0 := by
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hzv : w ≠ v := (Finset.mem_erase.mp hw).1
      have hzu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
      simp [f, hzu, hzv]
    rw [hrest, add_zero]
    simp only [f, ↓reduceIte, huv.symm]
    ring
  have hquad_eq : y ⬝ᵥ (G.normLapMatrix *ᵥ y) = 1 * (y ⬝ᵥ y) := by
    rw [one_mul, G.dotProduct_normLapMatrix_mulVec_sqrtDeg f]
    have hadj0 : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = 0 := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      by_cases hau : a = u
      · subst hau
        have hrow : ∑ b : V, G.adjMatrix ℝ a b * f b = 0 := by
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hba : b = a
          · subst hba; simp
          · by_cases hbv : b = v
            · subst hbv; simp [adjMatrix_apply, hnadj]
            · simp [f, hba, hbv]
        rw [hrow, mul_zero]
      · by_cases hav : a = v
        · subst hav
          have hrow : ∑ b : V, G.adjMatrix ℝ a b * f b = 0 := by
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            by_cases hbu : b = u
            · subst hbu
              have hnadj' : ¬ G.Adj a b := fun h ↦ hnadj h.symm
              simp [adjMatrix_apply, hnadj']
            · by_cases hba : b = a
              · subst hba; simp
              · simp [f, hbu, hba]
          rw [hrow, mul_zero]
        · simp [f, hau, hav]
    have hdeg_eq : f ⬝ᵥ (G.degMatrix ℝ *ᵥ f) = y ⬝ᵥ y := by
      simp only [dotProduct, y, sqrtDegMatrix_mulVec_apply, degMatrix_mulVec_apply]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hsq : Real.sqrt (G.degree w) * Real.sqrt (G.degree w) = G.degree w :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      calc f w * ((G.degree w : ℝ) * f w)
          = (Real.sqrt (G.degree w) * Real.sqrt (G.degree w)) * (f w * f w) := by rw [hsq]; ring
        _ = (Real.sqrt (G.degree w) * f w) * (Real.sqrt (G.degree w) * f w) := by ring
    have hlap : G.lapMatrix ℝ *ᵥ f = G.degMatrix ℝ *ᵥ f - G.adjMatrix ℝ *ᵥ f :=
      Matrix.sub_mulVec _ _ f
    rw [hlap, dotProduct_sub, hadj0, sub_zero, hdeg_eq]
  exact ascNormLapEigenvalue_one_le_of_rayleigh G hφ0 G.normLapMatrix_mulVec_sqrtDeg_eq_zero
    hy0 horth zero_le_one hquad_eq.le

/-- **Chung's Lemma 1.7(iii)**: for any non-complete graph `G ≠ ⊤` on a nontrivial finite vertex
set `V`, the second ascending normalized Laplacian eigenvalue satisfies `λ₁ ≤ 1`. -/
theorem ascNormLapEigenvalue_one_le_one_of_ne_top [Nontrivial V] {G : SimpleGraph V}
    (hne : G ≠ ⊤) :
    G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤ 1 := by
  by_cases hG : G.Connected
  · exact connected_ascNormLapEigenvalue_one_le_one_of_ne_top hG hne
  · have hnot : ¬ 0 < G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ :=
      fun hpos ↦ hG (G.ascNormLapEigenvalue_one_pos_iff_connected.mp hpos)
    linarith

/-- **Chung's Lemma 1.7(iv), upper bound**: for any connected graph `G` on a nontrivial finite
vertex set `V`, `G.ascNormLapEigenvalue ⟨1, _⟩ ≤ |V| / (|V| - 1)`. -/
theorem Connected.ascNormLapEigenvalue_one_le [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ ≤
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  have hsum := hG.sum_ascNormLapEigenvalue
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), G.ascNormLapEigenvalue_zero, zero_add]
    at hsum
  have hle_each : ∀ i ∈ Finset.univ.erase i₀,
      G.ascNormLapEigenvalue i₁ ≤ G.ascNormLapEigenvalue i := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have h1le : i₁ ≤ i := by
      have : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      change 1 ≤ i.val; omega
    exact G.ascNormLapEigenvalue_mono h1le
  have hsum_ge :
      ((Fintype.card V : ℝ) - 1) * G.ascNormLapEigenvalue i₁ ≤ Fintype.card V := by
    have hcard_erase : (#(Finset.univ.erase i₀) : ℝ) = (Fintype.card V : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    calc ((Fintype.card V : ℝ) - 1) * G.ascNormLapEigenvalue i₁
        = ∑ _i ∈ Finset.univ.erase i₀, G.ascNormLapEigenvalue i₁ := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_erase]
      _ ≤ ∑ i ∈ Finset.univ.erase i₀, G.ascNormLapEigenvalue i := Finset.sum_le_sum hle_each
      _ = Fintype.card V := hsum
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
    linarith
  exact (le_div_iff₀' hnm1_pos).mpr hsum_ge

/-- **Chung's Lemma 1.7(iv), equality rigidity for `λ₁`**: on a nontrivial finite vertex set `V`,
a connected graph `G` satisfies `λ₁(G) = |V| / (|V| - 1)` if and only if `G = ⊤`. -/
theorem Connected.ascNormLapEigenvalue_one_eq_div_iff_eq_top [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.ascNormLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
        (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) ↔
      G = ⊤ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ ascNormLapEigenvalue_top_of_ne_zero (by simp [Fin.ext_iff])⟩
  by_contra hne
  have h1 := connected_ascNormLapEigenvalue_one_le_one_of_ne_top hG hne
  have hnm1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.one_lt_card (α := V)
    linarith
  have hgt1 : 1 < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
    rw [one_lt_div hnm1_pos]; linarith
  linarith

/-- **Chung's Lemma 1.7(iv), full non-harmonic spectrum rigidity**: on a nontrivial finite vertex
set `V`, a connected graph `G` has all nonzero-index eigenvalues equal to `|V| / (|V| - 1)` if and
only if `G = ⊤`. -/
theorem Connected.forall_ascNormLapEigenvalue_eq_div_iff_eq_top [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    (∀ i : Fin (Fintype.card V), i ≠ ⟨0, Fintype.card_pos⟩ →
        G.ascNormLapEigenvalue i = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) ↔
      G = ⊤ := by
  refine ⟨fun hall ↦ hG.ascNormLapEigenvalue_one_eq_div_iff_eq_top.mp
    (hall ⟨1, Fintype.one_lt_card⟩ (by simp [Fin.ext_iff])), ?_⟩
  rintro rfl i hi
  exact ascNormLapEigenvalue_top_of_ne_zero hi

end CompleteAndChung

/-! ### 6. Dual Edge-Sum Quadratic Form and Spectral Characterization of Bipartiteness -/

section BipartiteCharacterization

variable {V : Type*} [Fintype V]

/-- Dual half-sum quadratic-form identity for `2 (y ⬝ᵥ y) - y ⬝ᵥ (G.normLapMatrix *ᵥ y)` when every
vertex of `G` has positive degree. -/
theorem two_mul_dotProduct_sub_normLapMatrix_mulVec [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (y : V → ℝ) :
    2 * (y ⬝ᵥ y) - y ⬝ᵥ (G.normLapMatrix *ᵥ y) =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if G.Adj u v then (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2
        else 0 := by
  let f : V → ℝ := fun u ↦ y u / Real.sqrt (G.degree u)
  have hsingle : ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) = y ⬝ᵥ y := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinner :
        ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) = (G.degree u : ℝ) * f u ^ 2 := by
      rw [G.degree_eq_sum_if_adj, Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp
    rw [hinner]
    have hpos : (0 : ℝ) < G.degree u := Nat.cast_pos.mpr (hdeg u)
    dsimp only [f]
    rw [div_pow, Real.sq_sqrt hpos.le, mul_div_cancel₀ _ hpos.ne', sq]
  have hsymm :
      ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) =
        ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
      if_congr (G.adj_comm v u) rfl rfl
  have hpara :
      ∑ u : V, ∑ v : V, (if G.Adj u v then (f u + f v) ^ 2 else 0) +
          ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
        4 * (y ⬝ᵥ y) := by
    rw [← Finset.sum_add_distrib]
    have h1 :
        (∑ u : V, (∑ v : V, (if G.Adj u v then (f u + f v) ^ 2 else 0) +
            ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0))) =
          2 * ∑ u : V, ∑ v : V, (if G.Adj u v then f u ^ 2 else 0) +
            2 * ∑ u : V, ∑ v : V, (if G.Adj u v then f v ^ 2 else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [h1, hsymm, hsingle]; ring
  rw [G.dotProduct_normLapMatrix_mulVec_eq_half_sum y]
  change 2 * (y ⬝ᵥ y) - 2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then (f u - f v) ^ 2 else 0) =
    2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then (f u + f v) ^ 2 else 0)
  linarith

/-- Unordered `edgeFinset` form of the dual edge-sum quadratic identity when every vertex of `G`
has positive degree. -/
theorem two_mul_dotProduct_sub_normLapMatrix_mulVec_eq_sum_edgeFinset [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) (y : V → ℝ) :
    2 * (y ⬝ᵥ y) - y ⬝ᵥ (G.normLapMatrix *ᵥ y) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2,
          fun u v ↦ by ring⟩ e := by
  let g : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2,
      fun u v ↦ by ring⟩
  have hpair :
      ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) = ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun (d : G.Dart) _ ↦ (d.fst, d.snd))
      (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
      (fun _ _ _ _ h ↦ by
        ext
        · exact congrArg Prod.fst h
        · exact congrArg Prod.snd h)
      (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hdart : ∑ d : G.Dart, g d.edge = 2 • ∑ e ∈ G.edgeFinset, g e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem), Finset.smul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    calc ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g d.edge
        = ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), g e :=
          Finset.sum_congr rfl fun d hd ↦ congrArg g (Finset.mem_filter.mp hd).2
      _ = #(Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)) • g e := Finset.sum_const _
      _ = 2 • g e := by rw [G.dart_edge_fiber_card e (G.mem_edgeFinset.mp he)]
  rw [two_mul_dotProduct_sub_normLapMatrix_mulVec hdeg y]
  change 2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then g s(u, v) else 0) = _
  rw [hpair, hdart, nsmul_eq_mul, Nat.cast_ofNat, inv_mul_cancel_left₀ two_ne_zero]

private lemma posSemidef_two_smul_one_sub_normLapMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix).PosSemidef := by
  have hH : ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul 2).sub G.isSymm_normLapMatrix)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun y ↦ ?_
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  linarith [G.dotProduct_normLapMatrix_mulVec_le_two_mul y]

omit [Fintype V] in
private lemma abs_eq_of_reachable_of_adj_neg {G : SimpleGraph V} {f : V → ℝ}
    (hadj_neg : ∀ u v : V, G.Adj u v → f v = -f u) {u v : V} (hr : G.Reachable u v) :
    |f u| = |f v| := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | @cons a b _ hadj _ ih => rw [← ih, hadj_neg a b hadj, abs_neg]

/-- **Bauer–Jost / Chung bipartite characterization**: for a connected graph `G` on a nontrivial
finite vertex set `V`, the largest normalized Laplacian eigenvalue equals `2` if and only if `G` is
bipartite. -/
theorem Connected.ascNormLapEigenvalue_last_eq_two_iff_isBipartite [Nontrivial V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.ascNormLapEigenvalue ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ = 2 ↔
      G.IsBipartite := by
  classical
  let lastIdx : Fin (Fintype.card V) :=
    ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hdeg : ∀ v : V, 0 < G.degree v := fun v ↦ connected_degree_pos hG v
  constructor
  · intro hlast
    obtain ⟨y, hy0, hy2⟩ :=
      (G.mem_range_ascNormLapEigenvalue_iff 2).mp ⟨lastIdx, hlast⟩
    let f : V → ℝ := fun v ↦ y v / Real.sqrt (G.degree v)
    have hdual0 :
        2⁻¹ * ∑ u : V, ∑ v : V, (if G.Adj u v then (f u + f v) ^ 2 else 0) = 0 := by
      rw [← two_mul_dotProduct_sub_normLapMatrix_mulVec hdeg y, hy2, dotProduct_smul, smul_eq_mul,
        sub_self]
    have hadj_neg : ∀ u v : V, G.Adj u v → f v = -f u := by
      intro u v huv
      have hsum0 : ∑ a : V, ∑ b : V, (if G.Adj a b then (f a + f b) ^ 2 else 0) = 0 :=
        (mul_eq_zero.mp hdual0).resolve_left (by norm_num)
      have hrow0 : ∑ b : V, (if G.Adj u b then (f u + f b) ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
          Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity).mp
          hsum0 u (Finset.mem_univ u)
      have hterm0 : (if G.Adj u v then (f u + f v) ^ 2 else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ by split_ifs <;> positivity).mp
          hrow0 v (Finset.mem_univ v)
      simp only [huv, ↓reduceIte, sq_eq_zero_iff] at hterm0
      exact eq_neg_of_add_eq_zero_right hterm0
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy0
    have hfv₀ : f v₀ ≠ 0 :=
      div_ne_zero hv₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v₀))).ne'
    have hf_ne : ∀ v : V, f v ≠ 0 := fun v ↦ by
      have habs := abs_eq_of_reachable_of_adj_neg hadj_neg (hG.preconnected v₀ v)
      exact abs_ne_zero.mp (habs ▸ abs_ne_zero.mpr hfv₀)
    refine ⟨Coloring.mk (G := G) (fun v ↦ if 0 < f v then (0 : Fin 2) else 1) ?_⟩
    intro u v huv
    have hneg := hadj_neg u v huv
    have hfu := hf_ne u
    by_cases hpos : 0 < f u
    · have hfv : ¬ 0 < f v := by linarith
      simp [hpos, hfv]
    · have hfu_neg : f u < 0 := lt_of_le_of_ne (not_lt.mp hpos) hfu
      have hfv : 0 < f v := by linarith
      simp [hpos, hfv]
  · rintro ⟨c⟩
    let σ : V → ℝ := fun v ↦ if c v = 0 then 1 else -1
    let y : V → ℝ := fun v ↦ σ v * Real.sqrt (G.degree v)
    have hy0 : y ≠ 0 := by
      obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
      intro h0
      have hv₀ := congr_fun h0 v₀
      have hpos : 0 < Real.sqrt (G.degree v₀) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v₀))
      have hσ : σ v₀ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
      exact mul_ne_zero hσ hpos.ne' hv₀
    have hfy : ∀ v : V, y v / Real.sqrt (G.degree v) = σ v := fun v ↦
      mul_div_cancel_right₀ (σ v) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
    have hσ_sum : ∀ u v : V, G.Adj u v → σ u + σ v = 0 := fun u v huv ↦ by
      have hne : c u ≠ c v := c.valid huv
      dsimp [σ]
      rcases eq_or_ne (c u) 0 with h1 | h1 <;> rcases eq_or_ne (c v) 0 with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (by omega : c u = c v) hne
    have hquad0 : y ⬝ᵥ (((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ y) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, two_mul_dotProduct_sub_normLapMatrix_mulVec hdeg y]
      suffices ∑ u : V, ∑ v : V,
          (if G.Adj u v then (y u / Real.sqrt (G.degree u) + y v / Real.sqrt (G.degree v)) ^ 2
            else 0) = 0 by rw [this, mul_zero]
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with huv
      · rw [hfy u, hfy v, hσ_sum u v huv, zero_pow two_ne_zero]
      · rfl
    have hmul0 : ((2 : ℝ) • (1 : Matrix V V ℝ) - G.normLapMatrix) *ᵥ y = 0 := by
      have hpsd := posSemidef_two_smul_one_sub_normLapMatrix G
      rwa [← hpsd.toLinearMap₂'_zero_iff, star_trivial, Matrix.toLinearMap₂'_apply']
    have heig2 : G.normLapMatrix *ᵥ y = (2 : ℝ) • y := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul0
      exact hmul0.symm
    obtain ⟨j, hj⟩ := (G.mem_range_ascNormLapEigenvalue_iff 2).mpr ⟨y, hy0, heig2⟩
    have hj_le : j ≤ lastIdx := by change j.val ≤ Fintype.card V - 1; omega
    exact le_antisymm (G.ascNormLapEigenvalue_le_two lastIdx)
      (hj ▸ G.ascNormLapEigenvalue_mono hj_le)

end BipartiteCharacterization

/-! ### 7. Regular Graph Bridge and Connected-Component Spectrum Decomposition -/

section RegularAndComponents

variable {V : Type*} [Fintype V]

/-- For a `d`-regular finite simple graph `G` with `0 < d`, the normalized Laplacian matrix
satisfies `G.normLapMatrix = 1 - d⁻¹ • G.adjMatrix ℝ`. -/
theorem _root_.PaperLib.SimpleGraph.IsRegularOfDegree.normLapMatrix_eq [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d) (hreg : G.IsRegularOfDegree d) :
    G.normLapMatrix = 1 - (d : ℝ)⁻¹ • G.adjMatrix ℝ := by
  ext u v
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases huv : u = v
  · subst huv
    have hdu : 0 < G.degree u := by rw [hreg.degree_eq u]; exact hd
    rw [normLapMatrix_apply_self_of_degree_pos G hdu]
    simp [Matrix.one_apply_eq]
  · rw [Matrix.one_apply_ne huv, zero_sub]
    by_cases hadj : G.Adj u v
    · rw [normLapMatrix_apply_of_adj G hadj, hreg.degree_eq u, hreg.degree_eq v,
        Real.sqrt_mul_self (Nat.cast_nonneg d)]
      simp [adjMatrix_apply, hadj]
    · rw [normLapMatrix_apply_of_ne_not_adj G huv hadj]
      simp [adjMatrix_apply, hadj]

/-- For a `d`-regular finite simple graph `G` with `0 < d`, `μ` belongs to the range of
`G.ascNormLapEigenvalue` if and only if `μ = 1 - d⁻¹ * θ` for some root `θ` of the adjacency
characteristic polynomial `(G.adjMatrix ℝ).charpoly`. -/
theorem IsRegularOfDegree.mem_range_ascNormLapEigenvalue_iff_charpoly [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (hd : 0 < d)
    (hreg : G.IsRegularOfDegree d) (μ : ℝ) :
    μ ∈ Set.range G.ascNormLapEigenvalue ↔
      ∃ θ ∈ (G.adjMatrix ℝ).charpoly.roots, μ = 1 - (d : ℝ)⁻¹ * θ := by
  let hA := G.isHermitian_adjMatrix ℝ
  have hroots : ∀ θ : ℝ,
      θ ∈ (G.adjMatrix ℝ).charpoly.roots ↔ ∃ y : V → ℝ, y ≠ 0 ∧ G.adjMatrix ℝ *ᵥ y = θ • y := by
    intro θ
    rw [← mem_range_eigenvalues_iff_exists_mulVec hA (G.isSymm_adjMatrix (α := ℝ)) θ,
      hA.charpoly_eq, Polynomial.roots_prod]
    · simp [Set.mem_range]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [G.mem_range_ascNormLapEigenvalue_iff μ]
  constructor
  · rintro ⟨y, hy0, hy⟩
    let θ : ℝ := (d : ℝ) * (1 - μ)
    have hμ : μ = 1 - (d : ℝ)⁻¹ * θ := by
      simp only [θ, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul, sub_sub_cancel]
    refine ⟨θ, (hroots θ).mpr ⟨y, hy0, ?_⟩, hμ⟩
    rw [PaperLib.SimpleGraph.IsRegularOfDegree.normLapMatrix_eq hd hreg,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hy
    ext v
    have hv := congr_fun hy v
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv ⊢
    calc (G.adjMatrix ℝ *ᵥ y) v
        = (d : ℝ) * ((d : ℝ)⁻¹ * (G.adjMatrix ℝ *ᵥ y) v) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
      _ = (d : ℝ) * (y v - μ * y v) := by congr 1; linarith
      _ = θ * y v := by dsimp [θ]; ring
  · rintro ⟨θ, hθ, rfl⟩
    obtain ⟨y, hy0, hy⟩ := (hroots θ).mp hθ
    refine ⟨y, hy0, ?_⟩
    rw [PaperLib.SimpleGraph.IsRegularOfDegree.normLapMatrix_eq hd hreg,
      Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hy]
    ext v; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

private lemma induce_supp_degree_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.ConnectedComponent) [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj]
    (x : c.supp) :
    (G.induce c.supp).degree x = G.degree x.1 :=
  ((Embedding.induce c.supp).degree_eq_of_neighborSet_subset_range fun w hw ↦
    ⟨⟨w, c.mem_supp_of_adj_mem_supp x.2 hw⟩, rfl⟩).symm

private lemma induce_supp_normLapMatrix_apply [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c.supp]
    [DecidableRel (G.induce c.supp).Adj] (x y : c.supp) :
    (G.induce c.supp).normLapMatrix x y = G.normLapMatrix x.1 y.1 := by
  have hx := induce_supp_degree_eq G c x
  have hy := induce_supp_degree_eq G c y
  by_cases hxy : x = y
  · subst hxy
    rw [normLapMatrix_apply_self, normLapMatrix_apply_self, hx]
  · have hxy1 : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    by_cases hadj : G.Adj x.1 y.1
    · have hadj' : (G.induce c.supp).Adj x y := hadj
      rw [normLapMatrix_apply_of_adj _ hadj', normLapMatrix_apply_of_adj G hadj, hx, hy]
    · have hadj' : ¬ (G.induce c.supp).Adj x y := hadj
      rw [normLapMatrix_apply_of_ne_not_adj _ hxy hadj',
        normLapMatrix_apply_of_ne_not_adj G hxy1 hadj]

private lemma normLapMatrix_apply_eq_zero_of_mem_not_mem [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : G.ConnectedComponent} {u v : V} (hu : u ∈ c.supp)
    (hv : v ∉ c.supp) :
    G.normLapMatrix u v = 0 :=
  G.normLapMatrix_apply_of_ne_not_adj (fun h ↦ hv (h ▸ hu))
    (fun hadj ↦ hv (c.mem_supp_of_adj_mem_supp hu hadj))

private lemma normLapMatrix_apply_eq_zero_of_not_mem_mem [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c : G.ConnectedComponent} {u v : V} (hu : u ∉ c.supp)
    (hv : v ∈ c.supp) :
    G.normLapMatrix u v = 0 :=
  G.normLapMatrix_apply_of_ne_not_adj (fun h ↦ hu (h ▸ hv))
    (fun hadj ↦ hu (c.mem_supp_of_adj_mem_supp hv hadj.symm))

/-- The normalized Laplacian spectrum of a finite simple graph `G` is the union of the normalized
Laplacian spectra of the subgraphs `G.induce c.supp` induced on its connected components. -/
theorem mem_range_ascNormLapEigenvalue_iff_exists_connectedComponent (G : SimpleGraph V)
    [∀ c : G.ConnectedComponent, Fintype c.supp] (μ : ℝ) :
    μ ∈ Set.range G.ascNormLapEigenvalue ↔
      ∃ c : G.ConnectedComponent, μ ∈ Set.range (G.induce c.supp).ascNormLapEigenvalue := by
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  rw [G.mem_range_ascNormLapEigenvalue_iff μ]
  constructor
  · rintro ⟨y, hy0, hy⟩
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hy0
    let c : G.ConnectedComponent := G.connectedComponentMk v₀
    have hv₀_mem : v₀ ∈ c.supp := by simp [c]
    let _ := Classical.decRel (G.induce c.supp).Adj
    refine ⟨c, ((G.induce c.supp).mem_range_ascNormLapEigenvalue_iff μ).mpr ?_⟩
    let z : c.supp → ℝ := fun x ↦ y x.1
    refine ⟨z, fun h0 ↦ hv₀ (congr_fun h0 ⟨v₀, hv₀_mem⟩), ?_⟩
    ext x
    have hmul : ((G.induce c.supp).normLapMatrix *ᵥ z) x = (G.normLapMatrix *ᵥ y) x.1 := by
      simp only [Matrix.mulVec, dotProduct, induce_supp_normLapMatrix_apply, z]
      calc ∑ a : c.supp, G.normLapMatrix x.1 a.1 * y a.1
          = ∑ w ∈ Finset.univ.filter (fun w : V ↦ w ∈ c.supp), G.normLapMatrix x.1 w * y w :=
            Finset.sum_bij (fun (a : c.supp) _ ↦ a.1)
              (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
        _ = ∑ w : V, G.normLapMatrix x.1 w * y w := by
            refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
            simp [normLapMatrix_apply_eq_zero_of_mem_not_mem G x.2 hw]
    rw [hmul, hy]; rfl
  · rintro ⟨c, hc⟩
    let _ := Classical.decRel (G.induce c.supp).Adj
    obtain ⟨z, hz0, hz⟩ := ((G.induce c.supp).mem_range_ascNormLapEigenvalue_iff μ).mp hc
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hz0
    let y : V → ℝ := fun v ↦ if hv : v ∈ c.supp then z ⟨v, hv⟩ else 0
    refine ⟨y, fun h0 ↦ hx₀ (by simpa [y, x₀.2] using congr_fun h0 x₀.1), ?_⟩
    ext v
    by_cases hv : v ∈ c.supp
    · have hmul : (G.normLapMatrix *ᵥ y) v =
          ((G.induce c.supp).normLapMatrix *ᵥ z) ⟨v, hv⟩ := by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.sum_subset (s₁ := Finset.univ.filter fun w : V ↦ w ∈ c.supp)
          (Finset.subset_univ _) fun w _ hw ↦ ?_).symm.trans ?_
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          simp [y, hw]
        · refine Finset.sum_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun a _ ↦ ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩) fun w hw ↦ ?_
          have hwc : w ∈ c.supp := (Finset.mem_filter.mp hw).2
          rw [← induce_supp_normLapMatrix_apply G c ⟨v, hv⟩ ⟨w, hwc⟩]
          simp [y, hwc]
      rw [hmul, hz]; simp [y, hv]
    · simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, y, hv, ↓reduceDIte, smul_zero]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hwc : w ∈ c.supp
      · simp [normLapMatrix_apply_eq_zero_of_not_mem_mem G hv hwc]
      · simp [hwc]

end RegularAndComponents

/-! ### 8. Concrete `[Nontrivial]` Witnesses on `Fin 3` (`K₃` and `pathGraph 3`) -/

section Witnesses

/-- The smallest ascending normalized Laplacian eigenvalue of `K₃` is `0`. -/
theorem ascNormLapEigenvalue_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).ascNormLapEigenvalue 0 = 0 :=
  (⊤ : SimpleGraph (Fin 3)).ascNormLapEigenvalue_zero

/-- The second ascending normalized Laplacian eigenvalue of `K₃` equals `3 / 2`, attaining Chung's
sharp connected upper bound `n / (n - 1)`. -/
theorem ascNormLapEigenvalue_top_fin_three_one :
    (⊤ : SimpleGraph (Fin 3)).ascNormLapEigenvalue 1 = 3 / 2 := by
  have h := ascNormLapEigenvalue_top_of_ne_zero (V := Fin 3)
    (i := (1 : Fin (Fintype.card (Fin 3)))) (by decide)
  norm_num at h ⊢
  exact h

/-- The largest ascending normalized Laplacian eigenvalue of `K₃` equals `3 / 2 < 2` (witnessing
non-bipartiteness of `K₃`). -/
theorem ascNormLapEigenvalue_top_fin_three_two :
    (⊤ : SimpleGraph (Fin 3)).ascNormLapEigenvalue 2 = 3 / 2 := by
  have h := ascNormLapEigenvalue_top_of_ne_zero (V := Fin 3)
    (i := (2 : Fin (Fintype.card (Fin 3)))) (by decide)
  norm_num at h ⊢
  exact h

private lemma connected_pathGraph_three : (pathGraph 3).Connected := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  refine ⟨fun i j ↦ ?_⟩
  fin_cases i <;> fin_cases j
  · exact Reachable.refl _
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h01.symm.reachable
  · exact Reachable.refl _
  · exact h12.reachable
  · exact h12.symm.reachable.trans h01.symm.reachable
  · exact h12.symm.reachable
  · exact Reachable.refl _

/-- The smallest ascending normalized Laplacian eigenvalue of `pathGraph 3` (`P₃`) is `0`. -/
theorem ascNormLapEigenvalue_pathGraph_three_zero :
    (pathGraph 3).ascNormLapEigenvalue 0 = 0 :=
  (pathGraph 3).ascNormLapEigenvalue_zero

/-- The largest ascending normalized Laplacian eigenvalue of `pathGraph 3` (`P₃`) equals `2`,
witnessing the connected bipartite upper bound. -/
theorem ascNormLapEigenvalue_pathGraph_three_two :
    (pathGraph 3).ascNormLapEigenvalue 2 = 2 :=
  connected_pathGraph_three.ascNormLapEigenvalue_last_eq_two_iff_isBipartite.mpr
    (IsBipartite.pathGraph 3)

/-- The middle ascending normalized Laplacian eigenvalue of `pathGraph 3` (`P₃`) equals `1`,
attaining Chung's non-complete upper bound `λ₁ ≤ 1`. -/
theorem ascNormLapEigenvalue_pathGraph_three_one :
    (pathGraph 3).ascNormLapEigenvalue 1 = 1 := by
  have hsum := connected_pathGraph_three.sum_ascNormLapEigenvalue
  let c : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := finCongr (Fintype.card_fin 3).symm
  have h3 : (∑ x : Fin 3, (pathGraph 3).ascNormLapEigenvalue (c x)) =
      ∑ i, (pathGraph 3).ascNormLapEigenvalue i :=
    Fintype.sum_equiv c _ _ fun _ ↦ rfl
  rw [← h3, Fin.sum_univ_three] at hsum
  have hc0 : c 0 = 0 := rfl
  have hc1 : c 1 = 1 := rfl
  have hc2 : c 2 = 2 := rfl
  have hcard3 : (Fintype.card (Fin 3) : ℝ) = 3 := by simp
  rw [hc0, hc1, hc2, ascNormLapEigenvalue_pathGraph_three_zero,
    ascNormLapEigenvalue_pathGraph_three_two, hcard3] at hsum
  linarith

end Witnesses

end SimpleGraph
