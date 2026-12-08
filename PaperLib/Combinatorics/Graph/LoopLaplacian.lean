/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleBasis
public import PaperLib.Combinatorics.Graph.Symanzik
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism

/-!
# Loop Laplacians, Symanzik Determinant Identities, and 2-Forest Adjugate Cofactors

This module develops the loop Laplacian matrix associated to a unimodular cycle basis of a finite
connected multigraph (`Graph α β`), proves Kirchhoff's first Symanzik determinant identity and
positive definiteness for positive edge parameters, establishes the spanning 2-forest adjugate
cofactor formula for the reduced graph Laplacian, and proves the second Symanzik Schur-complement
identity.

## Main declarations

- `Graph.loopLaplacian`, `Graph.loopLaplacian_def`, `Graph.loopLaplacian_apply`,
  `Graph.loopLaplacian_isSymm`: the loop Laplacian matrix `Mᵀ * Matrix.diagonal x * M` and its
  symmetry.
- `Graph.det_loopLaplacian_eq_firstSymanzikPoly`, `Graph.posDef_loopLaplacian`: the first Symanzik
  determinant identity `(loopLaplacian M (fun e ↦ x e.1)).det = G.firstSymanzikPoly x` and
  positive definiteness of the loop Laplacian for positive edge weights.
- `Graph.adjugate_reducedLaplacian_apply`: the spanning 2-forest adjugate cofactor formula for
  `(G.reducedLaplacian c v₀).adjugate`.
- `Graph.firstSymanzikPoly_mul_schur_eq_secondSymanzikPoly`: the second Symanzik Schur-complement
  identity relating the loop Laplacian Schur complement to `G.secondSymanzikPoly`.
- `Graph.exists_loopLaplacian_posDef_and_schur_banana`: concrete example on the two-edge banana
  multigraph with positive edge weights and nonzero conserved external momenta.
-/

public section

open Set Matrix
open scoped Graph InnerProductSpace

universe u v w

namespace Graph

/-! ### 1. Loop Laplacians, Symanzik Identities, and Adjugate Cofactor Formula -/

section LoopLaplacian

variable {α : Type u} {β : Type v} {ι : Type*} {R : Type w} {G : Graph α β}

/-- The loop Laplacian matrix `Mᵀ * Matrix.diagonal x * M` for an edge-weight function
`x : E(G) → R`. -/
def loopLaplacian [Fintype E(G)] [DecidableEq β] [CommRing R]
    (M : Matrix E(G) ι R) (x : E(G) → R) : Matrix ι ι R :=
  Mᵀ * Matrix.diagonal x * M

/-- Unfolding characterization of `Graph.loopLaplacian`. -/
theorem loopLaplacian_def [Fintype E(G)] [DecidableEq β] [CommRing R]
    (M : Matrix E(G) ι R) (x : E(G) → R) :
    loopLaplacian M x = Mᵀ * Matrix.diagonal x * M := by rw [loopLaplacian]

/-- Entrywise formula for `Graph.loopLaplacian`. -/
@[simp]
theorem loopLaplacian_apply [Fintype E(G)] [DecidableEq β] [CommRing R]
    (M : Matrix E(G) ι R) (x : E(G) → R) (i j : ι) :
    loopLaplacian M x i j = ∑ e : E(G), M e i * x e * M e j := by
  rw [loopLaplacian_def, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]

/-- `Graph.loopLaplacian` is always a symmetric matrix. -/
theorem loopLaplacian_isSymm [Fintype E(G)] [DecidableEq β] [CommRing R]
    (M : Matrix E(G) ι R) (x : E(G) → R) : (loopLaplacian M x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, loopLaplacian_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma prod_edgeSet_eq_finprod [Fintype E(G)] {M : Type*} [CommMonoid M]
    (x : β → M) : (∏ e : E(G), x e.1) = ∏ᶠ e ∈ E(G), x e := by
  rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite E(G))]
  exact Finset.prod_bij (fun e _ ↦ e.1) (fun e _ ↦ (Set.toFinite E(G)).mem_toFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Set.toFinite E(G)).mem_toFinset.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma finprod_inv_mul_prod_edgeSet [Fintype E(G)] {x : β → ℝ}
    (hx : ∀ e ∈ E(G), x e ≠ 0) {S : Set β} (hS : S ⊆ E(G)) :
    (∏ᶠ e ∈ S, (x e)⁻¹) * (∏ e : E(G), x e.1) = ∏ᶠ e ∈ E(G) \ S, x e := by
  have hSfin := (Set.toFinite E(G)).subset hS
  conv_lhs => rw [prod_edgeSet_eq_finprod, ← Set.union_sdiff_cancel hS,
    finprod_mem_union disjoint_sdiff_self_right hSfin (Set.toFinite E(G)).sdiff, ← mul_assoc]
  rw [show (∏ᶠ e ∈ S, (x e)⁻¹) * ∏ᶠ e ∈ S, x e = 1 from by
    rw [finprod_mem_eq_finite_toFinset_prod _ hSfin, finprod_mem_eq_finite_toFinset_prod _ hSfin,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e he ↦ inv_mul_cancel₀ (hx e (hS (hSfin.mem_toFinset.mp he))),
    one_mul]

private lemma det_reducedLaplacian_inv_mul_prod [Fintype V(G)] [Fintype E(G)] [DecidableEq α]
    {x : β → ℝ} (hx : ∀ e ∈ E(G), x e ≠ 0) (v₀ : V(G)) :
    (G.reducedLaplacian (fun e ↦ (x e)⁻¹) v₀).det * (∏ e : E(G), x e.1) =
      G.firstSymanzikPoly x := by
  rw [G.det_reducedLaplacian_eq_finsum_finprod, firstSymanzikPoly_def,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_spanningTreeSets, Finset.sum_mul]
  exact Finset.sum_congr rfl fun T hT ↦
    finprod_inv_mul_prod_edgeSet hx (G.finite_spanningTreeSets.mem_toFinset.mp hT).1

private lemma det_reducedLaplacian_one_pos [Fintype V(G)] [Finite E(G)] [DecidableEq α]
    (hG : G.Connected) (v₀ : V(G)) : 0 < (G.reducedLaplacian (fun _ ↦ (1 : ℝ)) v₀).det := by
  rw [G.det_reducedLaplacian_one]; exact Nat.cast_pos.mpr hG.spanningTreeCount_pos

private lemma det_reducedLaplacian_inv_pos [Fintype V(G)] [Finite E(G)] [DecidableEq α]
    (hG : G.Connected) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) (v₀ : V(G)) :
    0 < (G.reducedLaplacian (fun e ↦ (x e)⁻¹) v₀).det := by
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  exact pos_of_mul_pos_left
    ((det_reducedLaplacian_inv_mul_prod (fun e he ↦ (hx e he).ne') v₀) ▸
      firstSymanzikPoly_pos hG hx) (Finset.prod_pos fun e _ ↦ hx e.1 e.2).le

private lemma det_reducedIncidence_mul_transpose_pos [Fintype V(G)] [Fintype E(G)]
    [DecidableEq α] (hG : G.Connected) (o : G.Orientation) (v₀ : V(G)) :
    0 < (o.reducedIncidenceMatrix v₀ ℝ * (o.reducedIncidenceMatrix v₀ ℝ)ᵀ).det := by
  classical
  have h1 := o.reducedIncidenceMatrix_mul_diagonal_transpose_eq_reducedLaplacian
    v₀ (fun _ ↦ (1 : ℝ))
  rw [Matrix.diagonal_one, Matrix.mul_one] at h1
  rw [h1]; exact det_reducedLaplacian_one_pos hG v₀

private lemma diag_mul_diag_inv [Fintype E(G)] [DecidableEq β] {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 < x e) :
    Matrix.diagonal (fun e : E(G) ↦ x e.1) * Matrix.diagonal (fun e : E(G) ↦ (x e.1)⁻¹) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congr_arg Matrix.diagonal (funext fun e ↦ mul_inv_cancel₀ (hx e.1 e.2).ne')

private lemma det_transpose_mul_self_eq [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) :
    (Mᵀ * M).det = (o.reducedIncidenceMatrix v₀ ℝ * (o.reducedIncidenceMatrix v₀ ℝ)ᵀ).det := by
  let A := o.reducedIncidenceMatrix v₀ ℝ
  have hKpos := det_reducedIncidence_mul_transpose_pos hG o v₀
  obtain ⟨hAM, eqv, heqv⟩ := (Orientation.isUnimodularCycleBasis_def _ _ _).mp hM
  let B := (Matrix.fromRows A Mᵀ).submatrix id eqv
  have hBB : B * Bᵀ = Matrix.fromBlocks (A * Aᵀ) 0 0 (Mᵀ * M) := by
    have h1 : B * Bᵀ = Matrix.fromRows A Mᵀ * (Matrix.fromRows A Mᵀ)ᵀ := by
      rw [Matrix.transpose_submatrix]; exact Matrix.submatrix_mul_equiv _ _ id eqv id
    rw [h1, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols, Matrix.transpose_transpose,
      hAM, show Mᵀ * Aᵀ = 0 from by rw [← Matrix.transpose_mul, hAM, Matrix.transpose_zero]]
  have hdet : B.det ^ 2 = (A * Aᵀ).det * (Mᵀ * M).det := by
    rw [sq]; conv_lhs => rhs; rw [← Matrix.det_transpose B]
    rw [← Matrix.det_mul, hBB, Matrix.det_fromBlocks_zero₂₁]
  rw [heqv, sq] at hdet; exact mul_left_cancel₀ hKpos.ne' hdet.symm

private lemma det_loopLaplacian_eq_firstSymanzikPoly_of_pos [Fintype V(G)] [Fintype E(G)]
    [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    (loopLaplacian M (fun e ↦ x e.1)).det = G.firstSymanzikPoly x := by
  let A := o.reducedIncidenceMatrix v₀ ℝ
  let X : Matrix E(G) E(G) ℝ := Matrix.diagonal fun e : E(G) ↦ x e.1
  let XInv : Matrix E(G) E(G) ℝ := Matrix.diagonal fun e : E(G) ↦ (x e.1)⁻¹
  have hXXInv : X * XInv = 1 := diag_mul_diag_inv hx
  let L_inv := G.reducedLaplacian (fun e ↦ (x e)⁻¹) v₀
  have hLinv_eq : A * XInv * Aᵀ = L_inv :=
    o.reducedIncidenceMatrix_mul_diagonal_transpose_eq_reducedLaplacian v₀ (fun e ↦ (x e)⁻¹)
  have hLinv_pos := det_reducedLaplacian_inv_pos hG hx v₀
  have hKpos := det_reducedIncidence_mul_transpose_pos hG o v₀
  have hMM := det_transpose_mul_self_eq hG hM
  obtain ⟨hAM, eqv, heqv⟩ := (Orientation.isUnimodularCycleBasis_def _ _ _).mp hM
  let B := (Matrix.fromRows A Mᵀ).submatrix id eqv
  let Q := (Matrix.fromCols (XInv * Aᵀ) M).submatrix eqv id
  let P := (Matrix.fromRows A (Mᵀ * X)).submatrix id eqv
  have hBQ : B * Q = Matrix.fromBlocks L_inv 0 (Mᵀ * XInv * Aᵀ) (Mᵀ * M) := by
    rw [Matrix.submatrix_mul_equiv _ _ id eqv id, Matrix.submatrix_id_id,
      Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, hLinv_eq, hAM, Matrix.mul_assoc]
  have hQ_sq : Q.det ^ 2 = L_inv.det ^ 2 := by
    have h1 : B.det ^ 2 * Q.det ^ 2 = (L_inv.det * (Mᵀ * M).det) ^ 2 := by
      rw [← mul_pow, ← Matrix.det_mul, hBQ, Matrix.det_fromBlocks_zero₁₂]
    rw [heqv, hMM, mul_pow, mul_comm (L_inv.det ^ 2)] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 hKpos.ne') h1
  have hP_eq : P = Qᵀ * Matrix.diagonal (fun k ↦ x (eqv k).1) := by
    ext r k; rcases r with v | ℓ
    · simp only [P, Q, Matrix.submatrix_apply, Matrix.fromRows_apply_inl, Matrix.mul_diagonal,
        Matrix.transpose_apply, Matrix.fromCols_apply_inl, Matrix.diagonal_mul, XInv, id_eq]
      rw [mul_right_comm, inv_mul_cancel₀ (hx _ (eqv k).2).ne', one_mul]
    · simp [P, Q, X, Matrix.mul_diagonal]
  have hPQ : P * Q = Matrix.fromBlocks L_inv 0 (Mᵀ * Aᵀ) (loopLaplacian M fun e ↦ x e.1) := by
    rw [Matrix.submatrix_mul_equiv _ _ id eqv id, Matrix.submatrix_id_id,
      Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, hLinv_eq, hAM,
      ← Matrix.mul_assoc (Mᵀ * X) XInv Aᵀ, Matrix.mul_assoc Mᵀ X XInv, hXXInv, Matrix.mul_one,
      ← loopLaplacian_def]
  have h1 : L_inv.det * (loopLaplacian M fun e ↦ x e.1).det = (P * Q).det := by
    rw [hPQ, Matrix.det_fromBlocks_zero₁₂]
  rw [Matrix.det_mul, hP_eq, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Equiv.prod_comp eqv (fun e ↦ x e.1), mul_right_comm, ← sq, hQ_sq] at h1
  have hLdet : (loopLaplacian M fun e ↦ x e.1).det = L_inv.det * ∏ e : E(G), x e.1 :=
    mul_left_cancel₀ hLinv_pos.ne' (by rw [h1, sq, mul_assoc])
  rw [hLdet]; exact det_reducedLaplacian_inv_mul_prod (fun e he ↦ (hx e he).ne') v₀

/-- **First Symanzik determinant identity**: for any unimodular cycle basis `M` of a finite
connected multigraph `G` and any edge parameters `x : β → ℝ`,
`(loopLaplacian M (fun e ↦ x e.1)).det = G.firstSymanzikPoly x`. -/
theorem det_loopLaplacian_eq_firstSymanzikPoly [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) (x : β → ℝ) :
    (loopLaplacian M (fun e ↦ x e.1)).det = G.firstSymanzikPoly x := by
  let P₁ : MvPolynomial β ℝ := ((M.map MvPolynomial.C)ᵀ *
    Matrix.diagonal (fun e : E(G) ↦ MvPolynomial.X e.1) * M.map MvPolynomial.C).det
  have heval : ∀ y : β → ℝ, MvPolynomial.eval y P₁ = (loopLaplacian M fun e ↦ y e.1).det :=
    fun y ↦ by
      rw [RingHom.map_det]; congr 1; ext i j; simp [Matrix.mul_apply, Matrix.diagonal_apply]
  have hfun : P₁ = G.firstSymanzikMvPoly :=
    MvPolynomial.funext_set (fun _ ↦ Set.Ioi (0 : ℝ)) (fun _ ↦ Set.Ioi_infinite 0) fun y hy ↦ by
      rw [heval y, eval_firstSymanzikMvPoly]
      exact det_loopLaplacian_eq_firstSymanzikPoly_of_pos hG hM fun e _ ↦ hy e (Set.mem_univ _)
  have hx := congr_arg (MvPolynomial.eval x) hfun; rwa [heval x, eval_firstSymanzikMvPoly] at hx

/-- For a finite connected multigraph and strictly positive edge parameters `x`, the loop
Laplacian `loopLaplacian M (fun e ↦ x e.1)` is positive definite. -/
theorem posDef_loopLaplacian [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    (loopLaplacian M fun e ↦ x e.1).PosDef := by
  have hMM_unit : IsUnit (Mᵀ * M) := (Matrix.isUnit_iff_isUnit_det _).mpr <| by
    rw [det_transpose_mul_self_eq hG hM]
    exact (det_reducedIncidence_mul_transpose_pos hG o v₀).ne'.isUnit
  have hinj : Function.Injective M.mulVec := fun z₁ z₂ hz ↦ sub_eq_zero.mp <| by
    have h1 : (Mᵀ * M) *ᵥ (z₁ - z₂) = 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hz, sub_self, Matrix.mulVec_zero]
    rw [← Matrix.one_mulVec (z₁ - z₂),
      ← Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hMM_unit),
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact loopLaplacian_isSymm M _
  obtain ⟨e₀, he₀⟩ := Function.ne_iff.mp fun h ↦ hz (hinj (by simpa [Matrix.mulVec_zero] using h))
  rw [show star z ⬝ᵥ (loopLaplacian M (fun e ↦ x e.1) *ᵥ z) =
      ∑ e : E(G), x e.1 * ((M *ᵥ z) e) ^ 2 from by
    rw [star_trivial, loopLaplacian_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]; ring]
  exact Finset.sum_pos' (fun e _ ↦ mul_nonneg (hx e.1 e.2).le (sq_nonneg _))
    ⟨e₀, Finset.mem_univ _, mul_pos (hx e₀.1 e₀.2) (sq_pos_of_ne_zero he₀)⟩

private abbrev addOptionEdge (G : Graph α β) {u w : α} (hu : u ∈ V(G)) (hw : w ∈ V(G)) :
    Graph α (Option β) where
  vertexSet := V(G)
  edgeSet := insert none (some '' E(G))
  IsLink e x y := match e with
    | none => (x = u ∧ y = w) ∨ (x = w ∧ y = u)
    | some e₀ => G.IsLink e₀ x y
  isLink_symm e _ := by
    rcases e with _ | e₀
    · exact ⟨fun _ _ h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ Or.inr ⟨rfl, rfl⟩)
        (fun ⟨rfl, rfl⟩ ↦ Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink e x y z v h₁ h₂ := by
    rcases e with _ | e₀
    · rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        simp [h3, h4]
    · exact h₁.left_eq_or_eq h₂
  edge_mem_iff_exists_isLink e := by
    rcases e with _ | e₀
    · simp only [mem_insert_iff, true_or, true_iff]; exact ⟨u, w, Or.inl ⟨rfl, rfl⟩⟩
    · simp only [mem_insert_iff, reduceCtorEq, mem_image, Option.some.injEq,
        exists_eq_right, false_or]; exact G.edge_mem_iff_exists_isLink e₀
  left_mem_of_isLink e x y h := by
    rcases e with _ | e₀
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
    · exact h.left_mem

private lemma addOptionEdge_isNonloopAt_none {G : Graph α β} {u w : α} (hu : u ∈ V(G))
    (hw : w ∈ V(G)) (x : α) :
    (addOptionEdge G hu hw).IsNonloopAt none x ↔ (x = u ∨ x = w) ∧ u ≠ w := by
  rw [isNonloopAt_iff_inc_not_isLoopAt]; constructor
  · rintro ⟨⟨y, hy⟩, hnl⟩
    refine ⟨by rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp, fun h ↦ hnl ?_⟩
    subst h; rw [← isLink_self_iff]; rcases hy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  · rintro ⟨hx, huw⟩
    refine ⟨hx.elim (fun h ↦ ⟨w, Or.inl ⟨h, rfl⟩⟩) (fun h ↦ ⟨u, Or.inr ⟨h, rfl⟩⟩), fun hl ↦ ?_⟩
    rw [← isLink_self_iff] at hl; rcases hl with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      [exact huw h; exact huw h.symm]

private lemma addOptionEdge_isNonloopAt_some {G : Graph α β} {u w : α} (hu : u ∈ V(G))
    (hw : w ∈ V(G)) (e : β) (x : α) :
    (addOptionEdge G hu hw).IsNonloopAt (some e) x ↔ G.IsNonloopAt e x := by
  simp only [isNonloopAt_iff_inc_not_isLoopAt, Inc, ← isLink_self_iff]

private lemma addOptionEdge_reducedLaplacian [Finite E(G)] [DecidableEq α] [CommRing R]
    {u w : α} (hu : u ∈ V(G)) (hw : w ∈ V(G)) (c : β → R) (v₀ : V(G)) :
    (addOptionEdge G hu hw).reducedLaplacian (fun e ↦ Option.elim e 1 c) v₀ =
      G.reducedLaplacian c v₀ +
        Matrix.vecMulVec
          ((fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = u then (1 : R) else 0) -
            (fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = w then (1 : R) else 0))
          ((fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = u then (1 : R) else 0) -
            (fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = w then (1 : R) else 0)) := by
  classical
  let G' := addOptionEdge G hu hw; let c' : Option β → R := fun e ↦ Option.elim e 1 c
  have hEfin := (Set.toFinite E(G)).image some
  ext a b; rw [reducedLaplacian_apply, Matrix.add_apply, reducedLaplacian_apply,
    Matrix.vecMulVec_apply]; dsimp only [Pi.sub_apply]
  by_cases hab : a = b
  · subst hab; rw [weightedLaplacian_apply_self, weightedLaplacian_apply_self]
    change (∑ᶠ e ∈ insert none (some '' E(G)), if G'.IsNonloopAt e a.1.1 then c' e else 0) = _
    rw [finsum_mem_insert _ (by simp) hEfin, finsum_mem_image (Option.some_injective β).injOn]
    simp only [G', c', Option.elim_none, Option.elim_some, addOptionEdge_isNonloopAt_none,
      addOptionEdge_isNonloopAt_some]; rw [add_comm]; congr 1
    by_cases huw : u = w
    · subst huw; simp
    · by_cases hau : a.1.1 = u <;> by_cases haw : a.1.1 = w <;> simp_all
  · have hab' : a.1 ≠ b.1 := fun h ↦ hab (Subtype.ext h)
    rw [weightedLaplacian_apply_of_ne G' c' (show (a.1 : V(G')) ≠ b.1 from hab'),
      weightedLaplacian_apply_of_ne G c hab']
    change -(∑ᶠ e ∈ insert none (some '' E(G)), if G'.IsLink e a.1.1 b.1.1 then c' e else 0) = _
    rw [finsum_mem_insert _ (by simp) hEfin, finsum_mem_image (Option.some_injective β).injOn]
    simp only [G', c', Option.elim_none, Option.elim_some, neg_add]; rw [add_comm]; congr 1
    have hne : a.1.1 ≠ b.1.1 := fun h ↦ hab' (Subtype.ext h)
    by_cases hau : a.1.1 = u <;> by_cases haw : a.1.1 = w <;>
      by_cases hbu : b.1.1 = u <;> by_cases hbw : b.1.1 = w <;> simp_all

private noncomputable def addOptionEdge_restrict_iso {G : Graph α β} {u w : α}
    (hu : u ∈ V(G)) (hw : w ∈ V(G)) {F : Set β} (hF : F ⊆ E(G)) :
    Graph.Iso (G.restrict F) ((addOptionEdge G hu hw).restrict (some '' F)) where
  vertexEquiv := Equiv.refl _
  edgeEquiv :=
    { toFun := fun e ↦ ⟨some e.1, by
        have he : e.1 ∈ E(G) ∧ e.1 ∈ F := by simpa [edgeSet_restrict] using e.2
        rw [edgeSet_restrict]
        exact ⟨mem_insert_of_mem none (mem_image_of_mem some he.1), mem_image_of_mem some he.2⟩⟩
      invFun := fun e ↦
        have hex : ∃ x ∈ F, some x = e.1 := by simpa [edgeSet_restrict] using e.2.2
        ⟨hex.choose, by rw [edgeSet_restrict]; exact ⟨hF hex.choose_spec.1, hex.choose_spec.1⟩⟩
      left_inv := fun e ↦ Subtype.ext <|
        Option.some.inj (⟨e.1, (by simpa [edgeSet_restrict] using e.2 : _ ∧ _).2, rfl⟩ :
          ∃ x ∈ F, some x = some e.1).choose_spec.2
      right_inv := fun e ↦ Subtype.ext <|
        (by simpa [edgeSet_restrict] using e.2.2 : ∃ x ∈ F, some x = e.1).choose_spec.2 }
  map_isLink_iff e x y := by
    have heF : e.1 ∈ F := by simpa [edgeSet_restrict] using e.2.2
    simp [restrict_isLink, heF]; rfl

private lemma addOptionEdge_restrict_reachable_iff {G : Graph α β} {u w : α} (hu : u ∈ V(G))
    (hw : w ∈ V(G)) {F : Set β} (hF : F ⊆ E(G)) (x y : α) :
    ((addOptionEdge G hu hw).restrict (some '' F)).Reachable x y ↔
      (G.restrict F).Reachable x y := by
  by_cases hx : x ∈ V(G)
  · by_cases hy : y ∈ V(G)
    · exact (addOptionEdge_restrict_iso hu hw hF).reachable_iff ⟨x, hx⟩ ⟨y, hy⟩
    · exact ⟨fun h ↦ absurd h.right_mem hy, fun h ↦ absurd h.right_mem hy⟩
  · exact ⟨fun h ↦ absurd h.left_mem hx, fun h ↦ absurd h.left_mem hx⟩

private lemma det_reducedLaplacian_add_vecMulVec [Fintype V(G)] [Finite E(G)] [DecidableEq α]
    [CommRing R] {u w : α} (hu : u ∈ V(G)) (hw : w ∈ V(G)) (c : β → R) (v₀ : V(G)) :
    (G.reducedLaplacian c v₀ +
        Matrix.vecMulVec
          ((fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = u then (1 : R) else 0) -
            (fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = w then (1 : R) else 0))
          ((fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = u then (1 : R) else 0) -
            (fun v : {v : V(G) // v ≠ v₀} ↦ if v.1.1 = w then (1 : R) else 0))).det =
      (G.reducedLaplacian c v₀).det +
        ∑ᶠ F ∈ {F ∈ G.twoForestSets | ¬ (G.restrict F).Reachable u w}, ∏ᶠ e ∈ F, c e := by
  classical
  rw [← addOptionEdge_reducedLaplacian hu hw c v₀]
  let G' := addOptionEdge G hu hw; let c' : Option β → R := fun e ↦ Option.elim e 1 c
  have _ : Finite E(G') := ((Set.toFinite E(G)).image some).insert none
  rw [G'.det_reducedLaplacian_eq_finsum_finprod, G.det_reducedLaplacian_eq_finsum_finprod]
  let S₀ : Set (Set (Option β)) := {T' ∈ G'.spanningTreeSets | none ∉ T'}
  let S₁ : Set (Set (Option β)) := {T' ∈ G'.spanningTreeSets | none ∈ T'}
  have hpre : ∀ {T' : Set (Option β)}, T' ⊆ E(G') → some ⁻¹' T' ⊆ E(G) := fun hT'E e he ↦ by
    rcases hT'E he with h | ⟨e₀, he₀, heq⟩ <;> [simp at h; rwa [← Option.some.inj heq]]
  have hsubE : ∀ {S : Set β}, S ⊆ E(G) → some '' S ⊆ E(G') := by
    rintro S hS _ ⟨e, he, rfl⟩; exact mem_insert_of_mem none (mem_image_of_mem some (hS he))
  have hS_union : S₀ ∪ S₁ = G'.spanningTreeSets := by
    ext T'; simp only [mem_union, mem_ofPred_eq, S₀, S₁]; tauto
  rw [← hS_union, finsum_mem_union (s := S₀) (t := S₁) (Set.disjoint_left.mpr fun _ h0 h1 ↦
      h0.2 h1.2)
    (G'.finite_spanningTreeSets.subset fun _ h ↦ h.1)
    (G'.finite_spanningTreeSets.subset fun _ h ↦ h.1)]
  have hS₀_eq : S₀ = (fun T : Set β ↦ some '' T) '' G.spanningTreeSets := by
    ext T'; simp only [S₀, mem_ofPred_eq, mem_image, mem_spanningTreeSets_iff, isSpanningTree_def]
    refine ⟨fun ⟨⟨hT'E, _, hTree⟩, hnone⟩ ↦ ?_, fun ⟨T, ⟨hTE, _, hTree⟩, hT'⟩ ↦ hT' ▸
      ⟨⟨hsubE hTE, restrict_isSpanningSubgraph G' _,
        (addOptionEdge_restrict_iso hu hw hTE).isTree_iff.mp hTree⟩, by simp⟩⟩
    have hTE := hpre hT'E
    have heq : some '' (some ⁻¹' T') = T' := by ext e; rcases e with _ | e₀ <;> simp [hnone]
    exact ⟨some ⁻¹' T', ⟨hTE, restrict_isSpanningSubgraph G _,
      (addOptionEdge_restrict_iso hu hw hTE).isTree_iff.mpr (by rwa [heq])⟩, heq⟩
  have hS₁_eq : S₁ = (fun F : Set β ↦ insert none (some '' F)) ''
      {F ∈ G.twoForestSets | ¬ (G.restrict F).Reachable u w} := by
    ext T'; simp only [S₁, mem_ofPred_eq, mem_image, mem_spanningTreeSets_iff, isSpanningTree_def]
    constructor
    · rintro ⟨⟨hT'E, _, hTree⟩, hnone⟩
      let F := some ⁻¹' T'; have hFE : F ⊆ E(G) := hpre hT'E
      have hT'_eq : T' = insert none (some '' F) := by
        ext e; rcases e with _ | e₀ <;> simp [F, hnone]
      have hdel : (G'.restrict T').deleteEdges {none} = G'.restrict (some '' F) := by
        refine Graph.ext (by simp) fun e x y ↦ ?_
        simp only [deleteEdges_isLink, restrict_isLink, mem_singleton_iff, hT'_eq,
          mem_insert_iff, mem_image]; rcases e with _ | e₀ <;> simp
      have hbr := hTree.isForest.isBridge (by rw [edgeSet_restrict]; exact ⟨hT'E hnone, hnone⟩)
      have _ : Finite V(G'.restrict (some '' F)) := ‹Fintype V(G)›.finite
      have _ : Finite V(G.restrict F) := ‹Fintype V(G)›.finite
      have _ : Finite V(G'.restrict T') := ‹Fintype V(G)›.finite
      have hfor' := hdel ▸ hTree.isForest.anti deleteEdges_le
      have hfor := (addOptionEdge_restrict_iso hu hw hFE).isForest_iff.mp hfor'
      have h1 := hfor'.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      have h2 := hfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      rw [← hdel, hbr.componentCount_deleteEdges, componentCount_eq_one_iff.mpr hTree.connected,
        hdel, vertexSet_restrict, show V(G') = V(G) from rfl, edgeSet_restrict,
        inter_eq_right.mpr (hsubE hFE),
        Set.ncard_image_of_injective _ (Option.some_injective β)] at h1
      rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hFE] at h2
      refine ⟨F, ⟨mem_twoForestSets_iff.mpr ⟨hFE, hfor, by omega⟩, ?_⟩, hT'_eq.symm⟩
      rw [← addOptionEdge_restrict_reachable_iff hu hw hFE, ← hdel]
      exact hbr.not_reachable_deleteEdges
        (by rw [restrict_isLink]; exact ⟨hnone, Or.inl ⟨rfl, rfl⟩⟩)
    · rintro ⟨F, ⟨hF, hnr⟩, rfl⟩
      obtain ⟨hFE, hFfor, hFcnt⟩ := mem_twoForestSets_iff.mp hF
      have hT'E : insert none (some '' F) ⊆ E(G') :=
        insert_subset (mem_insert none _) (hsubE hFE)
      have hfor' := (addOptionEdge_restrict_iso hu hw hFE).isForest_iff.mpr hFfor
      have hnr' := (addOptionEdge_restrict_reachable_iff hu hw hFE u w).not.mpr hnr
      have hforT : (G'.restrict (insert none (some '' F))).IsForest := by
        by_contra hnot
        exact hnr' (hfor'.reachable_restrict_of_not_isForest_insert (Or.inl ⟨rfl, rfl⟩)
          (by simp) hnot)
      have _ : Finite V(G.restrict F) := ‹Fintype V(G)›.finite
      have _ : Finite V(G'.restrict (insert none (some '' F))) := ‹Fintype V(G)›.finite
      have hV_F := hFfor.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
      rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hFE, hFcnt] at hV_F
      have hnc : (insert none (some '' F)).ncard = F.ncard + 1 := by
        rw [Set.ncard_insert_of_notMem (by simp) (((Set.toFinite E(G)).subset hFE).image some),
          Set.ncard_image_of_injective F (Option.some_injective β)]
      exact ⟨⟨hT'E, restrict_isSpanningSubgraph G' _,
        isTree_iff_isForest_and_ncard_vertexSet_eq.mpr ⟨hforT, by
          rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hT'E,
            show V(G') = V(G) from rfl]; omega⟩⟩, mem_insert _ _⟩
  have hinj₀ : Set.InjOn (fun T : Set β ↦ some '' T) G.spanningTreeSets :=
    fun _ _ _ _ h ↦ Set.image_injective.mpr (Option.some_injective β) h
  have hinj₁ : Set.InjOn (fun F : Set β ↦ insert none (some '' F))
      {F ∈ G.twoForestSets | ¬ (G.restrict F).Reachable u w} := fun _ _ _ _ h ↦ by
    ext e; simpa [Option.some_inj] using Set.ext_iff.mp h (some e)
  rw [hS₀_eq, hS₁_eq, finsum_mem_image hinj₀, finsum_mem_image hinj₁]; congr 1
  · exact finsum_mem_congr rfl fun T _ ↦ finprod_mem_image (Option.some_injective β).injOn
  · refine finsum_mem_congr rfl fun F hF ↦ ?_
    have hFfin :=
      ((Set.toFinite E(G)).subset (mem_twoForestSets_iff.mp hF.1).1).image some
    rw [finprod_mem_insert _ (by simp) hFfin, finprod_mem_image (Option.some_injective β).injOn]
    simp

private lemma finsum_sep_twoForest [Finite E(G)] {M : Type*} [AddCommMonoid M]
    (p : Set β → Prop) [DecidablePred p] (f : Set β → M) :
    (∑ᶠ F ∈ {F ∈ G.twoForestSets | p F}, f F) =
      ∑ F ∈ G.finite_twoForestSets.toFinset, if p F then f F else 0 := by
  have hfin := G.finite_twoForestSets.subset (fun _ h ↦ h.1 :
    {F ∈ G.twoForestSets | p F} ⊆ G.twoForestSets)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_subset (s₁ := hfin.toFinset)
    (fun F hF ↦ G.finite_twoForestSets.mem_toFinset.mpr (hfin.mem_toFinset.mp hF).1)]
  · exact Finset.sum_congr rfl fun F hF ↦
      (ite_eq_left_iff.mpr fun hp ↦ absurd (hfin.mem_toFinset.mp hF).2 hp).symm
  · exact fun F hF hnot ↦ ite_eq_right_iff.mpr fun hp ↦
      absurd (hfin.mem_toFinset.mpr ⟨G.finite_twoForestSets.mem_toFinset.mp hF, hp⟩) hnot

private lemma twoForest_reachable_iff_iff {F : Set β} (hF : F ∈ G.twoForestSets) (v₀ : V(G))
    {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G)) :
    (G.restrict F).Reachable x y ↔
      ((G.restrict F).Reachable v₀.1 x ↔ (G.restrict F).Reachable v₀.1 y) := by
  refine ⟨fun hr ↦ ⟨fun h ↦ h.trans hr, fun h ↦ h.trans hr.symm⟩, fun hiff ↦ ?_⟩
  by_cases hrx : (G.restrict F).Reachable v₀.1 x
  · exact hrx.symm.trans (hiff.mp hrx)
  · have hry : ¬ (G.restrict F).Reachable v₀.1 y := fun h ↦ hrx (hiff.mpr h)
    obtain ⟨C₁, C₂, hunion, _, _, _, hr₁, hr₂, _⟩ :=
      exists_two_components_of_mem_twoForestSets hF
    have hv₀ : v₀.1 ∈ C₁ ∪ C₂ := by rw [hunion]; exact v₀.2
    have hx' : x ∈ C₁ ∪ C₂ := by rw [hunion]; exact hx
    have hy' : y ∈ C₁ ∪ C₂ := by rw [hunion]; exact hy
    rcases hv₀ with hv₁ | hv₂
    · exact hr₂ x (hx'.resolve_left fun h ↦ hrx (hr₁ v₀.1 hv₁ x h))
        y (hy'.resolve_left fun h ↦ hry (hr₁ v₀.1 hv₁ y h))
    · exact hr₁ x (hx'.resolve_right fun h ↦ hrx (hr₂ v₀.1 hv₂ x h))
        y (hy'.resolve_right fun h ↦ hry (hr₂ v₀.1 hv₂ y h))

private lemma adjugate_reducedLaplacian_apply_mvPoly [Fintype V(G)] [Finite E(G)] [DecidableEq α]
    (v₀ : V(G)) (a b : {v : V(G) // v ≠ v₀}) :
    let cX : β → MvPolynomial β ℤ := MvPolynomial.X
    (G.reducedLaplacian cX v₀).adjugate a b = ∑ᶠ F ∈ G.twoForestSets,
      @ite (MvPolynomial β ℤ)
        (a.1.1 ∈ G.twoForestOtherVerts F v₀ ∧ b.1.1 ∈ G.twoForestOtherVerts F v₀)
        (Classical.propDecidable _) (∏ᶠ e ∈ F, cX e) 0 := by
  classical
  let cX : β → MvPolynomial β ℤ := MvPolynomial.X; let L := G.reducedLaplacian cX v₀
  have hL_adj_symm : L.adjugate b a = L.adjugate a b := by
    have hL_symm : Lᵀ = L := Matrix.ext fun x y ↦ by
      dsimp only [L]; rw [Matrix.transpose_apply, reducedLaplacian_apply,
        reducedLaplacian_apply, weightedLaplacian_symm]
    exact congr_fun (congr_fun
      (by rw [Matrix.adjugate_transpose, hL_symm] : L.adjugateᵀ = L.adjugate) a) b
  let ind : α → {v : V(G) // v ≠ v₀} → MvPolynomial β ℤ := fun z v ↦ if v.1.1 = z then 1 else 0
  have hind_v₀ : ind v₀.1 = 0 := funext fun v ↦ by
    simp only [ind, Pi.zero_apply]; split_ifs with h <;> [exact absurd (Subtype.ext h) v.2; rfl]
  have hsum_ind : ∀ (f : {v : V(G) // v ≠ v₀} → MvPolynomial β ℤ) (x : {v : V(G) // v ≠ v₀}),
      (∑ j, f j * ind x.1.1 j) = f x := fun f x ↦ by
    simp only [ind, ← Subtype.ext_iff, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hpair : ∀ {u w : α}, u ∈ V(G) → w ∈ V(G) →
      (L + Matrix.vecMulVec (ind u - ind w) (ind u - ind w)).det = L.det +
        ∑ᶠ F ∈ {F ∈ G.twoForestSets | ¬ (G.restrict F).Reachable u w}, ∏ᶠ e ∈ F, cX e :=
    fun hu hw ↦ det_reducedLaplacian_add_vecMulVec hu hw cX v₀
  have hdiag : ∀ x : {v : V(G) // v ≠ v₀}, L.adjugate x x =
      ∑ᶠ F ∈ {F ∈ G.twoForestSets | ¬ (G.restrict F).Reachable v₀.1 x.1.1},
        ∏ᶠ e ∈ F, cX e := fun x ↦ by
    have hvx := hpair v₀.2 x.1.2
    rw [Matrix.det_add_vecMulVec_adjugate_sum, hind_v₀, zero_sub] at hvx
    rw [show ∑ i, ∑ j, L.adjugate j i * (-ind x.1.1) i * (-ind x.1.1) j = L.adjugate x x from by
      simp_rw [Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg, hsum_ind]] at hvx
    exact add_left_cancel hvx
  have hab : L.adjugate a a + L.adjugate b b - 2 * L.adjugate a b =
      ∑ᶠ F ∈ {F ∈ G.twoForestSets | ¬ (G.restrict F).Reachable a.1.1 b.1.1},
        ∏ᶠ e ∈ F, cX e := by
    have h_ab := hpair a.1.2 b.1.2; rw [Matrix.det_add_vecMulVec_adjugate_sum] at h_ab
    rw [show ∑ i, ∑ j, L.adjugate j i * (ind a.1.1 - ind b.1.1) i * (ind a.1.1 - ind b.1.1) j =
        L.adjugate a a + L.adjugate b b - 2 * L.adjugate a b from by
      simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, hsum_ind, Finset.sum_sub_distrib,
        hsum_ind]; rw [hL_adj_symm]; ring] at h_ab
    exact add_left_cancel h_ab
  have h2 : (2 : MvPolynomial β ℤ) * L.adjugate a b = 2 * ∑ᶠ F ∈ G.twoForestSets,
      if a.1.1 ∈ G.twoForestOtherVerts F v₀ ∧ b.1.1 ∈ G.twoForestOtherVerts F v₀ then
        ∏ᶠ e ∈ F, cX e else 0 := by
    rw [show 2 * L.adjugate a b = L.adjugate a a + L.adjugate b b -
        (L.adjugate a a + L.adjugate b b - 2 * L.adjugate a b) from by ring,
      hab, hdiag a, hdiag b, finsum_sep_twoForest, finsum_sep_twoForest, finsum_sep_twoForest,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    rw [twoForest_reachable_iff_iff (G.finite_twoForestSets.mem_toFinset.mp hF) v₀
      a.1.2 b.1.2, mem_twoForestOtherVerts_iff, mem_twoForestOtherVerts_iff]
    simp only [a.1.2, b.1.2, true_and]
    by_cases ha : (G.restrict F).Reachable v₀.1 a.1.1 <;>
      by_cases hb : (G.restrict F).Reachable v₀.1 b.1.1 <;> simp [ha, hb]; ring
  have h2ne : (2 : MvPolynomial β ℤ) ≠ 0 := fun h ↦ by
    have hev := congr_arg (MvPolynomial.eval (0 : β → ℤ)) h
    rw [map_ofNat] at hev; norm_num at hev
  convert mul_left_cancel₀ h2ne h2

/-- **2-forest adjugate cofactor formula**: for any multigraph `G` with finite vertex and edge
sets, root `v₀ : V(G)`, and non-root vertices `a, b : {v : V(G) // v ≠ v₀}`, the `(a, b)` entry
of `(G.reducedLaplacian c v₀).adjugate` equals the sum of edge-weight products `∏_{e ∈ F} c_e`
over all spanning 2-forests `F` whose component not containing `v₀` contains both `a` and `b`. -/
theorem adjugate_reducedLaplacian_apply [Fintype V(G)] [Finite E(G)] [DecidableEq α]
    [CommRing R] (c : β → R) (v₀ : V(G)) (a b : {v : V(G) // v ≠ v₀}) :
    (G.reducedLaplacian c v₀).adjugate a b =
      ∑ᶠ F ∈ G.twoForestSets,
        @ite R (a.1.1 ∈ G.twoForestOtherVerts F v₀ ∧ b.1.1 ∈ G.twoForestOtherVerts F v₀)
          (Classical.propDecidable _) (∏ᶠ e ∈ F, c e) 0 := by
  classical
  let φ : MvPolynomial β ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) c
  have hmapL : φ.mapMatrix (G.reducedLaplacian MvPolynomial.X v₀) = G.reducedLaplacian c v₀ := by
    ext x y; rw [RingHom.mapMatrix_apply, Matrix.map_apply, reducedLaplacian_apply,
      reducedLaplacian_apply]
    by_cases hxy : x = y
    · subst hxy; rw [weightedLaplacian_apply_self, weightedLaplacian_apply_self,
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)), map_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [φ]
    · have hxy' : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      rw [weightedLaplacian_apply_of_ne _ _ hxy', weightedLaplacian_apply_of_ne _ _ hxy',
        map_neg, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
        finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)), map_sum]
      exact congr_arg Neg.neg (Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp [φ])
  rw [show (G.reducedLaplacian c v₀).adjugate a b = φ (∑ᶠ F ∈ G.twoForestSets,
      @ite (MvPolynomial β ℤ)
        (a.1.1 ∈ G.twoForestOtherVerts F v₀ ∧ b.1.1 ∈ G.twoForestOtherVerts F v₀)
        (Classical.propDecidable _) (∏ᶠ e ∈ F, MvPolynomial.X e) 0) from by
      rw [← hmapL, ← RingHom.map_adjugate, RingHom.mapMatrix_apply, Matrix.map_apply,
        adjugate_reducedLaplacian_apply_mvPoly],
    finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets,
    finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets, map_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hFfin := (Set.toFinite E(G)).subset (mem_twoForestSets_iff.mp
    (G.finite_twoForestSets.mem_toFinset.mp hF)).1
  split_ifs with h <;> [rw [finprod_mem_eq_finite_toFinset_prod _ hFfin,
    finprod_mem_eq_finite_toFinset_prod _ hFfin, map_prod]; skip] <;> simp [φ]

private lemma sum_twoForestOtherVerts_eq_subtype [Fintype V(G)] [DecidableEq α]
    {M : Type*} [AddCommMonoid M] (F : Set β) (v₀ : V(G)) (f : α → M) :
    (∑ a : {v : V(G) // v ≠ v₀},
        @ite M (a.1.1 ∈ G.twoForestOtherVerts F v₀) (Classical.propDecidable _) (f a.1.1) 0) =
      ∑ᶠ v ∈ G.twoForestOtherVerts F v₀, f v := by
  classical
  have hfin := (Set.toFinite V(G)).subset
    (fun _ hv ↦ (mem_twoForestOtherVerts_iff.mp hv).1 : G.twoForestOtherVerts F v₀ ⊆ V(G))
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ ↦ a.1.1)
    (fun a ha ↦ hfin.mem_toFinset.mpr (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
  have hv' := mem_twoForestOtherVerts_iff.mp (hfin.mem_toFinset.mp hv)
  refine ⟨⟨⟨v, hv'.1⟩, fun heq ↦ hv'.2 ?_⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_twoForestOtherVerts_iff.mpr hv'⟩, rfl⟩
  have hv0 : v = v₀.1 := congrArg Subtype.val heq; rw [hv0]; exact Reachable.refl (by simp)

private lemma sum_edgeSet_eq_finsum [Fintype E(G)] {M : Type*} [AddCommMonoid M] (f : β → M) :
    (∑ e : E(G), f e.1) = ∑ᶠ e ∈ E(G), f e := by
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G))]
  exact Finset.sum_bij (fun e _ ↦ e.1) (fun e _ ↦ (Set.toFinite E(G)).mem_toFinset.mpr e.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, (Set.toFinite E(G)).mem_toFinset.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma euclideanSpace_sum_ofLp {γ : Type*} {D : ℕ} (s : Finset γ)
    (P : γ → EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    (∑ v ∈ s, P v).ofLp d = ∑ v ∈ s, (P v).ofLp d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private lemma schur_reducedIncidence_eq [Fintype V(G)] [Fintype E(G)] [Fintype ι]
    [DecidableEq α] [DecidableEq β] [DecidableEq ι] (hG : G.Connected) {o : G.Orientation}
    {v₀ : V(G)} {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 < x e) (q : E(G) → ℝ) (P_red : {v : V(G) // v ≠ v₀} → ℝ)
    (hq : o.reducedIncidenceMatrix v₀ ℝ *ᵥ q = P_red) :
    let X : Matrix E(G) E(G) ℝ := Matrix.diagonal fun e : E(G) ↦ x e.1
    let L := loopLaplacian M fun e ↦ x e.1
    let L_inv := G.reducedLaplacian (fun e ↦ (x e)⁻¹) v₀
    (q ⬝ᵥ (X *ᵥ q)) - (Mᵀ *ᵥ (X *ᵥ q)) ⬝ᵥ (L⁻¹ *ᵥ (Mᵀ *ᵥ (X *ᵥ q))) =
      P_red ⬝ᵥ (L_inv⁻¹ *ᵥ P_red) := by
  classical
  intro X L L_inv; let A := o.reducedIncidenceMatrix v₀ ℝ
  let XInv : Matrix E(G) E(G) ℝ := Matrix.diagonal fun e : E(G) ↦ (x e.1)⁻¹
  have hXXInv : X * XInv = 1 := diag_mul_diag_inv hx
  have hLinv_eq : A * XInv * Aᵀ = L_inv :=
    o.reducedIncidenceMatrix_mul_diagonal_transpose_eq_reducedLaplacian v₀ (fun e ↦ (x e)⁻¹)
  have hLinv_pos := det_reducedLaplacian_inv_pos hG hx v₀
  have hLinv_unit : IsUnit L_inv.det := hLinv_pos.ne'.isUnit
  have hL_unit : IsUnit L.det :=
    (Matrix.isUnit_iff_isUnit_det L).mp (posDef_loopLaplacian hG hM hx).isUnit
  have hKpos := det_reducedIncidence_mul_transpose_pos hG o v₀
  obtain ⟨hAM, eqv, _⟩ := (Orientation.isUnimodularCycleBasis_def _ _ _).mp hM
  let Q := (Matrix.fromCols (XInv * Aᵀ) M).submatrix eqv id
  have hQ_unit : IsUnit Q.det := by
    let B := (Matrix.fromRows A Mᵀ).submatrix id eqv
    have hBQ : B * Q = Matrix.fromBlocks L_inv 0 (Mᵀ * XInv * Aᵀ) (Mᵀ * M) := by
      rw [Matrix.submatrix_mul_equiv _ _ id eqv id, Matrix.submatrix_id_id,
        Matrix.fromRows_mul_fromCols, ← Matrix.mul_assoc, hLinv_eq, hAM, Matrix.mul_assoc]
    have hne : (B * Q).det ≠ 0 := by
      rw [hBQ, Matrix.det_fromBlocks_zero₁₂, det_transpose_mul_self_eq hG hM]
      exact mul_ne_zero hLinv_pos.ne' hKpos.ne'
    rw [Matrix.det_mul] at hne; exact (right_ne_zero_of_mul hne).isUnit
  let φ := L_inv⁻¹ *ᵥ P_red
  have hφ : L_inv *ᵥ φ = P_red := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hLinv_unit, Matrix.one_mulVec]
  let r := q - XInv *ᵥ (Aᵀ *ᵥ φ)
  have hAr : A *ᵥ r = 0 := by
    rw [Matrix.mulVec_sub, hq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLinv_eq, hφ, sub_self]
  let z := Q⁻¹ *ᵥ (r ∘ eqv)
  have hQz : (Matrix.fromCols (XInv * Aᵀ) M) *ᵥ z = r := by
    have h1 : Q *ᵥ z = r ∘ eqv := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hQ_unit, Matrix.one_mulVec]
    ext e; simpa [Q, Matrix.mulVec, dotProduct] using congr_fun h1 (eqv.symm e)
  have hr_decomp : r = XInv *ᵥ (Aᵀ *ᵥ (z ∘ Sum.inl)) + M *ᵥ (z ∘ Sum.inr) := by
    rw [← hQz]; ext e; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hz_inl : z ∘ Sum.inl = 0 := by
    have h1 : L_inv *ᵥ (z ∘ Sum.inl) = 0 := by
      have h2 := congr_arg (A *ᵥ ·) hr_decomp
      rw [hAr, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hLinv_eq,
        Matrix.mulVec_mulVec, hAM, Matrix.zero_mulVec, add_zero] at h2; exact h2.symm
    rw [← Matrix.one_mulVec (z ∘ Sum.inl), ← Matrix.nonsing_inv_mul _ hLinv_unit,
      ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  let c := z ∘ Sum.inr
  have hq_decomp : q = M *ᵥ c + XInv *ᵥ (Aᵀ *ᵥ φ) := eq_add_of_sub_eq <| by
    change r = M *ᵥ c; rw [hr_decomp, hz_inl, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
  have hMA : Mᵀ * Aᵀ = 0 := by rw [← Matrix.transpose_mul, hAM, Matrix.transpose_zero]
  have hMXq : Mᵀ *ᵥ (X *ᵥ q) = L *ᵥ c := by
    rw [hq_decomp, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec _ X XInv, hXXInv,
      Matrix.one_mulVec, Matrix.mulVec_mulVec φ Mᵀ Aᵀ, hMA, Matrix.zero_mulVec, add_zero,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← loopLaplacian_def]
  have hcross : (M *ᵥ c) ⬝ᵥ (X *ᵥ (XInv *ᵥ (Aᵀ *ᵥ φ))) = 0 := by
    rw [Matrix.mulVec_mulVec, hXXInv, Matrix.one_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hAM, Matrix.zero_mulVec, zero_dotProduct]
  have hcross₂ : (XInv *ᵥ (Aᵀ *ᵥ φ)) ⬝ᵥ (X *ᵥ (M *ᵥ c)) = 0 := by
    rw [Matrix.dotProduct_mulVec, show (XInv *ᵥ (Aᵀ *ᵥ φ)) ᵥ* X = X *ᵥ (XInv *ᵥ (Aᵀ *ᵥ φ)) from
      by conv_lhs => dsimp only [X]; rw [← Matrix.diagonal_transpose, Matrix.vecMul_transpose],
      dotProduct_comm, hcross]
  have hterm₁ : (M *ᵥ c) ⬝ᵥ (X *ᵥ (M *ᵥ c)) = c ⬝ᵥ (L *ᵥ c) := by
    symm; dsimp only [L]; rw [loopLaplacian_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hterm₂ : (XInv *ᵥ (Aᵀ *ᵥ φ)) ⬝ᵥ (X *ᵥ (XInv *ᵥ (Aᵀ *ᵥ φ))) =
      P_red ⬝ᵥ (L_inv⁻¹ *ᵥ P_red) := by
    rw [Matrix.mulVec_mulVec (Aᵀ *ᵥ φ) X XInv, hXXInv, Matrix.one_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hLinv_eq, hφ, dotProduct_comm]
  conv_lhs =>
    lhs; rw [hq_decomp, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hcross, hcross₂, hterm₁, hterm₂, add_zero, zero_add]
  rw [hMXq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hL_unit, Matrix.one_mulVec,
    dotProduct_comm, add_sub_cancel_left]

/-- **Second Symanzik Schur-complement identity**: for a finite connected multigraph `G`,
unimodular cycle basis `M`, conserved external momenta `P : α → EuclideanSpace ℝ (Fin D)`
with Kirchhoff flow `p : E(G) → EuclideanSpace ℝ (Fin D)`, squared masses `mSq : β → ℝ`, and
strictly positive edge parameters `x : β → ℝ`, multiplying the Schur complement of the loop
Laplacian by `G.firstSymanzikPoly x` yields `G.secondSymanzikPoly D P mSq x`. -/
theorem firstSymanzikPoly_mul_schur_eq_secondSymanzikPoly [Fintype V(G)] [Fintype E(G)]
    [Fintype ι] [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (hG : G.Connected) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1)
    (mSq : β → ℝ) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    let L := loopLaplacian M fun e ↦ x e.1
    let u : ι → EuclideanSpace ℝ (Fin D) := fun ℓ ↦ ∑ e : E(G), (x e.1 * M e ℓ) • p e
    G.firstSymanzikPoly x *
        (∑ e : E(G), x e.1 * (‖p e‖ ^ 2 + mSq e.1) -
          ∑ ℓ : ι, ∑ ℓ' : ι, ⟪u ℓ, u ℓ'⟫_ℝ * L⁻¹ ℓ ℓ') =
      G.secondSymanzikPoly D P mSq x := by
  classical
  intro L u; let A := o.reducedIncidenceMatrix v₀ ℝ
  let X : Matrix E(G) E(G) ℝ := Matrix.diagonal fun e : E(G) ↦ x e.1
  let L_inv := G.reducedLaplacian (fun e ↦ (x e)⁻¹) v₀
  have hLinv_pos := det_reducedLaplacian_inv_pos hG hx v₀
  have hsum_d : (∑ e : E(G), x e.1 * (‖p e‖ ^ 2 + mSq e.1) -
      ∑ ℓ : ι, ∑ ℓ' : ι, ⟪u ℓ, u ℓ'⟫_ℝ * L⁻¹ ℓ ℓ') =
      (∑ d : Fin D, (fun v ↦ (P v.1.1).ofLp d) ⬝ᵥ (L_inv⁻¹ *ᵥ fun v ↦ (P v.1.1).ofLp d)) +
        ∑ e : E(G), x e.1 * mSq e.1 := by
    have hnorm : ∑ e : E(G), x e.1 * (‖p e‖ ^ 2 + mSq e.1) =
        (∑ d : Fin D, (fun e ↦ (p e).ofLp d) ⬝ᵥ (X *ᵥ fun e ↦ (p e).ofLp d)) +
          ∑ e : E(G), x e.1 * mSq e.1 := by
      simp_rw [mul_add, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs, Finset.mul_sum]
      rw [Finset.sum_comm]; refine congrArg (· + _) (Finset.sum_congr rfl fun d _ ↦ ?_)
      simp only [dotProduct, X, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hu_comp : ∀ ℓ (d : Fin D), (u ℓ).ofLp d = (Mᵀ *ᵥ (X *ᵥ fun e ↦ (p e).ofLp d)) ℓ := by
      intro ℓ d; simp only [u, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [Matrix.mulVec]
      simp only [dotProduct, Matrix.transpose_apply, X, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad_u : ∑ ℓ : ι, ∑ ℓ' : ι, ⟪u ℓ, u ℓ'⟫_ℝ * L⁻¹ ℓ ℓ' =
        ∑ d : Fin D, (Mᵀ *ᵥ (X *ᵥ fun e ↦ (p e).ofLp d)) ⬝ᵥ
          (L⁻¹ *ᵥ (Mᵀ *ᵥ (X *ᵥ fun e ↦ (p e).ofLp d))) := by
      simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← show (fun ℓ ↦ (u ℓ).ofLp d) = Mᵀ *ᵥ (X *ᵥ fun e ↦ (p e).ofLp d) from
        funext fun ℓ ↦ hu_comp ℓ d]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hAq : ∀ d : Fin D, A *ᵥ (fun e ↦ (p e).ofLp d) = fun v ↦ (P v.1.1).ofLp d := fun d ↦ by
      ext v; simpa [A, o.reducedIncidenceMatrix_apply, Matrix.mulVec, dotProduct, WithLp.ofLp_sum,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using
        congr_arg (fun vec : EuclideanSpace ℝ (Fin D) ↦ vec.ofLp d) (hp v.1)
    rw [hnorm, hquad_u, add_sub_right_comm, ← Finset.sum_sub_distrib]
    exact congrArg (· + _) (Finset.sum_congr rfl fun d _ ↦
      schur_reducedIncidence_eq hG hM hx _ _ (hAq d))
  rw [hsum_d, mul_add, secondSymanzikPoly_def]; congr 1
  · have hdet_inv : L_inv.det • L_inv⁻¹ = L_inv.adjugate := by
      rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hLinv_pos.ne', one_smul]
    have hterm : ∑ d : Fin D, L_inv.det * (∏ e : E(G), x e.1) *
          ((fun v ↦ (P v.1.1).ofLp d) ⬝ᵥ (L_inv⁻¹ *ᵥ fun v ↦ (P v.1.1).ofLp d)) =
        (∏ e : E(G), x e.1) * ∑ d : Fin D, ∑ a : {v : V(G) // v ≠ v₀},
          ∑ b : {v : V(G) // v ≠ v₀},
            (P a.1.1).ofLp d * (P b.1.1).ofLp d * L_inv.adjugate a b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show L_inv.det * (∏ e : E(G), x e.1) * ((fun v ↦ (P v.1.1).ofLp d) ⬝ᵥ
            (L_inv⁻¹ *ᵥ fun v ↦ (P v.1.1).ofLp d)) = (∏ e : E(G), x e.1) *
          ((fun v ↦ (P v.1.1).ofLp d) ⬝ᵥ (L_inv.adjugate *ᵥ fun v ↦ (P v.1.1).ofLp d)) from by
        rw [← hdet_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; ring]
      congr 1; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsplit : ∀ d : Fin D, (∑ a : {v : V(G) // v ≠ v₀}, ∑ b : {v : V(G) // v ≠ v₀},
        (P a.1.1).ofLp d * (P b.1.1).ofLp d * ∑ᶠ F ∈ G.twoForestSets,
          @ite ℝ (a.1.1 ∈ G.twoForestOtherVerts F v₀ ∧ b.1.1 ∈ G.twoForestOtherVerts F v₀)
            (Classical.propDecidable _) (∏ᶠ e ∈ F, (x e)⁻¹) 0) =
        ∑ F ∈ G.finite_twoForestSets.toFinset,
          ((∑ᶠ v ∈ G.twoForestOtherVerts F v₀, (P v).ofLp d) ^ 2) *
            ∏ᶠ e ∈ F, (x e)⁻¹ := fun d ↦ by
      simp_rw [finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      simp_rw [show ∀ a b : {v : V(G) // v ≠ v₀}, (P a.1.1).ofLp d * (P b.1.1).ofLp d *
          (@ite ℝ (a.1.1 ∈ G.twoForestOtherVerts F v₀ ∧ b.1.1 ∈ G.twoForestOtherVerts F v₀)
            (Classical.propDecidable _) (∏ᶠ e ∈ F, (x e)⁻¹) 0) =
          ((@ite ℝ (a.1.1 ∈ G.twoForestOtherVerts F v₀) (Classical.propDecidable _)
              ((P a.1.1).ofLp d) 0) * (@ite ℝ (b.1.1 ∈ G.twoForestOtherVerts F v₀)
              (Classical.propDecidable _) ((P b.1.1).ofLp d) 0)) * ∏ᶠ e ∈ F, (x e)⁻¹ from
        fun a b ↦ by by_cases ha : a.1.1 ∈ G.twoForestOtherVerts F v₀ <;>
          by_cases hb : b.1.1 ∈ G.twoForestOtherVerts F v₀ <;> simp [ha, hb],
        ← Finset.sum_mul, ← Finset.sum_mul_sum]
      rw [← sq]; congr 2; exact sum_twoForestOtherVerts_eq_subtype F v₀ (fun v ↦ (P v).ofLp d)
    rw [← det_reducedLaplacian_inv_mul_prod (fun e he ↦ (hx e he).ne') v₀, Finset.mul_sum, hterm]
    simp_rw [L_inv, adjugate_reducedLaplacian_apply, hsplit]
    rw [Finset.sum_comm, Finset.mul_sum,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets]
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFmem := G.finite_twoForestSets.mem_toFinset.mp hF
    have hFfin := (Set.toFinite V(G)).subset
      (fun _ hv ↦ (mem_twoForestOtherVerts_iff.mp hv).1 : G.twoForestOtherVerts F v₀ ⊆ V(G))
    have hnorm_sq : ∑ d : Fin D, (∑ᶠ v ∈ G.twoForestOtherVerts F v₀, (P v).ofLp d) ^ 2 =
        ‖∑ᶠ v ∈ G.twoForestOtherVerts F v₀, P v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs, finsum_mem_eq_finite_toFinset_sum P hFfin,
        finsum_mem_eq_finite_toFinset_sum (fun v ↦ (P v).ofLp d) hFfin, euclideanSpace_sum_ofLp]
    rw [← Finset.sum_mul, mul_comm (∏ e : E(G), x e.1), mul_assoc,
      finprod_inv_mul_prod_edgeSet (fun e he ↦ (hx e he).ne')
        (mem_twoForestSets_iff.mp hFmem).1,
      hnorm_sq, norm_twoForestCutFlow_sq_eq_twoForestOtherVerts hFmem hP v₀]
  · exact congrArg _ (sum_edgeSet_eq_finsum (fun e ↦ x e * mSq e))

end LoopLaplacian

/-! ### 2. Concrete Examples -/

section Witnesses

private lemma spanningTreeSets_banana_univ_fin2 :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).spanningTreeSets = {{false}, {true}} := by
  let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
  have hVcard : V(G).ncard = 2 := by
    rw [show V(G) = {(0 : Fin 2), 1} from by ext x; simp [G]]
    exact Set.ncard_pair (by decide : (0 : Fin 2) ≠ 1)
  ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  simp only [mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, _, hcard⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1)
    cases e <;> [exact Or.inl rfl; exact Or.inr rfl]
  · have htr : ∀ c : Bool, G.restrict {c} = Graph.banana (0 : Fin 2) 1 {c} :=
      fun c ↦ by ext <;> simp [G]
    rcases h with rfl | rfl <;> exact ⟨by simp [G],
      htr _ ▸ componentCount_eq_one_iff.mp (componentCount_banana (singleton_nonempty _)),
      by rw [Set.ncard_singleton, hVcard]⟩

/-- Concrete example on the 2-edge banana multigraph with positive edge weights `x false = 2`,
`x true = 3` and nonzero conserved external momenta, instantiating the first Symanzik determinant
identity, positive definiteness of the loop Laplacian, and the second Symanzik Schur-complement
identity. -/
theorem exists_loopLaplacian_posDef_and_schur_banana :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    ∃ (_ : Fintype V(G)) (_ : Fintype E(G)) (o : G.Orientation) (v₀ : V(G))
      (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (M : Matrix E(G) ι ℝ)
      (P : Fin 2 → EuclideanSpace ℝ (Fin 1)) (p : E(G) → EuclideanSpace ℝ (Fin 1))
      (mSq x : Bool → ℝ),
      G.Connected ∧ o.IsUnimodularCycleBasis v₀ M ∧
        (∀ e ∈ E(G), 0 < x e) ∧ P ≠ 0 ∧ (∑ᶠ v ∈ V(G), P v = 0) ∧
        (∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) ∧
        (loopLaplacian M fun e ↦ x e.1).det = G.firstSymanzikPoly x ∧
        (loopLaplacian M fun e ↦ x e.1).PosDef ∧
        G.firstSymanzikPoly x *
            (∑ e : E(G), x e.1 * (‖p e‖ ^ 2 + mSq e.1) -
              ∑ ℓ : ι, ∑ ℓ' : ι,
                ⟪∑ e : E(G), (x e.1 * M e ℓ) • p e,
                  ∑ e : E(G), (x e.1 * M e ℓ') • p e⟫_ℝ *
                (loopLaplacian M fun e ↦ x e.1)⁻¹ ℓ ℓ') =
          G.secondSymanzikPoly 1 P mSq x := by
  classical
  intro G
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  let _ : Fintype E(G) := Fintype.ofFinite E(G)
  have hG : G.Connected :=
    componentCount_eq_one_iff.mp (componentCount_banana (Set.univ_nonempty))
  let o : G.Orientation :=
    { tail := fun _ ↦ ⟨0, by simp [G]⟩
      head := fun _ ↦ ⟨1, by simp [G]⟩
      isLink := fun e ↦ by simp [G] }
  let v₀ : V(G) := ⟨0, by simp [G]⟩
  let T₀ : Set Bool := {false}
  have hT₀ : T₀ ∈ G.spanningTreeSets := by
    rw [spanningTreeSets_banana_univ_fin2]; simp [T₀]
  let ι := {e : E(G) // e.1 ∉ T₀}
  let _ : Fintype ι := Fintype.ofFinite ι
  let M : Matrix E(G) ι ℝ := (o.fundamentalCycleMatrix hT₀).map (Int.castRingHom ℝ)
  have hM : o.IsUnimodularCycleBasis v₀ M :=
    o.isUnimodularCycleBasis_map_fundamentalCycleMatrix v₀ hT₀ ℝ
  let q₀ : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ ↦ (1 : ℝ))
  let P : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun v ↦ if v = 0 then q₀ else -q₀
  let p : E(G) → EuclideanSpace ℝ (Fin 1) := fun e ↦ if e.1 = false then q₀ else 0
  let mSq : Bool → ℝ := fun _ ↦ 1
  let x : Bool → ℝ := fun b ↦ if b then 3 else 2
  have hx : ∀ e ∈ E(G), 0 < x e := fun e _ ↦ by cases e <;> norm_num [x]
  have hP0 : P ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun f : Fin 2 → EuclideanSpace ℝ (Fin 1) ↦ (f 0).ofLp 0) h
    simp [P, q₀] at h0
  have hV : V(G) = {(0 : Fin 2), 1} := by ext z; simp [G]
  have hPsum : ∑ᶠ v ∈ V(G), P v = 0 := by
    rw [hV, finsum_mem_pair (by decide : (0 : Fin 2) ≠ 1)]
    simp [P]
  have hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1 := by
    intro ⟨v, hv⟩
    have hE : E(G) = ({false, true} : Set Bool) := by ext b; cases b <;> simp [G]
    let g : Bool → EuclideanSpace ℝ (Fin 1) :=
      fun b ↦ (o.incidenceMatrix ℝ ⟨v, hv⟩ ⟨b, by simp [G]⟩ : ℝ) • (if b = false then q₀ else 0)
    have hsum : (∑ e : E(G), (o.incidenceMatrix ℝ ⟨v, hv⟩ e : ℝ) • p e) = ∑ᶠ e ∈ E(G), g e := by
      rw [← sum_edgeSet_eq_finsum g]
    rw [hsum, hE, finsum_mem_pair (by decide : false ≠ true)]
    fin_cases v
    · simp [g, o, Orientation.incidenceMatrix_apply, P]
    · simp [g, o, Orientation.incidenceMatrix_apply, P]
  exact ⟨inferInstance, inferInstance, o, v₀, ι, inferInstance, inferInstance, M, P, p, mSq, x,
    hG, hM, hx, hP0, hPsum, hp,
    det_loopLaplacian_eq_firstSymanzikPoly hG hM x,
    posDef_loopLaplacian hG hM hx,
    firstSymanzikPoly_mul_schur_eq_secondSymanzikPoly hG hM hPsum hp mSq hx⟩

end Witnesses

end Graph
