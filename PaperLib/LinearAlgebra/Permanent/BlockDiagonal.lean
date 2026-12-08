/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Permanent

import PaperLib.LinearAlgebra.Permanent.KroneckerBounds

/-!
# Permanents of Block Triangular and Block Diagonal Matrices

This module develops multi-block multiplicativity of the matrix permanent under block-diagonal
decompositions, together with arbitrary bijective submatrix reindexing invariance, non-vacuity
evaluations, and non-zero off-diagonal sharpness witnesses. The `2 × 2` block-triangular and
block-diagonal identities (`Matrix.permanent_fromBlocks_zero₁₂`,
`Matrix.permanent_fromBlocks_zero₂₁`, `Matrix.permanent_fromBlocks_zero`) are re-exported from
`CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks`.

## Main declarations

* `Matrix.permanent_submatrix_equiv_block_diagonal`: `(M.submatrix e₁ e₂).permanent = M.permanent`
  for any bijections `e₁, e₂ : m ≃ n`.
* `Matrix.permanent_blockDiagonal'`:
  `(blockDiagonal' M).permanent = ∏ i, (M i).permanent` for heterogeneous square blocks.
* `Matrix.permanent_blockDiagonal`:
  `(blockDiagonal M).permanent = ∏ i, (M i).permanent` for homogeneous square blocks.
* `Matrix.permanent_fromBlocks_zero_fin_two_witness`: concrete `2 × 2` block-diagonal evaluation
  witness over `ℕ`.
* `Matrix.permanent_fromBlocks_nonzero_offdiag_sharpness`: sharpness witness over `ℕ` showing that
  nonzero off-diagonal blocks strictly violate multiplicativity (`2 ≠ 1`).
-/

public section

namespace Matrix

/-! ### 2. Submatrix reindexing and multi-block diagonal matrices -/

section BlockDiagonal

/-- Permuting or reindexing the rows and columns of a square matrix by arbitrary bijections
`e₁, e₂ : m ≃ n` preserves its permanent. -/
theorem permanent_submatrix_equiv_block_diagonal {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (e₁ e₂ : m ≃ n) (M : Matrix n n R) :
    (M.submatrix e₁ e₂).permanent = M.permanent := by
  have hre : M.reindex e₁.symm e₂.symm = M.submatrix e₁ e₂ := rfl
  rw [← hre, permanent_reindex]

private lemma sigma_mk_cast {o : Type*} {m' : o → Type*} {p : Σ i, m' i} {i : o}
    (hp : p.1 = i) : (⟨i, cast (congrArg m' hp) p.2⟩ : Σ a, m' a) = p := by
  rcases p with ⟨j, y⟩
  cases hp
  rfl

private def sigmaPermEquiv (o : Type*) (m' : o → Type*) :
    {σ : Equiv.Perm (Σ i, m' i) // ∀ p : Σ i, m' i, (σ p).1 = p.1} ≃
      (∀ i : o, Equiv.Perm (m' i)) where
  toFun s i :=
    let σ := s.1
    have h : ∀ p : Σ a, m' a, (σ p).1 = p.1 := s.2
    have h_symm : ∀ p : Σ a, m' a, (σ.symm p).1 = p.1 := fun p ↦ by
      simpa [Equiv.apply_symm_apply] using (h (σ.symm p)).symm
    { toFun := fun x ↦ cast (congrArg m' (h ⟨i, x⟩)) (σ ⟨i, x⟩).2
      invFun := fun y ↦ cast (congrArg m' (h_symm ⟨i, y⟩)) (σ.symm ⟨i, y⟩).2
      left_inv := fun x ↦ by
        let fx : m' i := cast (congrArg m' (h ⟨i, x⟩)) (σ ⟨i, x⟩).2
        have hp : (⟨i, cast (congrArg m' (h_symm ⟨i, fx⟩)) (σ.symm ⟨i, fx⟩).2⟩ :
            Σ a, m' a) = ⟨i, x⟩ := by
          rw [sigma_mk_cast (h_symm ⟨i, fx⟩),
            show (⟨i, fx⟩ : Σ a, m' a) = σ ⟨i, x⟩ from sigma_mk_cast (h ⟨i, x⟩),
            Equiv.symm_apply_apply]
        exact eq_of_heq (Sigma.mk.inj hp).2
      right_inv := fun y ↦ by
        let gy : m' i := cast (congrArg m' (h_symm ⟨i, y⟩)) (σ.symm ⟨i, y⟩).2
        have hp : (⟨i, cast (congrArg m' (h ⟨i, gy⟩)) (σ ⟨i, gy⟩).2⟩ :
            Σ a, m' a) = ⟨i, y⟩ := by
          rw [sigma_mk_cast (h ⟨i, gy⟩),
            show (⟨i, gy⟩ : Σ a, m' a) = σ.symm ⟨i, y⟩ from sigma_mk_cast (h_symm ⟨i, y⟩),
            Equiv.apply_symm_apply]
        exact eq_of_heq (Sigma.mk.inj hp).2 }
  invFun τ := ⟨Equiv.sigmaCongrRight τ, fun ⟨_, _⟩ ↦ rfl⟩
  left_inv s := by
    apply Subtype.ext
    ext1 ⟨i, x⟩
    exact sigma_mk_cast (s.2 ⟨i, x⟩)
  right_inv τ := by
    ext i x
    rfl

/-- The permanent of a heterogeneous block diagonal matrix `Matrix.blockDiagonal' M` equals the
product of the permanents of its diagonal blocks. -/
theorem permanent_blockDiagonal' {o : Type*} {m' : o → Type*} {R : Type*}
    [Fintype o] [DecidableEq o] [∀ i, Fintype (m' i)] [∀ i, DecidableEq (m' i)]
    [CommSemiring R] (M : ∀ i, Matrix (m' i) (m' i) R) :
    (blockDiagonal' M).permanent = ∏ i, (M i).permanent := by
  let S : Finset (Equiv.Perm (Σ i, m' i)) :=
    Finset.univ.filter fun σ ↦ ∀ p : Σ i, m' i, (σ p).1 = p.1
  have hzero : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Σ i, m' i))), σ ∉ S →
      (∏ p : Σ i, m' i, (blockDiagonal' M) (σ p) p) = 0 := by
    intro σ _ hσ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hσ
    obtain ⟨p, hp⟩ := hσ
    refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
    exact dite_eq_right hp
  have hsub : (blockDiagonal' M).permanent =
      ∑ σ ∈ S, ∏ p : Σ i, m' i, (blockDiagonal' M) (σ p) p := by
    rw [Matrix.permanent]
    exact (Finset.sum_subset (Finset.subset_univ S) hzero).symm
  let eS : {σ : Equiv.Perm (Σ i, m' i) // σ ∈ S} ≃
      {σ : Equiv.Perm (Σ i, m' i) // ∀ p : Σ i, m' i, (σ p).1 = p.1} :=
    Equiv.subtypeEquivRight fun σ ↦ by simp [S]
  have hcoe : (∑ σ ∈ S, ∏ p : Σ i, m' i, (blockDiagonal' M) (σ p) p) =
      ∑ τ : ∀ i, Equiv.Perm (m' i),
        ∏ p : Σ i, m' i, (blockDiagonal' M) (Equiv.sigmaCongrRight τ p) p := by
    rw [← Finset.sum_coe_sort S]
    refine Fintype.sum_equiv (eS.trans (sigmaPermEquiv o m')) _ _ fun σ ↦ ?_
    have hinv : (sigmaPermEquiv o m').symm ((sigmaPermEquiv o m') (eS σ)) = eS σ :=
      (sigmaPermEquiv o m').symm_apply_apply _
    have hcoe_eq : Equiv.sigmaCongrRight ((sigmaPermEquiv o m') (eS σ)) = σ.1 := by
      simpa [sigmaPermEquiv, eS] using congrArg Subtype.val hinv
    simp [Equiv.trans_apply, hcoe_eq]
  rw [hsub, hcoe]
  simp_rw [Fintype.prod_sigma, Equiv.sigmaCongrRight_apply, blockDiagonal'_apply_eq]
  exact (Fintype.prod_sum fun i (σᵢ : Equiv.Perm (m' i)) ↦ ∏ x : m' i, M i (σᵢ x) x).symm

/-- The permanent of a homogeneous block diagonal matrix `Matrix.blockDiagonal M` equals the
product of the permanents of its diagonal blocks. -/
theorem permanent_blockDiagonal {o m R : Type*} [Fintype o] [DecidableEq o]
    [Fintype m] [DecidableEq m] [CommSemiring R] (M : o → Matrix m m R) :
    (blockDiagonal M).permanent = ∏ i, (M i).permanent := by
  let e : (Σ _ : o, m) ≃ m × o := (Equiv.sigmaEquivProd o m).trans (Equiv.prodComm o m)
  have hre : (blockDiagonal' M).reindex e e = blockDiagonal M := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp [e, Matrix.reindex_apply, blockDiagonal'_eq_blockDiagonal]
  rw [← hre, permanent_reindex, permanent_blockDiagonal']

end BlockDiagonal

/-! ### 3. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `Fin 2`: for concrete `2 × 2` blocks `A` and `D` over `ℕ`,
`A.permanent = 3`, `D.permanent = 7`, and `(fromBlocks A 0 0 D).permanent = 21`. -/
theorem permanent_fromBlocks_zero_fin_two_witness :
    let A : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 1 else 1)
    let D : Matrix (Fin 2) (Fin 2) ℕ :=
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 3)
    A.permanent = 3 ∧ D.permanent = 7 ∧ (fromBlocks A 0 0 D).permanent = 21 := by
  intro A D
  have hA : A.permanent = 3 := by decide
  have hD : D.permanent = 7 := by decide
  refine ⟨hA, hD, ?_⟩
  rw [permanent_fromBlocks_zero, hA, hD]; rfl

/-- Sharpness witness on `Fin 1 ⊕ Fin 1`: when both off-diagonal blocks are nonzero
(`A = B = C = D = 1` on `Fin 1`),
`(fromBlocks A B C D).permanent = 2 ≠ 1 = A.permanent * D.permanent`. -/
theorem permanent_fromBlocks_nonzero_offdiag_sharpness :
    let E : Matrix (Fin 1) (Fin 1) ℕ := 1
    (fromBlocks E E E E).permanent = 2 ∧
      E.permanent * E.permanent = 1 ∧
      (fromBlocks E E E E).permanent ≠ E.permanent * E.permanent := by
  intro E
  have hall : (fromBlocks E E E E).permanent = 2 := by decide
  have hprod : E.permanent * E.permanent = 1 := by simp [E]
  refine ⟨hall, hprod, ?_⟩
  rw [hall, hprod]
  norm_num

end Witnesses

end Matrix
