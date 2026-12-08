/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.Data.Matrix.Permanent
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Borchardt's Determinant-Permanent Identity and the Carlitz–Levine Theorem

This module proves row/column scaling formulas for `Matrix.permanent` (re-exporting the row-zero
expansion `Matrix.permanent_succ_row_zero` from `CslibFrontier.Foundations.Data.Matrix.Permanent`),
Borchardt's classical identity (1855) for Cauchy matrices of order two,
$$
  \det\bigl[(a_i + b_j)^{-2}\bigr] = \det\bigl[(a_i + b_j)^{-1}\bigr]\,
    \mathrm{per}\bigl[(a_i + b_j)^{-1}\bigr],
$$
and the Carlitz–Levine theorem (1960) extending Borchardt's identity to arbitrary matrices of rank
at most two with no zero entries over an infinite field:
$$
  \det[M_{-2}] = \det[M_{-1}]\,\mathrm{per}[M_{-1}],
$$
where $M_p(i, j) = M(i, j)^p$ denotes the entrywise $p$-th Hadamard power.

## Main declarations

* `Matrix.permanent_mul_row`, `Matrix.permanent_mul_column`: row-wise and column-wise diagonal
  scaling formulas for `Matrix.permanent` over any commutative semiring.
* `Matrix.exists_vecMulVec_add_vecMulVec_of_rank_le_two`: explicit two-term outer-product
  decomposition `M = vecMulVec u v + vecMulVec w x` for any matrix of rank at most `2` over a
  field.
* `Matrix.det_cauchyNegTwo_eq_det_mul_permanent`: Borchardt's identity over any field.
* `Matrix.det_entrywiseNegTwo_eq_det_mul_permanent_of_rank_le_two`: the Carlitz–Levine theorem over
  any infinite field.
* Concrete `Fin 2` and `Fin 3` witnesses, plus rank-`3` and zero-entry sharpness counterexamples.
-/

@[expose] public section

open Equiv Equiv.Perm Finset

namespace Matrix

/-! ### 1. Scaling for `Matrix.permanent` -/

section PermanentAPI

variable {n R : Type*} [CommSemiring R]

/-- Multiplying column `j` of a matrix by `v j` for all `j` multiplies its permanent by
`∏ j, v j`. -/
theorem permanent_mul_row [Fintype n] [DecidableEq n] (v : n → R) (A : Matrix n n R) :
    (of fun i j ↦ v j * A i j).permanent = (∏ i, v i) * A.permanent := by
  simp only [permanent, of_apply, Finset.prod_mul_distrib, Finset.mul_sum]

/-- Multiplying row `i` of a matrix by `v i` for all `i` multiplies its permanent by
`∏ i, v i`. -/
theorem permanent_mul_column [Fintype n] [DecidableEq n] (v : n → R) (A : Matrix n n R) :
    (of fun i j ↦ v i * A i j).permanent = (∏ i, v i) * A.permanent := by
  rw [← permanent_transpose, ← permanent_transpose A]
  have h : (of fun i j ↦ v i * A i j)ᵀ = of fun i j ↦ v j * Aᵀ i j := rfl
  rw [h, permanent_mul_row]

end PermanentAPI

/-! ### 2. Rank-`≤ 2` Outer-Product Decomposition -/

section RankTwo

/-- Every matrix of rank at most `2` over a field decomposes as a sum
`vecMulVec u v + vecMulVec w x` of two rank-at-most-`1` outer products. -/
theorem exists_vecMulVec_add_vecMulVec_of_rank_le_two {F m n : Type*} [Field F]
    [Fintype n] {M : Matrix m n F} (hM : M.rank ≤ 2) :
    ∃ (u w : m → F) (v x : n → F), M = vecMulVec u v + vecMulVec w x := by
  obtain ⟨L, R, hLR⟩ := exists_eq_mul_of_rank_le M hM
  refine ⟨fun i ↦ L i 0, fun i ↦ L i 1, fun j ↦ R 0 j, fun j ↦ R 1 j, ?_⟩
  ext i j
  rw [hLR, Matrix.mul_apply, Fin.sum_univ_two]
  simp [vecMulVec_apply]

end RankTwo

/-! ### 3. Borchardt's Identity for Cauchy Matrices -/

section Borchardt

open Polynomial

/-- **Borchardt's identity** (1855): over any field `F`, for vectors `a, b : Fin n → F` with
`a i + b j ≠ 0` for all `i, j`,
`det [(a i + b j)⁻²] = det [(a i + b j)⁻¹] * per [(a i + b j)⁻¹]`. -/
theorem det_cauchyNegTwo_eq_det_mul_permanent {F : Type*} [Field F] :
    ∀ {n : ℕ} (a b : Fin n → F), (∀ i j, a i + b j ≠ 0) →
      (Matrix.of fun i j : Fin n ↦ ((a i + b j) ^ 2)⁻¹).det =
        (Matrix.of fun i j : Fin n ↦ (a i + b j)⁻¹).det *
          (Matrix.of fun i j : Fin n ↦ (a i + b j)⁻¹).permanent
  | 0, _, _, _ => by simp [Matrix.det_isEmpty, Matrix.permanent_isEmpty]
  | n + 1, a, b, hab => by
    classical
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
      Matrix.of fun i j ↦ ((a i + b j) ^ 2)⁻¹
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
      Matrix.of fun i j ↦ (a i + b j)⁻¹
    by_cases ha : Function.Injective a
    · by_cases hb : Function.Injective b
      · have ih : ∀ j : Fin (n + 1),
            (B.submatrix Fin.succ j.succAbove).det =
              (C.submatrix Fin.succ j.succAbove).det *
                (C.submatrix Fin.succ j.succAbove).permanent := fun j ↦ by
          have hBsub : B.submatrix Fin.succ j.succAbove =
              Matrix.of fun i k ↦ ((a i.succ + b (j.succAbove k)) ^ 2)⁻¹ := rfl
          have hCsub : C.submatrix Fin.succ j.succAbove =
              Matrix.of fun i k ↦ (a i.succ + b (j.succAbove k))⁻¹ := rfl
          rw [hBsub, hCsub]
          exact det_cauchyNegTwo_eq_det_mul_permanent (a ∘ Fin.succ) (b ∘ j.succAbove)
            fun i k ↦ hab i.succ (j.succAbove k)
        let D : F[X] := ∏ k : Fin (n + 1), (Polynomial.X + Polynomial.C (b k))
        let E : Fin (n + 1) → F[X] := fun j ↦
          ∏ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (b k))
        have hED : ∀ j : Fin (n + 1), E j * (Polynomial.X + Polynomial.C (b j)) = D := fun j ↦ by
          dsimp [E, D]
          rw [mul_comm]
          exact Finset.mul_prod_erase Finset.univ (fun k ↦ Polynomial.X + Polynomial.C (b k))
            (Finset.mem_univ j)
        have hdegE : ∀ j : Fin (n + 1), (E j).natDegree ≤ n := fun j ↦ by
          dsimp [E]
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          have hdeg1 : ∀ k : Fin (n + 1),
              (Polynomial.X + Polynomial.C (b k)).natDegree ≤ 1 := fun k ↦
            (Polynomial.natDegree_add_le _ _).trans (by simp)
          have hsum :
              ∑ k ∈ Finset.univ.erase j, (Polynomial.X + Polynomial.C (b k)).natDegree ≤
                ∑ _k ∈ Finset.univ.erase j, 1 :=
            Finset.sum_le_sum fun k _ ↦ hdeg1 k
          refine hsum.trans_eq ?_
          simp only [Finset.sum_const, smul_eq_mul, mul_one,
            Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin, Nat.add_sub_cancel]
        let P : F[X] := ∑ j : Fin (n + 1),
          Polynomial.C ((-1 : F) ^ (j : ℕ) * (B.submatrix Fin.succ j.succAbove).det) * (E j) ^ 2
        let Q : F[X] := ∑ j : Fin (n + 1),
          Polynomial.C ((-1 : F) ^ (j : ℕ) * (C.submatrix Fin.succ j.succAbove).det) * E j
        let R : F[X] := ∑ j : Fin (n + 1),
          Polynomial.C ((C.submatrix Fin.succ j.succAbove).permanent) * E j
        have hEvalSum : ∀ (f : Fin (n + 1) → F[X]) (z : F),
            (∑ j : Fin (n + 1), f j).eval z = ∑ j : Fin (n + 1), (f j).eval z := fun f z ↦
          map_sum (Polynomial.evalRingHom z) f Finset.univ
        have hdegP : P.natDegree ≤ 2 * n := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_pow_le).trans (by have := hdegE j; omega))
        have hdegQ : Q.natDegree ≤ n := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (hdegE j)
        have hdegR : R.natDegree ≤ n := by
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (hdegE j)
        have hdegDiff : (P - Q * R).natDegree ≤ 2 * n := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le hdegP ?_)
          exact (Polynomial.natDegree_mul_le).trans (by omega)
        have hEvalD : ∀ i : Fin (n + 1), D.eval (a i) ≠ 0 := fun i ↦ by
          dsimp [D]
          rw [Polynomial.eval_prod]
          exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ by simpa using hab i k
        have hEvalE_at_a : ∀ i j : Fin (n + 1),
            (E j).eval (a i) = D.eval (a i) * (a i + b j)⁻¹ := fun i j ↦ by
          have h := congrArg (Polynomial.eval (a i)) (hED j)
          rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
            Polynomial.eval_C] at h
          exact (eq_mul_inv_iff_mul_eq₀ (hab i j)).mpr h
        have hP_at_a : ∀ i : Fin (n + 1),
            P.eval (a i) =
              (D.eval (a i)) ^ 2 * (B.updateRow 0 (B i)).det := fun i ↦ by
          have hrow : (B.updateRow 0 (B i)).det =
              ∑ j : Fin (n + 1), (-1 : F) ^ (j : ℕ) * B i j *
                (B.submatrix Fin.succ j.succAbove).det := by
            rw [Matrix.det_succ_row_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsub : (B.updateRow 0 (B i)).submatrix Fin.succ j.succAbove =
                B.submatrix Fin.succ j.succAbove := by
              ext r c
              simp
            rw [Matrix.updateRow_self, hsub]
          rw [hrow, Finset.mul_sum]
          dsimp [P]
          rw [hEvalSum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, hEvalE_at_a]
          simp only [B, Matrix.of_apply, mul_pow, ← inv_pow]
          ring
        have hQ_at_a : ∀ i : Fin (n + 1),
            Q.eval (a i) =
              D.eval (a i) * (C.updateRow 0 (C i)).det := fun i ↦ by
          have hrow : (C.updateRow 0 (C i)).det =
              ∑ j : Fin (n + 1), (-1 : F) ^ (j : ℕ) * C i j *
                (C.submatrix Fin.succ j.succAbove).det := by
            rw [Matrix.det_succ_row_zero]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsub : (C.updateRow 0 (C i)).submatrix Fin.succ j.succAbove =
                C.submatrix Fin.succ j.succAbove := by
              ext r c
              simp
            rw [Matrix.updateRow_self, hsub]
          rw [hrow, Finset.mul_sum]
          dsimp [Q]
          rw [hEvalSum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, hEvalE_at_a]
          simp only [C, Matrix.of_apply]
          ring
        have hR_at_a0 : R.eval (a 0) = D.eval (a 0) * C.permanent := by
          rw [Matrix.permanent_succ_row_zero C, Finset.mul_sum]
          dsimp [R]
          rw [hEvalSum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.eval_mul, Polynomial.eval_C, hEvalE_at_a]
          simp only [C, Matrix.of_apply]
          ring
        have hE_at_neg_b : ∀ j m : Fin (n + 1), j ≠ m → (E j).eval (-b m) = 0 := by
          intro j m hjm
          dsimp [E]
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjm.symm, Finset.mem_univ m⟩) ?_
          simp
        let SA : Finset F := Finset.univ.image (fun i : Fin n ↦ a i.succ)
        let SB : Finset F := Finset.univ.image (fun j : Fin (n + 1) ↦ -b j)
        have hdisj : Disjoint SA SB := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          rw [Finset.mem_image] at hzA hzB
          obtain ⟨i, _, rfl⟩ := hzA
          obtain ⟨j, _, hj⟩ := hzB
          have h0 : a i.succ + b j = 0 := by rw [← hj]; ring
          exact hab i.succ j h0
        have hcardSA : SA.card = n := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ Fin.succ_injective n (ha h),
            Finset.card_univ, Fintype.card_fin]
        have hcardSB : SB.card = n + 1 := by
          rw [Finset.card_image_of_injective _ fun _ _ h ↦ hb (neg_injective h),
            Finset.card_univ, Fintype.card_fin]
        have hcardS : (SA ∪ SB).card = 2 * n + 1 := by
          rw [Finset.card_union_of_disjoint hdisj, hcardSA, hcardSB]
          omega
        have hroots : ∀ z ∈ SA ∪ SB, (P - Q * R).IsRoot z := by
          intro z hz
          rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero]
          rcases Finset.mem_union.mp hz with hzA | hzB
          · rw [Finset.mem_image] at hzA
            obtain ⟨i, _, rfl⟩ := hzA
            have hBi : (B.updateRow 0 (B i.succ)).det = 0 :=
              Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by simp)
            have hCi : (C.updateRow 0 (C i.succ)).det = 0 :=
              Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by simp)
            rw [hP_at_a i.succ, hBi, mul_zero, hQ_at_a i.succ, hCi, mul_zero, zero_mul]
          · rw [Finset.mem_image] at hzB
            obtain ⟨m, _, rfl⟩ := hzB
            have hP_m : P.eval (-b m) =
                (-1 : F) ^ (m : ℕ) * (B.submatrix Fin.succ m.succAbove).det *
                  ((E m).eval (-b m)) ^ 2 := by
              dsimp [P]
              rw [hEvalSum]
              rw [Finset.sum_eq_single m
                (fun j _ hjm ↦ by
                  rw [Polynomial.eval_mul, Polynomial.eval_pow, hE_at_neg_b j m hjm]; simp)
                (fun hm ↦ absurd (Finset.mem_univ m) hm),
                Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow]
            have hQ_m : Q.eval (-b m) =
                (-1 : F) ^ (m : ℕ) * (C.submatrix Fin.succ m.succAbove).det *
                  (E m).eval (-b m) := by
              dsimp [Q]
              rw [hEvalSum]
              rw [Finset.sum_eq_single m
                (fun j _ hjm ↦ by rw [Polynomial.eval_mul, hE_at_neg_b j m hjm, mul_zero])
                (fun hm ↦ absurd (Finset.mem_univ m) hm),
                Polynomial.eval_mul, Polynomial.eval_C]
            have hR_m : R.eval (-b m) =
                (C.submatrix Fin.succ m.succAbove).permanent * (E m).eval (-b m) := by
              dsimp [R]
              rw [hEvalSum]
              rw [Finset.sum_eq_single m
                (fun j _ hjm ↦ by rw [Polynomial.eval_mul, hE_at_neg_b j m hjm, mul_zero])
                (fun hm ↦ absurd (Finset.mem_univ m) hm),
                Polynomial.eval_mul, Polynomial.eval_C]
            rw [hP_m, hQ_m, hR_m, ih m]
            ring
        have hpolyZero : P - Q * R = 0 := by
          by_contra hne
          have hsub : (SA ∪ SB).val ⊆ (P - Q * R).roots := by
            intro z hz
            exact (Polynomial.mem_roots hne).mpr (hroots z (Finset.mem_coe.mpr hz))
          have hcard_le := Polynomial.card_le_degree_of_subset_roots hsub
          rw [hcardS] at hcard_le
          omega
        have hEvalZero := congrArg (Polynomial.eval (a 0)) hpolyZero
        rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, sub_eq_zero,
          hP_at_a 0, hQ_at_a 0, hR_at_a0, Matrix.updateRow_eq_self,
          Matrix.updateRow_eq_self] at hEvalZero
        have hDsq : (D.eval (a 0)) ^ 2 ≠ 0 := pow_ne_zero 2 (hEvalD 0)
        calc
          B.det = ((D.eval (a 0)) ^ 2)⁻¹ * ((D.eval (a 0)) ^ 2 * B.det) := by
              rw [← mul_assoc, inv_mul_cancel₀ hDsq, one_mul]
          _ = ((D.eval (a 0)) ^ 2)⁻¹ * (D.eval (a 0) * C.det * (D.eval (a 0) * C.permanent)) := by
              rw [hEvalZero]
          _ = C.det * C.permanent := by
              have hD0 : D.eval (a 0) ≠ 0 := hEvalD 0
              field_simp
      · rw [Function.Injective] at hb
        push Not at hb
        obtain ⟨j₁, j₂, hbj, hjne⟩ := hb
        have hB0 : B.det = 0 :=
          Matrix.det_zero_of_column_eq hjne fun k ↦ by simp [B, hbj]
        have hC0 : C.det = 0 :=
          Matrix.det_zero_of_column_eq hjne fun k ↦ by simp [C, hbj]
        rw [hB0, hC0, zero_mul]
    · rw [Function.Injective] at ha
      push Not at ha
      obtain ⟨i₁, i₂, hai, hine⟩ := ha
      have hB0 : B.det = 0 :=
        Matrix.det_zero_of_row_eq hine (funext fun k ↦ by simp [B, hai])
      have hC0 : C.det = 0 :=
        Matrix.det_zero_of_row_eq hine (funext fun k ↦ by simp [C, hai])
      rw [hB0, hC0, zero_mul]

end Borchardt

/-! ### 4. The Carlitz–Levine Theorem -/

section CarlitzLevine

/-- **The Carlitz–Levine theorem** (1960): for any matrix `M` over an infinite field `F` of rank
at most `2` with no zero entries,
$$
  \det[M_{-2}] = \det[M_{-1}]\,\mathrm{per}[M_{-1}],
$$
where `M_p` denotes the entrywise `p`-th Hadamard power `(M i j) ^ p`. -/
theorem det_entrywiseNegTwo_eq_det_mul_permanent_of_rank_le_two {F ι : Type*} [Field F]
    [Infinite F] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι F) (hrank : M.rank ≤ 2)
    (hne : ∀ i j, M i j ≠ 0) :
    (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).det =
      (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).det *
        (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).permanent := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let M' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F := M.submatrix e e
  have hrank' : M'.rank ≤ 2 := (Matrix.rank_submatrix_le M e e).trans hrank
  have hne' : ∀ i j, M' i j ≠ 0 := fun i j ↦ hne (e i) (e j)
  suffices hfin :
      (Matrix.of fun i j ↦ (M' i j) ^ (-2 : ℤ)).det =
        (Matrix.of fun i j ↦ (M' i j) ^ (-1 : ℤ)).det *
          (Matrix.of fun i j ↦ (M' i j) ^ (-1 : ℤ)).permanent by
    have hperm_sub :
        (Matrix.of fun i j ↦ (M' i j) ^ (-1 : ℤ)).permanent =
          (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).permanent := by
      let f : Perm (Fin (Fintype.card ι)) ≃ Perm ι := Equiv.permCongr e
      simp only [Matrix.permanent, Matrix.of_apply, M', Matrix.submatrix_apply]
      refine Fintype.sum_equiv f _ _ fun σ ↦ ?_
      refine Fintype.prod_equiv e _ _ fun i ↦ ?_
      simp [f, Equiv.permCongr_apply]
    have hdet2 :
        (Matrix.of fun i j ↦ (M' i j) ^ (-2 : ℤ)).det =
          (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).det := by
      have hsub :
          (Matrix.of fun i j ↦ (M' i j) ^ (-2 : ℤ)) =
            (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).submatrix e e := rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    have hdet1 :
        (Matrix.of fun i j ↦ (M' i j) ^ (-1 : ℤ)).det =
          (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).det := by
      have hsub :
          (Matrix.of fun i j ↦ (M' i j) ^ (-1 : ℤ)) =
            (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).submatrix e e := rfl
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rwa [hdet2, hdet1, hperm_sub] at hfin
  clear hrank hne
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hc0 | hcpos
  · have : IsEmpty (Fin (Fintype.card ι)) := ⟨fun i ↦ absurd i.2 (by omega)⟩
    simp [Matrix.det_isEmpty, Matrix.permanent_isEmpty]
  · obtain ⟨u, w, v, x, hdecomp⟩ := exists_vecMulVec_add_vecMulVec_of_rank_le_two hrank'
    let i₀ : Fin (Fintype.card ι) := ⟨0, hcpos⟩
    have huw : ∀ i, u i ≠ 0 ∨ w i ≠ 0 := fun i ↦ by
      by_contra h
      push Not at h
      have h0 := congrArg (fun N : Matrix _ _ F ↦ N i i₀) hdecomp
      simp only [Matrix.add_apply, vecMulVec_apply, h.1, h.2, zero_mul, add_zero] at h0
      exact hne' i i₀ h0
    have hvx : ∀ j, v j ≠ 0 ∨ x j ≠ 0 := fun j ↦ by
      by_contra h
      push Not at h
      have h0 := congrArg (fun N : Matrix _ _ F ↦ N i₀ j) hdecomp
      simp only [Matrix.add_apply, vecMulVec_apply, h.1, h.2, mul_zero, add_zero] at h0
      exact hne' i₀ j h0
    let bad : Finset F :=
      (Finset.univ.filter (fun i ↦ u i ≠ 0)).image (fun i ↦ -w i / u i) ∪
      (Finset.univ.filter (fun j ↦ x j ≠ 0)).image (fun j ↦ v j / x j)
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
    let w' : Fin (Fintype.card ι) → F := fun i ↦ s * u i + w i
    let v' : Fin (Fintype.card ι) → F := fun j ↦ v j - s * x j
    have hw'_ne : ∀ i, w' i ≠ 0 := fun i ↦ by
      by_cases hui : u i = 0
      · have hwi : w i ≠ 0 := (huw i).resolve_left (not_not.mpr hui)
        simpa [w', hui] using hwi
      · intro h0
        have hs_mem : s ∈ bad := by
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hui⟩
          · exact (eq_div_of_mul_eq hui (eq_neg_of_add_eq_zero_left h0)).symm
        exact hs hs_mem
    have hv'_ne : ∀ j, v' j ≠ 0 := fun j ↦ by
      by_cases hxj : x j = 0
      · have hvj : v j ≠ 0 := (hvx j).resolve_right (not_not.mpr hxj)
        simpa [v', hxj] using hvj
      · intro h0
        have hs_mem : s ∈ bad := by
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, ?_⟩)
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩
          · exact (eq_div_of_mul_eq hxj (sub_eq_zero.mp h0).symm).symm
        exact hs hs_mem
    let a : Fin (Fintype.card ι) → F := fun i ↦ u i / w' i
    let b : Fin (Fintype.card ι) → F := fun j ↦ x j / v' j
    have hM'_eq : ∀ i j, M' i j = w' i * v' j * (a i + b j) := fun i j ↦ by
      have hij := congrArg (fun N : Matrix _ _ F ↦ N i j) hdecomp
      simp only [Matrix.add_apply, vecMulVec_apply] at hij
      rw [hij]
      have hwi : w' i ≠ 0 := hw'_ne i
      have hvj : v' j ≠ 0 := hv'_ne j
      dsimp [a, b]
      field_simp
      dsimp [w', v']
      ring
    have hab : ∀ i j, a i + b j ≠ 0 := fun i j h0 ↦ by
      have hM0 := hM'_eq i j
      rw [h0, mul_zero] at hM0
      exact hne' i j hM0
    let B : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F :=
      Matrix.of fun i j ↦ ((a i + b j) ^ 2)⁻¹
    let C : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) F :=
      Matrix.of fun i j ↦ (a i + b j)⁻¹
    have hscale2 :
        (Matrix.of fun i j ↦ (M' i j) ^ (-2 : ℤ)) =
          Matrix.of fun i j ↦
            ((w' i) ^ 2)⁻¹ * (Matrix.of fun r c ↦ ((v' c) ^ 2)⁻¹ * B r c) i j := by
      ext i j
      have hwi : w' i ≠ 0 := hw'_ne i
      have hvj : v' j ≠ 0 := hv'_ne j
      have habij : a i + b j ≠ 0 := hab i j
      simp only [Matrix.of_apply, hM'_eq, B]
      rw [show (-2 : ℤ) = Int.negSucc 1 by rfl, zpow_negSucc]
      field_simp
      ring
    have hscale1 :
        (Matrix.of fun i j ↦ (M' i j) ^ (-1 : ℤ)) =
          Matrix.of fun i j ↦ (w' i)⁻¹ * (Matrix.of fun r c ↦ (v' c)⁻¹ * C r c) i j := by
      ext i j
      have hwi : w' i ≠ 0 := hw'_ne i
      have hvj : v' j ≠ 0 := hv'_ne j
      have habij : a i + b j ≠ 0 := hab i j
      simp only [Matrix.of_apply, hM'_eq, C]
      field_simp
    rw [hscale2, Matrix.det_mul_column, Matrix.det_mul_row,
      hscale1, Matrix.det_mul_column, Matrix.det_mul_row,
      Matrix.permanent_mul_column, Matrix.permanent_mul_row,
      det_cauchyNegTwo_eq_det_mul_permanent a b hab]
    have hw : ∏ i, ((w' i) ^ 2)⁻¹ = (∏ i, (w' i)⁻¹) * (∏ i, (w' i)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← inv_pow, sq]
    have hv : ∏ j, ((v' j) ^ 2)⁻¹ = (∏ j, (v' j)⁻¹) * (∏ j, (v' j)⁻¹) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← inv_pow, sq]
    change (∏ i, ((w' i) ^ 2)⁻¹) * ((∏ j, ((v' j) ^ 2)⁻¹) * (C.det * C.permanent)) =
      (∏ i, (w' i)⁻¹) * ((∏ j, (v' j)⁻¹) * C.det) *
        ((∏ i, (w' i)⁻¹) * ((∏ j, (v' j)⁻¹) * C.permanent))
    calc
      (∏ i, ((w' i) ^ 2)⁻¹) * ((∏ j, ((v' j) ^ 2)⁻¹) * (C.det * C.permanent))
        = (∏ i, ((w' i) ^ 2)⁻¹) * (∏ j, ((v' j) ^ 2)⁻¹) * (C.det * C.permanent) := by ring
      _ = ((∏ i, (w' i)⁻¹) * (∏ i, (w' i)⁻¹)) * ((∏ j, (v' j)⁻¹) * (∏ j, (v' j)⁻¹)) *
            (C.det * C.permanent) := by rw [hw, hv]
      _ = (∏ i, (w' i)⁻¹) * ((∏ j, (v' j)⁻¹) * C.det) *
            ((∏ i, (w' i)⁻¹) * ((∏ j, (v' j)⁻¹) * C.permanent)) := by ring

end CarlitzLevine

/-! ### 5. Non-Vacuity Witnesses and Sharpness Counterexamples -/

section Witnesses

private lemma permanent_fin_two_aux {R : Type*} [CommSemiring R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_two]
  simp [Matrix.permanent_unique]

private lemma permanent_fin_three_aux {R : Type*} [CommSemiring R]
    (A : Matrix (Fin 3) (Fin 3) R) :
    A.permanent =
      A 0 0 * (A 1 1 * A 2 2 + A 1 2 * A 2 1) +
      A 0 1 * (A 1 0 * A 2 2 + A 1 2 * A 2 0) +
      A 0 2 * (A 1 0 * A 2 1 + A 1 1 * A 2 0) := by
  rw [Matrix.permanent_succ_row_zero, Fin.sum_univ_three]
  simp only [permanent_fin_two_aux, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.succAbove]
  norm_num

/-- Concrete `2 × 2` rational witness satisfying the Carlitz–Levine theorem:
the matrix with rows `(1, 2)` and `(3, 5)` has rank `2` and no zero entries, and
`det M_{-2} = det M_{-1} * per M_{-1}`. -/
theorem det_entrywiseNegTwo_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => 2
        | 1, 0 => 3
        | _, _ => 5
    M.rank = 2 ∧ (∀ i j, M i j ≠ 0) ∧
      (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).det =
        (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).det *
          (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).permanent := by
  intro M
  have hdetM : M.det ≠ 0 := by
    rw [Matrix.det_fin_two]
    norm_num [M]
  have hrank : M.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdetM
  have hne : ∀ i j, M i j ≠ 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨hrank, hne, det_entrywiseNegTwo_eq_det_mul_permanent_of_rank_le_two M hrank.le hne⟩

/-- Concrete `3 × 3` rational witness of exact rank `2` with no zero entries satisfying the
Carlitz–Levine theorem. -/
theorem det_entrywiseNegTwo_fin_three_rank_two_witness :
    let M : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦ (i.1 + j.1 + 1 : ℚ)
    M.rank = 2 ∧ (∀ i j, M i j ≠ 0) ∧
      (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).det =
        (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).det *
          (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).permanent := by
  intro M
  have hne : ∀ i j, M i j ≠ 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  have hrank_le : M.rank ≤ 2 := by
    rw [rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun (i : Fin 3) (k : Fin 2) ↦ if k.1 = 0 then (i.1 + 1 : ℚ) else 1,
      Matrix.of fun (k : Fin 2) (j : Fin 3) ↦ if k.1 = 0 then 1 else (j.1 : ℚ), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply]
  have hrank_ge : 2 ≤ M.rank := by
    let f : Fin 2 → Fin 3 := Fin.castLE (by decide : 2 ≤ 3)
    have hsub : (M.submatrix f f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [M, f]
    have h2 : (M.submatrix f f).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hsub
    rw [← h2]
    exact Matrix.rank_submatrix_le M f f
  have hrank : M.rank = 2 := le_antisymm hrank_le hrank_ge
  exact ⟨hrank, hne, det_entrywiseNegTwo_eq_det_mul_permanent_of_rank_le_two M hrank_le hne⟩

/-- Sharpness counterexample for the rank-`≤ 2` hypothesis: for the rank-`3` matrix with rows
`(1, 1, 1)`, `(1, 2, 3)`, and `(1, 3, 6)` and no zero entries,
`det M_{-2} ≠ det M_{-1} * per M_{-1}`. -/
theorem not_det_entrywiseNegTwo_rank_three_sharpness :
    let M : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, _ => 1
        | 1, 0 => 1
        | 1, 1 => 2
        | 1, _ => 3
        | _, 0 => 1
        | _, 1 => 3
        | _, _ => 6
    M.rank = 3 ∧ (∀ i j, M i j ≠ 0) ∧
      (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).det ≠
        (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).det *
          (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).permanent := by
  intro M
  have hdetM : M.det ≠ 0 := by
    rw [Matrix.det_fin_three]
    norm_num [M]
  have hrank : M.rank = 3 := by simpa using Matrix.rank_of_det_ne_zero hdetM
  have hne : ∀ i j, M i j ≠ 0 := fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [M]
  refine ⟨hrank, hne, ?_⟩
  rw [Matrix.det_fin_three, Matrix.det_fin_three, permanent_fin_three_aux]
  norm_num [M]

/-- Sharpness counterexample for the no-zero-entries hypothesis (under Lean's totalized `0⁻¹ = 0`):
the `3 × 3` rank-`2` matrix with rows `(0, 1, 1)`, `(1, 1, 2)`, and `(1, 2, 3)` satisfies
`det M_{-2} = -11/18 ≠ -7/9 = det M_{-1} * per M_{-1}`. -/
theorem not_det_entrywiseNegTwo_zero_entry_sharpness :
    let M : Matrix (Fin 3) (Fin 3) ℚ :=
      Matrix.of fun i j ↦
        match i.1, j.1 with
        | 0, 0 => 0
        | 0, _ => 1
        | 1, 0 => 1
        | 1, 1 => 1
        | 1, _ => 2
        | _, 0 => 1
        | _, 1 => 2
        | _, _ => 3
    M.rank = 2 ∧
      (Matrix.of fun i j ↦ (M i j) ^ (-2 : ℤ)).det ≠
        (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).det *
          (Matrix.of fun i j ↦ (M i j) ^ (-1 : ℤ)).permanent := by
  intro M
  have hrank_le : M.rank ≤ 2 := by
    rw [rank_le_iff_exists_eq_mul]
    refine ⟨Matrix.of fun (i : Fin 3) (k : Fin 2) ↦
        if k.1 = 0 then (if i.1 = 0 then 0 else 1) else (if i.1 = 2 then 2 else 1),
      Matrix.of fun (k : Fin 2) (j : Fin 3) ↦
        if k.1 = 0 then (if j.1 = 1 then 0 else 1) else (if j.1 = 0 then 0 else 1), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, Matrix.mul_apply]
  have hrank_ge : 2 ≤ M.rank := by
    let f : Fin 2 → Fin 3 := Fin.castLE (by decide : 2 ≤ 3)
    have hsub : (M.submatrix f f).det ≠ 0 := by
      rw [Matrix.det_fin_two]
      norm_num [M, f]
    have h2 : (M.submatrix f f).rank = 2 := by
      simpa using Matrix.rank_of_det_ne_zero hsub
    rw [← h2]
    exact Matrix.rank_submatrix_le M f f
  refine ⟨le_antisymm hrank_le hrank_ge, ?_⟩
  rw [Matrix.det_fin_three, Matrix.det_fin_three, permanent_fin_three_aux]
  norm_num [M]

end Witnesses

end Matrix
