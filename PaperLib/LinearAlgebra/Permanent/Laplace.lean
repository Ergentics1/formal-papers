/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks
public import CslibFrontier.Foundations.Data.Matrix.Permanent.Relay
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Laplace Expansion and Low-Dimensional Permanent Identities

This module develops row and column Laplace expansion formulas for `Matrix.permanent` over an
arbitrary commutative semiring, row- and column-linearity (`updateRow` / `updateCol`) identities
for the permanent, the `2 × 2` permanent formula, and the `3 × 3` symmetric zero-diagonal
determinant and rank criterion together with non-vacuity and characteristic-two sharpness
witnesses. The base identities `Matrix.permanent_succ_row`, `Matrix.permanent_succ_column_zero`,
`Matrix.permanent_updateRow_add`, and `Matrix.permanent_updateCol_add` are re-exported from
`CslibFrontier.Foundations.Data.Matrix.Permanent.Relay` and
`CslibFrontier.Foundations.Data.Matrix.Permanent.Blocks`.

## Main declarations

* `Matrix.permanent_fin_succ_row_zero`, `Matrix.permanent_succ_row_last`: row Laplace expansion
  for `Matrix.permanent` along row `0` and row `Fin.last n`.
* `Matrix.permanent_succ_column_laplace`, `Matrix.permanent_succ_column_last`: column Laplace
  expansion for `Matrix.permanent` along an arbitrary column `j` and column `Fin.last n`.
* `Matrix.permanent_updateRow_zero`, `Matrix.permanent_updateCol_zero`,
  `Matrix.permanent_updateRow_eq_sum_single`, `Matrix.permanent_updateCol_eq_sum_single`,
  `Matrix.permanent_updateRow_single_eq_sum_filter`, `Matrix.permanent_eq_sum_erase_row`,
  `Matrix.permanent_eq_sum_erase_col`: zero annihilation and `Pi.single` / `Finset.univ.erase`
  Laplace expansion of `Matrix.permanent` over arbitrary finite index types.
* `Matrix.permanent_updateRow_single`, `Matrix.permanent_updateRow_fin_succ`,
  `Matrix.permanent_updateCol_single`, `Matrix.permanent_updateCol_fin_succ`: single-entry and
  `Fin (n + 1)` row/column-replacement formulas for `Matrix.permanent`.
* `Matrix.permanent_fin_two`: explicit `2 × 2` permanent formula
  `A 0 0 * A 1 1 + A 0 1 * A 1 0`.
* `Matrix.det_fin_three_of_isSymm_diag_zero`, `Matrix.det_ne_zero_of_isSymm_diag_zero_fin_three`,
  `Matrix.rank_eq_three_of_isSymm_diag_zero_fin_three`: determinant formula
  `2 * B 0 1 * B 0 2 * B 1 2` and nonvanishing / full-rank `3` criterion for `3 × 3` symmetric
  zero-diagonal matrices when `(2 : K) ≠ 0` and off-diagonal entries are nonzero.
* `Matrix.zmod_three_symm_diag_zero_rank_three`,
  `Matrix.zmod_two_symm_diag_zero_det_zero_rank_lt_three`: non-vacuity witness over `ZMod 3` and
  characteristic-two sharpness witness over `ZMod 2`.
-/

@[expose] public section

namespace Matrix

/-! ### 1. Row and column Laplace expansion for `Matrix.permanent` -/

section Laplace

variable {R : Type*} [CommSemiring R]

private lemma permanent_eq_sum_row {n : Type*} [DecidableEq n] [Fintype n] (A : Matrix n n R) :
    A.permanent = ∑ σ : Equiv.Perm n, ∏ i : n, A i (σ i) := by
  rw [← permanent_transpose, permanent]
  rfl

/-- Laplace expansion of `Matrix.permanent` along row `0`. -/
theorem permanent_fin_succ_row_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent = ∑ j : Fin (n + 1), A 0 j * (A.submatrix Fin.succ j.succAbove).permanent := by
  simpa [Fin.succAbove_zero] using permanent_succ_row A 0

/-- Laplace expansion of `Matrix.permanent` along the last row `Fin.last n`. -/
theorem permanent_succ_row_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent =
      ∑ j : Fin (n + 1), A (Fin.last n) j * (A.submatrix Fin.castSucc j.succAbove).permanent := by
  simpa [Fin.succAbove_last] using permanent_succ_row A (Fin.last n)

/-- Laplace expansion of `Matrix.permanent` along column `j` for an `(n + 1) × (n + 1)` matrix
over any commutative semiring. -/
theorem permanent_succ_column_laplace {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (j : Fin (n + 1)) :
    A.permanent =
      ∑ i : Fin (n + 1), A i j * (A.submatrix i.succAbove j.succAbove).permanent := by
  rw [← permanent_transpose, permanent_succ_row _ j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [transpose_apply, ← permanent_transpose, transpose_submatrix, transpose_transpose]

/-- Laplace expansion of `Matrix.permanent` along the last column `Fin.last n`. -/
theorem permanent_succ_column_last {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A.permanent =
      ∑ i : Fin (n + 1), A i (Fin.last n) * (A.submatrix i.succAbove Fin.castSucc).permanent := by
  simpa [Fin.succAbove_last] using permanent_succ_column_laplace A (Fin.last n)

end Laplace

/-! ### 2. Row and column update linearity for `Matrix.permanent` -/

section UpdateLinearity

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- Replacing row `i` with `0` annihilates `Matrix.permanent`. -/
@[simp]
theorem permanent_updateRow_zero (M : Matrix ι ι R) (i : ι) :
    (M.updateRow i 0).permanent = 0 := by
  simpa using permanent_updateRow_smul M i (0 : R) 0

/-- Replacing column `j` with `0` annihilates `Matrix.permanent`. -/
@[simp]
theorem permanent_updateCol_zero (M : Matrix ι ι R) (j : ι) :
    (M.updateCol j 0).permanent = 0 := by
  simpa using permanent_updateCol_smul M j (0 : R) 0

/-- Replacing row `i` with `v` on any finite type `ι` expands `Matrix.permanent` as the sum over
`j : ι` of `v j * (M.updateRow i (Pi.single j 1)).permanent`. -/
theorem permanent_updateRow_eq_sum_single (M : Matrix ι ι R) (i : ι) (v : ι → R) :
    (M.updateRow i v).permanent =
      ∑ j : ι, v j * (M.updateRow i (Pi.single j 1)).permanent := by
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : R) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ s : Finset ι,
      (M.updateRow i (∑ j ∈ s, v j • Pi.single j (1 : R))).permanent =
        ∑ j ∈ s, v j * (M.updateRow i (Pi.single j 1)).permanent := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, permanent_updateRow_add, permanent_updateRow_smul, ih,
        Finset.sum_insert ha]
  nth_rw 1 [hv]
  exact hlin Finset.univ

/-- Replacing column `j` with `v` on any finite type `ι` expands `Matrix.permanent` as the sum
over `i : ι` of `v i * (M.updateCol j (Pi.single i 1)).permanent`. -/
theorem permanent_updateCol_eq_sum_single (M : Matrix ι ι R) (j : ι) (v : ι → R) :
    (M.updateCol j v).permanent =
      ∑ i : ι, v i * (M.updateCol j (Pi.single i 1)).permanent := by
  rw [← permanent_transpose, ← updateRow_transpose, permanent_updateRow_eq_sum_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← permanent_transpose, updateRow_transpose, transpose_transpose]

/-- For any finite type `ι`, `(M.updateRow i (Pi.single j c)).permanent` equals `c` times the sum
over permutations sending `i` to `j` of the complementary products. -/
theorem permanent_updateRow_single_eq_sum_filter (M : Matrix ι ι R) (i j : ι) (c : R) :
    (M.updateRow i (Pi.single j c)).permanent =
      c * ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ i = j),
        ∏ r ∈ Finset.univ.erase i, M r (σ r) := by
  have hsmul : Pi.single j c = c • Pi.single j (1 : R) := by
    ext k
    simp [Pi.single_apply]
  rw [hsmul, permanent_updateRow_smul, permanent_eq_sum_row]
  congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm ι ↦ σ i = j)
    (fun σ : Equiv.Perm ι ↦ ∏ r : ι, (M.updateRow i (Pi.single j 1)) r (σ r))
  have hzero :
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ¬ σ i = j),
        ∏ r : ι, (M.updateRow i (Pi.single j 1)) r (σ r) = 0 :=
    Finset.sum_eq_zero fun σ hσ ↦ Finset.prod_eq_zero (Finset.mem_univ i) <| by
      rw [updateRow_self, Pi.single_eq_of_ne (Finset.mem_filter.mp hσ).2]
  have h0 :
      (∑ σ : Equiv.Perm ι, ∏ r : ι, (M.updateRow i (Pi.single j 1)) r (σ r)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ i = j),
          ∏ r : ι, (M.updateRow i (Pi.single j 1)) r (σ r) := by
    simpa [hzero] using hsplit.symm
  rw [h0]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), updateRow_self,
    (Finset.mem_filter.mp hσ).2, Pi.single_eq_same, one_mul]
  exact Finset.prod_congr rfl fun r hr ↦ by rw [updateRow_ne (Finset.ne_of_mem_erase hr)]

/-- Row Laplace expansion on any finite type `ι` (in `Finset.univ.erase` permutation form). -/
theorem permanent_eq_sum_erase_row (M : Matrix ι ι R) (i : ι) :
    M.permanent =
      ∑ j : ι, M i j *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ i = j),
          ∏ r ∈ Finset.univ.erase i, M r (σ r) := by
  conv_lhs => rw [← updateRow_eq_self M i, permanent_updateRow_eq_sum_single]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h := permanent_updateRow_single_eq_sum_filter M i j 1
  rw [one_mul] at h
  rw [h]

/-- Column Laplace expansion on any finite type `ι` (in `Finset.univ.erase` permutation form). -/
theorem permanent_eq_sum_erase_col (M : Matrix ι ι R) (j : ι) :
    M.permanent =
      ∑ i : ι, M i j *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ i = j),
          ∏ r ∈ Finset.univ.erase i, M r (σ r) := by
  conv_lhs => rw [← updateCol_eq_self M j, permanent_updateCol_eq_sum_single]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := permanent_updateRow_single_eq_sum_filter Mᵀ j i 1
  rw [one_mul] at h
  rw [← permanent_transpose (M.updateCol j (Pi.single i 1)), ← updateRow_transpose, h]
  simp only [transpose_apply]
  congr 1
  refine Finset.sum_bij' (fun σ _ ↦ σ⁻¹) (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact Equiv.Perm.inv_eq_iff_eq.mpr hσ.symm
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact Equiv.Perm.inv_eq_iff_eq.mpr hσ.symm
  · intro σ _; simp
  · intro σ _; simp
  · intro σ hσ
    have hσij : σ j = i := (Finset.mem_filter.mp hσ).2
    refine Finset.prod_bij' (fun c _ ↦ σ c) (fun r _ ↦ σ⁻¹ r) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc ⊢
      exact fun heq ↦ hc (σ.injective (heq.trans hσij.symm))
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr ⊢
      exact fun heq ↦ hr (by rw [← hσij, ← heq]; simp)
    · intro c _; simp
    · intro r _; simp
    · intro c _; simp

/-- Expanding `Matrix.permanent (M.updateRow i v)` on `Fin (n + 1)` as a linear combination of the
complementary `(i, j)`-minors. -/
theorem permanent_updateRow_fin_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i : Fin (n + 1)) (v : Fin (n + 1) → R) :
    (M.updateRow i v).permanent =
      ∑ j : Fin (n + 1), v j * (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_succ_row _ i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [updateRow_self, submatrix_updateRow_succAbove]

/-- Expanding `Matrix.permanent (M.updateCol j v)` on `Fin (n + 1)` as a linear combination of the
complementary `(i, j)`-minors. -/
theorem permanent_updateCol_fin_succ {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (j : Fin (n + 1)) (v : Fin (n + 1) → R) :
    (M.updateCol j v).permanent =
      ∑ i : Fin (n + 1), v i * (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_succ_column_laplace _ j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [updateCol_self, submatrix_updateCol_succAbove]

/-- Replacing row `i` with `Pi.single j c` evaluates `Matrix.permanent` as `c` times the
`(i, j)`-complementary minor permanent on `Fin (n + 1)`. -/
@[simp]
theorem permanent_updateRow_single {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) (c : R) :
    (M.updateRow i (Pi.single j c)).permanent =
      c * (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [permanent_updateRow_fin_succ, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [Pi.single_eq_of_ne hk]
  · intro hmem
    exact (hmem (Finset.mem_univ j)).elim

/-- Replacing column `j` with `Pi.single i c` evaluates `Matrix.permanent` as `c` times the
`(i, j)`-complementary minor permanent on `Fin (n + 1)`. -/
@[simp]
theorem permanent_updateCol_single {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) (c : R) :
    (M.updateCol j (Pi.single i c)).permanent =
      c * (M.submatrix i.succAbove j.succAbove).permanent := by
  rw [← permanent_transpose, ← updateRow_transpose, permanent_updateRow_single,
    ← permanent_transpose, transpose_submatrix, transpose_transpose]

end UpdateLinearity

/-! ### 3. Low-dimensional identities and `3 × 3` symmetric zero-diagonal criterion -/

section LowDim

/-- Explicit formula for the permanent of a `2 × 2` matrix over any commutative semiring. -/
theorem permanent_fin_two {R : Type*} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    A.permanent = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  simp [permanent_fin_succ_row_zero, Fin.sum_univ_two, Matrix.permanent_unique, Fin.succAbove]

/-- Explicit determinant of a `3 × 3` symmetric matrix with zero diagonal over any commutative
ring: `B.det = 2 * B 0 1 * B 0 2 * B 1 2`. -/
theorem det_fin_three_of_isSymm_diag_zero {R : Type*} [CommRing R]
    (B : Matrix (Fin 3) (Fin 3) R) (hSymm : B.IsSymm) (hdiag : ∀ i, B i i = 0) :
    B.det = 2 * B 0 1 * B 0 2 * B 1 2 := by
  rw [Matrix.det_fin_three, hdiag 0, hdiag 1, hdiag 2, hSymm.apply 1 0, hSymm.apply 2 0,
    hSymm.apply 2 1]
  ring

/-- Over a field `K` with `2 ≠ 0`, a `3 × 3` symmetric matrix with zero diagonal and nonzero
off-diagonal entries has nonzero determinant. -/
theorem det_ne_zero_of_isSymm_diag_zero_fin_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B : Matrix (Fin 3) (Fin 3) K) (hSymm : B.IsSymm) (hdiag : ∀ i, B i i = 0)
    (hoff : ∀ i j, i ≠ j → B i j ≠ 0) :
    B.det ≠ 0 := by
  rw [det_fin_three_of_isSymm_diag_zero B hSymm hdiag]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 (hoff 0 1 (by decide))) (hoff 0 2 (by decide)))
    (hoff 1 2 (by decide))

/-- Over a field `K` with `2 ≠ 0`, a `3 × 3` symmetric matrix with zero diagonal and nonzero
off-diagonal entries has full rank `3`. -/
theorem rank_eq_three_of_isSymm_diag_zero_fin_three {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (B : Matrix (Fin 3) (Fin 3) K) (hSymm : B.IsSymm) (hdiag : ∀ i, B i i = 0)
    (hoff : ∀ i j, i ≠ j → B i j ≠ 0) :
    B.rank = 3 := by
  simpa using Matrix.rank_of_det_ne_zero
    (det_ne_zero_of_isSymm_diag_zero_fin_three h2 B hSymm hdiag hoff)

end LowDim

/-! ### 4. Non-vacuity and characteristic-two sharpness witnesses -/

section Witnesses

private def allOffDiagOnesFinThree (R : Type*) [Zero R] [One R] : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

private lemma allOffDiagOnesFinThree_isSymm {R : Type*} [Zero R] [One R] :
    (allOffDiagOnesFinThree R).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  by_cases hij : i = j
  · simp [allOffDiagOnesFinThree, hij]
  · simp [allOffDiagOnesFinThree, hij, Ne.symm hij]

private lemma allOffDiagOnesFinThree_diag {R : Type*} [Zero R] [One R] (i : Fin 3) :
    allOffDiagOnesFinThree R i i = 0 := by
  simp [allOffDiagOnesFinThree]

private lemma allOffDiagOnesFinThree_offDiag {R : Type*} [Zero R] [One R] [NeZero (1 : R)]
    (i j : Fin 3) (hij : i ≠ j) : allOffDiagOnesFinThree R i j ≠ 0 := by
  simp [allOffDiagOnesFinThree, hij]

/-- Non-vacuity witness over `ZMod 3`: the `3 × 3` hollow all-ones matrix is symmetric with zero
diagonal, nonzero off-diagonal entries, determinant `2 ≠ 0`, and full rank `3`. -/
theorem zmod_three_symm_diag_zero_rank_three :
    let B : Matrix (Fin 3) (Fin 3) (ZMod 3) := Matrix.of fun i j ↦ if i = j then 0 else 1
    B.IsSymm ∧ (∀ i, B i i = 0) ∧ (∀ i j, i ≠ j → B i j ≠ 0) ∧ B.det ≠ 0 ∧ B.rank = 3 := by
  intro B
  have hB : B = allOffDiagOnesFinThree (ZMod 3) := rfl
  have h2 : (2 : ZMod 3) ≠ 0 := by decide
  have hSymm : B.IsSymm := hB ▸ allOffDiagOnesFinThree_isSymm
  have hdiag : ∀ i, B i i = 0 := hB ▸ allOffDiagOnesFinThree_diag
  have hoff : ∀ i j, i ≠ j → B i j ≠ 0 := hB ▸ allOffDiagOnesFinThree_offDiag
  exact ⟨hSymm, hdiag, hoff, det_ne_zero_of_isSymm_diag_zero_fin_three h2 B hSymm hdiag hoff,
    rank_eq_three_of_isSymm_diag_zero_fin_three h2 B hSymm hdiag hoff⟩

/-- Characteristic-two sharpness witness over `ZMod 2`: `2 = 0` in `ZMod 2`, and the `3 × 3`
hollow all-ones matrix is symmetric with zero diagonal and all off-diagonal entries equal to
`1 ≠ 0`, yet has determinant `0` and rank strictly less than `3`. -/
theorem zmod_two_symm_diag_zero_det_zero_rank_lt_three :
    let B : Matrix (Fin 3) (Fin 3) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 0 else 1
    (2 : ZMod 2) = 0 ∧ B.IsSymm ∧ (∀ i, B i i = 0) ∧ (∀ i j, i ≠ j → B i j ≠ 0) ∧
      B.det = 0 ∧ B.rank < 3 := by
  intro B
  have hB : B = allOffDiagOnesFinThree (ZMod 2) := rfl
  have h2 : (2 : ZMod 2) = 0 := by decide
  have hSymm : B.IsSymm := hB ▸ allOffDiagOnesFinThree_isSymm
  have hdiag : ∀ i, B i i = 0 := hB ▸ allOffDiagOnesFinThree_diag
  have hoff : ∀ i j, i ≠ j → B i j ≠ 0 := hB ▸ allOffDiagOnesFinThree_offDiag
  have hdet : B.det = 0 := by
    rw [det_fin_three_of_isSymm_diag_zero B hSymm hdiag, h2]
    ring
  have hlt : B.rank < 3 := by
    refine lt_of_le_of_ne (Matrix.rank_le_width B) ?_
    intro hrank
    have hsurj : B.mulVec.Surjective := by
      rw [Matrix.mulVec_surjective_iff_rank_eq_card]
      simpa using hrank
    have hinj : Function.Injective B.mulVec := by
      change Function.Injective B.mulVecLin
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj
    have hv : B *ᵥ (fun _ : Fin 3 ↦ (1 : ZMod 2)) = 0 := by
      ext i
      fin_cases i <;> decide
    have hzero : (fun _ : Fin 3 ↦ (1 : ZMod 2)) = 0 := hinj (hv.trans (Matrix.mulVec_zero B).symm)
    exact one_ne_zero (congrFun hzero 0)
  exact ⟨h2, hSymm, hdiag, hoff, hdet, hlt⟩

end Witnesses

end Matrix
