module

public import PaperLib.Analysis.Matrix.SymmVec
public import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant
public import PaperLib.NumericalAnalysis.LinearAlgebra.InPlaceLU
public import TauCeti.LinearAlgebra.Matrix.Triangular

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Matrix Volume, Singular-Value Perturbation, Entry Max Norm, and Triangular Inverse Bounds

This module develops four reusable components for numerical linear algebra in `namespace Matrix`:

1. **Weyl, Eckart–Young, submatrix interlacing, and product singular-value bounds**: rank-vanishing,
   Weyl additive and Lipschitz bounds, Eckart–Young `IsLeast` characterization via `truncatedSVD`,
   injective submatrix contraction, codimension-one row/column interlacing via `Fin.succAbove`,
   product bounds, and Gram squaring $\sigma_i(A^{\top} A) = \sigma_i(A A^{\top}) = \sigma_i(A)^2$.
2. **Matrix volume (`Matrix.matrixVolume`)**: $\mathrm{vol}(A) = \prod_{j < \min(m, n)} \sigma_j(A)$
   with invariance, rank/determinant, tall Gram, submatrix, and Cauchy–Binet volume bounds.
3. **Entry max norm comparisons & Faddeev–Faddeeva bounds**: re-exporting `Matrix.entryMaxNorm` and
   its core norm API from `PaperLib.Analysis.Matrix.SymmVec`, adding `Finset.fold`, submatrix,
   $D_1(A) = \|A\|_{\max}$, spectral/Frobenius comparisons, and Faddeev–Faddeeva exponential
   entrywise and Frobenius bounds $\|U^{-1}\|_{\mathrm{F}}^2 \le (4^k + 6k - 1)/9 \le 4^k$.
4. **Non-vacuity and sharpness witnesses**: `Fin 2`, `Fin 3 × Fin 2`, and `Fin 3` witnesses for
   `matrixVolume`, Cauchy–Binet strict drop, `entryMaxNorm` vs. spectral norm, and Faddeev–Faddeeva.

## Main declarations

* `Matrix.matrixSingularValue_eq_zero_of_rank_le`, `Matrix.matrixSingularValue_add_index_le`,
  `Matrix.matrixSingularValue_add_le`, `Matrix.abs_matrixSingularValue_sub_le`,
  `Matrix.matrixSingularValue_le_matrixSingularValue_sub_of_rank_le`,
  `Matrix.eckartYoung_isLeast_l2OpNorm_sub`, `Matrix.matrixSingularValue_submatrix_cols_le`,
  `Matrix.matrixSingularValue_submatrix_le`, `Matrix.matrixSingularValue_succ_le_submatrix_dropCol`,
  `Matrix.matrixSingularValue_succ_le_submatrix_dropRow`,
  `Matrix.matrixSingularValue_mul_le_l2OpNorm_left`,
  `Matrix.matrixSingularValue_mul_le_l2OpNorm_right`,
  `Matrix.matrixSingularValue_mul_add_index_le`, `Matrix.matrixSingularValue_transpose_mul_self`,
  `Matrix.matrixSingularValue_mul_transpose_self`.
* `Matrix.matrixVolume`, `Matrix.matrixVolume_def`, `Matrix.matrixVolume_nonneg`,
  `Matrix.matrixVolume_eq_one_of_min_eq_zero`, `Matrix.matrixVolume_zero`,
  `Matrix.matrixVolume_one`, `Matrix.matrixVolume_transpose`, `Matrix.matrixVolume_submatrix_equiv`,
  `Matrix.matrixVolume_orthogonal_mul`, `Matrix.matrixVolume_mul_orthogonal`,
  `Matrix.matrixVolume_smul`, `Matrix.matrixVolume_pos_iff_rank`, `Matrix.matrixVolume_eq_zero_iff`,
  `Matrix.matrixVolume_eq_abs_det`, `Matrix.matrixVolume_transpose_mul_self`,
  `Matrix.matrixVolume_sq_eq_det_transpose_mul_self`, `Matrix.matrixVolume_submatrix_le`,
  `Matrix.matrixVolume_transpose_mul_le`.
* `Matrix.entryMaxNorm` (from `PaperLib.Analysis.Matrix.SymmVec`),
  `Matrix.entryMaxNorm_eq_fold_max`, `Matrix.entryMaxNorm_submatrix_le`,
  `Matrix.entryMaxNorm_eq_maxSubdet_one`, `Matrix.entryMaxNorm_le_l2OpNorm`,
  `Matrix.frobenius_norm_sq_le_card_mul_entryMaxNorm_sq`,
  `Matrix.l2OpNorm_le_sqrt_mul_entryMaxNorm`, `Matrix.abs_inv_apply_le_of_isUpperUnitriangular`,
  `Matrix.sum_sq_inv_le_of_isUpperUnitriangular`,
  `Matrix.sum_sq_inv_le_four_pow_of_isUpperUnitriangular`,
  `Matrix.abs_inv_apply_le_of_isUnitLowerTriangular`,
  `Matrix.sum_sq_inv_le_of_isUnitLowerTriangular`,
  `Matrix.sum_sq_inv_le_four_pow_of_isUnitLowerTriangular`.
* `Matrix.matrixVolume_witness_fin_two`, `Matrix.matrixVolume_transpose_mul_strict_witness`,
  `Matrix.entryMaxNorm_l2OpNorm_witness_fin_two`, `Matrix.faddeev_faddeeva_sharp_fin_three`,
  `Matrix.faddeev_faddeeva_offDiag_gt_one_witness_fin_three`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Weyl, Eckart–Young, Submatrix Interlacing, and Product Singular-Value Bounds -/

section SingularValueCalculus

private lemma toCLM_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    (toEuclideanLin (A + B)).toContinuousLinearMap =
      (toEuclideanLin A).toContinuousLinearMap + (toEuclideanLin B).toContinuousLinearMap := by
  ext x i; simp [toEuclideanLin, toLpLin_apply]

private lemma toCLM_mul {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) :
    (toEuclideanLin (A * B)).toContinuousLinearMap =
      (toEuclideanLin A).toContinuousLinearMap.comp (toEuclideanLin B).toContinuousLinearMap := by
  ext x i; simp [toEuclideanLin, toLpLin_apply, mulVec_mulVec]

private lemma matrixSingularValue_eq_clm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    matrixSingularValue A i = ((toEuclideanLin A).toContinuousLinearMap.singularValue i : ℝ) := by
  rw [matrixSingularValue_eq_singularValues,
    ContinuousLinearMap.singularValue_eq_linearMap_singularValues]
  rfl

/-- If `A.rank ≤ i`, then the `i`-th singular value `matrixSingularValue A i` vanishes. -/
theorem matrixSingularValue_eq_zero_of_rank_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {i : ℕ} (hi : A.rank ≤ i) : matrixSingularValue A i = 0 := by
  rw [matrixSingularValue_eq_singularValues,
    LinearMap.singularValues_eq_zero_iff_le_finrank_range,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin A]
  exact hi

/-- **Weyl mixed-index additive singular-value inequality**:
`matrixSingularValue (A + B) (i + j) ≤ matrixSingularValue A i + matrixSingularValue B j`. -/
theorem matrixSingularValue_add_index_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (i j : ℕ) :
    matrixSingularValue (A + B) (i + j) ≤
      matrixSingularValue A i + matrixSingularValue B j := by
  rw [matrixSingularValue_eq_clm, matrixSingularValue_eq_clm, matrixSingularValue_eq_clm,
    toCLM_add]
  exact_mod_cast ContinuousLinearMap.singularValue_add_index_le
    (toEuclideanLin A).toContinuousLinearMap (toEuclideanLin B).toContinuousLinearMap i j

/-- **Additive spectral-norm perturbation bound for singular values**:
`matrixSingularValue (A + B) i ≤ matrixSingularValue A i + ‖CLM B‖`. -/
theorem matrixSingularValue_add_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    matrixSingularValue (A + B) i ≤
      matrixSingularValue A i + ‖(toEuclideanLin B).toContinuousLinearMap‖ := by
  simpa only [add_zero, matrixSingularValue_zero_eq_l2_opNorm] using
    matrixSingularValue_add_index_le A B i 0

/-- **Weyl Lipschitz bound for matrix singular values**:
`|matrixSingularValue A i - matrixSingularValue B i| ≤ ‖CLM (A - B)‖`. -/
theorem abs_matrixSingularValue_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    |matrixSingularValue A i - matrixSingularValue B i| ≤
      ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ := by
  rw [matrixSingularValue_eq_singularValues, matrixSingularValue_eq_singularValues]
  simpa only [map_sub] using
    LinearMap.abs_singularValues_sub_singularValues_le (toEuclideanLin A) (toEuclideanLin B) i

/-- **Weyl low-rank perturbation lower bound**: if `B.rank ≤ k`, then
`matrixSingularValue A (k + j) ≤ matrixSingularValue (A - B) j`. -/
theorem matrixSingularValue_le_matrixSingularValue_sub_of_rank_le {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.rank ≤ k) (j : ℕ) :
    matrixSingularValue A (k + j) ≤ matrixSingularValue (A - B) j := by
  have h := matrixSingularValue_add_index_le (A - B) B j k
  rw [sub_add_cancel, add_comm j k, matrixSingularValue_eq_zero_of_rank_le B hB, add_zero] at h
  exact h

/-- **Eckart–Young variational spectral theorem**: `matrixSingularValue A k` is the least
Euclidean operator-norm distance from `A` to matrices of rank at most `k`. -/
theorem eckartYoung_isLeast_l2OpNorm_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    IsLeast
      {r : ℝ | ∃ B : Matrix (Fin m) (Fin n) ℝ,
        B.rank ≤ k ∧ ‖(toEuclideanLin (A - B)).toContinuousLinearMap‖ = r}
      (matrixSingularValue A k) := by
  open scoped Matrix.Norms.L2Operator in
  refine ⟨⟨A.truncatedSVD k, A.rank_truncatedSVD_le k, ?_⟩, ?_⟩
  · change ‖A - A.truncatedSVD k‖ = matrixSingularValue A k
    rw [A.l2_opNorm_sub_truncatedSVD k, matrixSingularValue_eq_singularValues]
  · rintro r ⟨B, hBrank, rfl⟩
    rw [matrixSingularValue_eq_singularValues]
    exact singularValues_le_l2_opNorm_self_sub_of_rank_le A hBrank

/-- Extracting an injective subset of columns cannot increase any singular value. -/
theorem matrixSingularValue_submatrix_cols_le {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {g : Fin q → Fin n} (hg : Function.Injective g) (i : ℕ) :
    matrixSingularValue (A.submatrix id g) i ≤ matrixSingularValue A i := by
  rw [← matrixSingularValue_transpose (A.submatrix id g), transpose_submatrix,
    ← matrixSingularValue_transpose A]
  exact matrixSingularValue_submatrix_rows_le Aᵀ hg i

/-- Extracting injective row and column submatrices cannot increase any singular value. -/
theorem matrixSingularValue_submatrix_le {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : Fin p → Fin m} {g : Fin q → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) (i : ℕ) :
    matrixSingularValue (A.submatrix f g) i ≤ matrixSingularValue A i := by
  have h : A.submatrix f g = (A.submatrix f id).submatrix id g := by ext a b; rfl
  rw [h]
  exact (matrixSingularValue_submatrix_cols_le (A.submatrix f id) hg i).trans
    (matrixSingularValue_submatrix_rows_le A hf i)

/-- **Codimension-one column interlacing**: deleting column `c` yields
`matrixSingularValue A (j + 1) ≤ matrixSingularValue (A.submatrix id (Fin.succAbove c)) j`. -/
theorem matrixSingularValue_succ_le_submatrix_dropCol {m n : ℕ}
    (A : Matrix (Fin m) (Fin (n + 1)) ℝ) (c : Fin (n + 1)) (j : ℕ) :
    matrixSingularValue A (j + 1) ≤ matrixSingularValue (A.submatrix id (Fin.succAbove c)) j := by
  let B : Matrix (Fin m) (Fin n) ℝ := A.submatrix id (Fin.succAbove c)
  let A₀ : Matrix (Fin m) (Fin (n + 1)) ℝ := Matrix.of fun i k ↦ if k = c then 0 else A i k
  let R : Matrix (Fin m) (Fin (n + 1)) ℝ := Matrix.of fun i k ↦ if k = c then A i c else 0
  have hAR : A - R = A₀ := by
    ext i k
    by_cases hk : k = c <;> simp [A₀, R, hk]
  have hR_rank : R.rank ≤ 1 := by
    let L₁ : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ ↦ A i c
    let R₁ : Matrix (Fin 1) (Fin (n + 1)) ℝ := Matrix.of fun _ k ↦ if k = c then 1 else 0
    have hfac : R = L₁ * R₁ := by
      ext i k
      by_cases hk : k = c <;> simp [R, L₁, R₁, Matrix.mul_apply, hk]
    rw [hfac]
    exact (rank_mul_le_right L₁ R₁).trans (by simpa using R₁.rank_le_card_height)
  have hweyl : matrixSingularValue A (j + 1) ≤ matrixSingularValue A₀ j := by
    rw [add_comm j 1, ← hAR]
    exact matrixSingularValue_le_matrixSingularValue_sub_of_rank_le A hR_rank j
  let Q₀ : Matrix (Fin n) (Fin (n + 1)) ℝ :=
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).submatrix (Fin.succAbove c) id
  have hBQ₀ : B * Q₀ = A₀ := by
    ext i k
    simp only [B, Q₀, Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply, A₀, of_apply]
    by_cases hk : k = c
    · rw [hk]
      simp [Fin.succAbove_ne c]
    · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hk
      rw [← hl, Finset.sum_eq_single l]
      · simp
      · intro r _ hr
        simp [(Fin.strictMono_succAbove c).injective.ne hr]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  let Q : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (toEuclideanLin Q₀).toContinuousLinearMap
  have hQ_norm : ‖Q‖₊ ≤ 1 := by
    change ‖Q‖ ≤ 1
    refine ContinuousLinearMap.opNorm_le_bound Q zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hsq : ‖Q x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      have hcoord : ∀ l : Fin n, (Q x).ofLp l = x.ofLp (c.succAbove l) := fun l ↦ by
        simp [Q, Q₀, toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Matrix.one_apply]
      simp_rw [hcoord]
      rw [Fin.sum_univ_succAbove (fun k : Fin (n + 1) ↦ x.ofLp k ^ 2) c]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hA₀_le : matrixSingularValue A₀ j ≤ matrixSingularValue B j := by
    rw [← hBQ₀, matrixSingularValue_eq_clm, matrixSingularValue_eq_clm, toCLM_mul]
    exact_mod_cast (ContinuousLinearMap.singularValue_comp_le_right
      (toEuclideanLin B).toContinuousLinearMap Q j).trans (mul_le_of_le_one_right zero_le hQ_norm)
  exact hweyl.trans hA₀_le

/-- **Codimension-one row interlacing**: deleting row `r` yields
`matrixSingularValue A (j + 1) ≤ matrixSingularValue (A.submatrix (Fin.succAbove r) id) j`. -/
theorem matrixSingularValue_succ_le_submatrix_dropRow {m n : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin n) ℝ) (r : Fin (m + 1)) (j : ℕ) :
    matrixSingularValue A (j + 1) ≤ matrixSingularValue (A.submatrix (Fin.succAbove r) id) j := by
  rw [← matrixSingularValue_transpose A,
    ← matrixSingularValue_transpose (A.submatrix (Fin.succAbove r) id), transpose_submatrix]
  exact matrixSingularValue_succ_le_submatrix_dropCol Aᵀ r j

/-- **Left operator-norm product singular-value bound**:
`matrixSingularValue (A * B) i ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖ * σᵢ(B)`. -/
theorem matrixSingularValue_mul_le_l2OpNorm_left {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) (i : ℕ) :
    matrixSingularValue (A * B) i ≤
      ‖(toEuclideanLin A).toContinuousLinearMap‖ * matrixSingularValue B i := by
  rw [matrixSingularValue_eq_clm, matrixSingularValue_eq_clm, toCLM_mul]
  exact_mod_cast ContinuousLinearMap.singularValue_comp_le_left
    (toEuclideanLin A).toContinuousLinearMap (toEuclideanLin B).toContinuousLinearMap i

/-- **Right operator-norm product singular-value bound**:
`matrixSingularValue (A * B) i ≤ σᵢ(A) * ‖(toEuclideanLin B).toContinuousLinearMap‖`. -/
theorem matrixSingularValue_mul_le_l2OpNorm_right {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) (i : ℕ) :
    matrixSingularValue (A * B) i ≤
      matrixSingularValue A i * ‖(toEuclideanLin B).toContinuousLinearMap‖ := by
  rw [matrixSingularValue_eq_clm, matrixSingularValue_eq_clm, toCLM_mul]
  exact_mod_cast ContinuousLinearMap.singularValue_comp_le_right
    (toEuclideanLin A).toContinuousLinearMap (toEuclideanLin B).toContinuousLinearMap i

/-- **Mixed-index product singular-value bound**:
`matrixSingularValue (A * B) (i + j) ≤ matrixSingularValue A i * matrixSingularValue B j`. -/
theorem matrixSingularValue_mul_add_index_le {m r n : ℕ} (A : Matrix (Fin m) (Fin r) ℝ)
    (B : Matrix (Fin r) (Fin n) ℝ) (i j : ℕ) :
    matrixSingularValue (A * B) (i + j) ≤
      matrixSingularValue A i * matrixSingularValue B j := by
  rw [matrixSingularValue_eq_clm, matrixSingularValue_eq_clm, matrixSingularValue_eq_clm,
    toCLM_mul]
  exact_mod_cast ContinuousLinearMap.singularValue_comp_add_le_mul
    (toEuclideanLin A).toContinuousLinearMap (toEuclideanLin B).toContinuousLinearMap i j

/-- **Gram singular-value squaring**:
`matrixSingularValue (Aᵀ * A) i = matrixSingularValue A i ^ 2`. -/
theorem matrixSingularValue_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    matrixSingularValue (Aᵀ * A) i = matrixSingularValue A i ^ 2 := by
  by_cases hi : i < min m n
  · let D := canonicalFullSVD A
    have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
    rcases hD with ⟨hU, hV, hs, hanti, hA⟩
    let d : Fin n → ℝ := fun j ↦ if hj : j.1 < min m n then D.s ⟨j.1, hj⟩ ^ 2 else 0
    have hd_nn : ∀ j : Fin n, 0 ≤ d j := fun j ↦ by
      dsimp [d]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hd_anti : Antitone d := fun a b hab ↦ by
      dsimp [d]
      by_cases hb : b.1 < min m n
      · have ha : a.1 < min m n := lt_of_le_of_lt hab hb
        simp only [ha, hb, ↓reduceDIte]
        exact pow_le_pow_left₀ (hs _) (hanti (Fin.le_def.mpr hab)) 2
      · simp only [hb, ↓reduceDIte]; split_ifs <;> [exact sq_nonneg _; exact le_rfl]
    have hsig_sq : D.sigmaMatrixᵀ * D.sigmaMatrix = diagonal d := by
      ext a b; rw [Matrix.mul_apply]
      by_cases hab : a = b
      · subst hab
        by_cases ha : a.1 < m
        · have ham : a.1 < min m n := lt_min ha a.2
          rw [Finset.sum_eq_single ⟨a.1, ha⟩]
          · simp only [diagonal_apply_eq, transpose_apply, FullSVD.sigmaMatrix_apply, ↓reduceDIte,
              d, ham, sq]
          · intro r _ hr
            have hne : r.1 ≠ a.1 := fun h ↦ hr (Fin.ext h)
            simp [FullSVD.sigmaMatrix_apply, hne]
          · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
        · have ham : ¬ a.1 < min m n := fun h ↦ ha (lt_of_lt_of_le h (min_le_left m n))
          simp only [diagonal_apply_eq, d, ham, ↓reduceDIte]
          exact Finset.sum_eq_zero fun r _ ↦ by
            have hne : r.1 ≠ a.1 := fun h ↦ ha (h ▸ r.2)
            simp [FullSVD.sigmaMatrix_apply, hne]
      · rw [diagonal_apply_ne d hab]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hra : r.1 = a.1
        · have hrb : r.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hra.symm.trans h))
          simp [FullSVD.sigmaMatrix_apply, hrb]
        · simp [FullSVD.sigmaMatrix_apply, hra]
    have hgram : Aᵀ * A = D.V * diagonal d * D.Vᵀ := by
      rw [hA, FullSVD.eval_def, transpose_mul, transpose_mul, transpose_transpose]
      calc D.V * (D.sigmaMatrixᵀ * D.Uᵀ) * (D.U * D.sigmaMatrix * D.Vᵀ)
          = D.V * (D.sigmaMatrixᵀ * (D.Uᵀ * D.U) * D.sigmaMatrix) * D.Vᵀ := by
            simp only [Matrix.mul_assoc]
        _ = D.V * diagonal d * D.Vᵀ := by
            rw [(mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU, Matrix.mul_one, hsig_sq]
    have hdiag_sv : matrixSingularValue (diagonal d) i =
        d ⟨i, lt_of_lt_of_le hi (min_le_right m n)⟩ := by
      rw [matrixSingularValue_eq_singularValues, toEuclideanLin_eq_toLin_orthonormal]
      have hnorm : ∀ j : Fin n, ‖d j‖ = d j := fun j ↦ Real.norm_of_nonneg (hd_nn j)
      have hanti' : Antitone (fun j : Fin n ↦ ‖d j‖) := by simpa only [hnorm] using hd_anti
      simpa only [Equiv.refl_apply, hnorm] using Matrix.singularValues_toLin_diagonal
        (EuclideanSpace.basisFun (Fin n) ℝ) d (Equiv.refl _) hanti'
        ⟨i, lt_of_lt_of_le hi (min_le_right m n)⟩
    rw [hgram, matrixSingularValue_mul_orthogonal _ (transpose_mem_orthogonalGroup hV),
      matrixSingularValue_orthogonal_mul hV, hdiag_sv]
    dsimp [d]; rw [dite_eq_left hi, (isFullSVD_canonicalFullSVD A).matrixSingularValue_eq ⟨i, hi⟩]
  · push Not at hi
    rw [matrixSingularValue_of_le A hi, zero_pow two_ne_zero]
    have hAmin : A.rank ≤ min m n :=
      le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
    exact matrixSingularValue_eq_zero_of_rank_le (Aᵀ * A)
      ((rank_mul_le_right Aᵀ A).trans (hAmin.trans hi))

/-- **Left Gram singular-value squaring**:
`matrixSingularValue (A * Aᵀ) i = matrixSingularValue A i ^ 2`. -/
theorem matrixSingularValue_mul_transpose_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    matrixSingularValue (A * Aᵀ) i = matrixSingularValue A i ^ 2 := by
  simpa only [transpose_transpose, matrixSingularValue_transpose] using
    matrixSingularValue_transpose_mul_self Aᵀ i

end SingularValueCalculus

/-! ### 2. Matrix Volume (`Matrix.matrixVolume`) -/

section MatrixVolume

/-- The *matrix volume* $\mathrm{vol}(A) = \prod_{j < \min(m, n)} \sigma_j(A)$ of a real
`m × n` matrix `A`, equal to `1` when `min m n = 0` (empty product). -/
def matrixVolume {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∏ j : Fin (min m n), matrixSingularValue A j

/-- Definitional expansion of `Matrix.matrixVolume`. -/
theorem matrixVolume_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixVolume A = ∏ j : Fin (min m n), matrixSingularValue A j :=
  rfl

/-- `Matrix.matrixVolume` is unconditionally nonnegative. -/
theorem matrixVolume_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matrixVolume A :=
  Finset.prod_nonneg fun j _ ↦ matrixSingularValue_nonneg A j

/-- When `min m n = 0` (either dimension is zero), the empty product gives `matrixVolume A = 1`. -/
theorem matrixVolume_eq_one_of_min_eq_zero {m n : ℕ} (h : min m n = 0)
    (A : Matrix (Fin m) (Fin n) ℝ) : matrixVolume A = 1 := by
  rw [matrixVolume_def]
  exact Finset.prod_eq_one fun j _ ↦ False.elim (Nat.not_lt_zero j.1 (by simpa [h] using j.2))

/-- For positive dimensions `[NeZero m] [NeZero n]`, the zero matrix has `matrixVolume 0 = 0`. -/
@[simp, grind =]
theorem matrixVolume_zero {m n : ℕ} [NeZero m] [NeZero n] :
    matrixVolume (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  have hpos : 0 < min m n := lt_min (NeZero.pos m) (NeZero.pos n)
  rw [matrixVolume_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hpos⟩ : Fin (min m n)))
    (matrixSingularValue_zero 0)

/-- Transposition preserves `Matrix.matrixVolume`. -/
@[simp, grind =]
theorem matrixVolume_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixVolume Aᵀ = matrixVolume A := by
  rw [matrixVolume_def, matrixVolume_def, ← (finCongr (min_comm n m)).prod_comp]
  exact Finset.prod_congr rfl fun j _ ↦ matrixSingularValue_transpose A j

/-- Left multiplication by an orthogonal matrix preserves `Matrix.matrixVolume`. -/
theorem matrixVolume_orthogonal_mul {m n : ℕ} {U : Matrix (Fin m) (Fin m) ℝ}
    (hU : U ∈ orthogonalGroup (Fin m) ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixVolume (U * A) = matrixVolume A := by
  rw [matrixVolume_def, matrixVolume_def]
  exact Finset.prod_congr rfl fun j _ ↦ matrixSingularValue_orthogonal_mul hU A j

/-- Right multiplication by an orthogonal matrix preserves `Matrix.matrixVolume`. -/
theorem matrixVolume_mul_orthogonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : V ∈ orthogonalGroup (Fin n) ℝ) :
    matrixVolume (A * V) = matrixVolume A := by
  rw [matrixVolume_def, matrixVolume_def]
  exact Finset.prod_congr rfl fun j _ ↦ matrixSingularValue_mul_orthogonal A hV j

/-- Scaling `A` by `c : ℝ` scales `matrixVolume A` by `|c| ^ min m n`. -/
theorem matrixVolume_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixVolume (c • A) = |c| ^ min m n * matrixVolume A := by
  simp only [matrixVolume_def, matrixSingularValue_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- `matrixVolume A` is strictly positive if and only if `A` has full rank `min m n`. -/
theorem matrixVolume_pos_iff_rank {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 < matrixVolume A ↔ A.rank = min m n := by
  let D := canonicalThinSVD A
  have hD : D.IsOrderedThinSVD A := isOrderedThinSVD_canonicalThinSVD A
  have hsv : ∀ j : Fin (min m n), matrixSingularValue A j.1 = D.s j := fun j ↦ by
    rw [matrixSingularValue_eq_singularValues, hD.singularValues_eq j]
  have hpos_iff : 0 < matrixVolume A ↔ ∀ j : Fin (min m n), 0 < matrixSingularValue A j.1 := by
    rw [matrixVolume_def]
    constructor
    · intro hprod j
      refine lt_of_le_of_ne (matrixSingularValue_nonneg A j.1) fun h0 ↦ ?_
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h0.symm] at hprod
      exact lt_irrefl 0 hprod
    · exact fun hall ↦ Finset.prod_pos fun j _ ↦ hall j
  rw [hpos_iff]
  have hr_le : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  constructor
  · intro hall
    refine le_antisymm hr_le ?_
    by_contra hlt
    push Not at hlt
    have h0 : 0 < D.s ⟨A.rank, hlt⟩ := by
      rw [hD.singularValues_eq ⟨A.rank, hlt⟩, ← matrixSingularValue_eq_singularValues]
      exact hall ⟨A.rank, hlt⟩
    exact lt_irrefl A.rank ((hD.singularValues_pos_iff_lt_rank ⟨A.rank, hlt⟩).mp h0)
  · intro hrank j
    rw [hsv j, hD.singularValues_pos_iff_lt_rank j, hrank]
    exact j.2

/-- `matrixVolume A = 0` if and only if `A` is rank-deficient (`A.rank < min m n`). -/
theorem matrixVolume_eq_zero_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixVolume A = 0 ↔ A.rank < min m n := by
  have hr_le : A.rank ≤ min m n :=
    le_min (by simpa using A.rank_le_card_height) (by simpa using A.rank_le_card_width)
  have hpos := (matrixVolume_pos_iff_rank A).not
  have h0 : ¬ 0 < matrixVolume A ↔ matrixVolume A = 0 :=
    ⟨fun h ↦ le_antisymm (not_lt.mp h) (matrixVolume_nonneg A),
      fun h ↦ by rw [h]; exact lt_irrefl 0⟩
  rw [h0] at hpos; rw [hpos]; omega

/-- For a square real matrix `A : Matrix (Fin p) (Fin p) ℝ`, `matrixVolume A = |A.det|`. -/
theorem matrixVolume_eq_abs_det {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    matrixVolume A = |A.det| := by
  let D := canonicalFullSVD A
  have hD : D.IsFullSVD A := isFullSVD_canonicalFullSVD A
  rcases hD with ⟨hU, hV, hs, _, hA⟩
  let c : Fin p ≃ Fin (min p p) := finCongr (min_self p).symm
  have hsig : D.sigmaMatrix = diagonal (fun j : Fin p ↦ D.s (c j)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [FullSVD.sigmaMatrix_apply, ↓reduceDIte, diagonal_apply_eq, c, finCongr_apply]
      congr 1
    · simp [FullSVD.sigmaMatrix_apply, hij, Fin.val_ne_of_ne hij]
  have hdet : A.det = D.U.det * (∏ j : Fin p, D.s (c j)) * D.Vᵀ.det := by
    rw [hA, FullSVD.eval_def, hsig, det_mul, det_mul, det_diagonal]
  rw [hdet, abs_mul, abs_mul, abs_det_eq_one_of_mem_orthogonalGroup hU,
    abs_det_eq_one_of_mem_orthogonalGroup (transpose_mem_orthogonalGroup hV), one_mul, mul_one,
    abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hs (c j)), matrixVolume_def, ← c.prod_comp]
  exact Finset.prod_congr rfl fun j _ ↦ (isFullSVD_canonicalFullSVD A).matrixSingularValue_eq (c j)

/-- The identity matrix has `matrixVolume 1 = 1`. -/
@[simp, grind =]
theorem matrixVolume_one {p : ℕ} : matrixVolume (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := by
  rw [matrixVolume_eq_abs_det, det_one, abs_one]

/-- Extracting injective row and column submatrices bounds `matrixVolume (A.submatrix f g)` by
the product of the top `min p q` singular values of `A`. -/
theorem matrixVolume_submatrix_le {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {f : Fin p → Fin m} {g : Fin q → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    matrixVolume (A.submatrix f g) ≤ ∏ j : Fin (min p q), matrixSingularValue A j := by
  rw [matrixVolume_def]
  exact Finset.prod_le_prod₀ (fun j _ ↦ matrixSingularValue_nonneg _ j)
    fun j _ ↦ matrixSingularValue_submatrix_le A hf hg j

/-- Reindexing rows and columns by equivalences preserves `Matrix.matrixVolume`. -/
@[simp, grind =]
theorem matrixVolume_submatrix_equiv {m n p q : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (e₁ : Fin p ≃ Fin m) (e₂ : Fin q ≃ Fin n) :
    matrixVolume (A.submatrix e₁ e₂) = matrixVolume A := by
  have hp : p = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e₁
  have hq : q = n := by simpa only [Fintype.card_fin] using Fintype.card_congr e₂
  subst hp; subst hq
  refine le_antisymm (matrixVolume_submatrix_le A e₁.injective e₂.injective) ?_
  have h : A = (A.submatrix e₁ e₂).submatrix e₁.symm e₂.symm := by ext i j; simp
  conv_lhs => rw [h]
  exact matrixVolume_submatrix_le (A.submatrix e₁ e₂) e₁.symm.injective e₂.symm.injective

/-- For `q ≤ p` and `A : Matrix (Fin p) (Fin q) ℝ`, `matrixVolume (Aᵀ * A) = matrixVolume A ^ 2`. -/
theorem matrixVolume_transpose_mul_self {p q : ℕ} (hqp : q ≤ p) (A : Matrix (Fin p) (Fin q) ℝ) :
    matrixVolume (Aᵀ * A) = matrixVolume A ^ 2 := by
  have hmin1 : min q q = min p q := by rw [min_self, min_eq_right hqp]
  rw [matrixVolume_def, matrixVolume_def, ← (finCongr hmin1).prod_comp, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [finCongr_apply, Fin.val_cast, matrixSingularValue_transpose_mul_self]

/-- **Tall Gram volume-determinant identity**: for `q ≤ p` and `A : Matrix (Fin p) (Fin q) ℝ`,
`matrixVolume A ^ 2 = (Aᵀ * A).det`. -/
theorem matrixVolume_sq_eq_det_transpose_mul_self {p q : ℕ} (hqp : q ≤ p)
    (A : Matrix (Fin p) (Fin q) ℝ) :
    matrixVolume A ^ 2 = (Aᵀ * A).det := by
  have hdet_nn : 0 ≤ (Aᵀ * A).det := by
    rw [det_mul_eq_sum_fin_orderEmb Aᵀ A]
    refine Finset.sum_nonneg fun e _ ↦ ?_
    rw [← transpose_submatrix, det_transpose, ← sq]
    exact sq_nonneg _
  rw [← matrixVolume_transpose_mul_self hqp A, matrixVolume_eq_abs_det, abs_of_nonneg hdet_nn]

/-- **Cauchy–Binet volume submultiplicativity**: for `X Y : Matrix (Fin m) (Fin k) ℝ` with
`k ≤ m`, `matrixVolume (Xᵀ * Y) ≤ matrixVolume X * matrixVolume Y`. -/
theorem matrixVolume_transpose_mul_le {m k : ℕ} (hkm : k ≤ m)
    (X Y : Matrix (Fin m) (Fin k) ℝ) :
    matrixVolume (Xᵀ * Y) ≤ matrixVolume X * matrixVolume Y := by
  have hsq : |(Xᵀ * Y).det| ^ 2 ≤ (matrixVolume X * matrixVolume Y) ^ 2 := by
    rw [sq_abs, mul_pow, matrixVolume_sq_eq_det_transpose_mul_self hkm X,
      matrixVolume_sq_eq_det_transpose_mul_self hkm Y,
      det_mul_eq_sum_fin_orderEmb Xᵀ Y, det_mul_eq_sum_fin_orderEmb Xᵀ X,
      det_mul_eq_sum_fin_orderEmb Yᵀ Y]
    have hcongr : ∀ Z W : Matrix (Fin m) (Fin k) ℝ,
        (∑ e : Fin k ↪o Fin m, (Zᵀ.submatrix id e).det * (W.submatrix e id).det) =
          ∑ e : Fin k ↪o Fin m, (Z.submatrix e id).det * (W.submatrix e id).det := by
      intro Z W
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← transpose_submatrix, det_transpose]
    rw [hcongr X Y, hcongr X X, hcongr Y Y]
    simp_rw [← sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun e : Fin k ↪o Fin m ↦ (X.submatrix e id).det)
      (fun e : Fin k ↪o Fin m ↦ (Y.submatrix e id).det)
  rw [matrixVolume_eq_abs_det]
  exact (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (matrixVolume_nonneg X) (matrixVolume_nonneg Y))).mp hsq

end MatrixVolume

/-! ### 3. Entry Max Norm Comparisons and Faddeev–Faddeeva Triangular Inverse Bounds -/

section EntryMaxNormComparisons

/-- `Finset.fold` presentation of `Matrix.entryMaxNorm` for `[Fintype]` index types. -/
theorem entryMaxNorm_eq_fold_max {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    entryMaxNorm A = Finset.fold max 0 (fun p : m × n ↦ |A p.1 p.2|) Finset.univ := by
  let r := Finset.fold max 0 (fun p : m × n ↦ |A p.1 p.2|) Finset.univ
  have hr : 0 ≤ r ∧ ∀ p : m × n, |A p.1 p.2| ≤ r := by
    have h := (Finset.fold_max_le r).mp le_rfl
    exact ⟨h.1, fun p ↦ h.2 p (Finset.mem_univ _)⟩
  refine le_antisymm ((entryMaxNorm_le_iff A).mpr ⟨hr.1, fun i j ↦ hr.2 (i, j)⟩) ?_
  exact (Finset.fold_max_le (entryMaxNorm A)).mpr
    ⟨entryMaxNorm_nonneg A, fun p _ ↦ abs_entry_le_entryMaxNorm A p.1 p.2⟩

/-- Pulling back a matrix along any row and column maps cannot increase `entryMaxNorm`. -/
theorem entryMaxNorm_submatrix_le {m n p q : Type*} [Finite m] [Finite n] [Finite p] [Finite q]
    (A : Matrix m n ℝ) (f : p → m) (g : q → n) :
    entryMaxNorm (A.submatrix f g) ≤ entryMaxNorm A :=
  (entryMaxNorm_le_iff _).mpr
    ⟨entryMaxNorm_nonneg A, fun i j ↦ abs_entry_le_entryMaxNorm A (f i) (g j)⟩

/-- On `Fin m × Fin n`, `Matrix.entryMaxNorm A` equals the order-`1` maximal subdeterminant
`Matrix.maxSubdet 1 A`. -/
theorem entryMaxNorm_eq_maxSubdet_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    entryMaxNorm A = maxSubdet 1 A := by
  refine le_antisymm ?_ ?_
  · rw [entryMaxNorm_le_iff]
    exact ⟨maxSubdet_nonneg 1 A, fun i j ↦ abs_apply_le_maxSubdet_one A i j⟩
  · rw [maxSubdet_le_iff (entryMaxNorm_nonneg A)]
    intro I J
    rw [det_fin_one, submatrix_apply]
    exact abs_entry_le_entryMaxNorm A (I 0) (J 0)

/-- Every entry modulus is bounded above by the Euclidean spectral operator norm:
`entryMaxNorm A ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖`. -/
theorem entryMaxNorm_le_l2OpNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    entryMaxNorm A ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [entryMaxNorm_le_iff]
  refine ⟨norm_nonneg _, fun i j ↦ ?_⟩
  have h := Matrix.norm_apply_le_l2_opNorm A i j
  rw [Real.norm_eq_abs, l2_opNorm_def] at h
  exact h

/-- Frobenius squared norm bound by entrywise maximum norm:
`∑ i, ∑ j, A i j ^ 2 ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * entryMaxNorm A ^ 2`. -/
theorem frobenius_norm_sq_le_card_mul_entryMaxNorm_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ∑ i : m, ∑ j : n, A i j ^ 2 ≤
      (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * entryMaxNorm A ^ 2 := by
  calc ∑ i : m, ∑ j : n, A i j ^ 2
      ≤ ∑ _ : m, ∑ _ : n, entryMaxNorm A ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_entry_le_entryMaxNorm A i j) 2
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * entryMaxNorm A ^ 2 := by
        simp [mul_assoc]

/-- Spectral operator norm bound by entrywise maximum norm:
`‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ √(|m| * |n|) * entryMaxNorm A`. -/
theorem l2OpNorm_le_sqrt_mul_entryMaxNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤
      Real.sqrt ((Fintype.card m : ℝ) * (Fintype.card n : ℝ)) * entryMaxNorm A := by
  open scoped Matrix.Norms.L2Operator in
  have hop' := (l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).1
  change ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i : m, ∑ j : n, ‖A i j‖ ^ 2) at hop'
  have hop : ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hop'
  refine hop.trans ((Real.sqrt_le_sqrt (frobenius_norm_sq_le_card_mul_entryMaxNorm_sq A)).trans ?_)
  rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_sq (entryMaxNorm_nonneg A)]

end EntryMaxNormComparisons

section FaddeevFaddeeva

private lemma one_add_sum_range_two_pow :
    ∀ m : ℕ, 1 + ∑ t ∈ Finset.range m, (2 : ℝ) ^ t = (2 : ℝ) ^ m
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ, ← add_assoc, one_add_sum_range_two_pow m, pow_succ]; ring

private lemma three_mul_sum_range_four_pow_add_one :
    ∀ k : ℕ, 3 * (∑ t ∈ Finset.range k, (4 : ℝ) ^ t) + 1 = (4 : ℝ) ^ k
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, mul_add, add_right_comm, three_mul_sum_range_four_pow_add_one k,
        pow_succ]; ring

private lemma abs_inv_apply_lt_pow_aux {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U.IsUpperUnitriangular) (hbound : ∀ i j, |U i j| ≤ 1) :
    ∀ d : ℕ, ∀ i j : Fin k, i < j → j.1 - i.1 = d → |U⁻¹ i j| ≤ (2 : ℝ) ^ (d - 1) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hij hd
    have hUinv : U⁻¹.IsUpperUnitriangular := hU.inv
    have hmul : (U * U⁻¹) i j = 0 := by
      rw [mul_nonsing_inv U hU.isUnit_det, Matrix.one_apply_ne hij.ne]
    let S : Finset (Fin k) := Finset.univ.filter fun l : Fin k ↦ i < l ∧ l < j
    have hsplit : (U * U⁻¹) i j =
        U i i * U⁻¹ i j + U i j * U⁻¹ j j + ∑ l ∈ S, U i l * U⁻¹ l j := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩)]
      have hrest : (∑ l ∈ (Finset.univ.erase i).erase j, U i l * U⁻¹ l j) =
          ∑ l ∈ S, U i l * U⁻¹ l j := by
        refine (Finset.sum_subset (fun l hl ↦ ?_) (fun l hl hnot ↦ ?_)).symm
        · have hl' := (Finset.mem_filter.mp hl).2
          exact Finset.mem_erase.mpr ⟨hl'.2.ne, Finset.mem_erase.mpr ⟨hl'.1.ne', Finset.mem_univ _⟩⟩
        · have hne_j : l ≠ j := (Finset.mem_erase.mp hl).1
          have hne_i : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          have hnot' : ¬ (i < l ∧ l < j) :=
            fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rcases lt_or_gt_of_ne hne_i with hli | hil
          · rw [hU.isUpperTriangular hli, zero_mul]
          · have hjl : j < l := lt_of_le_of_ne (not_lt.mp fun h ↦ hnot' ⟨hil, h⟩) hne_j.symm
            rw [hUinv.isUpperTriangular hjl, mul_zero]
      rw [hrest]; ring
    rw [hsplit, hU.apply_diag i, hUinv.apply_diag j, one_mul, mul_one, add_assoc] at hmul
    have hinv_eq : U⁻¹ i j = -(U i j + ∑ l ∈ S, U i l * U⁻¹ l j) := eq_neg_of_add_eq_zero_left hmul
    have hle1 : |U⁻¹ i j| ≤ 1 + ∑ l ∈ S, |U⁻¹ l j| := by
      rw [hinv_eq, abs_neg]
      refine (abs_add_le _ _).trans (add_le_add (hbound i j) ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hbound i l)
    let f : Fin k → ℕ := fun l ↦ j.1 - l.1 - 1
    have hS_le : ∑ l ∈ S, |U⁻¹ l j| ≤ ∑ l ∈ S, (2 : ℝ) ^ (f l) :=
      Finset.sum_le_sum fun l hl ↦ by
        have hl' := (Finset.mem_filter.mp hl).2
        have hijv : i.1 < j.1 := Fin.lt_def.mp hij; have hli : i.1 < l.1 := Fin.lt_def.mp hl'.1
        exact ih (j.1 - l.1) (by omega) l j hl'.2 rfl
    have hfinj : Set.InjOn f (S : Set (Fin k)) := fun l₁ hl₁ l₂ hl₂ heq ↦ by
      have h1 := (Finset.mem_filter.mp hl₁).2; have h2 := (Finset.mem_filter.mp hl₂).2
      dsimp only [f] at heq; exact Fin.ext (by omega)
    have himage_sub : S.image f ⊆ Finset.range (d - 1) := by
      intro t ht; rcases Finset.mem_image.mp ht with ⟨l, hl, rfl⟩
      have hli : i.1 < l.1 := Fin.lt_def.mp (Finset.mem_filter.mp hl).2.1
      have hlj : l.1 < j.1 := Fin.lt_def.mp (Finset.mem_filter.mp hl).2.2
      dsimp only [f]; exact Finset.mem_range.mpr (by omega)
    have hsum_range : ∑ l ∈ S, (2 : ℝ) ^ (f l) ≤ ∑ t ∈ Finset.range (d - 1), (2 : ℝ) ^ t := by
      rw [← Finset.sum_image (f := fun t ↦ (2 : ℝ) ^ t) hfinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himage_sub fun _ _ _ ↦ pow_nonneg zero_le_two _
    exact hle1.trans ((add_le_add_right (hS_le.trans hsum_range) 1).trans_eq
      (one_add_sum_range_two_pow (d - 1)))

/-- **Faddeev–Faddeeva entrywise bound for unit upper-triangular matrices**: if
`U : Matrix (Fin k) (Fin k) ℝ` is upper unitriangular with `∀ i j, |U i j| ≤ 1`, then
`(U⁻¹) i j = 0` for `j < i`, `(U⁻¹) i j = 1` for `i = j`, and
`|(U⁻¹) i j| ≤ 2 ^ (j.1 - i.1 - 1)` for `i < j`. -/
theorem abs_inv_apply_le_of_isUpperUnitriangular {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U.IsUpperUnitriangular) (hbound : ∀ i j, |U i j| ≤ 1) (i j : Fin k) :
    (j < i → U⁻¹ i j = 0) ∧ (i = j → U⁻¹ i j = 1) ∧
      (i < j → |U⁻¹ i j| ≤ (2 : ℝ) ^ (j.1 - i.1 - 1)) :=
  ⟨fun hji ↦ hU.inv.isUpperTriangular hji, fun hij ↦ hij ▸ hU.inv.apply_diag i,
    fun hij ↦ abs_inv_apply_lt_pow_aux hU hbound (j.1 - i.1) i j hij rfl⟩

private lemma sum_sq_upperBound_eq :
    ∀ k : ℕ,
      (∑ i : Fin k, ∑ j : Fin k,
          (if i.1 = j.1 then (1 : ℝ)
            else if i.1 < j.1 then (2 : ℝ) ^ (j.1 - i.1 - 1) else 0) ^ 2) =
        ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9
  | 0 => by norm_num
  | k + 1 => by
      let g : ℕ → ℕ → ℝ := fun i j ↦
        if i = j then 1 else if i < j then (2 : ℝ) ^ (j - i - 1) else 0
      change (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), g i.1 j.1 ^ 2) = _
      rw [Fin.sum_univ_castSucc]
      simp_rw [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [Finset.sum_add_distrib]
      have hlast_row : (∑ j : Fin k, g k j.1 ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [g, j.2.ne', not_lt_of_gt j.2]
      have hdiag : g k k ^ 2 = 1 := by simp [g]
      have hlast_col : (∑ i : Fin k, g i.1 k ^ 2) = ((4 : ℝ) ^ k - 1) / 3 := by
        have hterm : ∀ i : Fin k, g i.1 k ^ 2 = (4 : ℝ) ^ (k - 1 - i.1) := fun i ↦ by
          have hi : i.1 < k := i.2
          simp only [g, hi.ne, hi, ↓reduceIte]
          rw [← pow_mul, show (k - i.1 - 1) * 2 = 2 * (k - 1 - i.1) by omega, pow_mul]
          norm_num
        simp_rw [hterm]
        have hrev : (∑ i : Fin k, (4 : ℝ) ^ (k - 1 - i.1)) = ∑ i : Fin k, (4 : ℝ) ^ i.1 := by
          rw [← Equiv.sum_comp Fin.revPerm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Fin.revPerm_apply, Fin.val_rev]
          congr 1; have hi : i.1 < k := i.2; omega
        rw [hrev, Fin.sum_univ_eq_sum_range (fun t ↦ (4 : ℝ) ^ t)]
        linarith [three_mul_sum_range_four_pow_add_one k]
      have hih := sum_sq_upperBound_eq k
      change (∑ i : Fin k, ∑ j : Fin k, g i.1 j.1 ^ 2) = ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9 at hih
      have hge1 : ∀ n : ℕ, 1 ≤ 4 ^ n + 6 * n := fun n ↦
        le_trans (Nat.one_le_pow n 4 (by decide)) (Nat.le_add_right _ _)
      rw [hih, hlast_col, hlast_row, hdiag, Nat.cast_sub (hge1 k), Nat.cast_sub (hge1 (k + 1))]
      push_cast; rw [pow_succ]; ring

/-- **Faddeev–Faddeeva Frobenius inverse bound for unit upper-triangular matrices**: if
`U : Matrix (Fin k) (Fin k) ℝ` is upper unitriangular with `∀ i j, |U i j| ≤ 1`, then
`∑ i, ∑ j, (U⁻¹ i j) ^ 2 ≤ ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9`. -/
theorem sum_sq_inv_le_of_isUpperUnitriangular {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U.IsUpperUnitriangular) (hbound : ∀ i j, |U i j| ≤ 1) :
    ∑ i : Fin k, ∑ j : Fin k, (U⁻¹ i j) ^ 2 ≤ ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9 := by
  let g : ℕ → ℕ → ℝ := fun i j ↦
    if i = j then 1 else if i < j then (2 : ℝ) ^ (j - i - 1) else 0
  have hle : ∑ i : Fin k, ∑ j : Fin k, (U⁻¹ i j) ^ 2 ≤
      ∑ i : Fin k, ∑ j : Fin k, g i.1 j.1 ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨hlt, heq, hgt⟩ := abs_inv_apply_le_of_isUpperUnitriangular hU hbound i j
    rw [← sq_abs (U⁻¹ i j)]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hijv : i.1 < j.1 := Fin.lt_def.mp hij
      simpa only [g, hijv.ne, hijv, ↓reduceIte] using hgt hij
    · simp only [g, ↓reduceIte, heq rfl, abs_one, le_rfl]
    · have hjiv : j.1 < i.1 := Fin.lt_def.mp hji
      simp only [g, hjiv.ne', not_lt_of_gt hjiv, ↓reduceIte, hlt hji, abs_zero, le_rfl]
  exact hle.trans_eq (sum_sq_upperBound_eq k)

private lemma nat_four_pow_add_six_mul_sub_one_div_le (k : ℕ) :
    ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9 ≤ (4 : ℝ) ^ k := by
  have hge1 : 1 ≤ 4 ^ k + 6 * k :=
    le_trans (Nat.one_le_pow k 4 (by decide)) (Nat.le_add_right _ _)
  have hk4 : k ≤ 4 ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
        have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
        rw [pow_succ]; omega
  have hnat : 6 * k ≤ 8 * 4 ^ k + 1 := by omega
  rw [Nat.cast_sub hge1]
  have hreal : (6 : ℝ) * k ≤ 8 * (4 : ℝ) ^ k + 1 := by exact_mod_cast hnat
  push_cast; linarith

/-- **Exponential Frobenius bound for unit upper-triangular inverses**: if
`U : Matrix (Fin k) (Fin k) ℝ` is upper unitriangular with `∀ i j, |U i j| ≤ 1`, then
`∑ i, ∑ j, (U⁻¹ i j) ^ 2 ≤ (4 : ℝ) ^ k`. -/
theorem sum_sq_inv_le_four_pow_of_isUpperUnitriangular {k : ℕ} {U : Matrix (Fin k) (Fin k) ℝ}
    (hU : U.IsUpperUnitriangular) (hbound : ∀ i j, |U i j| ≤ 1) :
    ∑ i : Fin k, ∑ j : Fin k, (U⁻¹ i j) ^ 2 ≤ (4 : ℝ) ^ k :=
  (sum_sq_inv_le_of_isUpperUnitriangular hU hbound).trans
    (nat_four_pow_add_six_mul_sub_one_div_le k)

private lemma isUpperUnitriangular_transpose_of_isUnitLowerTriangular {k : ℕ}
    {L : Matrix (Fin k) (Fin k) ℝ} (hL : L.IsUnitLowerTriangular) :
    Lᵀ.IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  exact ⟨fun _ _ hij ↦ hL.apply_of_lt hij, fun i ↦ hL.apply_diag i⟩

/-- **Faddeev–Faddeeva entrywise bound for unit lower-triangular matrices**: if
`L : Matrix (Fin k) (Fin k) ℝ` is unit lower triangular with `∀ i j, |L i j| ≤ 1`, then
`(L⁻¹) i j = 0` for `i < j`, `(L⁻¹) i j = 1` for `i = j`, and
`|(L⁻¹) i j| ≤ 2 ^ (i.1 - j.1 - 1)` for `j < i`. -/
theorem abs_inv_apply_le_of_isUnitLowerTriangular {k : ℕ} {L : Matrix (Fin k) (Fin k) ℝ}
    (hL : L.IsUnitLowerTriangular) (hbound : ∀ i j, |L i j| ≤ 1) (i j : Fin k) :
    (i < j → L⁻¹ i j = 0) ∧ (i = j → L⁻¹ i j = 1) ∧
      (j < i → |L⁻¹ i j| ≤ (2 : ℝ) ^ (i.1 - j.1 - 1)) := by
  have hU := abs_inv_apply_le_of_isUpperUnitriangular
    (isUpperUnitriangular_transpose_of_isUnitLowerTriangular hL)
    (fun a b ↦ hbound b a) j i
  have htr : L⁻¹ i j = (Lᵀ)⁻¹ j i := by rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
  rw [htr]
  exact ⟨hU.1, fun hij ↦ hU.2.1 hij.symm, hU.2.2⟩

/-- **Faddeev–Faddeeva Frobenius inverse bound for unit lower-triangular matrices**: if
`L : Matrix (Fin k) (Fin k) ℝ` is unit lower triangular with `∀ i j, |L i j| ≤ 1`, then
`∑ i, ∑ j, (L⁻¹ i j) ^ 2 ≤ ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9`. -/
theorem sum_sq_inv_le_of_isUnitLowerTriangular {k : ℕ} {L : Matrix (Fin k) (Fin k) ℝ}
    (hL : L.IsUnitLowerTriangular) (hbound : ∀ i j, |L i j| ≤ 1) :
    ∑ i : Fin k, ∑ j : Fin k, (L⁻¹ i j) ^ 2 ≤ ((4 ^ k + 6 * k - 1 : ℕ) : ℝ) / 9 := by
  have hsum : ∑ i : Fin k, ∑ j : Fin k, (L⁻¹ i j) ^ 2 =
      ∑ j : Fin k, ∑ i : Fin k, ((Lᵀ)⁻¹ j i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
  rw [hsum]
  exact sum_sq_inv_le_of_isUpperUnitriangular
    (isUpperUnitriangular_transpose_of_isUnitLowerTriangular hL) (fun a b ↦ hbound b a)

/-- **Exponential Frobenius bound for unit lower-triangular inverses**: if
`L : Matrix (Fin k) (Fin k) ℝ` is unit lower triangular with `∀ i j, |L i j| ≤ 1`, then
`∑ i, ∑ j, (L⁻¹ i j) ^ 2 ≤ (4 : ℝ) ^ k`. -/
theorem sum_sq_inv_le_four_pow_of_isUnitLowerTriangular {k : ℕ} {L : Matrix (Fin k) (Fin k) ℝ}
    (hL : L.IsUnitLowerTriangular) (hbound : ∀ i j, |L i j| ≤ 1) :
    ∑ i : Fin k, ∑ j : Fin k, (L⁻¹ i j) ^ 2 ≤ (4 : ℝ) ^ k :=
  (sum_sq_inv_le_of_isUnitLowerTriangular hL hbound).trans
    (nat_four_pow_add_six_mul_sub_one_div_le k)

end FaddeevFaddeeva

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` positive and rank-deficient witnesses for `Matrix.matrixVolume`:
`A₁ = [[2, 1], [0, 3]]` has `rank = 2` and `matrixVolume A₁ = 6 > 0`, whereas nonzero
`A₂ = [[2, 4], [0, 0]]` has `rank < 2` and `matrixVolume A₂ = 0`. -/
theorem matrixVolume_witness_fin_two :
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 1
        else if i = 1 ∧ j = 1 then 3 else 0
    let A₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 0 ∧ j = 1 then 4 else 0
    A₁.rank = 2 ∧ matrixVolume A₁ = 6 ∧ 0 < matrixVolume A₁ ∧
      A₂ ≠ 0 ∧ A₂.rank < 2 ∧ matrixVolume A₂ = 0 := by
  intro A₁ A₂
  have hvol₁ : matrixVolume A₁ = 6 := by
    rw [matrixVolume_eq_abs_det, det_fin_two]; norm_num [A₁]
  have hpos₁ : 0 < matrixVolume A₁ := by linarith
  have hrank₁ : A₁.rank = 2 := by simpa using (matrixVolume_pos_iff_rank A₁).mp hpos₁
  have hA₂_ne : A₂ ≠ 0 := fun h ↦ by simpa [A₂] using congrFun (congrFun h 0) 0
  have hvol₂ : matrixVolume A₂ = 0 := by
    rw [matrixVolume_eq_abs_det, det_fin_two]; norm_num [A₂]
  have hrank₂ : A₂.rank < 2 := by simpa using (matrixVolume_eq_zero_iff A₂).mp hvol₂
  exact ⟨hrank₁, hvol₁, hpos₁, hA₂_ne, hrank₂, hvol₂⟩

/-- Concrete tall `3 × 2` strict submultiplicativity witness for `matrixVolume_transpose_mul_le`:
for standard coordinate embeddings `X = [e₀, e₁]` and `Y = [e₀, e₂]` in `M_{3 × 2}(ℝ)`,
`matrixVolume X = 1` and `matrixVolume Y = 1`, while `matrixVolume (Xᵀ * Y) = 0 < 1`. -/
theorem matrixVolume_transpose_mul_strict_witness :
    let X : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
    let Y : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then 1 else 0
    matrixVolume X = 1 ∧ matrixVolume Y = 1 ∧
      matrixVolume (Xᵀ * Y) = 0 ∧ matrixVolume (Xᵀ * Y) < matrixVolume X * matrixVolume Y := by
  intro X Y
  have hX_gram : Xᵀ * X = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [X, Matrix.mul_apply, Fin.sum_univ_three]
  have hY_gram : Yᵀ * Y = 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hvolX : matrixVolume X = 1 := by
    have hsq := matrixVolume_sq_eq_det_transpose_mul_self (by decide : 2 ≤ 3) X
    rw [hX_gram, det_one] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [matrixVolume_nonneg X])
  have hvolY : matrixVolume Y = 1 := by
    have hsq := matrixVolume_sq_eq_det_transpose_mul_self (by decide : 2 ≤ 3) Y
    rw [hY_gram, det_one] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [matrixVolume_nonneg Y])
  have hXY : Xᵀ * Y = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [X, Y, Matrix.mul_apply, Fin.sum_univ_three]
  have hvolXY : matrixVolume (Xᵀ * Y) = 0 := by
    rw [hXY, matrixVolume_eq_abs_det, det_fin_two]; norm_num
  refine ⟨hvolX, hvolY, hvolXY, ?_⟩
  rw [hvolX, hvolY, hvolXY]; norm_num

/-- Concrete `Fin 2` separation witness for `entryMaxNorm` and `l2OpNorm`: the all-ones matrix
`A` has `entryMaxNorm A = 1 < 2 = ‖CLM A‖` and attains equality in both
`l2OpNorm_le_sqrt_mul_entryMaxNorm` and `frobenius_norm_sq_le_card_mul_entryMaxNorm_sq`. -/
theorem entryMaxNorm_l2OpNorm_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    entryMaxNorm A = 1 ∧ maxSubdet 1 A = 1 ∧
      ‖(toEuclideanLin A).toContinuousLinearMap‖ = 2 ∧
      entryMaxNorm A < ‖(toEuclideanLin A).toContinuousLinearMap‖ ∧
      ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 =
        (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) * entryMaxNorm A ^ 2 := by
  intro A
  have hmax : entryMaxNorm A = 1 := by
    refine le_antisymm ((entryMaxNorm_le_iff A).mpr ⟨zero_le_one, fun _ _ ↦ by simp [A]⟩) ?_
    simpa [A] using abs_entry_le_entryMaxNorm A 0 0
  have hsub : maxSubdet 1 A = 1 := (entryMaxNorm_eq_maxSubdet_one A).symm.trans hmax
  have hle : ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 2 := by
    have h := l2OpNorm_le_sqrt_mul_entryMaxNorm A
    rw [hmax, Fintype.card_fin] at h
    norm_num at h
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h
  have hge : 2 ≤ ‖(toEuclideanLin A).toContinuousLinearMap‖ := by
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have hu_norm : ‖u‖ = Real.sqrt 2 := by rw [EuclideanSpace.norm_eq]; simp [u]
    have hAu_norm : ‖(toEuclideanLin A).toContinuousLinearMap u‖ = 2 * Real.sqrt 2 := by
      have hAu : (toEuclideanLin A).toContinuousLinearMap u =
          WithLp.toLp 2 fun _ ↦ (2 : ℝ) := by
        apply WithLp.ofLp_injective 2; ext i
        simp [A, u, toEuclideanLin, toLpLin_apply, mulVec, dotProduct]
      rw [hAu, EuclideanSpace.norm_eq]
      simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
    have hbound := ContinuousLinearMap.le_opNorm (toEuclideanLin A).toContinuousLinearMap u
    rw [hu_norm, hAu_norm] at hbound
    exact (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr zero_lt_two)).mp hbound
  have hop : ‖(toEuclideanLin A).toContinuousLinearMap‖ = 2 := le_antisymm hle hge
  have hfrob : ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 =
      (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) * entryMaxNorm A ^ 2 := by
    rw [hmax, Fintype.card_fin]; simp [A]
  exact ⟨hmax, hsub, hop, by linarith, hfrob⟩

/-- **Faddeev–Faddeeva `Fin 3` sharpness witness**: `U = [[1, -1, -1], [0, 1, -1], [0, 0, 1]]`
satisfies `∀ i j, |U i j| ≤ 1` and attains `|(U⁻¹) 0 2| = 2` and
`∑ i, ∑ j, (U⁻¹ i j) ^ 2 = 9 = ((4 ^ 3 + 6 * 3 - 1 : ℕ) : ℝ) / 9`. -/
theorem faddeev_faddeeva_sharp_fin_three :
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i < j then -1 else 0
    U.IsUpperUnitriangular ∧ (∀ i j, |U i j| ≤ 1) ∧
      |U⁻¹ 0 2| = (2 : ℝ) ^ (2 - 0 - 1) ∧
      ∑ i : Fin 3, ∑ j : Fin 3, (U⁻¹ i j) ^ 2 = ((4 ^ 3 + 6 * 3 - 1 : ℕ) : ℝ) / 9 := by
  intro U
  have hU : U.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hij ↦ by
      have hlt : j < i := hij; simp [U, hlt.ne', not_lt_of_gt hlt], fun i ↦ by simp [U]⟩
  have hbound : ∀ i j, |U i j| ≤ 1 := fun i j ↦ by dsimp [U]; split_ifs <;> norm_num
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 2 then 2 else if i < j then 1 else 0
  have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_three];
      norm_num
  refine ⟨hU, hbound, ?_, ?_⟩
  · rw [hinv]; norm_num [V]
  · rw [hinv]; simp [V, Fin.sum_univ_three]; norm_num

/-- **Faddeev–Faddeeva `Fin 3` hypothesis-sharpness witness**: violating `|U i j| ≤ 1` on
`U = [[1, -2, -2], [0, 1, -2], [0, 0, 1]]` breaks both the entrywise and Frobenius bounds. -/
theorem faddeev_faddeeva_offDiag_gt_one_witness_fin_three :
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun i j ↦ if i = j then 1 else if i < j then -2 else 0
    U.IsUpperUnitriangular ∧ ¬ (∀ i j, |U i j| ≤ 1) ∧
      (2 : ℝ) ^ (2 - 0 - 1) < |U⁻¹ 0 2| ∧
      ((4 ^ 3 + 6 * 3 - 1 : ℕ) : ℝ) / 9 < ∑ i : Fin 3, ∑ j : Fin 3, (U⁻¹ i j) ^ 2 := by
  intro U
  have hU : U.IsUpperUnitriangular := by
    rw [Matrix.isUpperUnitriangular_def]
    exact ⟨fun i j hij ↦ by
      have hlt : j < i := hij; simp [U, hlt.ne', not_lt_of_gt hlt], fun i ↦ by simp [U]⟩
  have hnot : ¬ (∀ i j, |U i j| ≤ 1) := fun h ↦ by have h01 := h 0 1; norm_num [U] at h01
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 2 then 6 else if i < j then 2 else 0
  have hinv : U⁻¹ = V := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_three];
      norm_num
  refine ⟨hU, hnot, ?_, ?_⟩
  · rw [hinv]; norm_num [V]
  · rw [hinv]; simp [V, Fin.sum_univ_three]; norm_num

end Witnesses

end Matrix
