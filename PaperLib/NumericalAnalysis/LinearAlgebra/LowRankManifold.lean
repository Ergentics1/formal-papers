module

public import PaperLib.Analysis.Matrix.LowRankTangent
public import PaperLib.NumericalAnalysis.LinearAlgebra.FrobeniusSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning

import PaperLib.Analysis.Matrix.UnitaryOrbit.TraceWeyl
import PaperLib.NumericalAnalysis.LinearAlgebra.MultitermSylvester
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Matrix.HoffmanWielandt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Fixed-Rank Matrix Manifolds, Tangent-Space and Galerkin Projections, and Weyl Perturbation

This module develops Weyl additive singular-value perturbation inequalities for low-rank
truncations, factored rank-`r` truncated singular value decompositions and basis-invariant
orthonormal range projectors, and the geometry of fixed-rank matrix manifolds, intrinsic
(`Matrix.lowRankTangentProj`) and factored (`Matrix.factorTangentProj`) tangent-space projections,
two-sided Petrov–Galerkin projections, and Koch–Lubich dynamical low-rank factor evolution inside
`namespace Matrix`:

1. **Weyl additive singular-value inequalities and low-rank Frobenius perturbation bounds**:
   building on `Matrix.singularValues_le_l2_opNorm_sub_of_rank_le` (`LowRankTangent`),
   `Matrix.singularValues_add_le` (`TraceWeyl`), and `Matrix.truncatedSVD_of_rank_le` /
   `Matrix.frobenius_norm_truncatedSVD_le` (`FrobeniusSVD`), we establish the low-rank Weyl shift
   `σ_{r+j}(Y + E) ≤ σ_j(E)` when `rank(Y) ≤ r`, full-rank reproduction of `Matrix.truncatedSVD`,
   Pythagorean Frobenius splitting, the sharp Frobenius low-rank perturbation bound
   `‖(Y + E) - (Y + E).truncatedSVD r‖_F ≤ ‖E‖_F`, and the explicit rank-count Weyl bound
   `‖(Y + E) - (Y + E).truncatedSVD r‖_F ^ 2 ≤ (min(min(|n|, |m|), K) - r) * ‖E‖_F ^ 2`.
2. **Factored rank-`r` truncated SVD and orthonormal column-range bases (`orthoCols`)**:
   explicit real SVD factors `Matrix.truncatedSVDLeft`, `Matrix.truncatedSVDDiag`, and
   `Matrix.truncatedSVDRight` satisfying `U_r * Σ_r * V_rᵀ = A.truncatedSVD r` with unitary
   columns, orthonormal column-range basis predicate `Matrix.IsOrthonormalRangeBasis` and
   canonical constructor `Matrix.orthoCols`, basis-invariance `Q * Qᵀ = X.rangeProjector`,
   subspace-inclusion fixed-point identities, square orthonormal matrix identities, and Frobenius
   non-expansiveness of symmetric idempotent projectors.
3. **Fixed-rank manifold `lowRankManifold`, `lowRankTangentProj` vs. `factorTangentProj` and
   two-sided Galerkin projections, and Koch–Lubich factor evolution**: `Matrix.lowRankManifold`,
   `Matrix.lowRankClosure`, `Matrix.factorTangentProj`, bridges `colProj A = A.rangeProjector`,
   `rowProj A = (Aᵀ).rangeProjector`, and
   `lowRankTangentProj Y Z = Y.rangeProjector * Z - Y.rangeProjector * Z * (Yᵀ).rangeProjector +
   Z * (Yᵀ).rangeProjector`, factor-to-manifold agreement for `U * S * Vᵀ` with invertible `S`,
   full-rank collapse at `r = min(|m|, |n|)`, manifold density approximation for singular `S`,
   two-sided Galerkin dominance over tangent-space projection, the Koch–Lubich factor evolution
   derivative identity, and concrete `Fin 2` witnesses exhibiting strict Galerkin improvement.

## Main declarations

- `Matrix.singularValues_toEuclideanLin_nonneg`, `Matrix.singularValues_add_le_of_rank_le`,
  `Matrix.truncatedSVD_eq_self_of_min_le`, `Matrix.frobenius_norm_truncatedSVD_sq_add_sub_sq`,
  `Matrix.frobenius_norm_add_sub_truncatedSVD_le`,
  `Matrix.frobenius_norm_add_sub_truncatedSVD_sq_le_sum_singularValues`,
  `Matrix.frobenius_norm_add_sub_truncatedSVD_sq_le_card`.
- `Matrix.truncatedSVDLeft`, `Matrix.truncatedSVDDiag`, `Matrix.truncatedSVDRight`,
  `Matrix.isUnitaryCols_truncatedSVDLeft`, `Matrix.isUnitaryCols_truncatedSVDRight`,
  `Matrix.truncatedSVDLeft_mul_diag_mul_transpose_right`, `Matrix.IsOrthonormalRangeBasis`,
  `Matrix.orthoCols`, `Matrix.isOrthonormalRangeBasis_orthoCols`,
  `Matrix.IsOrthonormalRangeBasis.mul_transpose_eq_rangeProjector`,
  `Matrix.orthoCols_mul_transpose`, `Matrix.rangeProjector_mul_of_range_le`,
  `Matrix.mul_rangeProjector_of_range_transpose_le`, `Matrix.IsUnitaryCols.mul_transpose_self`,
  `Matrix.IsUnitaryCols.range_transpose_mul_mulVecLin_eq`,
  `Matrix.frobenius_norm_mul_le_of_isSymm_idempotent`,
  `Matrix.frobenius_norm_mul_right_le_of_isSymm_idempotent`,
  `Matrix.frobenius_norm_mul_mul_le_of_isSymm_idempotent`.
- `Matrix.lowRankManifold`, `Matrix.lowRankClosure`, `Matrix.factorTangentProj`,
  `Matrix.colProj_eq_rangeProjector`, `Matrix.rowProj_eq_rangeProjector_transpose`,
  `Matrix.lowRankTangentProj_eq_rangeProjector`, `Matrix.sub_factorTangentProj`,
  `Matrix.sub_lowRankTangentProj_eq_complRangeProjector`,
  `Matrix.frobenius_norm_sq_eq_factorTangentProj_add_sub`,
  `Matrix.frobenius_norm_sq_eq_lowRankTangentProj_add_sub`,
  `Matrix.mem_lowRankManifold_of_isUnitaryCols_of_isUnit`,
  `Matrix.lowRankTangentProj_mul_mul_transpose_of_isUnitaryCols_of_isUnit`,
  `Matrix.lowRankTangentProj_eq_self_of_mem_lowRankManifold_min`,
  `Matrix.exists_mem_lowRankManifold_norm_sub_lt_and_lowRankTangentProj_eq`,
  `Matrix.mul_factorTangentProj_mul_eq`, `Matrix.frobenius_norm_sub_twoSidedProj_sq_add_sq_eq`,
  `Matrix.frobenius_norm_sub_twoSidedProj_le_sub_factorTangentProj`,
  `Matrix.hasDerivAt_kochLubich_mul`,
  `Matrix.exists_strict_galerkin_lt_lowRankTangentProj_fin_two`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### 1. Weyl Additive Singular-Value Inequalities & Truncated SVD Perturbation Bounds -/

section WeylAndTruncatedSVD

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Nonnegativity of Euclidean singular values: `0 ≤ (toEuclideanLin A).singularValues i`. -/
theorem singularValues_toEuclideanLin_nonneg (A : Matrix m n 𝕜) (i : ℕ) :
    0 ≤ (toEuclideanLin A).singularValues i :=
  LinearMap.singularValues_nonneg _ i

/-- **Low-rank Weyl singular-value shift.** If `Y.rank ≤ r`, then for every perturbation `E` and
index `j : ℕ`, `(toEuclideanLin (Y + E)).singularValues (r + j) ≤
  (toEuclideanLin E).singularValues j`. -/
theorem singularValues_add_le_of_rank_le {Y : Matrix m n 𝕜} (E : Matrix m n 𝕜) {r : ℕ}
    (hY : Y.rank ≤ r) (j : ℕ) :
    (toEuclideanLin (Y + E)).singularValues (r + j) ≤ (toEuclideanLin E).singularValues j := by
  have hY0 : (toEuclideanLin Y).singularValues r = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact hY
  simpa only [hY0, zero_add] using singularValues_add_le Y E r j

/-- Full-dimension collapse of `Matrix.truncatedSVD`: if
`min (Fintype.card n) (Fintype.card m) ≤ r`, then `A.truncatedSVD r = A`. -/
theorem truncatedSVD_eq_self_of_min_le (A : Matrix m n 𝕜) {r : ℕ}
    (hr : min (Fintype.card n) (Fintype.card m) ≤ r) :
    A.truncatedSVD r = A :=
  truncatedSVD_of_rank_le
    ((le_min A.rank_le_card_width A.rank_le_card_height).trans hr)

private lemma toEuclideanLin_truncatedSVD_apply (A : Matrix m n 𝕜) (r : ℕ)
    (x : EuclideanSpace 𝕜 n) :
    toEuclideanLin (A.truncatedSVD r) x =
      A.toEuclideanLin ((A.toEuclideanLin.rightSingularBasis.spanIndices
        {i | (i : ℕ) < r}).starProjection x) := by
  rw [truncatedSVD_def]
  simp only [LinearEquiv.apply_symm_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius splitting of `A` into `A.truncatedSVD r` and `A - A.truncatedSVD r`. -/
theorem frobenius_norm_truncatedSVD_sq_add_sub_sq (A : Matrix m n 𝕜) (r : ℕ) :
    ‖A.truncatedSVD r‖ ^ 2 + ‖A - A.truncatedSVD r‖ ^ 2 = ‖A‖ ^ 2 := by
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  have hF (M : Matrix m n 𝕜) : ‖M‖ ^ 2 = ∑ i, ‖toEuclideanLin M (v i)‖ ^ 2 := by
    rw [show ‖M‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m) (toEuclideanLin M) by
      rw [← LinearMap.frobenius_norm_toMatrix _ (EuclideanSpace.basisFun n 𝕜)
        (EuclideanSpace.basisFun m 𝕜), toEuclideanLin_eq_toLin_orthonormal,
        LinearMap.toMatrix_toLin],
      TauCeti.UnitarilyInvariantSeminorm.sq_frobenius_apply v]
  rw [hF (A.truncatedSVD r), hF (A - A.truncatedSVD r), hF A, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, LinearMap.sub_apply, toEuclideanLin_truncatedSVD_apply]
  by_cases hi : (i : ℕ) < r
  · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hi), sub_self,
      norm_zero, zero_pow two_ne_zero, add_zero]
  · have horth : v i ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, norm_zero,
      zero_pow two_ne_zero, zero_add, sub_zero]

open scoped Matrix.Norms.Frobenius in
/-- **Sharp Eckart–Young Frobenius low-rank perturbation bound.** If `Y.rank ≤ r`, then
`‖(Y + E) - (Y + E).truncatedSVD r‖ ≤ ‖E‖` in the Frobenius norm. -/
theorem frobenius_norm_add_sub_truncatedSVD_le {Y : Matrix m n 𝕜} (E : Matrix m n 𝕜)
    {r : ℕ} (hY : Y.rank ≤ r) :
    ‖(Y + E) - (Y + E).truncatedSVD r‖ ≤ ‖E‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [(Y + E).frobenius_norm_sub_truncatedSVD_sq r]
  simpa only [add_sub_cancel_left] using
    sum_sq_singularValues_le_frobenius_norm_sub_sq_of_rank_le (Y + E) hY

open scoped Matrix.Norms.Frobenius in
/-- **Weyl singular-value tail sum bound for rank-bounded perturbations.** If `Y.rank ≤ r` and
`(Y + E).rank ≤ K`, then `‖(Y + E) - (Y + E).truncatedSVD r‖ ^ 2` is bounded above by the sum of
the first `min (min (Fintype.card n) (Fintype.card m)) K - r` squared singular values of `E`. -/
theorem frobenius_norm_add_sub_truncatedSVD_sq_le_sum_singularValues
    {Y : Matrix m n 𝕜} (E : Matrix m n 𝕜) {r K : ℕ}
    (hY : Y.rank ≤ r) (hYE : (Y + E).rank ≤ K) :
    ‖(Y + E) - (Y + E).truncatedSVD r‖ ^ 2 ≤
      ∑ k ∈ Finset.range (min (min (Fintype.card n) (Fintype.card m)) K - r),
        ((toEuclideanLin E).singularValues k) ^ 2 := by
  rw [(Y + E).frobenius_norm_sub_truncatedSVD_sq r]
  set p := min (Fintype.card n) (Fintype.card m)
  have hsub : ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ)),
        ((toEuclideanLin (Y + E)).singularValues j) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < K),
        ((toEuclideanLin (Y + E)).singularValues j) ^ 2 := by
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hj hnot
      have h0 : (toEuclideanLin (Y + E)).singularValues j = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← rank_eq_finrank_range_toEuclideanLin]
        exact hYE.trans (hnot hj)
      rw [h0, zero_pow two_ne_zero]
  rw [hsub]
  calc ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < K),
          ((toEuclideanLin (Y + E)).singularValues j) ^ 2
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ r ≤ (j : ℕ) ∧ (j : ℕ) < K),
          ((toEuclideanLin E).singularValues ((j : ℕ) - r)) ^ 2 := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hrj := (Finset.mem_filter.mp hj).2.1
        have hw := singularValues_add_le_of_rank_le E hY ((j : ℕ) - r)
        rw [Nat.add_sub_of_le hrj] at hw
        exact pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _) hw 2
    _ = ∑ k ∈ Finset.range (min p K - r), ((toEuclideanLin E).singularValues k) ^ 2 := by
        refine Finset.sum_bij (fun j _ ↦ (j : ℕ) - r) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
          (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
        · have hj' := (Finset.mem_filter.mp hj).2
          have hjp : (j : ℕ) < min p K := lt_min j.isLt hj'.2
          exact Finset.mem_range.mpr (by omega)
        · have hj₁' := (Finset.mem_filter.mp hj₁).2.1
          have hj₂' := (Finset.mem_filter.mp hj₂).2.1
          exact Fin.ext (by omega)
        · rw [Finset.mem_range] at hk
          have hkp : r + k < p := by omega
          have hkK : r + k < K := by omega
          exact ⟨⟨r + k, hkp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.le_add_right r k, hkK⟩, Nat.add_sub_cancel_left r k⟩

open scoped Matrix.Norms.Frobenius in
/-- **Explicit rank-count Weyl Frobenius perturbation bound.** If `Y.rank ≤ r` and
`(Y + E).rank ≤ K`, then
`‖(Y + E) - (Y + E).truncatedSVD r‖ ^ 2 ≤
  ((min (min (Fintype.card n) (Fintype.card m)) K - r : ℕ) : ℝ) * ‖E‖ ^ 2`. -/
theorem frobenius_norm_add_sub_truncatedSVD_sq_le_card
    {Y : Matrix m n 𝕜} (E : Matrix m n 𝕜) {r K : ℕ}
    (hY : Y.rank ≤ r) (hYE : (Y + E).rank ≤ K) :
    ‖(Y + E) - (Y + E).truncatedSVD r‖ ^ 2 ≤
      ((min (min (Fintype.card n) (Fintype.card m)) K - r : ℕ) : ℝ) * ‖E‖ ^ 2 := by
  have hsingle (k : ℕ) : ((toEuclideanLin E).singularValues k) ^ 2 ≤ ‖E‖ ^ 2 := by
    set p := min (Fintype.card n) (Fintype.card m)
    by_cases hk : k < p
    · have hEsq := E.frobenius_norm_sub_truncatedSVD_sq 0
      rw [truncatedSVD_zero, sub_zero] at hEsq; rw [hEsq]
      let j₀ : Fin p := ⟨k, hk⟩
      have hj₀ : j₀ ∈ Finset.univ.filter (fun j : Fin p ↦ 0 ≤ (j : ℕ)) := by simp [j₀]
      exact Finset.single_le_sum
        (f := fun j : Fin p ↦ ((toEuclideanLin E).singularValues j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) hj₀
    · have h0 : (toEuclideanLin E).singularValues k = 0 := by
        rcases min_cases (Fintype.card n) (Fintype.card m) with ⟨hp, _⟩ | ⟨hp, _⟩
        · exact (toEuclideanLin E).singularValues_of_finrank_le
            (finrank_euclideanSpace.trans_le (hp ▸ not_lt.mp hk))
        · exact (toEuclideanLin E).singularValues_of_finrank_le_right
            (finrank_euclideanSpace.trans_le (hp ▸ not_lt.mp hk))
      rw [h0, zero_pow two_ne_zero]; exact sq_nonneg _
  calc ‖(Y + E) - (Y + E).truncatedSVD r‖ ^ 2
      ≤ ∑ k ∈ Finset.range (min (min (Fintype.card n) (Fintype.card m)) K - r),
          ((toEuclideanLin E).singularValues k) ^ 2 :=
        frobenius_norm_add_sub_truncatedSVD_sq_le_sum_singularValues E hY hYE
    _ ≤ ∑ _k ∈ Finset.range (min (min (Fintype.card n) (Fintype.card m)) K - r), ‖E‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ hsingle k
    _ = ((min (min (Fintype.card n) (Fintype.card m)) K - r : ℕ) : ℝ) * ‖E‖ ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

end WeylAndTruncatedSVD

/-! ### 2. Factored Rank-`r` Truncated SVD & Orthonormal Range Basis (`orthoCols`) -/

section FactoredTruncatedSVD

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Left orthonormal singular-vector factor `A.truncatedSVDLeft hr : Matrix m (Fin r) ℝ` of the
rank-`r` truncated SVD of `A : Matrix m n ℝ` for `r ≤ min (Fintype.card m) (Fintype.card n)`. -/
noncomputable def truncatedSVDLeft (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) : Matrix m (Fin r) ℝ :=
  let w := A.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector.choose
  let hm : r ≤ Module.finrank ℝ (EuclideanSpace ℝ m) :=
    hr.trans ((min_le_left _ _).trans_eq finrank_euclideanSpace.symm)
  Matrix.of fun i k ↦ w (Fin.castLE hm k) i

/-- Definitional formula for `Matrix.truncatedSVDLeft`. -/
theorem truncatedSVDLeft_def (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
    A.truncatedSVDLeft hr =
      let w := A.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector.choose
      let hm : r ≤ Module.finrank ℝ (EuclideanSpace ℝ m) :=
        hr.trans ((min_le_left _ _).trans_eq finrank_euclideanSpace.symm)
      Matrix.of fun i k ↦ w (Fin.castLE hm k) i := rfl

/-- Diagonal singular-value factor `A.truncatedSVDDiag r : Matrix (Fin r) (Fin r) ℝ` containing the
leading `r` singular values of `A : Matrix m n ℝ`. -/
noncomputable def truncatedSVDDiag (A : Matrix m n ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  diagonal fun k : Fin r ↦ (toEuclideanLin A).singularValues k

/-- Definitional formula for `Matrix.truncatedSVDDiag`. -/
theorem truncatedSVDDiag_def (A : Matrix m n ℝ) (r : ℕ) :
    A.truncatedSVDDiag r = diagonal fun k : Fin r ↦ (toEuclideanLin A).singularValues k := rfl

@[simp, grind =]
theorem truncatedSVDDiag_apply (A : Matrix m n ℝ) (r : ℕ) (i j : Fin r) :
    A.truncatedSVDDiag r i j =
      if i = j then (toEuclideanLin A).singularValues i else 0 := by
  simp [truncatedSVDDiag_def, diagonal_apply]

/-- Right orthonormal singular-vector factor `A.truncatedSVDRight hr : Matrix n (Fin r) ℝ` of the
rank-`r` truncated SVD of `A : Matrix m n ℝ` for `r ≤ min (Fintype.card m) (Fintype.card n)`. -/
noncomputable def truncatedSVDRight (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) : Matrix n (Fin r) ℝ :=
  let v := A.toEuclideanLin.rightSingularBasis
  let hn : r ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    hr.trans ((min_le_right _ _).trans_eq finrank_euclideanSpace.symm)
  Matrix.of fun j k ↦ v (Fin.castLE hn k) j

/-- Definitional formula for `Matrix.truncatedSVDRight`. -/
theorem truncatedSVDRight_def (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
    A.truncatedSVDRight hr =
      let v := A.toEuclideanLin.rightSingularBasis
      let hn : r ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
        hr.trans ((min_le_right _ _).trans_eq finrank_euclideanSpace.symm)
      Matrix.of fun j k ↦ v (Fin.castLE hn k) j := rfl

private lemma isUnitaryCols_of_orthonormal {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {b : κ → EuclideanSpace ℝ ι} (hb : Orthonormal ℝ b) :
    (Matrix.of fun i k ↦ b k i).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext k₁ k₂
  have hinner := orthonormal_iff_ite.mp hb k₁ k₂
  rw [PiLp.inner_apply] at hinner
  simpa [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, mul_comm] using hinner

/-- The left truncated SVD factor `A.truncatedSVDLeft hr` has orthonormal columns. -/
theorem isUnitaryCols_truncatedSVDLeft (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
    (A.truncatedSVDLeft hr).IsUnitaryCols :=
  isUnitaryCols_of_orthonormal
    (A.toEuclideanLin.exists_orthonormalBasis_apply_eq_leftSingularVector.choose.orthonormal.comp _
      (Fin.castLE_injective (hr.trans ((min_le_left _ _).trans_eq finrank_euclideanSpace.symm))))

/-- The right truncated SVD factor `A.truncatedSVDRight hr` has orthonormal columns. -/
theorem isUnitaryCols_truncatedSVDRight (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
    (A.truncatedSVDRight hr).IsUnitaryCols :=
  isUnitaryCols_of_orthonormal (A.toEuclideanLin.rightSingularBasis.orthonormal.comp _
    (Fin.castLE_injective (hr.trans ((min_le_right _ _).trans_eq finrank_euclideanSpace.symm))))

/-- **Exact factored rank-`r` truncated SVD identity.** For `A : Matrix m n ℝ` and
`hr : r ≤ min (Fintype.card m) (Fintype.card n)`,
`A.truncatedSVDLeft hr * A.truncatedSVDDiag r * (A.truncatedSVDRight hr)ᵀ = A.truncatedSVD r`. -/
@[simp, grind =]
theorem truncatedSVDLeft_mul_diag_mul_transpose_right (A : Matrix m n ℝ) {r : ℕ}
    (hr : r ≤ min (Fintype.card m) (Fintype.card n)) :
    A.truncatedSVDLeft hr * A.truncatedSVDDiag r * (A.truncatedSVDRight hr)ᵀ =
      A.truncatedSVD r := by
  let L := A.toEuclideanLin
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let w := L.exists_orthonormalBasis_apply_eq_leftSingularVector.choose
  have hw := L.exists_orthonormalBasis_apply_eq_leftSingularVector.choose_spec
  let hm : r ≤ Module.finrank ℝ (EuclideanSpace ℝ m) :=
    hr.trans ((min_le_left _ _).trans_eq finrank_euclideanSpace.symm)
  let hn : r ≤ Module.finrank ℝ (EuclideanSpace ℝ n) :=
    hr.trans ((min_le_right _ _).trans_eq finrank_euclideanSpace.symm)
  refine toEuclideanLin.injective (v.toBasis.ext fun idx ↦ ?_)
  rw [OrthonormalBasis.coe_toBasis, toEuclideanLin_truncatedSVD_apply]
  have hVt (k : Fin r) :
      ((A.truncatedSVDRight hr)ᵀ *ᵥ (v idx).ofLp) k = if (k : ℕ) = (idx : ℕ) then 1 else 0 := by
    have horth := orthonormal_iff_ite.mp v.orthonormal (Fin.castLE hn k) idx
    rw [PiLp.inner_apply] at horth
    simp only [Fin.ext_iff, Fin.val_castLE, RCLike.inner_apply', conj_trivial] at horth
    rw [truncatedSVDRight_def, mulVec, dotProduct]
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans horth
  ext i
  rw [toLpLin_apply, WithLp.ofLp_toLp, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
  have hdiag (k : Fin r) :
      (A.truncatedSVDDiag r *ᵥ ((A.truncatedSVDRight hr)ᵀ *ᵥ (v idx).ofLp)) k =
        if (k : ℕ) = (idx : ℕ) then L.singularValues k else 0 := by
    rw [truncatedSVDDiag_def, mulVec_diagonal, hVt k, mul_ite, mul_one, mul_zero]
  have hLHS :
      (A.truncatedSVDLeft hr *ᵥ
          (A.truncatedSVDDiag r *ᵥ ((A.truncatedSVDRight hr)ᵀ *ᵥ (v idx).ofLp))) i =
        ∑ k : Fin r, A.truncatedSVDLeft hr i k *
          (if (k : ℕ) = (idx : ℕ) then L.singularValues k else 0) := by
    rw [mulVec, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hdiag k]
  rw [hLHS]
  by_cases hlt : (idx : ℕ) < r
  · rw [Submodule.starProjection_eq_self_iff.mpr (v.mem_spanIndices_of_mem hlt),
      L.apply_rightSingularBasis idx]
    let k₀ : Fin r := ⟨idx, hlt⟩
    rw [Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [show (k : ℕ) ≠ idx from fun h ↦ hk (Fin.ext h)])
      (fun hk₀ ↦ absurd (Finset.mem_univ k₀) hk₀)]
    simp only [k₀, ite_true, truncatedSVDLeft, Matrix.of_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hσ : L.singularValues idx = 0
    · simp [hσ]
    · have hwk := hw idx (Fin.castLE hm k₀) rfl hσ
      change w (Fin.castLE hm k₀) i * L.singularValues idx =
        L.singularValues idx * L.leftSingularVector idx i
      rw [hwk, mul_comm]
  · have horth : v idx ∈ Vᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hlt
    rw [(Submodule.starProjection_apply_eq_zero_iff V).mpr horth, map_zero, PiLp.zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [show (k : ℕ) ≠ idx from fun h ↦ hlt (h ▸ k.isLt)]

end FactoredTruncatedSVD

section OrthoRangeBasis

variable {m n p q : Type*} [Fintype m] [Fintype n] [Fintype p] [Fintype q]

/-- `Q : Matrix m q ℝ` is an *orthonormal column-range basis* (`ortho(X)`) for `X : Matrix m p ℝ`
if `Q` has orthonormal columns (`Q.IsUnitaryCols`) and the same column space as `X`
(`LinearMap.range Q.mulVecLin = LinearMap.range X.mulVecLin`). -/
def IsOrthonormalRangeBasis [DecidableEq q] (X : Matrix m p ℝ) (Q : Matrix m q ℝ) : Prop :=
  Q.IsUnitaryCols ∧ LinearMap.range Q.mulVecLin = LinearMap.range X.mulVecLin

/-- Definitional unfolding of `Matrix.IsOrthonormalRangeBasis`. -/
theorem isOrthonormalRangeBasis_def [DecidableEq q] (X : Matrix m p ℝ) (Q : Matrix m q ℝ) :
    IsOrthonormalRangeBasis X Q ↔
      Q.IsUnitaryCols ∧ LinearMap.range Q.mulVecLin = LinearMap.range X.mulVecLin := Iff.rfl

/-- Simplification characterization of `Matrix.IsOrthonormalRangeBasis`. -/
@[simp, grind =]
theorem isOrthonormalRangeBasis_iff [DecidableEq q] {X : Matrix m p ℝ} {Q : Matrix m q ℝ} :
    IsOrthonormalRangeBasis X Q ↔
      Q.IsUnitaryCols ∧ LinearMap.range Q.mulVecLin = LinearMap.range X.mulVecLin := Iff.rfl

/-- An orthonormal column-range basis has `Fintype.card q = X.rank`. -/
theorem IsOrthonormalRangeBasis.card_eq_rank [DecidableEq q] {X : Matrix m p ℝ}
    {Q : Matrix m q ℝ} (h : IsOrthonormalRangeBasis X Q) :
    Fintype.card q = X.rank := by
  rw [← h.1.rank_eq_card, Matrix.rank, Matrix.rank, h.2]

/-- Canonical orthonormal column-range basis `X.orthoCols : Matrix m (Fin X.rank) ℝ` of
`X : Matrix m p ℝ`, constructed from the standard orthonormal basis of the Euclidean column space
of `X`. -/
noncomputable def orthoCols (X : Matrix m p ℝ) : Matrix m (Fin X.rank) ℝ :=
  let W : Submodule ℝ (EuclideanSpace ℝ m) :=
    Submodule.map (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap (LinearMap.range X.mulVecLin)
  let b : OrthonormalBasis (Fin X.rank) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex
      (finCongr (LinearEquiv.finrank_map_eq _ (LinearMap.range X.mulVecLin)))
  Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ m) i

/-- Definitional formula for `Matrix.orthoCols`. -/
theorem orthoCols_def (X : Matrix m p ℝ) :
    X.orthoCols =
      let W : Submodule ℝ (EuclideanSpace ℝ m) :=
        Submodule.map (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap
          (LinearMap.range X.mulVecLin)
      let b : OrthonormalBasis (Fin X.rank) ℝ W :=
        (stdOrthonormalBasis ℝ W).reindex
          (finCongr (LinearEquiv.finrank_map_eq _ (LinearMap.range X.mulVecLin)))
      Matrix.of fun i k ↦ (b k : EuclideanSpace ℝ m) i := rfl

/-- `X.orthoCols` has orthonormal columns (`X.orthoCols.IsUnitaryCols`). -/
theorem isUnitaryCols_orthoCols (X : Matrix m p ℝ) : X.orthoCols.IsUnitaryCols := by
  let W : Submodule ℝ (EuclideanSpace ℝ m) :=
    Submodule.map (WithLp.linearEquiv 2 ℝ (m → ℝ)).symm.toLinearMap (LinearMap.range X.mulVecLin)
  let b : OrthonormalBasis (Fin X.rank) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex
      (finCongr (LinearEquiv.finrank_map_eq _ (LinearMap.range X.mulVecLin)))
  exact isUnitaryCols_of_orthonormal (orthonormal_iff_ite.mpr fun k₁ k₂ ↦ by
    simpa only [Submodule.coe_inner] using orthonormal_iff_ite.mp b.orthonormal k₁ k₂)

/-- `X.orthoCols` is an orthonormal column-range basis for `X`. -/
theorem isOrthonormalRangeBasis_orthoCols (X : Matrix m p ℝ) :
    IsOrthonormalRangeBasis X X.orthoCols := by
  refine ⟨X.isUnitaryCols_orthoCols, ?_⟩
  let e := WithLp.linearEquiv 2 ℝ (m → ℝ)
  let W := Submodule.map e.symm.toLinearMap (LinearMap.range X.mulVecLin)
  let b : OrthonormalBasis (Fin X.rank) ℝ W :=
    (stdOrthonormalBasis ℝ W).reindex
      (finCongr (LinearEquiv.finrank_map_eq _ (LinearMap.range X.mulVecLin)))
  have hmul (c : Fin X.rank → ℝ) :
      X.orthoCols.mulVecLin c = e (∑ k : Fin X.rank, c k • (b k : EuclideanSpace ℝ m)) := by
    ext i; simp [orthoCols, W, b, e, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  ext y; simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    rw [hmul c]
    rcases (Submodule.coe_mem (∑ k : Fin X.rank, c k • b k : W)) with ⟨z, hz, hzeq⟩
    have hcoe : (∑ k : Fin X.rank, c k • b k : W).1 =
        ∑ k : Fin X.rank, c k • (b k : EuclideanSpace ℝ m) := by simp
    rw [← hcoe, ← hzeq]; simpa [e] using hz
  · rintro ⟨u, rfl⟩
    let w : W := ⟨e.symm (X.mulVecLin u), ⟨X.mulVecLin u, ⟨u, rfl⟩, rfl⟩⟩
    refine ⟨b.toBasis.repr w, ?_⟩
    rw [hmul]; simpa [w, e] using congrArg (fun v : W ↦ e v.1) (b.toBasis.sum_repr w)

/-- Subspace-inclusion fixed-point identity on the left: if
`LinearMap.range B.mulVecLin ≤ LinearMap.range X.mulVecLin`, then `X.rangeProjector * B = B`. -/
theorem rangeProjector_mul_of_range_le {X : Matrix m p ℝ} {B : Matrix m q ℝ}
    (h : LinearMap.range B.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    X.rangeProjector * B = B := by
  classical
  ext i j
  obtain ⟨u, hu⟩ := h ⟨Pi.single j 1, rfl⟩
  have hu' : X *ᵥ u = B *ᵥ Pi.single j 1 := hu
  have h1 : (X.rangeProjector * B) *ᵥ Pi.single j 1 = B *ᵥ Pi.single j 1 := by
    rw [← mulVec_mulVec, ← hu', mulVec_mulVec, X.rangeProjector_mul_eq_self]
  simpa only [mulVec_single_one, col_apply] using congrFun h1 i

/-- Subspace-inclusion fixed-point identity on the right: if
`LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range X.mulVecLin`, then `C * X.rangeProjector = C`. -/
theorem mul_rangeProjector_of_range_transpose_le {X : Matrix m p ℝ} {C : Matrix q m ℝ}
    (h : LinearMap.range Cᵀ.mulVecLin ≤ LinearMap.range X.mulVecLin) :
    C * X.rangeProjector = C := by
  simpa only [transpose_mul, transpose_transpose, transpose_rangeProjector] using
    congrArg transpose (rangeProjector_mul_of_range_le h)

/-- Two matrices with the same column space have the same orthogonal range projector. -/
theorem rangeProjector_eq_of_range_eq {A : Matrix m p ℝ} {B : Matrix m q ℝ}
    (h : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin) :
    A.rangeProjector = B.rangeProjector := by
  have hAB : A.rangeProjector * B.rangeProjector = B.rangeProjector := by
    rw [rangeProjector_def B, ← Matrix.mul_assoc, rangeProjector_mul_of_range_le h.ge]
  have hBA : B.rangeProjector * A.rangeProjector = A.rangeProjector := by
    rw [rangeProjector_def A, ← Matrix.mul_assoc, rangeProjector_mul_of_range_le h.le]
  calc A.rangeProjector = B.rangeProjector * A.rangeProjector := hBA.symm
    _ = (A.rangeProjector * B.rangeProjector)ᵀ := by
          rw [transpose_mul, transpose_rangeProjector, transpose_rangeProjector]
    _ = B.rangeProjector := by rw [hAB, transpose_rangeProjector]

/-- **Basis-invariance of the orthogonal range projector.** For any orthonormal column-range basis
`Q` of `X` (`IsOrthonormalRangeBasis X Q`), `Q * Qᵀ = X.rangeProjector`. -/
theorem IsOrthonormalRangeBasis.mul_transpose_eq_rangeProjector [DecidableEq q]
    {X : Matrix m p ℝ} {Q : Matrix m q ℝ} (h : IsOrthonormalRangeBasis X Q) :
    Q * Qᵀ = X.rangeProjector := by
  have hQ : Q.rangeProjector = Q * Qᵀ := by
    rw [rangeProjector_def, pinv_eq_of_mulVec_injective h.1.mulVec_injective,
      isUnitaryCols_iff.mp h.1, inv_one, Matrix.one_mul, conjTranspose_eq_transpose_of_trivial]
  exact hQ.symm.trans (rangeProjector_eq_of_range_eq h.2)

/-- The canonical orthonormal basis `X.orthoCols` satisfies
`X.orthoCols * (X.orthoCols)ᵀ = X.rangeProjector`. -/
@[simp, grind =]
theorem orthoCols_mul_transpose (X : Matrix m p ℝ) :
    X.orthoCols * (X.orthoCols)ᵀ = X.rangeProjector :=
  (isOrthonormalRangeBasis_orthoCols X).mul_transpose_eq_rangeProjector

open scoped Matrix.Norms.Frobenius in
/-- Left Frobenius non-expansiveness for a symmetric idempotent projector `P`:
if `P.IsSymm` and `P * P = P`, then `‖P * Z‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_mul_le_of_isSymm_idempotent {P : Matrix m m ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (Z : Matrix m n ℝ) :
    ‖P * Z‖ ≤ ‖Z‖ := by
  have horth : ⟪P * Z, Z - P * Z⟫_ℝ = 0 := by
    rw [PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left, hPs.eq,
      Matrix.mul_sub, ← Matrix.mul_assoc, hPi, sub_self, inner_zero_right]
  have hpyth : ‖Z‖ ^ 2 = ‖P * Z‖ ^ 2 + ‖Z - P * Z‖ ^ 2 := by
    conv_lhs => rw [show Z = P * Z + (Z - P * Z) by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖Z - P * Z‖])

open scoped Matrix.Norms.Frobenius in
/-- Right Frobenius non-expansiveness for a symmetric idempotent projector `Q`:
if `Q.IsSymm` and `Q * Q = Q`, then `‖Z * Q‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_mul_right_le_of_isSymm_idempotent {Q : Matrix n n ℝ}
    (hQs : Q.IsSymm) (hQi : Q * Q = Q) (Z : Matrix m n ℝ) :
    ‖Z * Q‖ ≤ ‖Z‖ := by
  have horth : ⟪Z * Q, Z - Z * Q⟫_ℝ = 0 := by
    rw [PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_right, hQs.eq,
      Matrix.sub_mul, Matrix.mul_assoc, hQi, sub_self, inner_zero_right]
  have hpyth : ‖Z‖ ^ 2 = ‖Z * Q‖ ^ 2 + ‖Z - Z * Q‖ ^ 2 := by
    conv_lhs => rw [show Z = Z * Q + (Z - Z * Q) by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖Z - Z * Q‖])

open scoped Matrix.Norms.Frobenius in
/-- Two-sided Frobenius non-expansiveness for symmetric idempotent projectors `P` and `Q`:
`‖P * Z * Q‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_mul_mul_le_of_isSymm_idempotent {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (hQs : Q.IsSymm) (hQi : Q * Q = Q)
    (Z : Matrix m n ℝ) :
    ‖P * Z * Q‖ ≤ ‖Z‖ :=
  (frobenius_norm_mul_right_le_of_isSymm_idempotent hQs hQi (P * Z)).trans
    (frobenius_norm_mul_le_of_isSymm_idempotent hPs hPi Z)

end OrthoRangeBasis

section SquareUnitaryCols

variable {m n p : Type*} [Fintype m] [DecidableEq m]

/-- A square real matrix `U : Matrix m m ℝ` with unitary columns satisfies `U * Uᵀ = 1`. -/
theorem IsUnitaryCols.mul_transpose_self {U : Matrix m m ℝ} (hU : U.IsUnitaryCols) :
    U * Uᵀ = 1 := by
  have hUtU : Uᵀ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hU
  exact mul_eq_one_comm.mp hUtU

/-- Right multiplication by a square orthonormal matrix `U : Matrix m m ℝ` (`U.IsUnitaryCols`)
preserves the column space of any matrix `A : Matrix p m ℝ`. -/
theorem IsUnitaryCols.range_mul_mulVecLin_eq (A : Matrix p m ℝ)
    {U : Matrix m m ℝ} (hU : U.IsUnitaryCols) :
    LinearMap.range (A * U).mulVecLin = LinearMap.range A.mulVecLin := by
  refine le_antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨U *ᵥ x, by simp [mulVec_mulVec]⟩) ?_
  rintro _ ⟨y, rfl⟩
  refine ⟨Uᵀ *ᵥ y, ?_⟩
  change (A * U) *ᵥ (Uᵀ *ᵥ y) = A *ᵥ y
  rw [mulVec_mulVec, Matrix.mul_assoc, hU.mul_transpose_self, Matrix.mul_one]

/-- Right multiplication of `Fᵀ` by a square orthonormal matrix `U : Matrix m m ℝ`
(`U.IsUnitaryCols`) preserves the column space:
`LinearMap.range (Fᵀ * U).mulVecLin = LinearMap.range Fᵀ.mulVecLin`. -/
theorem IsUnitaryCols.range_transpose_mul_mulVecLin_eq (F : Matrix m n ℝ)
    {U : Matrix m m ℝ} (hU : U.IsUnitaryCols) :
    LinearMap.range (Fᵀ * U).mulVecLin = LinearMap.range Fᵀ.mulVecLin :=
  hU.range_mul_mulVecLin_eq Fᵀ

end SquareUnitaryCols

/-! ### 3. Fixed-Rank Matrix Manifold, Tangent vs. Galerkin Projections & Koch–Lubich Evolution -/

section LowRankManifoldDefs

/-- The *fixed-rank matrix manifold* `{Y : Matrix m n ℝ | Y.rank = r}` of `m × n` real matrices of
exact rank `r`. -/
def lowRankManifold (m n : Type*) [Fintype n] (r : ℕ) : Set (Matrix m n ℝ) :=
  {Y | Y.rank = r}

/-- Definitional unfolding of `Matrix.lowRankManifold`. -/
theorem lowRankManifold_def (m n : Type*) [Fintype n] (r : ℕ) :
    lowRankManifold m n r = {Y | Y.rank = r} := rfl

/-- Membership characterization for `Matrix.lowRankManifold`. -/
@[simp, grind =]
theorem mem_lowRankManifold_iff {m n : Type*} [Fintype n] {r : ℕ}
    {Y : Matrix m n ℝ} :
    Y ∈ lowRankManifold m n r ↔ Y.rank = r := Iff.rfl

/-- The *bounded-rank determinantal variety* `{Y : Matrix m n ℝ | Y.rank ≤ r}` of `m × n` real
matrices of rank at most `r`. -/
def lowRankClosure (m n : Type*) [Fintype n] (r : ℕ) : Set (Matrix m n ℝ) :=
  {Y | Y.rank ≤ r}

/-- Definitional unfolding of `Matrix.lowRankClosure`. -/
theorem lowRankClosure_def (m n : Type*) [Fintype n] (r : ℕ) :
    lowRankClosure m n r = {Y | Y.rank ≤ r} := rfl

/-- Membership characterization for `Matrix.lowRankClosure`. -/
@[simp, grind =]
theorem mem_lowRankClosure_iff {m n : Type*} [Fintype n] {r : ℕ}
    {Y : Matrix m n ℝ} :
    Y ∈ lowRankClosure m n r ↔ Y.rank ≤ r := Iff.rfl

/-- Every matrix in `lowRankManifold m n r` belongs to `lowRankClosure m n r`. -/
theorem lowRankManifold_subset_lowRankClosure (m n : Type*) [Fintype n] (r : ℕ) :
    lowRankManifold m n r ⊆ lowRankClosure m n r := fun _ hY ↦ hY.le

/-- Factored tangent-space projection
`factorTangentProj U V Z = U Uᵀ Z - U Uᵀ Z V Vᵀ + Z V Vᵀ` associated with left and right factor
matrices `U : Matrix m r_t ℝ` and `V : Matrix n r_t ℝ`. -/
def factorTangentProj {m n r_t : Type*} [Fintype m] [Fintype n] [Fintype r_t]
    (U : Matrix m r_t ℝ) (V : Matrix n r_t ℝ) (Z : Matrix m n ℝ) : Matrix m n ℝ :=
  U * Uᵀ * Z - U * Uᵀ * Z * V * Vᵀ + Z * V * Vᵀ

/-- Definitional formula for `Matrix.factorTangentProj`. -/
theorem factorTangentProj_def {m n r_t : Type*} [Fintype m] [Fintype n] [Fintype r_t]
    (U : Matrix m r_t ℝ) (V : Matrix n r_t ℝ) (Z : Matrix m n ℝ) :
    factorTangentProj U V Z = U * Uᵀ * Z - U * Uᵀ * Z * V * Vᵀ + Z * V * Vᵀ := rfl

@[simp, grind =]
theorem factorTangentProj_zero_right {m n r_t : Type*} [Fintype m] [Fintype n] [Fintype r_t]
    (U : Matrix m r_t ℝ) (V : Matrix n r_t ℝ) :
    factorTangentProj U V 0 = 0 := by simp [factorTangentProj_def]

@[simp, grind =]
theorem factorTangentProj_zero_left {m n r_t : Type*} [Fintype m] [Fintype n] [Fintype r_t]
    (Z : Matrix m n ℝ) :
    factorTangentProj (0 : Matrix m r_t ℝ) (0 : Matrix n r_t ℝ) Z = 0 := by
  simp [factorTangentProj_def]

end LowRankManifoldDefs

section TangentProjectionsAndGalerkin

variable {m n r_t : Type*} [Fintype m] [Fintype n] [Fintype r_t]

/-- Bridge over `ℝ` between `Matrix.colProj` (`LowRankTangent`) and `Matrix.rangeProjector`
(`LowRankPreconditioning`): `colProj A = A.rangeProjector`. -/
theorem colProj_eq_rangeProjector [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    colProj A = A.rangeProjector := by
  have h1 : colProj A * A.rangeProjector = A.rangeProjector := by
    rw [rangeProjector_def, ← Matrix.mul_assoc, colProj_mul_self_matrix]
  have h2 : A.rangeProjector * colProj A = colProj A := by
    have hrange : LinearMap.range (colProj A).mulVecLin ≤ LinearMap.range A.mulVecLin := by
      rintro _ ⟨x, rfl⟩
      have hx :
          (colProj A).toEuclideanLin (WithLp.toLp 2 x) ∈ LinearMap.range A.toEuclideanLin := by
        rw [toEuclideanLin_colProj]
        exact Submodule.starProjection_apply_mem _ _
      rcases hx with ⟨u, hu⟩
      exact ⟨u.ofLp, congrArg WithLp.ofLp hu⟩
    exact rangeProjector_mul_of_range_le hrange
  calc colProj A = (A.rangeProjector * colProj A)ᵀ := by
        rw [h2, ← conjTranspose_eq_transpose_of_trivial, conjTranspose_colProj]
    _ = colProj A * A.rangeProjector := by
        rw [transpose_mul, transpose_rangeProjector,
          ← conjTranspose_eq_transpose_of_trivial (A := colProj A), conjTranspose_colProj]
    _ = A.rangeProjector := h1

/-- Bridge over `ℝ` between `Matrix.rowProj` (`LowRankTangent`) and `Matrix.rangeProjector`
(`LowRankPreconditioning`): `rowProj A = (Aᵀ).rangeProjector`. -/
theorem rowProj_eq_rangeProjector_transpose [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) :
    rowProj A = (Aᵀ).rangeProjector := by
  rw [rowProj_def, conjTranspose_eq_transpose_of_trivial, colProj_eq_rangeProjector]

/-- Expresses `Matrix.lowRankTangentProj Y Z` over `ℝ` via `Matrix.rangeProjector`:
`lowRankTangentProj Y Z =
  Y.rangeProjector * Z - Y.rangeProjector * Z * (Yᵀ).rangeProjector + Z * (Yᵀ).rangeProjector`. -/
theorem lowRankTangentProj_eq_rangeProjector [DecidableEq m] [DecidableEq n]
    (Y Z : Matrix m n ℝ) :
    lowRankTangentProj Y Z =
      Y.rangeProjector * Z - Y.rangeProjector * Z * (Yᵀ).rangeProjector +
        Z * (Yᵀ).rangeProjector := by
  rw [lowRankTangentProj_def, colProj_eq_rangeProjector, rowProj_eq_rangeProjector_transpose]
  abel

/-- Complementary residual factorization for `Matrix.factorTangentProj`:
`Z - factorTangentProj U V Z = (1 - U * Uᵀ) * Z * (1 - V * Vᵀ)`. -/
theorem sub_factorTangentProj [DecidableEq m] [DecidableEq n]
    (U : Matrix m r_t ℝ) (V : Matrix n r_t ℝ) (Z : Matrix m n ℝ) :
    Z - factorTangentProj U V Z = (1 - U * Uᵀ) * Z * (1 - V * Vᵀ) := by
  rw [factorTangentProj_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- Complementary residual factorization for `Matrix.lowRankTangentProj` via
`Matrix.complRangeProjector`:
`Z - lowRankTangentProj Y Z = Y.complRangeProjector * Z * (Yᵀ).complRangeProjector`. -/
theorem sub_lowRankTangentProj_eq_complRangeProjector [DecidableEq m] [DecidableEq n]
    (Y Z : Matrix m n ℝ) :
    Z - lowRankTangentProj Y Z = Y.complRangeProjector * Z * (Yᵀ).complRangeProjector := by
  rw [sub_lowRankTangentProj_eq, colProj_eq_rangeProjector, rowProj_eq_rangeProjector_transpose,
    complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_inner_proj_tangent_sub_eq_zero {P : Matrix m m ℝ} {Q : Matrix n n ℝ}
    (hPs : P.IsSymm) (hPi : P * P = P) (hQs : Q.IsSymm) (hQi : Q * Q = Q)
    (Z : Matrix m n ℝ) :
    ⟪P * Z - P * Z * Q + Z * Q, Z - (P * Z - P * Z * Q + Z * Q)⟫_ℝ = 0 := by
  classical
  have hres : Z - (P * Z - P * Z * Q + Z * Q) = (1 - P) * Z * (1 - Q) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have hP1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPi, sub_self]
  have hQ1 : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQi, sub_self]
  have hP0 : Pᵀ * ((1 - P) * Z * (1 - Q)) = 0 := by
    rw [hPs.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP1, Matrix.zero_mul, Matrix.zero_mul]
  have hQ0 : (1 - P) * Z * (1 - Q) * Qᵀ = 0 := by
    rw [hQs.eq, Matrix.mul_assoc ((1 - P) * Z), hQ1, Matrix.mul_zero]
  rw [hres, Matrix.mul_assoc P Z Q, inner_add_left, inner_sub_left,
    PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left P Z,
    PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left P (Z * Q),
    PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_right Z Q
      ((1 - P) * Z * (1 - Q)),
    hP0, hQ0, inner_zero_right, inner_zero_right, sub_zero, add_zero]

/-- If `U` has orthonormal columns, `U * Uᵀ` is symmetric. -/
theorem IsUnitaryCols.isSymm_mul_transpose [DecidableEq r_t] {U : Matrix m r_t ℝ}
    (_hU : U.IsUnitaryCols) : (U * Uᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]

/-- If `U` has orthonormal columns, `U * Uᵀ` is idempotent: `(U * Uᵀ) * (U * Uᵀ) = U * Uᵀ`. -/
theorem IsUnitaryCols.mul_transpose_mul_self [DecidableEq r_t] {U : Matrix m r_t ℝ}
    (hU : U.IsUnitaryCols) : (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ := by
  have hUtU : Uᵀ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hU
  calc (U * Uᵀ) * (U * Uᵀ) = U * (Uᵀ * U) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * Uᵀ := by rw [hUtU, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius orthogonality of `factorTangentProj U V Z` and its residual
`Z - factorTangentProj U V Z` when `U` and `V` have orthonormal columns. -/
theorem frobenius_inner_factorTangentProj_sub_eq_zero [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (Z : Matrix m n ℝ) :
    ⟪factorTangentProj U V Z, Z - factorTangentProj U V Z⟫_ℝ = 0 := by
  have hform : factorTangentProj U V Z = (U * Uᵀ) * Z - (U * Uᵀ) * Z * (V * Vᵀ) + Z * (V * Vᵀ) := by
    simp only [factorTangentProj_def, Matrix.mul_assoc]
  rw [hform]
  exact frobenius_inner_proj_tangent_sub_eq_zero
    hU.isSymm_mul_transpose hU.mul_transpose_mul_self
    hV.isSymm_mul_transpose hV.mul_transpose_mul_self Z

open scoped Matrix.Norms.Frobenius in
/-- Pythagorean Frobenius identity for `factorTangentProj U V Z` when `U` and `V` have orthonormal
columns: `‖Z‖ ^ 2 = ‖factorTangentProj U V Z‖ ^ 2 + ‖Z - factorTangentProj U V Z‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_factorTangentProj_add_sub [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (Z : Matrix m n ℝ) :
    ‖Z‖ ^ 2 = ‖factorTangentProj U V Z‖ ^ 2 + ‖Z - factorTangentProj U V Z‖ ^ 2 := by
  conv_lhs => rw [show Z = factorTangentProj U V Z + (Z - factorTangentProj U V Z) by abel]
  rw [norm_add_sq_real, frobenius_inner_factorTangentProj_sub_eq_zero hU hV Z, mul_zero, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius non-expansiveness of `factorTangentProj U V Z` when `U` and `V` have orthonormal
columns: `‖factorTangentProj U V Z‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_factorTangentProj_le [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (Z : Matrix m n ℝ) :
    ‖factorTangentProj U V Z‖ ≤ ‖Z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sq_eq_factorTangentProj_add_sub hU hV Z,
      sq_nonneg ‖Z - factorTangentProj U V Z‖]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius non-expansiveness of the residual `Z - factorTangentProj U V Z` when `U` and `V`
have orthonormal columns: `‖Z - factorTangentProj U V Z‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_sub_factorTangentProj_le [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (Z : Matrix m n ℝ) :
    ‖Z - factorTangentProj U V Z‖ ≤ ‖Z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sq_eq_factorTangentProj_add_sub hU hV Z,
      sq_nonneg ‖factorTangentProj U V Z‖]

open scoped Matrix.Norms.Frobenius in
/-- Intrinsic Frobenius orthogonality of `lowRankTangentProj Y Z` and `Z - lowRankTangentProj Y Z`
in `Matrix.Norms.Frobenius`. -/
theorem frobenius_inner_lowRankTangentProj_sub_eq_zero [DecidableEq m] [DecidableEq n]
    (Y Z : Matrix m n ℝ) :
    ⟪lowRankTangentProj Y Z, Z - lowRankTangentProj Y Z⟫_ℝ = 0 := by
  rw [lowRankTangentProj_eq_rangeProjector]
  exact frobenius_inner_proj_tangent_sub_eq_zero
    (isSymm_rangeProjector Y) (rangeProjector_mul_self Y)
    (isSymm_rangeProjector Yᵀ) (rangeProjector_mul_self Yᵀ) Z

open scoped Matrix.Norms.Frobenius in
/-- Intrinsic Pythagorean Frobenius identity for `lowRankTangentProj Y Z` in
`Matrix.Norms.Frobenius`:
`‖Z‖ ^ 2 = ‖lowRankTangentProj Y Z‖ ^ 2 + ‖Z - lowRankTangentProj Y Z‖ ^ 2`. -/
theorem frobenius_norm_sq_eq_lowRankTangentProj_add_sub [DecidableEq m] [DecidableEq n]
    (Y Z : Matrix m n ℝ) :
    ‖Z‖ ^ 2 = ‖lowRankTangentProj Y Z‖ ^ 2 + ‖Z - lowRankTangentProj Y Z‖ ^ 2 := by
  conv_lhs => rw [show Z = lowRankTangentProj Y Z + (Z - lowRankTangentProj Y Z) by abel]
  rw [norm_add_sq_real, frobenius_inner_lowRankTangentProj_sub_eq_zero Y Z, mul_zero, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius non-expansiveness of `lowRankTangentProj Y Z`: `‖lowRankTangentProj Y Z‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_lowRankTangentProj_le [DecidableEq m] [DecidableEq n]
    (Y Z : Matrix m n ℝ) :
    ‖lowRankTangentProj Y Z‖ ≤ ‖Z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sq_eq_lowRankTangentProj_add_sub Y Z,
      sq_nonneg ‖Z - lowRankTangentProj Y Z‖]

open scoped Matrix.Norms.Frobenius in
/-- Frobenius non-expansiveness of the normal residual `Z - lowRankTangentProj Y Z`:
`‖Z - lowRankTangentProj Y Z‖ ≤ ‖Z‖`. -/
theorem frobenius_norm_sub_lowRankTangentProj_le [DecidableEq m] [DecidableEq n]
    (Y Z : Matrix m n ℝ) :
    ‖Z - lowRankTangentProj Y Z‖ ≤ ‖Z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sq_eq_lowRankTangentProj_add_sub Y Z,
      sq_nonneg ‖lowRankTangentProj Y Z‖]

/-- **Factor-to-manifold membership.** If `U : Matrix m (Fin r) ℝ` and `V : Matrix n (Fin r) ℝ`
have orthonormal columns and `S : Matrix (Fin r) (Fin r) ℝ` is invertible (`IsUnit S`), then
`U * S * Vᵀ ∈ lowRankManifold m n r`. -/
theorem mem_lowRankManifold_of_isUnitaryCols_of_isUnit {r : ℕ}
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} {S : Matrix (Fin r) (Fin r) ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hS : IsUnit S) :
    U * S * Vᵀ ∈ lowRankManifold m n r := by
  rw [mem_lowRankManifold_iff]
  have hle : (U * S * Vᵀ).rank ≤ r :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_left _ _).trans_eq
      (hU.rank_eq_card.trans (Fintype.card_fin r)))
  have hUtU : Uᵀ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hU
  have hVtV : Vᵀ * V = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hV
  have hrec : Uᵀ * (U * S * Vᵀ) * V = S := by
    calc Uᵀ * (U * S * Vᵀ) * V = (Uᵀ * U) * S * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
      _ = S := by rw [hUtU, hVtV, Matrix.one_mul, Matrix.mul_one]
  have hge : r ≤ (U * S * Vᵀ).rank := by
    calc r = S.rank := (rank_of_isUnit S hS).trans (Fintype.card_fin r) |>.symm
      _ = (Uᵀ * (U * S * Vᵀ) * V).rank := by rw [hrec]
      _ ≤ (U * S * Vᵀ).rank := (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  exact le_antisymm hle hge

/-- Left range projector of a nonsingular low-rank factorization: if `U` and `V` have orthonormal
columns and `IsUnit S`, then `(U * S * Vᵀ).rangeProjector = U * Uᵀ`. -/
theorem rangeProjector_mul_mul_transpose_of_isUnitaryCols_of_isUnit [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {S : Matrix r_t r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hS : IsUnit S) :
    (U * S * Vᵀ).rangeProjector = U * Uᵀ := by
  have hV_vec : Function.Injective Vᵀ.vecMul := fun x y hxy ↦
    hV.mulVec_injective (by simpa only [vecMul_transpose] using hxy)
  rw [rangeProjector_mul_eq_of_vecMul_injective (U * S) hV_vec,
    rangeProjector_eq_of_isUnit_right U hS, rangeProjector_def,
    pinv_eq_of_mulVec_injective hU.mulVec_injective, isUnitaryCols_iff.mp hU, inv_one,
    Matrix.one_mul, conjTranspose_eq_transpose_of_trivial]

/-- Right (transpose) range projector of a nonsingular low-rank factorization: if `U` and `V` have
orthonormal columns and `IsUnit S`, then `((U * S * Vᵀ)ᵀ).rangeProjector = V * Vᵀ`. -/
theorem rangeProjector_transpose_mul_mul_transpose_of_isUnitaryCols [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {S : Matrix r_t r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hS : IsUnit S) :
    ((U * S * Vᵀ)ᵀ).rangeProjector = V * Vᵀ := by
  have hSt : IsUnit Sᵀ :=
    (isUnit_iff_isUnit_det _).mpr ((det_transpose S).symm ▸ (isUnit_iff_isUnit_det S).mp hS)
  have htr : (U * S * Vᵀ)ᵀ = V * Sᵀ * Uᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [htr]; exact rangeProjector_mul_mul_transpose_of_isUnitaryCols_of_isUnit hV hU hSt

/-- **Factor-to-manifold tangent projector agreement.** If `U` and `V` have orthonormal columns and
`IsUnit S`, then `lowRankTangentProj (U * S * Vᵀ) Z = factorTangentProj U V Z`. -/
theorem lowRankTangentProj_mul_mul_transpose_of_isUnitaryCols_of_isUnit
    [DecidableEq m] [DecidableEq n] [DecidableEq r_t]
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {S : Matrix r_t r_t ℝ}
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) (hS : IsUnit S) (Z : Matrix m n ℝ) :
    lowRankTangentProj (U * S * Vᵀ) Z = factorTangentProj U V Z := by
  rw [lowRankTangentProj_eq_rangeProjector, factorTangentProj_def,
    rangeProjector_mul_mul_transpose_of_isUnitaryCols_of_isUnit hU hV hS,
    rangeProjector_transpose_mul_mul_transpose_of_isUnitaryCols hU hV hS]
  simp only [Matrix.mul_assoc]

private lemma rangeProjector_eq_one_of_rank_eq_card [DecidableEq m] {Y : Matrix m n ℝ}
    (hY : Y.rank = Fintype.card m) : Y.rangeProjector = 1 := by
  have htop : LinearMap.range Y.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hY, Module.finrank_fintype_fun_eq_card]
  have hone : LinearMap.range (1 : Matrix m m ℝ).mulVecLin = ⊤ := by
    rw [mulVecLin_one, LinearMap.range_id]
  rw [rangeProjector_eq_of_range_eq (htop.trans hone.symm), rangeProjector_one]

/-- **Full-rank collapse of `Matrix.lowRankTangentProj`.** If `Y ∈ lowRankManifold m n r` at
`r = min (Fintype.card m) (Fintype.card n)`, then `lowRankTangentProj Y Z = Z` (even when
`Fintype.card m ≠ Fintype.card n`). -/
theorem lowRankTangentProj_eq_self_of_mem_lowRankManifold_min [DecidableEq m] [DecidableEq n]
    {r : ℕ} (hr : r = min (Fintype.card m) (Fintype.card n)) {Y : Matrix m n ℝ}
    (hY : Y ∈ lowRankManifold m n r) (Z : Matrix m n ℝ) :
    lowRankTangentProj Y Z = Z := by
  rw [mem_lowRankManifold_iff, hr] at hY
  rcases le_total (Fintype.card m) (Fintype.card n) with hmn | hnm
  · rw [lowRankTangentProj_eq_rangeProjector,
      rangeProjector_eq_one_of_rank_eq_card (hY.trans (min_eq_left hmn)),
      Matrix.one_mul, sub_add_cancel]
  · have hQt : (Yᵀ).rank = Fintype.card n :=
      (rank_transpose Y).trans (hY.trans (min_eq_right hnm))
    rw [lowRankTangentProj_eq_rangeProjector, rangeProjector_eq_one_of_rank_eq_card hQt,
      Matrix.mul_one, Matrix.mul_one, sub_self, zero_add]

/-- **Manifold density approximation for singular cores.** For any `U : Matrix m (Fin r) ℝ`
(`U.IsUnitaryCols`), `V : Matrix n (Fin r) ℝ` (`V.IsUnitaryCols`), and any (possibly singular)
`S : Matrix (Fin r) (Fin r) ℝ`, for every `ε > 0` there exists `Y' ∈ lowRankManifold m n r` such
that `‖Y' - U * S * Vᵀ‖_F < ε` and `lowRankTangentProj Y' Z = factorTangentProj U V Z` for all `Z`.
-/
theorem exists_mem_lowRankManifold_norm_sub_lt_and_lowRankTangentProj_eq
    [DecidableEq m] [DecidableEq n] {r : ℕ}
    {U : Matrix m (Fin r) ℝ} {V : Matrix n (Fin r) ℝ} (S : Matrix (Fin r) (Fin r) ℝ)
    (hU : U.IsUnitaryCols) (hV : V.IsUnitaryCols) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y' ∈ lowRankManifold m n r,
      (open scoped Matrix.Norms.Frobenius in ‖Y' - U * S * Vᵀ‖ < ε) ∧
        ∀ Z : Matrix m n ℝ, lowRankTangentProj Y' Z = factorTangentProj U V Z := by
  open scoped Matrix.Norms.Frobenius in
  let η : ℝ := ε / (‖U * Vᵀ‖ + 1)
  have hden : 0 < ‖U * Vᵀ‖ + 1 := by linarith [norm_nonneg (U * Vᵀ)]
  let p : Polynomial ℝ := (-S).charpoly
  have hp_ne : p ≠ 0 := (-S).charpoly_monic.ne_zero
  have hroots_fin : {δ : ℝ | Polynomial.IsRoot p δ}.Finite :=
    (p.roots.toFinset.finite_toSet).subset fun δ hδ ↦ by
      simpa [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne] using hδ
  obtain ⟨δ, hδ_mem, hδ_nroot⟩ := ((Set.Ioo_infinite (div_pos hε hden)).sdiff hroots_fin).nonempty
  have hdet_ne : (S + δ • (1 : Matrix (Fin r) (Fin r) ℝ)).det ≠ 0 := fun h0 ↦ hδ_nroot <| by
    change Polynomial.eval δ (-S).charpoly = 0
    have hmat : Matrix.scalar (Fin r) δ - -S = S + δ • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij, add_comm]
    rwa [Matrix.eval_charpoly, hmat]
  have hS' : IsUnit (S + δ • (1 : Matrix (Fin r) (Fin r) ℝ)) :=
    (isUnit_iff_isUnit_det _).mpr hdet_ne.isUnit
  refine ⟨U * (S + δ • 1) * Vᵀ, mem_lowRankManifold_of_isUnitaryCols_of_isUnit hU hV hS', ?_,
    fun Z ↦ lowRankTangentProj_mul_mul_transpose_of_isUnitaryCols_of_isUnit hU hV hS' Z⟩
  have hdiff : U * (S + δ • 1) * Vᵀ - U * S * Vᵀ = δ • (U * Vᵀ) := by
    rw [Matrix.mul_add, Matrix.add_mul, add_sub_cancel_left, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_mem.1]
  calc δ * ‖U * Vᵀ‖ ≤ δ * (‖U * Vᵀ‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ_mem.1.le
    _ < η * (‖U * Vᵀ‖ + 1) := mul_lt_mul_of_pos_right hδ_mem.2 hden
    _ = ε := div_mul_cancel₀ ε hden.ne'

/-- **Exact reproduction of `factorTangentProj` by an augmented two-sided projector.** If
symmetric projectors `P_U` and `P_V` satisfy `P_U * U = U`, `P_U * (Z * V) = Z * V`,
`P_V * V = V`, and `P_V * (Zᵀ * U) = Zᵀ * U`, then
`P_U * factorTangentProj U V Z * P_V = factorTangentProj U V Z`. -/
theorem mul_factorTangentProj_mul_eq {P_U : Matrix m m ℝ} {P_V : Matrix n n ℝ}
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {Z : Matrix m n ℝ}
    (hPV_symm : P_V.IsSymm) (hU : P_U * U = U) (hZV : P_U * (Z * V) = Z * V)
    (hV : P_V * V = V) (hZtU : P_V * (Zᵀ * U) = Zᵀ * U) :
    P_U * factorTangentProj U V Z * P_V = factorTangentProj U V Z := by
  have hVt : Vᵀ * P_V = Vᵀ := by
    simpa only [transpose_mul, hPV_symm.eq] using congrArg transpose hV
  have hUtZ : Uᵀ * Z * P_V = Uᵀ * Z := by
    simpa only [transpose_mul, transpose_transpose, hPV_symm.eq, Matrix.mul_assoc] using
      congrArg transpose hZtU
  have hleft : P_U * factorTangentProj U V Z = factorTangentProj U V Z := by
    rw [factorTangentProj_def, Matrix.mul_add, Matrix.mul_sub]
    calc P_U * (U * Uᵀ * Z) - P_U * (U * Uᵀ * Z * V * Vᵀ) + P_U * (Z * V * Vᵀ)
        = (P_U * U) * Uᵀ * Z - (P_U * U) * Uᵀ * Z * V * Vᵀ + (P_U * (Z * V)) * Vᵀ := by
            simp only [Matrix.mul_assoc]
      _ = factorTangentProj U V Z := by rw [hU, hZV, factorTangentProj_def]
  rw [hleft, factorTangentProj_def, Matrix.add_mul, Matrix.sub_mul]
  calc U * Uᵀ * Z * P_V - U * Uᵀ * Z * V * Vᵀ * P_V + Z * V * Vᵀ * P_V
      = U * (Uᵀ * Z * P_V) - U * Uᵀ * Z * V * (Vᵀ * P_V) + Z * V * (Vᵀ * P_V) := by
          simp only [Matrix.mul_assoc]
    _ = U * Uᵀ * Z - U * Uᵀ * Z * V * Vᵀ + Z * V * Vᵀ := by
          rw [hUtZ, hVt]; simp only [Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
/-- **Pythagorean Frobenius identity between two-sided Galerkin and tangent-space projections.**
If symmetric idempotent projectors `P_U` and `P_V` satisfy `P_U * U = U`, `P_U * (Z * V) = Z * V`,
`P_V * V = V`, and `P_V * (Zᵀ * U) = Zᵀ * U`, then
`‖Z - P_U * Z * P_V‖ ^ 2 + ‖P_U * Z * P_V - factorTangentProj U V Z‖ ^ 2 =
  ‖Z - factorTangentProj U V Z‖ ^ 2`. -/
theorem frobenius_norm_sub_twoSidedProj_sq_add_sq_eq {P_U : Matrix m m ℝ} {P_V : Matrix n n ℝ}
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {Z : Matrix m n ℝ}
    (hPU_symm : P_U.IsSymm) (hPU_idem : P_U * P_U = P_U)
    (hPV_symm : P_V.IsSymm) (hPV_idem : P_V * P_V = P_V)
    (hU : P_U * U = U) (hZV : P_U * (Z * V) = Z * V)
    (hV : P_V * V = V) (hZtU : P_V * (Zᵀ * U) = Zᵀ * U) :
    ‖Z - P_U * Z * P_V‖ ^ 2 + ‖P_U * Z * P_V - factorTangentProj U V Z‖ ^ 2 =
      ‖Z - factorTangentProj U V Z‖ ^ 2 := by
  let W := P_U * Z * P_V - factorTangentProj U V Z
  have hW_fix : P_U * W * P_V = W := by
    dsimp [W]
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_factorTangentProj_mul_eq hPV_symm hU hZV hV hZtU]
    have h1 : P_U * (P_U * Z * P_V) * P_V = (P_U * P_U) * Z * (P_V * P_V) := by
      simp only [Matrix.mul_assoc]
    rw [h1, hPU_idem, hPV_idem]
  have horth : ⟪Z - P_U * Z * P_V, W⟫_ℝ = 0 := by
    rw [real_inner_comm, ← hW_fix,
      PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_right
        (P_U * W) P_V (Z - P_U * Z * P_V),
      PaperLib.NumericalAnalysis.LinearAlgebra.frobenius_real_inner_mul_left
        P_U W ((Z - P_U * Z * P_V) * P_Vᵀ),
      hPU_symm.eq, hPV_symm.eq]
    have hzero : P_U * ((Z - P_U * Z * P_V) * P_V) = 0 := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc (P_U * Z), hPV_idem]
      have h2 : P_U * (P_U * Z * P_V) = (P_U * P_U) * Z * P_V := by simp only [Matrix.mul_assoc]
      rw [h2, hPU_idem, Matrix.mul_assoc, sub_self]
    rw [hzero, inner_zero_right]
  have hsplit : Z - factorTangentProj U V Z = (Z - P_U * Z * P_V) + W := by dsimp [W]; abel
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- **Two-sided Galerkin projection dominates tangent-space projection.** Under the augmented-basis
conditions `P_U * U = U`, `P_U * (Z * V) = Z * V`, `P_V * V = V`, and `P_V * (Zᵀ * U) = Zᵀ * U` for
symmetric idempotent projectors `P_U` and `P_V`,
`‖Z - P_U * Z * P_V‖ ≤ ‖Z - factorTangentProj U V Z‖`. -/
theorem frobenius_norm_sub_twoSidedProj_le_sub_factorTangentProj
    {P_U : Matrix m m ℝ} {P_V : Matrix n n ℝ}
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {Z : Matrix m n ℝ}
    (hPU_symm : P_U.IsSymm) (hPU_idem : P_U * P_U = P_U)
    (hPV_symm : P_V.IsSymm) (hPV_idem : P_V * P_V = P_V)
    (hU : P_U * U = U) (hZV : P_U * (Z * V) = Z * V)
    (hV : P_V * V = V) (hZtU : P_V * (Zᵀ * U) = Zᵀ * U) :
    ‖Z - P_U * Z * P_V‖ ≤ ‖Z - factorTangentProj U V Z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sub_twoSidedProj_sq_add_sq_eq hPU_symm hPU_idem hPV_symm hPV_idem
      hU hZV hV hZtU, sq_nonneg ‖P_U * Z * P_V - factorTangentProj U V Z‖]

open scoped Matrix.Norms.Frobenius in
/-- Range-projector corollary of two-sided Galerkin dominance: if `K : Matrix m p ℝ` and
`L : Matrix n q ℝ` contain `U`, `Z * V` and `V`, `Zᵀ * U` in their column spaces respectively, then
`‖Z - K.rangeProjector * Z * L.rangeProjector‖ ≤ ‖Z - factorTangentProj U V Z‖`. -/
theorem frobenius_norm_sub_rangeProjector_mul_le_sub_factorTangentProj {p q : Type*}
    [Fintype p] [Fintype q] {K : Matrix m p ℝ} {L : Matrix n q ℝ}
    {U : Matrix m r_t ℝ} {V : Matrix n r_t ℝ} {Z : Matrix m n ℝ}
    (hU : LinearMap.range U.mulVecLin ≤ LinearMap.range K.mulVecLin)
    (hZV : LinearMap.range (Z * V).mulVecLin ≤ LinearMap.range K.mulVecLin)
    (hV : LinearMap.range V.mulVecLin ≤ LinearMap.range L.mulVecLin)
    (hZtU : LinearMap.range (Zᵀ * U).mulVecLin ≤ LinearMap.range L.mulVecLin) :
    ‖Z - K.rangeProjector * Z * L.rangeProjector‖ ≤ ‖Z - factorTangentProj U V Z‖ :=
  frobenius_norm_sub_twoSidedProj_le_sub_factorTangentProj
    (isSymm_rangeProjector K) (rangeProjector_mul_self K)
    (isSymm_rangeProjector L) (rangeProjector_mul_self L)
    (rangeProjector_mul_of_range_le hU) (rangeProjector_mul_of_range_le hZV)
    (rangeProjector_mul_of_range_le hV) (rangeProjector_mul_of_range_le hZtU)

end TangentProjectionsAndGalerkin

section KochLubichEvolution

/-- Entrywise characterization of `HasDerivAt` for real matrix curves. -/
theorem hasDerivAt_matrix_iff {m n : Type*}
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  simp only [HasDerivAt, hasDerivAtFilter_iff_hasFDerivAtFilter,
    hasFDerivAtFilter_iff_isLittleOTVS]
  exact (Asymptotics.isLittleOTVS_pi (ι := m) (E := fun _ ↦ n → ℝ)).trans
    (forall_congr' fun _ ↦ Asymptotics.isLittleOTVS_pi (ι := n) (E := fun _ ↦ ℝ))

/-- Matrix transpose commutes with time differentiation. -/
theorem HasDerivAt.matrix_transpose {m n : Type*}
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} (h : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t :=
  hasDerivAt_matrix_iff.mpr fun i j ↦ hasDerivAt_matrix_iff.mp h j i

/-- Product rule for real matrix curves: `(A * B)' = A' * B + A * B'`. -/
theorem HasDerivAt.matrix_mul {m n p : Type*} [Fintype n]
    {A : ℝ → Matrix m n ℝ} {B : ℝ → Matrix n p ℝ}
    {A' : Matrix m n ℝ} {B' : Matrix n p ℝ} {t : ℝ}
    (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s ↦ A s * B s) (A' * B t + A t * B') t := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i k
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hA i j).mul (hB j k)

/-- Orthogonality gauge identity `Uᵀ * U' = 0` for the Koch–Lubich basis evolution equation
`U' = (1 - U * Uᵀ) * W` when `U.IsUnitaryCols`. -/
theorem kochLubich_transpose_mul_eq_zero {m p q : Type*} [Fintype m] [Fintype p] [DecidableEq m]
    [DecidableEq p] {U : Matrix m p ℝ} (hU : U.IsUnitaryCols) (W : Matrix m q ℝ) :
    Uᵀ * ((1 - U * Uᵀ) * W) = 0 := by
  have hUtU : Uᵀ * U = 1 := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using isUnitaryCols_iff.mp hU
  calc Uᵀ * ((1 - U * Uᵀ) * W) = (Uᵀ - (Uᵀ * U) * Uᵀ) * W := by
          rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    _ = 0 := by rw [hUtU, Matrix.one_mul, sub_self, Matrix.zero_mul]

/-- **Koch–Lubich dynamical low-rank factor evolution identity.** If curves
`U : ℝ → Matrix m (Fin r) ℝ`, `S : ℝ → Matrix (Fin r) (Fin r) ℝ`, and `V : ℝ → Matrix n (Fin r) ℝ`
have derivatives `U'`, `S'`, `V'` at `t` satisfying the Koch–Lubich equations for `Z` with
`(U t).IsUnitaryCols`, `(V t).IsUnitaryCols`, and `IsUnit (S t)`, then `(U t)ᵀ * U' = 0`,
`(V t)ᵀ * V' = 0`, and `s ↦ U s * S s * (V s)ᵀ` has derivative
`factorTangentProj (U t) (V t) Z = lowRankTangentProj (U t * S t * (V t)ᵀ) Z` at `t`. -/
theorem hasDerivAt_kochLubich_mul {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {r : ℕ}
    {U : ℝ → Matrix m (Fin r) ℝ} {S : ℝ → Matrix (Fin r) (Fin r) ℝ}
    {V : ℝ → Matrix n (Fin r) ℝ}
    {U' : Matrix m (Fin r) ℝ} {S' : Matrix (Fin r) (Fin r) ℝ} {V' : Matrix n (Fin r) ℝ}
    {Z : Matrix m n ℝ} {t : ℝ}
    (hU : HasDerivAt U U' t) (hS : HasDerivAt S S' t) (hV : HasDerivAt V V' t)
    (hUt : (U t).IsUnitaryCols) (hVt : (V t).IsUnitaryCols) (hSt : IsUnit (S t))
    (hU' : U' = (1 - U t * (U t)ᵀ) * Z * V t * (S t)⁻¹)
    (hS' : S' = (U t)ᵀ * Z * V t)
    (hV' : V' = (1 - V t * (V t)ᵀ) * Zᵀ * U t * ((S t)⁻¹)ᵀ) :
    (U t)ᵀ * U' = 0 ∧ (V t)ᵀ * V' = 0 ∧
      HasDerivAt (fun s ↦ U s * S s * (V s)ᵀ) (factorTangentProj (U t) (V t) Z) t ∧
      HasDerivAt (fun s ↦ U s * S s * (V s)ᵀ)
        (lowRankTangentProj (U t * S t * (V t)ᵀ) Z) t := by
  have hS_det : IsUnit (S t).det := (isUnit_iff_isUnit_det (S t)).mp hSt
  have haugeU : (U t)ᵀ * U' = 0 := by
    rw [hU', Matrix.mul_assoc ((1 - U t * (U t)ᵀ)), Matrix.mul_assoc ((1 - U t * (U t)ᵀ))]
    exact kochLubich_transpose_mul_eq_zero hUt _
  have haugeV : (V t)ᵀ * V' = 0 := by
    rw [hV', Matrix.mul_assoc ((1 - V t * (V t)ᵀ)), Matrix.mul_assoc ((1 - V t * (V t)ᵀ))]
    exact kochLubich_transpose_mul_eq_zero hVt _
  have hprod : HasDerivAt (fun s ↦ U s * S s * (V s)ᵀ)
      ((U' * S t + U t * S') * (V t)ᵀ + (U t * S t) * V'ᵀ) t :=
    HasDerivAt.matrix_mul (HasDerivAt.matrix_mul hU hS) (HasDerivAt.matrix_transpose hV)
  have hterm1 : U' * S t * (V t)ᵀ = Z * V t * (V t)ᵀ - U t * (U t)ᵀ * Z * V t * (V t)ᵀ := by
    rw [hU', Matrix.mul_assoc _ (S t)⁻¹, nonsing_inv_mul (S t) hS_det, Matrix.mul_one]
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  have hterm2 : U t * S' * (V t)ᵀ = U t * (U t)ᵀ * Z * V t * (V t)ᵀ := by
    rw [hS']; simp only [Matrix.mul_assoc]
  have hterm3 : (U t * S t) * V'ᵀ = U t * (U t)ᵀ * Z - U t * (U t)ᵀ * Z * V t * (V t)ᵀ := by
    have hVtr : V'ᵀ = (S t)⁻¹ * (U t)ᵀ * Z * (1 - V t * (V t)ᵀ) := by
      rw [hV']
      simp only [transpose_mul, transpose_transpose, transpose_sub, transpose_one, Matrix.mul_assoc]
    rw [hVtr]
    calc (U t * S t) * ((S t)⁻¹ * (U t)ᵀ * Z * (1 - V t * (V t)ᵀ))
        = U t * (S t * (S t)⁻¹) * (U t)ᵀ * Z * (1 - V t * (V t)ᵀ) := by
            simp only [Matrix.mul_assoc]
      _ = U t * (U t)ᵀ * Z - U t * (U t)ᵀ * Z * V t * (V t)ᵀ := by
            rw [mul_nonsing_inv (S t) hS_det, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  have hsum : (U' * S t + U t * S') * (V t)ᵀ + (U t * S t) * V'ᵀ =
      factorTangentProj (U t) (V t) Z := by
    rw [Matrix.add_mul, hterm1, hterm2, hterm3, factorTangentProj_def]; abel
  rw [hsum] at hprod
  have htang := lowRankTangentProj_mul_mul_transpose_of_isUnitaryCols_of_isUnit hUt hVt hSt Z
  exact ⟨haugeU, haugeV, hprod, htang.symm ▸ hprod⟩

end KochLubichEvolution

/-! ### 4. Concrete `Fin 2` Benchmark & Strict Galerkin Improvement Witnesses -/

section Witnesses

private lemma isUnitaryCols_e0_fin_two :
    (Matrix.of fun (i : Fin 2) (_ : Fin 1) ↦ if i = 0 then (1 : ℝ) else 0).IsUnitaryCols := by
  rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]

/-- Positive witness for `Matrix.IsOrthonormalRangeBasis` on `Matrix (Fin 2) (Fin 1) ℝ`. -/
theorem exists_isOrthonormalRangeBasis_fin_two :
    ∃ (X Q : Matrix (Fin 2) (Fin 1) ℝ), X ≠ 0 ∧ IsOrthonormalRangeBasis X Q := by
  let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  exact ⟨Q, Q, fun h0 ↦ by simpa [Q] using congr_fun₂ h0 0 0, ⟨isUnitaryCols_e0_fin_two, rfl⟩⟩

/-- Negative witness for `Matrix.IsOrthonormalRangeBasis` on `Matrix (Fin 2) (Fin 1) ℝ`. -/
theorem exists_not_isOrthonormalRangeBasis_fin_two :
    ∃ (X Q : Matrix (Fin 2) (Fin 1) ℝ), ¬ IsOrthonormalRangeBasis X Q :=
  ⟨0, 0, fun h ↦ not_isUnitaryCols_zero h.1⟩

/-- Positive membership witness for `lowRankManifold (Fin 2) (Fin 2) 1`. -/
theorem exists_mem_lowRankManifold_fin_two :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℝ, Y ∈ lowRankManifold (Fin 2) (Fin 2) 1 :=
  ⟨_, mem_lowRankManifold_of_isUnitaryCols_of_isUnit
    isUnitaryCols_e0_fin_two isUnitaryCols_e0_fin_two isUnit_one⟩

/-- Negative membership witness for `lowRankManifold (Fin 2) (Fin 2) 1`. -/
theorem exists_not_mem_lowRankManifold_fin_two :
    ∃ Y : Matrix (Fin 2) (Fin 2) ℝ, Y ∉ lowRankManifold (Fin 2) (Fin 2) 1 :=
  ⟨0, by simp⟩

open scoped Matrix.Norms.Frobenius in
/-- **Strict improvement of BUG two-sided Galerkin projection over tangent-space projection on
`Fin 2`.** For `Y = diag(1, 0) ∈ lowRankManifold (Fin 2) (Fin 2) 1` (`Y = U * 1 * Uᵀ` with
`U = (1, 0)ᵀ`) and `Z = Matrix.of ![![0, 1], ![1, 1]]`, the BUG augmented bases
`K = fromCols U (Z * U)` and `L = fromCols U (Zᵀ * U)` have `K.rangeProjector = 1` and
`L.rangeProjector = 1`, yielding zero Galerkin projection residual `‖Z - P_U * Z * P_V‖ = 0`
strictly smaller than the tangent-space projection residual `‖Z - lowRankTangentProj Y Z‖ = 1`. -/
theorem exists_strict_galerkin_lt_lowRankTangentProj_fin_two :
    ∃ (U V : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
      (Z : Matrix (Fin 2) (Fin 2) ℝ),
      let Y := U * S * Vᵀ
      let P_U := (fromCols U (Z * V)).rangeProjector
      let P_V := (fromCols V (Zᵀ * U)).rangeProjector
      U.IsUnitaryCols ∧ V.IsUnitaryCols ∧ IsUnit S ∧
        Y ∈ lowRankManifold (Fin 2) (Fin 2) 1 ∧
        ‖Z - P_U * Z * P_V‖ = 0 ∧
        ‖Z - lowRankTangentProj Y Z‖ = 1 ∧
        ‖Z - P_U * Z * P_V‖ < ‖Z - lowRankTangentProj Y Z‖ := by
  let U : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 0 else 1
  have hU : U.IsUnitaryCols := isUnitaryCols_e0_fin_two
  have hZt : Zᵀ = Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [Z]
  have hK_top : LinearMap.range (fromCols U (Z * U)).mulVecLin = ⊤ := by
    rw [eq_top_iff]; intro y _
    refine ⟨Sum.elim (fun _ ↦ y 0) (fun _ ↦ y 1), ?_⟩
    ext i; fin_cases i <;> simp [U, Z, fromCols, mulVec, dotProduct, Matrix.mul_apply]
  have hone_top : LinearMap.range (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVecLin = ⊤ := by
    rw [mulVecLin_one, LinearMap.range_id]
  have hPU : (fromCols U (Z * U)).rangeProjector = 1 := by
    rw [rangeProjector_eq_of_range_eq (hK_top.trans hone_top.symm), rangeProjector_one]
  have hPV : (fromCols U (Zᵀ * U)).rangeProjector = 1 := hZt.symm ▸ hPU
  have hgal0 : ‖Z - (fromCols U (Z * U)).rangeProjector * Z *
      (fromCols U (Zᵀ * U)).rangeProjector‖ = 0 := by
    rw [hPU, hPV, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero]
  have hres : Z - lowRankTangentProj (U * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Uᵀ) Z =
      Matrix.single 1 1 (1 : ℝ) := by
    rw [lowRankTangentProj_mul_mul_transpose_of_isUnitaryCols_of_isUnit hU hU isUnit_one Z,
      sub_factorTangentProj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [U, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single]
  have htan1 : ‖Z - lowRankTangentProj (U * (1 : Matrix (Fin 1) (Fin 1) ℝ) * Uᵀ) Z‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [hres, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_two, Matrix.single]
  exact ⟨U, U, 1, Z, hU, hU, isUnit_one,
    mem_lowRankManifold_of_isUnitaryCols_of_isUnit hU hU isUnit_one,
    hgal0, htan1, by rw [hgal0, htan1]; exact zero_lt_one⟩

end Witnesses

end Matrix
