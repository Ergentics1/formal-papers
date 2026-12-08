module

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.InnerProductSpace.FanDominance
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

import PaperLib.Analysis.Matrix.SubmatrixSingularValues
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Mirsky's Low-Rank Optimality Theorem and Positive-Semidefinite Eigen-Truncation

This module establishes Mirsky's singular-value tail-shift and unitarily invariant norm low-rank
approximation optimality theorems for finite matrices, together with symmetric positive-semidefinite
principal-subspace truncation, Loewner-order singular-value monotonicity, and orthogonal-block
Frobenius decomposition:

1. **Singular-value tail shift and Mirsky's theorem (`[RCLike 𝕜]`)**:
   - Additive index bound `(S + T).singularValues (m + n) ≤ S.singularValues m + T.singularValues n`
     and rank-`r` perturbation tail shift `σ_{j + r}(A) ≤ σ_j(A - X)` for `X.rank ≤ r`
     (`LinearMap.singularValues_add_le_of_rank_le`, `Matrix.singularValues_sub_le_of_rank_le`).
   - Exact spectrum of the truncated-SVD residual:
     `σ_j(A - A.truncatedSVD r) = σ_{j + r}(A)`
     (`Matrix.singularValues_sub_truncatedSVD`).
   - **Mirsky's theorem** (`Matrix.mirsky_unitarilyInvariantSeminorm`): for every matrix `A`, every
     `X` with `X.rank ≤ r`, and every unitarily invariant seminorm `N`,
     `N (toEuclideanLin (A - A.truncatedSVD r)) ≤ N (toEuclideanLin (A - X))`.
2. **Symmetric PSD SVD identity and principal-subspace truncation (`ℝ`)**:
   - For any real symmetric positive-semidefinite matrix `M` and any compact SVD `D` of `M`,
     left and right singular vectors agree on every positive singular value
     (`Matrix.PosSemidef.col_U_eq_col_V_of_pos`) and `D.U * diagonal D.s * D.Uᵀ = M`
     (`Matrix.PosSemidef.mul_diagonal_mul_transpose_eq`).
   - Subspace compression `Matrix.projCompress U M = U * Uᵀ * M * U * Uᵀ` and deterministic
     rank-`r` symmetric SVD truncation `Matrix.symmPosSemidefTruncSVD M r`: both the truncation and
     its residual `M - symmPosSemidefTruncSVD M r` are symmetric positive semidefinite,
     `(symmPosSemidefTruncSVD M r).rank ≤ r`, and every ordered thin SVD of `M` attains Mirsky's
     lower bound across all unitarily invariant seminorms.
3. **Loewner-order singular-value monotonicity and orthogonal-block Frobenius splitting**:
   - Whenever `0 ⪯ A ⪯ B` (`A.PosSemidef` and `(B - A).PosSemidef`), every singular value and
     every unitarily invariant seminorm is monotone:
     `(toEuclideanLin A).singularValues j ≤ (toEuclideanLin B).singularValues j` and
     `N (toEuclideanLin A) ≤ N (toEuclideanLin B)`.
   - Four-block Frobenius Pythagorean identity `‖E‖_F^2 = ‖Uᵀ E U‖_F^2 + ‖U_perpᵀ E U‖_F^2 +
     ‖Uᵀ E U_perp‖_F^2 + ‖U_perpᵀ E U_perp‖_F^2` for complementary orthonormal column frames.
4. **Concrete `Fin 2` attainment and strict suboptimality witnesses**.

## Main declarations

* `LinearMap.singularValues_add_index_le`, `LinearMap.singularValues_add_le_of_rank_le`:
  operator singular-value index shift and rank-perturbation lower bound.
* `Matrix.singularValues_sub_le_of_rank_le`, `Matrix.singularValues_sub_truncatedSVD`,
  `Matrix.kyFanSum_sub_truncatedSVD_le`, `Matrix.mirsky_unitarilyInvariantSeminorm`: Mirsky's
  low-rank approximation theorem in every unitarily invariant seminorm.
* `Matrix.PosSemidef.col_U_eq_col_V_of_pos`, `Matrix.PosSemidef.mul_diagonal_mul_transpose_eq`,
  `Matrix.projCompress`, `Matrix.symmPosSemidefTruncSVD`,
  `Matrix.posSemidef_symmPosSemidefTruncSVD`, `Matrix.posSemidef_sub_symmPosSemidefTruncSVD`,
  `Matrix.rank_symmPosSemidefTruncSVD_le`, `Matrix.mirsky_symmPosSemidefTruncSVD`:
  symmetric positive-semidefinite eigen-truncation and unitarily invariant optimality.
* `Matrix.PosSemidef.singularValues_le_of_sub`, `Matrix.PosSemidef.kyFanSum_le_of_sub`,
  `Matrix.PosSemidef.unitarilyInvariantSeminorm_le_of_sub`,
  `Matrix.PosSemidef.frobenius_norm_le_of_sub`, `Matrix.frobenius_norm_sq_orth_block`:
  Loewner-order monotonicity and complementary orthonormal block Frobenius decomposition.
* `Matrix.exists_mirsky_attainment_fin_two`, `Matrix.exists_strict_mirsky_suboptimal_fin_two`:
  explicit `Fin 2` attainment and strict suboptimality witnesses.
-/

public section

open Module InnerProductSpace
open scoped Matrix InnerProductSpace

/-! ### 1. Singular-Value Tail Shift and Mirsky's Theorem -/

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Additive index inequality for singular values of finite-dimensional linear maps:
`(S + T).singularValues (m + n) ≤ S.singularValues m + T.singularValues n`. -/
theorem singularValues_add_index_le (S T : E →ₗ[𝕜] F) (m n : ℕ) :
    (S + T).singularValues (m + n) ≤ S.singularValues m + T.singularValues n := by
  let Sc := S.toContinuousLinearMap
  let Tc := T.toContinuousLinearMap
  have hS : S.singularValues m = (Sc.singularValue m : ℝ) :=
    (ContinuousLinearMap.singularValue_eq_linearMap_singularValues Sc m).symm
  have hT : T.singularValues n = (Tc.singularValue n : ℝ) :=
    (ContinuousLinearMap.singularValue_eq_linearMap_singularValues Tc n).symm
  have hST : (S + T).singularValues (m + n) = ((Sc + Tc).singularValue (m + n) : ℝ) :=
    (ContinuousLinearMap.singularValue_eq_linearMap_singularValues (Sc + Tc) (m + n)).symm
  rw [hS, hT, hST]
  exact_mod_cast ContinuousLinearMap.singularValue_add_index_le Sc Tc m n

/-- **Singular-value rank-perturbation shift**: if `finrank 𝕜 (range B) ≤ r`, then
`(A + B).singularValues (j + r) ≤ A.singularValues j` for every `j : ℕ`. -/
theorem singularValues_add_le_of_rank_le (A B : E →ₗ[𝕜] F) {r : ℕ}
    (hB : finrank 𝕜 (range B) ≤ r) (j : ℕ) :
    (A + B).singularValues (j + r) ≤ A.singularValues j := by
  let Bc := B.toContinuousLinearMap
  have hBr : (Bc : E →ₗ[𝕜] F).rank ≤ r := by
    have hrk : (finrank 𝕜 (LinearMap.range B) : Cardinal) = LinearMap.rank B :=
      Module.finrank_eq_rank 𝕜 (LinearMap.range B)
    have hle : (finrank 𝕜 (LinearMap.range B) : Cardinal) ≤ r := Nat.cast_le.mpr hB
    exact hrk ▸ hle
  have hzero : B.singularValues r = 0 := by
    have hBc : B.singularValues r = (Bc.singularValue r : ℝ) :=
      (ContinuousLinearMap.singularValue_eq_linearMap_singularValues Bc r).symm
    rw [hBc, ContinuousLinearMap.singularValue_eq_zero_of_rank_le hBr, NNReal.coe_zero]
  simpa only [hzero, add_zero] using singularValues_add_index_le A B j r

end LinearMap

namespace Matrix

section MirskyGeneral

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- Additive rank-perturbation tail shift for matrices: if `B.rank ≤ r`, then
`(toEuclideanLin (A + B)).singularValues (j + r) ≤ (toEuclideanLin A).singularValues j`. -/
private theorem singularValues_add_le_of_rank_le (A B : Matrix m n 𝕜) {r : ℕ}
    (hB : B.rank ≤ r) (j : ℕ) :
    (toEuclideanLin (A + B)).singularValues (j + r) ≤ (toEuclideanLin A).singularValues j := by
  rw [LinearEquiv.map_add]
  refine LinearMap.singularValues_add_le_of_rank_le _ _ ?_ j
  rwa [← B.rank_eq_finrank_range_toEuclideanLin]

/-- **Mirsky singular-value tail lower bound**: for any matrix `X` of rank at most `r` and every
`j : ℕ`, `(toEuclideanLin A).singularValues (j + r) ≤ (toEuclideanLin (A - X)).singularValues j`. -/
theorem singularValues_sub_le_of_rank_le (A X : Matrix m n 𝕜) {r : ℕ} (hX : X.rank ≤ r) (j : ℕ) :
    (toEuclideanLin A).singularValues (j + r) ≤ (toEuclideanLin (A - X)).singularValues j := by
  have hadd : A - X + X = A := sub_add_cancel A X
  have h := singularValues_add_le_of_rank_le (A - X) X hX j
  rwa [hadd] at h

private def modAddShiftEquiv (N r : ℕ) (hr : r < N) : Fin N ≃ Fin N where
  toFun k := ⟨(k.1 + r) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt hr)⟩
  invFun k := ⟨(k.1 + (N - r)) % N, Nat.mod_lt _ (Nat.zero_lt_of_lt hr)⟩
  left_inv k := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show k.1 + r + (N - r) = k.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.2]
  right_inv k := by
    ext
    dsimp only
    rw [Nat.mod_add_mod, show k.1 + (N - r) + r = k.1 + N by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.2]

private lemma modAddShiftEquiv_apply_lt {N r : ℕ} (hr : r < N) (k : Fin N) (hk : (k : ℕ) < N - r) :
    ((modAddShiftEquiv N r hr k : Fin N) : ℕ) = (k : ℕ) + r := by
  change (k.1 + r) % N = k.1 + r
  exact Nat.mod_eq_of_lt (by omega)

private lemma modAddShiftEquiv_apply_ge {N r : ℕ} (hr : r < N) (k : Fin N)
    (hk : N - r ≤ (k : ℕ)) :
    ((modAddShiftEquiv N r hr k : Fin N) : ℕ) < r := by
  change (k.1 + r) % N < r
  have hle : N ≤ k.1 + r := by omega
  have hlt : k.1 + r - N < N := by omega
  have hmod : (k.1 + r) % N = k.1 + r - N := by
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt]
  omega

/-- **Exact singular values of the truncated-SVD residual**: for every matrix `A`, truncation rank
`r : ℕ`, and index `j : ℕ`,
`(toEuclideanLin (A - A.truncatedSVD r)).singularValues j =`
`  (toEuclideanLin A).singularValues (j + r)`.
-/
theorem singularValues_sub_truncatedSVD (A : Matrix m n 𝕜) (r j : ℕ) :
    (toEuclideanLin (A - A.truncatedSVD r)).singularValues j =
      (toEuclideanLin A).singularValues (j + r) := by
  refine le_antisymm ?_ (singularValues_sub_le_of_rank_le A (A.truncatedSVD r)
    (A.rank_truncatedSVD_le r) j)
  let L := toEuclideanLin A
  let N := finrank 𝕜 (EuclideanSpace 𝕜 n)
  let v := L.rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < r}
  let P : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n := V.starProjection.toLinearMap
  let R : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 m := L - L ∘ₗ P
  have hR_eq : toEuclideanLin (A - A.truncatedSVD r) = R := by
    rw [map_sub, truncatedSVD_def, LinearEquiv.apply_symm_apply]
  rw [hR_eq]
  rcases le_or_gt N r with hNr | hrN
  · have hV : V = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro x
      exact (v.mem_spanIndices_iff).mpr fun i hi ↦
        absurd (lt_of_lt_of_le i.2 hNr) hi
    have hR0 : R = 0 := LinearMap.ext fun x ↦ by
      simp [R, P, hV, Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top]
    rw [hR0, LinearMap.singularValues_zero, Finsupp.zero_apply]
    exact L.singularValues_nonneg _
  · let π := modAddShiftEquiv N r hrN
    let e : OrthonormalBasis (Fin N) 𝕜 (EuclideanSpace 𝕜 n) := v.reindex π.symm
    let μ : Fin N → ℝ := fun k ↦
      if (k : ℕ) < N - r then L.singularValues (k + r) ^ 2 else 0
    have hμ_anti : Antitone μ := by
      intro a b hab
      dsimp only [μ]
      by_cases ha : (a : ℕ) < N - r <;> by_cases hb : (b : ℕ) < N - r
      · simp only [ha, hb, ↓reduceIte]
        exact L.sq_singularValues_antitone (Nat.add_le_add_right hab r)
      · simp only [ha, hb, ↓reduceIte]
        exact sq_nonneg _
      · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hab) hb) ha
      · simp only [ha, hb, ↓reduceIte, le_rfl]
    have heig : ∀ k : Fin N, (LinearMap.adjoint R ∘ₗ R) (e k) = (μ k : 𝕜) • e k := by
      intro k
      refine ext_inner_right 𝕜 fun x ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
      have hek : e k = v (π k) := by simp [e]
      rw [hek]
      by_cases hk : (k : ℕ) < N - r
      · have hge : r ≤ ((π k : Fin N) : ℕ) := by
          rw [modAddShiftEquiv_apply_lt hrN k hk]
          exact Nat.le_add_left r k.1
        have hv_orth : v (π k) ∈ Vᗮ := by
          rw [v.orthogonal_spanIndices]
          exact v.mem_spanIndices_of_mem (by simp [hge])
        have hP0 : P (v (π k)) = 0 := (Submodule.starProjection_apply_eq_zero_iff V).mpr hv_orth
        have hRk : R (v (π k)) = L (v (π k)) := by simp [R, hP0]
        have hPx_orth : inner 𝕜 (v (π k)) (P x) = 0 :=
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal V (v (π k))).mp hv_orth (P x)
            (Submodule.starProjection_apply_mem V x))
        have hinner : inner 𝕜 (R (v (π k))) (R x) =
            inner 𝕜 ((LinearMap.adjoint L ∘ₗ L) (v (π k))) (x - P x) := by
          rw [hRk, show R x = L (x - P x) from by simp [R, map_sub], LinearMap.comp_apply,
            LinearMap.adjoint_inner_left]
        rw [hinner, L.adjoint_comp_self_rightSingularBasis, inner_smul_left, inner_sub_right,
          hPx_orth, sub_zero, modAddShiftEquiv_apply_lt hrN k hk]
        simp only [μ, hk, ↓reduceIte, RCLike.conj_ofReal, inner_smul_left, v]
      · have hlt : ((π k : Fin N) : ℕ) < r := modAddShiftEquiv_apply_ge hrN k (not_lt.mp hk)
        have hv_mem : v (π k) ∈ V := v.mem_spanIndices_of_mem hlt
        have hPself : P (v (π k)) = v (π k) := Submodule.starProjection_eq_self_iff.mpr hv_mem
        have hRk : R (v (π k)) = 0 := by simp [R, hPself]
        simp [μ, hk, hRk]
    rcases lt_or_ge j N with hj | hj
    · have hsq : R.singularValues j ^ 2 = μ ⟨j, hj⟩ := by
        simpa only [Fin.val_mk] using R.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
          hμ_anti heig ⟨j, hj⟩
      dsimp only [μ, Fin.val_mk] at hsq
      split_ifs at hsq with hjr
      · exact ((sq_eq_sq₀ (R.singularValues_nonneg j)
          (L.singularValues_nonneg (j + r))).mp hsq).le
      · have hNj : N ≤ j + r := by omega
        rw [L.singularValues_of_finrank_le hNj, sq_eq_zero_iff.mp hsq]
    · rw [R.singularValues_of_finrank_le hj, L.singularValues_of_finrank_le (by omega)]

/-- **Ky Fan dominance for low-rank approximations**: for every `A X : Matrix m n 𝕜` with
`X.rank ≤ r` and every `k : ℕ`,
`(toEuclideanLin (A - A.truncatedSVD r)).kyFanSum k ≤ (toEuclideanLin (A - X)).kyFanSum k`. -/
theorem kyFanSum_sub_truncatedSVD_le (A X : Matrix m n 𝕜) {r : ℕ} (hX : X.rank ≤ r) (k : ℕ) :
    (toEuclideanLin (A - A.truncatedSVD r)).kyFanSum k ≤
      (toEuclideanLin (A - X)).kyFanSum k := by
  simp only [LinearMap.kyFanSum_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [A.singularValues_sub_truncatedSVD r j]
  exact A.singularValues_sub_le_of_rank_le X hX j

/-- **Mirsky's low-rank approximation theorem in every unitarily invariant norm**: for every matrix
`A : Matrix m n 𝕜`, every `X : Matrix m n 𝕜` with `X.rank ≤ r`, and every unitarily invariant
seminorm `N`, the truncated SVD `A.truncatedSVD r` minimizes the approximation error:
`N (toEuclideanLin (A - A.truncatedSVD r)) ≤ N (toEuclideanLin (A - X))`. -/
theorem mirsky_unitarilyInvariantSeminorm (A X : Matrix m n 𝕜) {r : ℕ} (hX : X.rank ≤ r)
    (N : TauCeti.UnitarilyInvariantSeminorm 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 m)) :
    N (toEuclideanLin (A - A.truncatedSVD r)) ≤ N (toEuclideanLin (A - X)) :=
  N.map_le_of_kyFanSum_le (A.kyFanSum_sub_truncatedSVD_le X hX)

end MirskyGeneral

/-! ### 2. Symmetric Positive-Semidefinite Principal-Subspace Eigen-Truncation -/

section SymmetricPSD

/-- For any real symmetric positive-semidefinite matrix `M` and any compact SVD `D` of `M`,
the left and right singular vectors coincide at every index with a positive singular value. -/
theorem PosSemidef.col_U_eq_col_V_of_pos {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d k} (hD : D.IsCompactSVD M)
    (i : Fin k) (hi : 0 < D.s i) :
    (fun r ↦ D.U r i) = (fun r ↦ D.V r i) := by
  let u : Fin d → ℝ := fun r ↦ D.U r i
  let v : Fin d → ℝ := fun r ↦ D.V r i
  have hMv : M *ᵥ v = D.s i • u := hD.mulVec_col_V i
  have hMu : M *ᵥ u = D.s i • v := by
    have hMt : Mᵀ = M := hM.isHermitian
    simpa only [hMt] using hD.transpose_mulVec_col_U i
  have hMeig : M *ᵥ (u - v) = (-(D.s i)) • (u - v) := by
    rw [mulVec_sub, hMu, hMv]
    ext r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hpsd : 0 ≤ dotProduct (u - v) (M *ᵥ (u - v)) := by
    simpa only [star_trivial] using hM.dotProduct_mulVec_nonneg (u - v)
  have hneg : 0 ≤ -(D.s i) * dotProduct (u - v) (u - v) := by
    simpa only [hMeig, dotProduct_smul, smul_eq_mul] using hpsd
  have hnonneg : 0 ≤ dotProduct (u - v) (u - v) :=
    Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (u r - v r)
  have hdot_le : dotProduct (u - v) (u - v) ≤ 0 := by nlinarith
  have hdot_eq : dotProduct (u - v) (u - v) = 0 := le_antisymm hdot_le hnonneg
  ext r
  have hsq : (u r - v r) ^ 2 = 0 := by
    have hle := Finset.single_le_sum (f := fun j ↦ (u j - v j) ^ 2)
      (fun j _ ↦ sq_nonneg (u j - v j)) (Finset.mem_univ r)
    have hsum_zero : ∑ j : Fin d, (u j - v j) ^ 2 = 0 := by
      simpa only [dotProduct, Pi.sub_apply, sq] using hdot_eq
    linarith [sq_nonneg (u r - v r)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Symmetric spectral reconstruction from any compact SVD of a real symmetric positive-semidefinite
matrix `M`: `D.U * diagonal D.s * D.Uᵀ = M`. -/
theorem PosSemidef.mul_diagonal_mul_transpose_eq {d k : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d k} (hD : D.IsCompactSVD M) :
    D.U * diagonal D.s * D.Uᵀ = M := by
  let Dsym : CompactSVD d d k := ⟨D.U, D.s, D.U⟩
  have hsym_eval : Dsym.eval = D.U * diagonal D.s * D.Uᵀ := rfl
  rw [← hsym_eval, Dsym.eval_eq_sum_vecMulVec, hD.eq_sum_smul_vecMulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_lt_of_le (hD.2.2.1 i) with h0 | hpos
  · simp [Dsym, ← h0]
  · simp only [Dsym, hM.col_U_eq_col_V_of_pos hD i hpos]

/-- Orthogonal subspace compression `U * Uᵀ * M * U * Uᵀ` of a square matrix `M` onto the column
span of `U`. -/
def projCompress {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  U * Uᵀ * M * U * Uᵀ

/-- Definitional formula for `Matrix.projCompress`. -/
theorem projCompress_def {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    projCompress U M = U * Uᵀ * M * U * Uᵀ := by rfl

@[simp, grind =]
theorem projCompress_zero_right {d k : ℕ} (U : Matrix (Fin d) (Fin k) ℝ) :
    projCompress U (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [projCompress]

@[simp, grind =]
theorem projCompress_zero_left {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    projCompress (0 : Matrix (Fin d) (Fin k) ℝ) M = 0 := by
  simp [projCompress]

/-- Deterministic rank-`r` symmetric SVD truncation `U_r * U_rᵀ * M * U_r * U_rᵀ` of a square real
matrix `M`, where `U_r` consists of the leading `min r d` left singular columns of
`canonicalThinSVD M`. -/
noncomputable def symmPosSemidefTruncSVD {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    Matrix (Fin d) (Fin d) ℝ :=
  let D := canonicalThinSVD M
  let Ur := D.U.submatrix id (Fin.castLE (min_le_right r (min d d)))
  projCompress Ur M

/-- Definitional formula for `Matrix.symmPosSemidefTruncSVD`. -/
theorem symmPosSemidefTruncSVD_def {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    symmPosSemidefTruncSVD M r =
      projCompress ((canonicalThinSVD M).U.submatrix id (Fin.castLE (min_le_right r (min d d))))
        M := by
  rfl

@[simp, grind =]
theorem symmPosSemidefTruncSVD_zero {d : ℕ} (r : ℕ) :
    symmPosSemidefTruncSVD (0 : Matrix (Fin d) (Fin d) ℝ) r = 0 := by
  simp [symmPosSemidefTruncSVD]

private lemma mul_diagonal_mul_transpose_apply {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ)
    (w : Fin k → ℝ) (i j : Fin d) :
    (Q * diagonal w * Qᵀ) i j = ∑ x : Fin k, Q i x * w x * Q j x := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]

private lemma posSemidef_mul_diagonal_mul_transpose {d k : ℕ} (Q : Matrix (Fin d) (Fin k) ℝ)
    (w : Fin k → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (Q * diagonal w * Qᵀ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      diagonal_transpose, Matrix.mul_assoc]
  · have hquad : star x ⬝ᵥ ((Q * diagonal w * Qᵀ) *ᵥ x) =
        ∑ i : Fin k, w i * ((Qᵀ *ᵥ x) i) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, mul_diagonal_mul_transpose_apply,
        transpose_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hr : ∀ r : Fin d, (∑ j : Fin d, x r * (Q r i * w i * Q j i * x j)) =
          (Q r i * x r) * (w i * ∑ j : Fin d, Q j i * x j) := fun r ↦ by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hr]
      rw [← Finset.sum_mul]
      ring
    rw [hquad]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)

private lemma projCompress_submatrix_eq {d k r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d k} (hD : D.IsCompactSVD M) :
    let Ur := D.U.submatrix id (Fin.castLE (min_le_right r k))
    projCompress Ur M =
      D.U * diagonal (fun j : Fin k ↦ if (j : ℕ) < r then D.s j else 0) * D.Uᵀ := by
  intro Ur
  have hU : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hD.1
  have hL : ∀ (a : Fin (min r k)) (x : Fin k), (Urᵀ * D.U) a x =
      if Fin.castLE (min_le_right r k) a = x then 1 else 0 := by
    intro a x
    have hent := congrFun (congrFun hU (Fin.castLE (min_le_right r k) a)) x
    simpa only [Ur, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using hent
  have hR : ∀ (x : Fin k) (b : Fin (min r k)), (D.Uᵀ * Ur) x b =
      if x = Fin.castLE (min_le_right r k) b then 1 else 0 := by
    intro x b
    have hent := congrFun (congrFun hU x) (Fin.castLE (min_le_right r k) b)
    simpa only [Ur, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] using hent
  have hmid : Urᵀ * M * Ur =
      diagonal (fun a : Fin (min r k) ↦ D.s (Fin.castLE (min_le_right r k) a)) := by
    rw [← hM.mul_diagonal_mul_transpose_eq hD]
    have hassoc : Urᵀ * (D.U * diagonal D.s * D.Uᵀ) * Ur =
        (Urᵀ * D.U) * diagonal D.s * (D.Uᵀ * Ur) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc]
    ext a₁ a₂
    rw [Matrix.mul_apply]
    have hleft : ∀ x : Fin k, ((Urᵀ * D.U) * diagonal D.s) a₁ x =
        (if Fin.castLE (min_le_right r k) a₁ = x then 1 else 0) * D.s x := by
      intro x
      rw [Matrix.mul_diagonal, hL]
    simp_rw [hleft, hR]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases ha : a₁ = a₂
    · subst ha; simp
    · have hne : Fin.castLE (min_le_right r k) a₁ ≠ Fin.castLE (min_le_right r k) a₂ :=
        fun h ↦ ha (Fin.castLE_injective (min_le_right r k) h)
      simp [ha, hne]
  have hfull :
      Ur * diagonal (fun a : Fin (min r k) ↦ D.s (Fin.castLE (min_le_right r k) a)) * Urᵀ =
        D.U * diagonal (fun j : Fin k ↦ if (j : ℕ) < r then D.s j else 0) * D.Uᵀ := by
    ext i j
    rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply]
    have hRsum : ∑ x : Fin k, D.U i x * (if (x : ℕ) < r then D.s x else 0) * D.U j x =
        ∑ x : Fin k, if (x : ℕ) < r then D.U i x * D.s x * D.U j x else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs <;> ring
    rw [hRsum, ← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ ↦ Fin.castLE (min_le_right r k) x) ?_ ?_ ?_ ?_
    · intro x _
      simp [lt_of_lt_of_le x.2 (min_le_left r k)]
    · intro x₁ x₂ _ _ h
      exact Fin.castLE_injective (min_le_right r k) h
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact ⟨⟨b.1, lt_min hb b.2⟩, Finset.mem_univ _, rfl⟩
    · intro x _
      rfl
  rw [projCompress_def, show Ur * Urᵀ * M * Ur * Urᵀ = Ur * (Urᵀ * M * Ur) * Urᵀ from by
    simp only [Matrix.mul_assoc], hmid, hfull]

private lemma sub_projCompress_submatrix_eq {d k r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d k} (hD : D.IsCompactSVD M) :
    let Ur := D.U.submatrix id (Fin.castLE (min_le_right r k))
    M - projCompress Ur M =
      D.U * diagonal (fun j : Fin k ↦ if r ≤ (j : ℕ) then D.s j else 0) * D.Uᵀ := by
  intro Ur
  have htrunc := projCompress_submatrix_eq (r := r) hM hD
  dsimp only at htrunc ⊢
  rw [htrunc]
  conv_lhs => rw [← hM.mul_diagonal_mul_transpose_eq hD]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext a b
  rw [Matrix.sub_apply, diagonal_apply, diagonal_apply, diagonal_apply]
  rcases eq_or_ne a b with rfl | hab
  · by_cases ha : (a : ℕ) < r
    · simp [ha, not_le_of_gt ha]
    · simp [ha, not_lt.mp ha]
  · simp [hab]

/-- For any compact SVD `D` of a symmetric PSD matrix `M`, the leading `r`-column SVD projection
`projCompress Ur M` is symmetric positive semidefinite. -/
theorem posSemidef_projCompress_compact {d k r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d k} (hD : D.IsCompactSVD M) :
    (projCompress (D.U.submatrix id (Fin.castLE (min_le_right r k))) M).PosSemidef := by
  rw [projCompress_submatrix_eq (r := r) hM hD]
  refine posSemidef_mul_diagonal_mul_transpose D.U _ fun j ↦ ?_
  split_ifs
  · exact hD.2.2.1 j
  · exact le_rfl

/-- For any compact SVD `D` of a symmetric PSD matrix `M`, the residual `M - projCompress Ur M`
is symmetric positive semidefinite. -/
theorem posSemidef_sub_projCompress_compact {d k r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d k} (hD : D.IsCompactSVD M) :
    (M - projCompress (D.U.submatrix id (Fin.castLE (min_le_right r k))) M).PosSemidef := by
  rw [sub_projCompress_submatrix_eq (r := r) hM hD]
  refine posSemidef_mul_diagonal_mul_transpose D.U _ fun j ↦ ?_
  split_ifs
  · exact hD.2.2.1 j
  · exact le_rfl

/-- Rank bound for any subspace projection `projCompress U M`: if `U : Matrix (Fin d) (Fin q) ℝ`,
then `(projCompress U M).rank ≤ q`. -/
theorem rank_projCompress_le {d q : ℕ} (U : Matrix (Fin d) (Fin q) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) :
    (projCompress U M).rank ≤ q := by
  rw [projCompress_def, show U * Uᵀ * M * U * Uᵀ = U * (Uᵀ * M * U * Uᵀ) from by
    simp only [Matrix.mul_assoc]]
  exact (Matrix.rank_mul_le_left _ _).trans
    (by simpa only [Fintype.card_fin] using U.rank_le_card_width)

/-- For any ordered thin SVD `D` of a symmetric PSD matrix `M`, the residual
`M - projCompress Ur M` has exact shifted singular values
`(toEuclideanLin M).singularValues (j + r)`. -/
theorem singularValues_sub_projCompress_thin {d r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d (min d d)} (hD : D.IsOrderedThinSVD M) (j : ℕ) :
    (toEuclideanLin
      (M - projCompress
        (D.U.submatrix id (Fin.castLE (min_le_right r (min d d)))) M)).singularValues j =
      (toEuclideanLin M).singularValues (j + r) := by
  have hsub := sub_projCompress_submatrix_eq (r := r) hM hD.1
  dsimp only at hsub
  rw [hsub]
  rcases le_or_gt d r with hdr | hrd
  · have hzero : diagonal (fun i : Fin (min d d) ↦ if r ≤ (i : ℕ) then D.s i else 0) = 0 := by
      ext a b
      rw [diagonal_apply]
      split_ifs with hab hle
      · have had : (a : ℕ) < d := lt_of_lt_of_le a.2 (min_le_left d d)
        exact absurd (lt_of_lt_of_le had hdr) (not_lt.mpr hle)
      · rfl
      · rfl
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul, map_zero, LinearMap.singularValues_zero,
      Finsupp.zero_apply]
    symm
    refine (toEuclideanLin M).singularValues_of_finrank_le ?_
    rw [finrank_euclideanSpace, Fintype.card_fin]
    omega
  · let π := modAddShiftEquiv d r hrd
    let eCast : Fin d ≃ Fin (min d d) := finCongr (min_self d).symm
    let Ufull : Matrix (Fin d) (Fin d) ℝ := D.U.submatrix id (eCast ∘ π)
    have hUmem : Ufull ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext a b
      have hU := Matrix.isOrthonormalCols_iff.mp hD.1.1
      have hent := congrFun (congrFun hU (eCast (π a))) (eCast (π b))
      simpa only [Ufull, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Function.comp_apply, Matrix.one_apply, Equiv.apply_eq_iff_eq, Fin.ext_iff] using hent
    let μ : Fin d → ℝ := fun k ↦
      if hk : (k : ℕ) < d - r then D.s (eCast ⟨k.1 + r, by omega⟩) else 0
    have hμ_nonneg : ∀ k, 0 ≤ μ k := fun k ↦ by
      dsimp only [μ]
      split_ifs
      · exact hD.1.2.2.1 _
      · exact le_rfl
    have hμ_anti : Antitone μ := by
      intro a b hab
      dsimp only [μ]
      by_cases ha : (a : ℕ) < d - r <;> by_cases hb : (b : ℕ) < d - r
      · simp only [ha, hb, ↓reduceDIte]
        exact hD.2 (Fin.mk_le_mk.mpr (Nat.add_le_add_right hab r))
      · simp only [ha, hb, ↓reduceDIte]
        exact hD.1.2.2.1 _
      · exact absurd (lt_of_le_of_lt (Fin.val_le_of_le hab) hb) ha
      · simp only [ha, hb, ↓reduceDIte, le_rfl]
    have hfact :
        D.U * diagonal (fun i : Fin (min d d) ↦ if r ≤ (i : ℕ) then D.s i else 0) * D.Uᵀ =
          Ufull * diagonal μ * Ufullᵀ := by
      ext a b
      rw [mul_diagonal_mul_transpose_apply, mul_diagonal_mul_transpose_apply]
      have hL : ∑ x : Fin (min d d),
          D.U a x * (if r ≤ (x : ℕ) then D.s x else 0) * D.U b x =
          ∑ x : Fin (min d d), if r ≤ (x : ℕ) then D.U a x * D.s x * D.U b x else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        split_ifs <;> ring
      have hR : ∑ x : Fin d, Ufull a x * μ x * Ufull b x =
          ∑ x : Fin d, if (x : ℕ) < d - r then
            D.U a (eCast (π x)) * D.s (eCast (π x)) * D.U b (eCast (π x)) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : (x : ℕ) < d - r
        · have hpi : π x = ⟨x.1 + r, by omega⟩ := by
            ext
            exact modAddShiftEquiv_apply_lt hrd x hx
          simp only [Ufull, Matrix.submatrix_apply, id_eq, Function.comp_apply, μ, hx,
            ↓reduceDIte, ↓reduceIte, hpi]
        · simp only [Ufull, Matrix.submatrix_apply, id_eq, Function.comp_apply, μ, hx,
            ↓reduceDIte, ↓reduceIte, mul_zero, zero_mul]
      rw [hL, hR, ← Finset.sum_filter, ← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun k _ ↦ eCast (π k)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        change r ≤ ((π k : Fin d) : ℕ)
        rw [modAddShiftEquiv_apply_lt hrd k hk]
        exact Nat.le_add_left r k.1
      · intro k₁ k₂ _ _ h
        exact π.injective (eCast.injective h)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hxd : x.1 < d := lt_of_lt_of_le x.2 (min_le_left d d)
        have hlt : ((⟨x.1 - r, by omega⟩ : Fin d) : ℕ) < d - r := by dsimp; omega
        refine ⟨⟨x.1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
        conv_rhs => rw [← eCast.apply_symm_apply x]
        congr 1
        ext
        rw [modAddShiftEquiv_apply_lt hrd ⟨x.1 - r, by omega⟩ hlt]
        change x.1 - r + r = ((eCast.symm x : Fin d) : ℕ)
        have hxe : ((eCast.symm x : Fin d) : ℕ) = x.1 := rfl
        omega
      · intro k _
        rfl
    rw [hfact]
    have hUorthL : Ufullᵀ * Ufull = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hUmem
    have hUorthR : Ufull * Ufullᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hUmem
    let Uu : Matrix.unitaryGroup (Fin d) ℝ :=
      ⟨Ufull, Unitary.mem_iff.mpr ⟨hUorthL, hUorthR⟩⟩
    have hUu_eq : Ufull * diagonal μ * Ufullᵀ =
        (Uu : Matrix (Fin d) (Fin d) ℝ) * diagonal μ *
          ((star Uu : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) := rfl
    rcases lt_or_ge j d with hj | hj
    · have hsv := Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
        (𝕜 := ℝ) (Ufull * diagonal μ * Ufullᵀ) μ hμ_nonneg hμ_anti Uu (star Uu) hUu_eq ⟨j, hj⟩
      dsimp only [Fin.val_mk] at hsv
      rw [hsv]
      dsimp only [μ, Fin.val_mk]
      split_ifs with hjr
      · have hcast_val : ((eCast ⟨j + r, by omega⟩ : Fin (min d d)) : ℕ) = j + r := rfl
        have hseq := hD.singularValues_eq (eCast ⟨j + r, by omega⟩)
        rwa [hcast_val] at hseq
      · symm
        refine (toEuclideanLin M).singularValues_of_finrank_le ?_
        rw [finrank_euclideanSpace, Fintype.card_fin]
        omega
    · rw [(toEuclideanLin (Ufull * diagonal μ * Ufullᵀ)).singularValues_of_finrank_le (by
          rw [finrank_euclideanSpace, Fintype.card_fin]; exact hj),
        (toEuclideanLin M).singularValues_of_finrank_le (by
          rw [finrank_euclideanSpace, Fintype.card_fin]; omega)]

/-- **Mirsky optimality for any ordered thin SVD of a symmetric PSD matrix**: for every symmetric
PSD matrix `M : Matrix (Fin d) (Fin d) ℝ`, every ordered thin SVD `D` of `M`, every `X` with
`X.rank ≤ r`, and every unitarily invariant seminorm `N`, the leading `r`-column SVD projection
attains Mirsky's minimum approximation error:
`N (toEuclideanLin (M - projCompress Ur M)) ≤ N (toEuclideanLin (M - X))`. -/
theorem mirsky_projCompress_thin {d r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d (min d d)} (hD : D.IsOrderedThinSVD M)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.rank ≤ r)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin
      (M - projCompress (D.U.submatrix id (Fin.castLE (min_le_right r (min d d)))) M)) ≤
      N (toEuclideanLin (M - X)) := by
  refine N.map_le_of_kyFanSum_le fun k ↦ ?_
  simp only [LinearMap.kyFanSum_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [singularValues_sub_projCompress_thin hM hD j]
  exact M.singularValues_sub_le_of_rank_le X hX j

/-- `symmPosSemidefTruncSVD M r` is symmetric positive semidefinite whenever `M` is symmetric
PSD. -/
theorem posSemidef_symmPosSemidefTruncSVD {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (r : ℕ) :
    (symmPosSemidefTruncSVD M r).PosSemidef :=
  posSemidef_projCompress_compact hM (isOrderedThinSVD_canonicalThinSVD M).1

/-- The residual `M - symmPosSemidefTruncSVD M r` is symmetric positive semidefinite whenever `M`
is symmetric PSD. -/
theorem posSemidef_sub_symmPosSemidefTruncSVD {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (r : ℕ) :
    (M - symmPosSemidefTruncSVD M r).PosSemidef :=
  posSemidef_sub_projCompress_compact hM (isOrderedThinSVD_canonicalThinSVD M).1

/-- Rank bound `(symmPosSemidefTruncSVD M r).rank ≤ r`. -/
theorem rank_symmPosSemidefTruncSVD_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (r : ℕ) :
    (symmPosSemidefTruncSVD M r).rank ≤ r :=
  (rank_projCompress_le _ M).trans (min_le_left r (min d d))

/-- **Exact singular values of `M - symmPosSemidefTruncSVD M r`** for symmetric PSD `M`. -/
theorem singularValues_sub_symmPosSemidefTruncSVD {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (r j : ℕ) :
    (toEuclideanLin (M - symmPosSemidefTruncSVD M r)).singularValues j =
      (toEuclideanLin M).singularValues (j + r) :=
  singularValues_sub_projCompress_thin hM (isOrderedThinSVD_canonicalThinSVD M) j

/-- **Mirsky optimality of `symmPosSemidefTruncSVD`** in every unitarily invariant norm for any
symmetric positive-semidefinite matrix `M`. -/
theorem mirsky_symmPosSemidefTruncSVD {d r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.rank ≤ r)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin (M - symmPosSemidefTruncSVD M r)) ≤ N (toEuclideanLin (M - X)) :=
  mirsky_projCompress_thin hM (isOrderedThinSVD_canonicalThinSVD M) hX N

end SymmetricPSD

/-! ### 3. Loewner-Order Singular-Value Monotonicity and Orthogonal-Block Frobenius Splitting -/

section LoewnerAndFrobenius

/-- **Loewner-order monotonicity of singular values**: if `A` and `B - A` are real symmetric
positive-semidefinite matrices (`0 ⪯ A ⪯ B`), then for every `j : ℕ`,
`(toEuclideanLin A).singularValues j ≤ (toEuclideanLin B).singularValues j`. -/
theorem PosSemidef.singularValues_le_of_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (j : ℕ) :
    (toEuclideanLin A).singularValues j ≤ (toEuclideanLin B).singularValues j := by
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add hBA
  rcases lt_or_ge j d with hj | hj
  · let idx : Fin (Fintype.card (Fin d)) := ⟨j, by simpa only [Fintype.card_fin] using hj⟩
    rw [hA.singularValues_eq_eigenvalues₀ idx, hB.singularValues_eq_eigenvalues₀ idx]
    let LA := toEuclideanLin A
    let LB := toEuclideanLin B
    have hLAsym : LA.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
    have hLBsym : LB.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
    change hLAsym.eigenvalues finrank_euclideanSpace idx ≤
      hLBsym.eigenvalues finrank_euclideanSpace idx
    refine hLAsym.eigenvalue_mono hLBsym finrank_euclideanSpace (fun x ↦ ?_) idx
    have hsub : 0 ≤ RCLike.re (inner ℝ ((LB - LA) x) x) := by
      rw [show LB - LA = toEuclideanLin (B - A) from (map_sub toEuclideanLin B A).symm]
      have hinner : inner ℝ (toEuclideanLin (B - A) x) x =
          star x.ofLp ⬝ᵥ ((B - A) *ᵥ x.ofLp) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
          Matrix.ofLp_toLpLin, Matrix.toLin'_apply, dotProduct]
      simp only [RCLike.re_to_real, hinner]
      exact hBA.dotProduct_mulVec_nonneg x.ofLp
    simpa only [LinearMap.sub_apply, inner_sub_left, map_sub, sub_nonneg] using hsub
  · rw [(toEuclideanLin A).singularValues_of_finrank_le (by
          rw [finrank_euclideanSpace_fin]; exact hj),
        (toEuclideanLin B).singularValues_of_finrank_le (by
          rw [finrank_euclideanSpace_fin]; exact hj)]

/-- Singular-value domination by `M` for symmetric PSD projection compression `projCompress Ur M`:
for any ordered thin SVD `D` of symmetric PSD `M`,
`(toEuclideanLin (projCompress Ur M)).singularValues j ≤ (toEuclideanLin M).singularValues j`. -/
theorem singularValues_projCompress_thin_le {d r : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {D : CompactSVD d d (min d d)} (hD : D.IsOrderedThinSVD M) (j : ℕ) :
    (toEuclideanLin
      (projCompress (D.U.submatrix id (Fin.castLE (min_le_right r (min d d)))) M)).singularValues
        j ≤
      (toEuclideanLin M).singularValues j :=
  PosSemidef.singularValues_le_of_sub (posSemidef_projCompress_compact hM hD.1)
    (posSemidef_sub_projCompress_compact hM hD.1) j

/-- Singular-value domination by `M` for `symmPosSemidefTruncSVD M r`. -/
theorem singularValues_symmPosSemidefTruncSVD_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (r j : ℕ) :
    (toEuclideanLin (symmPosSemidefTruncSVD M r)).singularValues j ≤
      (toEuclideanLin M).singularValues j :=
  singularValues_projCompress_thin_le hM (isOrderedThinSVD_canonicalThinSVD M) j

/-- **Loewner-order monotonicity of Ky Fan sums** for real symmetric PSD matrices. -/
theorem PosSemidef.kyFanSum_le_of_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) (k : ℕ) :
    (toEuclideanLin A).kyFanSum k ≤ (toEuclideanLin B).kyFanSum k := by
  simp only [LinearMap.kyFanSum_def]
  exact Finset.sum_le_sum fun j _ ↦ hA.singularValues_le_of_sub hBA j

/-- **Loewner-order monotonicity in every unitarily invariant seminorm**: whenever `A` and `B - A`
are real symmetric positive-semidefinite matrices (`0 ⪯ A ⪯ B`), `N (toEuclideanLin A) ≤
N (toEuclideanLin B)` for every unitarily invariant seminorm `N`. -/
theorem PosSemidef.unitarilyInvariantSeminorm_le_of_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef)
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    N (toEuclideanLin A) ≤ N (toEuclideanLin B) :=
  N.map_le_of_kyFanSum_le (hA.kyFanSum_le_of_sub hBA)

open scoped Matrix.Norms.Frobenius in
/-- **Loewner-order monotonicity of the Frobenius norm** for real symmetric PSD matrices: whenever
`A` and `B - A` are symmetric PSD (`0 ⪯ A ⪯ B`), `‖A‖ ≤ ‖B‖` in the Frobenius norm. -/
theorem PosSemidef.frobenius_norm_le_of_sub {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let NF := TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
    (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
  have hFA : ‖A‖ = NF (toEuclideanLin A) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  have hFB : ‖B‖ = NF (toEuclideanLin B) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hFA, hFB]
  exact hA.unitarilyInvariantSeminorm_le_of_sub hBA NF

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_eq_trace {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = (Mᵀ * M).trace := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq_split_left {d k m q : ℕ}
    (U : Matrix (Fin d) (Fin k) ℝ) (Uperp : Matrix (Fin d) (Fin m) ℝ)
    (hpart : U * Uᵀ + Uperp * Uperpᵀ = 1) (M : Matrix (Fin d) (Fin q) ℝ) :
    ‖M‖ ^ 2 = ‖Uᵀ * M‖ ^ 2 + ‖Uperpᵀ * M‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_trace M, frobenius_norm_sq_eq_trace (Uᵀ * M),
    frobenius_norm_sq_eq_trace (Uperpᵀ * M)]
  have h1 : (Uᵀ * M)ᵀ * (Uᵀ * M) = Mᵀ * (U * Uᵀ) * M := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have h2 : (Uperpᵀ * M)ᵀ * (Uperpᵀ * M) = Mᵀ * (Uperp * Uperpᵀ) * M := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, ← Matrix.trace_add, ← Matrix.add_mul, ← Matrix.mul_add, hpart, Matrix.mul_one]

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_transpose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ‖ = ‖M‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  exact Finset.sum_comm

open scoped Matrix.Norms.Frobenius in
/-- **Four-block orthogonal Frobenius Pythagorean identity**: whenever
`U : Matrix (Fin d) (Fin k) ℝ` and `Uperp : Matrix (Fin d) (Fin m) ℝ` give an orthogonal
resolution of the identity `U * Uᵀ + Uperp * Uperpᵀ = 1`, the squared Frobenius norm of
`E : Matrix (Fin d) (Fin d) ℝ` splits orthogonally as `‖E‖ ^ 2 =
‖Uᵀ * E * U‖ ^ 2 + ‖Uperpᵀ * E * U‖ ^ 2 + ‖Uᵀ * E * Uperp‖ ^ 2 + ‖Uperpᵀ * E * Uperp‖ ^ 2`.
-/
theorem frobenius_norm_sq_orth_block {d k m : ℕ}
    (U : Matrix (Fin d) (Fin k) ℝ) (Uperp : Matrix (Fin d) (Fin m) ℝ)
    (hpart : U * Uᵀ + Uperp * Uperpᵀ = 1) (E : Matrix (Fin d) (Fin d) ℝ) :
    ‖E‖ ^ 2 = ‖Uᵀ * E * U‖ ^ 2 + ‖Uperpᵀ * E * U‖ ^ 2 +
      ‖Uᵀ * E * Uperp‖ ^ 2 + ‖Uperpᵀ * E * Uperp‖ ^ 2 := by
  have hE : ‖E‖ ^ 2 = ‖Uᵀ * E‖ ^ 2 + ‖Uperpᵀ * E‖ ^ 2 :=
    frobenius_norm_sq_split_left U Uperp hpart E
  have hUE : ‖Uᵀ * E‖ ^ 2 = ‖Uᵀ * E * U‖ ^ 2 + ‖Uᵀ * E * Uperp‖ ^ 2 := by
    have hsplit := frobenius_norm_sq_split_left U Uperp hpart (Eᵀ * U)
    have hT1 : (Eᵀ * U)ᵀ = Uᵀ * E := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hT2 : (Uᵀ * (Eᵀ * U))ᵀ = Uᵀ * E * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hT3 : (Uperpᵀ * (Eᵀ * U))ᵀ = Uᵀ * E * Uperp := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← frobenius_norm_transpose_eq (Eᵀ * U), hT1,
      ← frobenius_norm_transpose_eq (Uᵀ * (Eᵀ * U)), hT2,
      ← frobenius_norm_transpose_eq (Uperpᵀ * (Eᵀ * U)), hT3] at hsplit
    exact hsplit
  have hUperpE : ‖Uperpᵀ * E‖ ^ 2 = ‖Uperpᵀ * E * U‖ ^ 2 + ‖Uperpᵀ * E * Uperp‖ ^ 2 := by
    have hsplit := frobenius_norm_sq_split_left U Uperp hpart (Eᵀ * Uperp)
    have hT1 : (Eᵀ * Uperp)ᵀ = Uperpᵀ * E := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have hT2 : (Uᵀ * (Eᵀ * Uperp))ᵀ = Uperpᵀ * E * U := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hT3 : (Uperpᵀ * (Eᵀ * Uperp))ᵀ = Uperpᵀ * E * Uperp := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← frobenius_norm_transpose_eq (Eᵀ * Uperp), hT1,
      ← frobenius_norm_transpose_eq (Uᵀ * (Eᵀ * Uperp)), hT2,
      ← frobenius_norm_transpose_eq (Uperpᵀ * (Eᵀ * Uperp)), hT3] at hsplit
    exact hsplit
  linarith

end LoewnerAndFrobenius

/-! ### 4. Concrete `Fin 2` Attainment and Strict Suboptimality Witnesses -/

section Witnesses

private def witnessDiagFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![3, 1]

private lemma witnessDiagFinTwo_posSemidef : witnessDiagFinTwo.PosSemidef := by
  have h := posSemidef_mul_diagonal_mul_transpose (1 : Matrix (Fin 2) (Fin 2) ℝ) ![3, 1]
    fun k ↦ by fin_cases k <;> norm_num
  simpa [witnessDiagFinTwo] using h

private lemma witnessDiagFinTwo_singularValues (i : Fin 2) :
    (toEuclideanLin witnessDiagFinTwo).singularValues i = ![3, 1] i := by
  have hanti : Antitone (![(3 : ℝ), 1]) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  have hnonneg : ∀ k : Fin 2, 0 ≤ ![(3 : ℝ), 1] k := fun k ↦ by fin_cases k <;> norm_num
  have h1 : witnessDiagFinTwo =
      ((1 : Matrix.unitaryGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
        Matrix.diagonal ![3, 1] *
        ((1 : Matrix.unitaryGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [witnessDiagFinTwo]
  exact Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (𝕜 := ℝ) witnessDiagFinTwo ![3, 1] hnonneg hanti 1 1 h1 i

private lemma witnessDiagFinTwo_l2_sub :
    (open scoped Matrix.Norms.L2Operator in
      ‖witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1‖ = 1) := by
  open scoped Matrix.Norms.L2Operator in
  have hσ_res0 :
      (toEuclideanLin
        (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)).singularValues 0 =
        1 := by
    rw [singularValues_sub_symmPosSemidefTruncSVD witnessDiagFinTwo_posSemidef 1 0, zero_add]
    exact witnessDiagFinTwo_singularValues ⟨1, by decide⟩
  rw [Matrix.l2_opNorm_def]
  have hop := LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero
    (toEuclideanLin (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1))
  change ‖LinearMap.toContinuousLinearMap
      (toEuclideanLin (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1))‖ = 1
  rw [hop, hσ_res0]

private lemma witnessDiagFinTwo_frob_sub :
    (open scoped Matrix.Norms.Frobenius in
      ‖witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1‖ = 1) := by
  open scoped Matrix.Norms.Frobenius in
  have hσ_res0 :
      (toEuclideanLin
        (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)).singularValues 0 =
        1 := by
    rw [singularValues_sub_symmPosSemidefTruncSVD witnessDiagFinTwo_posSemidef 1 0, zero_add]
    exact witnessDiagFinTwo_singularValues ⟨1, by decide⟩
  have hσ_res1 :
      (toEuclideanLin
        (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)).singularValues 1 =
        0 := by
    rw [singularValues_sub_symmPosSemidefTruncSVD witnessDiagFinTwo_posSemidef 1 1]
    exact (toEuclideanLin witnessDiagFinTwo).singularValues_of_finrank_le (by simp)
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hF : ‖witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
        (toEuclideanLin (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)) := by
    rw [← LinearMap.frobenius_norm_toMatrix _ e e, toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_toLin]
  rw [hF, TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues]
  have hsum :
      Finsupp.sum
        (toEuclideanLin
          (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)).singularValues
        (fun _ s ↦ s ^ 2) = 1 := by
    rw [← LinearMap.sum_fin_singularValues _ (fun s : ℝ ↦ s ^ 2) (zero_pow two_ne_zero),
      Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin)
        (fun i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ↦
          (toEuclideanLin
            (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)).singularValues i ^ 2)
        (fun i : Fin 2 ↦
          (toEuclideanLin
            (witnessDiagFinTwo - symmPosSemidefTruncSVD witnessDiagFinTwo 1)).singularValues i ^ 2)
        (fun _ ↦ rfl)]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hσ_res0, hσ_res1]
    norm_num
  rw [hsum, Real.sqrt_one]

/-- Positive attainment witness on `Fin 2`: on `A = diagonal ![3, 1]` with `r = 1`,
`symmPosSemidefTruncSVD A 1` has rank at most `1`, is symmetric PSD, and achieves exact
singular-value tail `(1, 0)` and operator/Frobenius error `1`. -/
theorem exists_mirsky_attainment_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.PosSemidef ∧
      (symmPosSemidefTruncSVD A 1).PosSemidef ∧
      (symmPosSemidefTruncSVD A 1).rank ≤ 1 ∧
      (open scoped Matrix.Norms.L2Operator in ‖A - symmPosSemidefTruncSVD A 1‖ = 1) ∧
      (open scoped Matrix.Norms.Frobenius in ‖A - symmPosSemidefTruncSVD A 1‖ = 1) :=
  ⟨witnessDiagFinTwo, witnessDiagFinTwo_posSemidef,
    posSemidef_symmPosSemidefTruncSVD witnessDiagFinTwo_posSemidef 1,
    rank_symmPosSemidefTruncSVD_le witnessDiagFinTwo 1,
    witnessDiagFinTwo_l2_sub, witnessDiagFinTwo_frob_sub⟩

/-- Strict suboptimality witness on `Fin 2`: for `A = diagonal ![3, 1]`, the zero matrix has rank
`0 ≤ 1` and strictly larger Frobenius error `√10 > 1 = ‖A - symmPosSemidefTruncSVD A 1‖` and
spectral operator error `3 > 1`. -/
theorem exists_strict_mirsky_suboptimal_fin_two :
    ∃ (A X : Matrix (Fin 2) (Fin 2) ℝ),
      A.PosSemidef ∧ X.rank ≤ 1 ∧
      (open scoped Matrix.Norms.L2Operator in
        ‖A - symmPosSemidefTruncSVD A 1‖ < ‖A - X‖) ∧
      (open scoped Matrix.Norms.Frobenius in
        ‖A - symmPosSemidefTruncSVD A 1‖ < ‖A - X‖) := by
  refine ⟨witnessDiagFinTwo, 0, witnessDiagFinTwo_posSemidef, by simp, ?_, ?_⟩
  · open scoped Matrix.Norms.L2Operator in
    rw [witnessDiagFinTwo_l2_sub, sub_zero, Matrix.l2_opNorm_def]
    have hop := LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero
      (toEuclideanLin witnessDiagFinTwo)
    have h0 := witnessDiagFinTwo_singularValues (0 : Fin 2)
    change (1 : ℝ) < ‖LinearMap.toContinuousLinearMap (toEuclideanLin witnessDiagFinTwo)‖
    rw [hop]
    change (1 : ℝ) < (toEuclideanLin witnessDiagFinTwo).singularValues ((0 : Fin 2) : ℕ)
    rw [h0]
    norm_num
  · open scoped Matrix.Norms.Frobenius in
    rw [witnessDiagFinTwo_frob_sub, sub_zero]
    have hsq : (1 : ℝ) ^ 2 < ‖witnessDiagFinTwo‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_trace]
      simp [witnessDiagFinTwo, Matrix.trace, Fin.sum_univ_two]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by simpa using hsq)

end Witnesses

end Matrix
