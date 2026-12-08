module

public import PaperLib.Analysis.Matrix.PositiveSpectralGap.Basic

import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Kronecker

/-!
# Kronecker Identity-Lift Spectral Invariance and Blockwise Action

Building on `PaperLib.Analysis.Matrix.PositiveSpectralGap.Basic` and
`PaperLib.NumericalAnalysis.LinearAlgebra.FastDiagonalization`, this module establishes
Kronecker left and right identity-lift invariance (`1 ⊗ₖ A` and `A ⊗ₖ 1`):

* **Structural lifting**: `IsHermitian.one_kronecker`,
  `hermitianPseudoInverse_one_kronecker`, `hermitianRangeProj_one_kronecker`, and
  `hermitianPseudoInverse_kronecker_one`.
* **Slice-wise action and kernel decomposition**: `PaperLib.Matrix.one_kronecker_mulVec_apply`,
  `pinv_one_kronecker_mulVec_apply`, `pinv_one_kronecker_mulVec_vec`,
  `hermitianPseudoInverse_one_kronecker_mulVec_apply`,
  `hermitianPseudoInverse_one_kronecker_mulVec_vec`,
  `mem_ker_toEuclideanLin_one_kronecker_iff`, and
  `mem_orthogonal_ker_toEuclideanLin_one_kronecker_iff`.
* **Spectral and condition invariance for nonempty `p`**: `spectrum_real_one_kronecker`,
  `lambdaMinPos_one_kronecker`, `l2_opNorm_one_kronecker`, `minPosSingularValue_one_kronecker`,
  `l2_opNorm_pinv_one_kronecker`, `posCondNum_one_kronecker`, and their symmetric right-identity
  counterparts (`spectrum_real_kronecker_one`, `lambdaMinPos_kronecker_one`,
  `l2_opNorm_kronecker_one`, `l2_opNorm_pinv_kronecker_one`, `posCondNum_kronecker_one`,
  `minPosSingularValue_kronecker_one`).

## Formalization Notes

None.
-/

@[expose] public section

open Module InnerProductSpace
open scoped ComplexOrder InnerProductSpace Kronecker Matrix Matrix.Norms.L2Operator MatrixOrder

namespace PaperLib.Matrix

/-- Blockwise slice action of `(1 : Matrix p p 𝕜) ⊗ₖ M` on a vector `v : p × n → 𝕜`. -/
theorem one_kronecker_mulVec_apply {𝕜 m n p : Type*} [RCLike 𝕜] [Fintype p] [DecidableEq p]
    [Fintype n] (M : Matrix m n 𝕜) (v : p × n → 𝕜) (i : p) (j : m) :
    (((1 : Matrix p p 𝕜) ⊗ₖ M) *ᵥ v) (i, j) = (M *ᵥ (fun k ↦ v (i, k))) j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'.symm]) (by simp)]; simp

end PaperLib.Matrix

namespace Matrix

section KroneckerSpectralInvariance

variable {𝕜 m n p : Type*} [RCLike 𝕜]

/-- Left tensoring by the identity preserves Hermiticity. -/
theorem IsHermitian.one_kronecker [DecidableEq p] {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    ((1 : Matrix p p 𝕜) ⊗ₖ A).IsHermitian := isHermitian_one.kronecker hA

/-- Kronecker left-identity lift of `Matrix.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_one_kronecker [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ A).hermitianPseudoInverse =
      (1 : Matrix p p 𝕜) ⊗ₖ A.hermitianPseudoInverse := by
  rw [hermitianPseudoInverse_def, hermitianPseudoInverse_def, cfc_one_kronecker]

/-- Kronecker left-identity lift of `Matrix.hermitianRangeProj`. -/
theorem hermitianRangeProj_one_kronecker [Fintype p] [DecidableEq p] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ A).hermitianRangeProj =
      (1 : Matrix p p 𝕜) ⊗ₖ A.hermitianRangeProj := by
  rw [hermitianRangeProj_def, hermitianRangeProj_def, hermitianPseudoInverse_one_kronecker,
    ← mul_kronecker_mul, Matrix.one_mul]

/-- Blockwise slice action of `((1 : Matrix p p 𝕜) ⊗ₖ M).pinv` on `v : p × m → 𝕜`. -/
theorem pinv_one_kronecker_mulVec_apply [Fintype p] [DecidableEq p] [Fintype m]
    [Fintype n] (M : Matrix m n 𝕜) (v : p × m → 𝕜) (i : p) (j : n) :
    (((1 : Matrix p p 𝕜) ⊗ₖ M).pinv *ᵥ v) (i, j) = (M.pinv *ᵥ (fun k ↦ v (i, k))) j := by
  classical
  rw [pinv_one_kronecker, PaperLib.Matrix.one_kronecker_mulVec_apply]

/-- Vectorized block-column solve identity for `Matrix.pinv`:
`((1 : Matrix p p 𝕜) ⊗ₖ M).pinv *ᵥ F.vec = (M.pinv * F).vec`. -/
theorem pinv_one_kronecker_mulVec_vec [Fintype p] [DecidableEq p] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) (F : Matrix m p 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ M).pinv *ᵥ F.vec = (M.pinv * F).vec := by
  classical
  rw [pinv_one_kronecker, kronecker_mulVec_vec, transpose_one, Matrix.mul_one]

/-- Blockwise slice action of `((1 : Matrix p p 𝕜) ⊗ₖ A).hermitianPseudoInverse` on
`v : p × n → 𝕜`. -/
theorem hermitianPseudoInverse_one_kronecker_mulVec_apply [Fintype p] [DecidableEq p] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (v : p × n → 𝕜) (i : p) (j : n) :
    (((1 : Matrix p p 𝕜) ⊗ₖ A).hermitianPseudoInverse *ᵥ v) (i, j) =
      (A.hermitianPseudoInverse *ᵥ (fun k ↦ v (i, k))) j := by
  rw [hermitianPseudoInverse_one_kronecker, PaperLib.Matrix.one_kronecker_mulVec_apply]

/-- Vectorized block-column solve identity for `Matrix.hermitianPseudoInverse`:
`((1 : Matrix p p 𝕜) ⊗ₖ A).hermitianPseudoInverse *ᵥ F.vec = (A.hermitianPseudoInverse * F).vec`.
-/
theorem hermitianPseudoInverse_one_kronecker_mulVec_vec [Fintype p] [DecidableEq p] [Fintype n]
    [DecidableEq n] (A : Matrix n n 𝕜) (F : Matrix n p 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ A).hermitianPseudoInverse *ᵥ F.vec =
      (A.hermitianPseudoInverse * F).vec := by
  rw [hermitianPseudoInverse_one_kronecker, kronecker_mulVec_vec, transpose_one, Matrix.mul_one]

/-- Kernel slice characterization for `(1 : Matrix p p 𝕜) ⊗ₖ M`:
`x ∈ ker (1 ⊗ₖ M)` if and only if each block slice `i ↦ (k ↦ x (i, k))` lies in `ker M`. -/
theorem mem_ker_toEuclideanLin_one_kronecker_iff [Fintype p] [DecidableEq p]
    [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 (p × n)) :
    x ∈ LinearMap.ker ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin ↔
      ∀ i : p, WithLp.toLp 2 (fun k ↦ x.ofLp (i, k)) ∈ LinearMap.ker M.toEuclideanLin := by
  simp only [LinearMap.mem_ker]
  refine ⟨fun hx i ↦ WithLp.ofLp_injective 2 (funext fun j ↦ ?_),
    fun hx ↦ WithLp.ofLp_injective 2 (funext fun ⟨i, j⟩ ↦ ?_)⟩
  · simpa [toLpLin_apply, PaperLib.Matrix.one_kronecker_mulVec_apply] using
      congr_fun (congrArg WithLp.ofLp hx) (i, j)
  · simpa [toLpLin_apply, PaperLib.Matrix.one_kronecker_mulVec_apply] using
      congr_fun (congrArg WithLp.ofLp (hx i)) j

/-- Orthogonal-complement kernel slice characterization for `(1 : Matrix p p 𝕜) ⊗ₖ M`:
`x ∈ (ker (1 ⊗ₖ M))ᗮ` if and only if each block slice `i ↦ (k ↦ x (i, k))` lies in `(ker M)ᗮ`. -/
theorem mem_orthogonal_ker_toEuclideanLin_one_kronecker_iff [Fintype p] [DecidableEq p]
    [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 (p × n)) :
    x ∈ (LinearMap.ker ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin)ᗮ ↔
      ∀ i : p, WithLp.toLp 2 (fun k ↦ x.ofLp (i, k)) ∈ (LinearMap.ker M.toEuclideanLin)ᗮ := by
  simp only [Submodule.mem_orthogonal, mem_ker_toEuclideanLin_one_kronecker_iff]
  refine ⟨fun hx i u hu ↦ ?_, fun hx y hy ↦ ?_⟩
  · let y : EuclideanSpace 𝕜 (p × n) :=
      WithLp.toLp 2 fun pq : p × n ↦ if pq.1 = i then u.ofLp pq.2 else 0
    have hy : ∀ i' : p, WithLp.toLp 2 (fun k ↦ y.ofLp (i', k)) ∈
        LinearMap.ker M.toEuclideanLin := fun i' ↦ by
      by_cases hi' : i' = i
      · subst hi'; simpa [y] using hu
      · rw [LinearMap.mem_ker]; apply WithLp.ofLp_injective 2; ext j
        simp [y, hi', toLpLin_apply, mulVec, dotProduct]
    have hsum : ⟪y, x⟫_𝕜 = ⟪u, WithLp.toLp 2 (fun k ↦ x.ofLp (i, k))⟫_𝕜 := by
      simp only [y, PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type]
      exact (Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)).trans (by simp)
    exact hsum ▸ hx y hy
  · have hsum : ⟪y, x⟫_𝕜 = ∑ i : p, ⟪WithLp.toLp 2 (fun k ↦ y.ofLp (i, k)),
        WithLp.toLp 2 (fun k ↦ x.ofLp (i, k))⟫_𝕜 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply', Fintype.sum_prod_type]
    rw [hsum]; exact Finset.sum_eq_zero fun i _ ↦ hx i _ (hy i)

section NonemptyLeftFactor

variable [DecidableEq p] [Nonempty p]

/-- For nonempty `p`, `(1 : Matrix p p 𝕜) ⊗ₖ M = 0` if and only if `M = 0`. -/
theorem one_kronecker_eq_zero_iff (M : Matrix m n 𝕜) :
    (1 : Matrix p p 𝕜) ⊗ₖ M = 0 ↔ M = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty p›
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, kronecker_zero]⟩
  ext r s; simpa using congr_fun₂ h (i₀, r) (i₀, s)

variable [Fintype p]

/-- For nonempty `p`, the real spectrum of `(1 : Matrix p p 𝕜) ⊗ₖ A` equals that of `A`. -/
theorem spectrum_real_one_kronecker [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    spectrum ℝ ((1 : Matrix p p 𝕜) ⊗ₖ A) = spectrum ℝ A := by
  ext μ; rw [mem_spectrum_real_iff_exists_mulVec, mem_spectrum_real_iff_exists_mulVec]
  constructor
  · rintro ⟨v, hv0, hmul⟩; obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp hv0
    refine ⟨fun j ↦ v (i₀, j), fun h0 ↦ hij (congr_fun h0 j₀), funext fun j ↦ ?_⟩
    simpa [PaperLib.Matrix.one_kronecker_mulVec_apply] using congr_fun hmul (i₀, j)
  · rintro ⟨x, hx0, hmul⟩; obtain ⟨i₀⟩ := ‹Nonempty p›; obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx0
    let v : p × n → 𝕜 := fun ij ↦ if ij.1 = i₀ then x ij.2 else 0
    refine ⟨v, fun h0 ↦ hj₀ (by simpa [v] using congr_fun h0 (i₀, j₀)), funext fun ⟨i, j⟩ ↦ ?_⟩
    rw [PaperLib.Matrix.one_kronecker_mulVec_apply]
    by_cases hi : i = i₀
    · subst hi; simpa [v] using congr_fun hmul j
    · simp [v, hi, mulVec, dotProduct]

/-- For nonempty `p`, `((1 : Matrix p p 𝕜) ⊗ₖ A).lambdaMinPos = A.lambdaMinPos`. -/
theorem lambdaMinPos_one_kronecker [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ A).lambdaMinPos = A.lambdaMinPos := by
  rw [lambdaMinPos_def, lambdaMinPos_def, spectrum_real_one_kronecker]

/-- For nonempty `p` and any rectangular `M : Matrix m n 𝕜`,
`‖(1 : Matrix p p 𝕜) ⊗ₖ M‖ = ‖M‖`. -/
theorem l2_opNorm_one_kronecker [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix m n 𝕜) :
    ‖(1 : Matrix p p 𝕜) ⊗ₖ M‖ = ‖M‖ := by
  rcases isEmpty_or_nonempty n with _ | _
  · have : IsEmpty (p × n) := inferInstance
    rw [Subsingleton.elim ((1 : Matrix p p 𝕜) ⊗ₖ M) 0, Subsingleton.elim M 0]; simp
  · have hgram : ((1 : Matrix p p 𝕜) ⊗ₖ M)ᴴ * ((1 : Matrix p p 𝕜) ⊗ₖ M) =
        (1 : Matrix p p 𝕜) ⊗ₖ (Mᴴ * M) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul]
    have hg1 := isGreatest_spectrum_conjTranspose_mul_self ((1 : Matrix p p 𝕜) ⊗ₖ M)
    rw [hgram, spectrum_real_one_kronecker] at hg1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hg1.unique (isGreatest_spectrum_conjTranspose_mul_self M))

/-- For nonempty `p` and any rectangular `M : Matrix m n 𝕜`,
`((1 : Matrix p p 𝕜) ⊗ₖ M).minPosSingularValue = M.minPosSingularValue`. -/
theorem minPosSingularValue_one_kronecker [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) : ((1 : Matrix p p 𝕜) ⊗ₖ M).minPosSingularValue = M.minPosSingularValue := by
  rcases eq_or_ne M 0 with rfl | hMne
  · simp
  · have hkMne : (1 : Matrix p p 𝕜) ⊗ₖ M ≠ 0 := by rwa [ne_eq, one_kronecker_eq_zero_iff]
    have h1 := isLeast_minPosSingularValue hkMne; have h2 := isLeast_minPosSingularValue hMne
    have hset1 : {s ∈ Set.range ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin.singularValues | 0 < s} =
        ((1 : Matrix p p 𝕜) ⊗ₖ M).posSingularValueSet := by
      ext s; simp only [Set.mem_ofPred_eq, posSingularValueSet_def, Set.mem_range]; exact and_comm
    have hset2 : {s ∈ Set.range M.toEuclideanLin.singularValues | 0 < s} =
        M.posSingularValueSet := by
      ext s; simp only [Set.mem_ofPred_eq, posSingularValueSet_def, Set.mem_range]; exact and_comm
    rw [hset1, posSingularValueSet_one_kronecker M] at h1
    rw [hset2] at h2
    exact h1.unique h2

/-- For nonempty `p` and any rectangular `M : Matrix m n 𝕜`,
`‖((1 : Matrix p p 𝕜) ⊗ₖ M).pinv‖ = ‖M.pinv‖`. -/
theorem l2_opNorm_pinv_one_kronecker [Fintype m] [DecidableEq m] [Fintype n] (M : Matrix m n 𝕜) :
    ‖((1 : Matrix p p 𝕜) ⊗ₖ M).pinv‖ = ‖M.pinv‖ := by
  classical
  rw [PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minPosSingularValue,
    PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minPosSingularValue,
    minPosSingularValue_one_kronecker]

/-- For nonempty `p`, `((1 : Matrix p p 𝕜) ⊗ₖ A).posCondNum = A.posCondNum`. -/
theorem posCondNum_one_kronecker [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) :
    ((1 : Matrix p p 𝕜) ⊗ₖ A).posCondNum = A.posCondNum := by
  rw [posCondNum_def, posCondNum_def, l2_opNorm_one_kronecker, lambdaMinPos_one_kronecker]

end NonemptyLeftFactor

section RightIdentityKronecker

variable [DecidableEq p]

/-- Kronecker right-identity lift of `Matrix.hermitianPseudoInverse`. -/
theorem hermitianPseudoInverse_kronecker_one [Fintype p] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) :
    (A ⊗ₖ (1 : Matrix p p 𝕜)).hermitianPseudoInverse =
      A.hermitianPseudoInverse ⊗ₖ (1 : Matrix p p 𝕜) := by
  rw [hermitianPseudoInverse_def, hermitianPseudoInverse_def, cfc_kronecker_one]

private def prodCommLIE (p q : Type*) [Fintype p] [Fintype q] :
    EuclideanSpace 𝕜 (q × p) ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 (p × q) where
  toFun x := WithLp.toLp 2 fun ij ↦ x.ofLp (ij.2, ij.1)
  invFun y := WithLp.toLp 2 fun ji ↦ y.ofLp (ji.2, ji.1)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; exact Finset.sum_comm

private lemma toEuclideanLin_kronecker_one [Fintype p] [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) :
    (M ⊗ₖ (1 : Matrix p p 𝕜)).toEuclideanLin =
      (prodCommLIE (𝕜 := 𝕜) p m).symm.toLinearIsometry.toLinearMap ∘ₗ
        ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin ∘ₗ
          (prodCommLIE (𝕜 := 𝕜) p n).toLinearIsometry.toLinearMap := by
  ext x ⟨r, i⟩
  have h1 : (((M ⊗ₖ (1 : Matrix p p 𝕜)).toEuclideanLin x).ofLp) (r, i) =
      ∑ s : n, ∑ i' : p, M r s * (if i = i' then 1 else 0) * x.ofLp (s, i') := by
    simp [toLpLin_apply, kroneckerMap_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply]
  have h2 : (((prodCommLIE (𝕜 := 𝕜) p m).symm.toLinearIsometry.toLinearMap ∘ₗ
        ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin ∘ₗ
          (prodCommLIE (𝕜 := 𝕜) p n).toLinearIsometry.toLinearMap) x).ofLp (r, i) =
      ∑ i' : p, ∑ s : n, (if i = i' then 1 else 0) * M r s * x.ofLp (s, i') := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      LinearIsometry.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.coe_toLinearIsometry]
    change (((((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin (prodCommLIE (𝕜 := 𝕜) p n x)).ofLp)
      (i, r)) = _
    simp only [toLpLin_apply, kroneckerMap_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    change (if i = i' then 1 else 0) * M r s * x.ofLp (s, i') = _
    rfl
  refine h1.trans (Finset.sum_comm.trans ?_)
  refine (Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_).trans h2.symm
  ring

/-- For nonempty `p`, the real spectrum of `A ⊗ₖ (1 : Matrix p p 𝕜)` equals that of `A`. -/
theorem spectrum_real_kronecker_one [Fintype p] [Nonempty p] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : spectrum ℝ (A ⊗ₖ (1 : Matrix p p 𝕜)) = spectrum ℝ A := by
  have hcomp := toEuclideanLin_kronecker_one (p := p) A
  let e := prodCommLIE (𝕜 := 𝕜) p n
  have hspec : spectrum ℝ (A ⊗ₖ (1 : Matrix p p 𝕜)) = spectrum ℝ ((1 : Matrix p p 𝕜) ⊗ₖ A) := by
    ext μ; rw [mem_spectrum_real_iff_exists_mulVec, mem_spectrum_real_iff_exists_mulVec]
    constructor
    · rintro ⟨x, hx0, hmul⟩; let xE := e (WithLp.toLp 2 x)
      refine ⟨xE.ofLp, fun h0 ↦ hx0 (congrArg WithLp.ofLp (e.injective
        ((WithLp.ofLp_injective 2 h0).trans (map_zero e).symm))), ?_⟩
      have hx_eig : (A ⊗ₖ (1 : Matrix p p 𝕜)).toEuclideanLin (WithLp.toLp 2 x) =
          (μ : 𝕜) • WithLp.toLp 2 x := WithLp.ofLp_injective 2 hmul
      have hcomp_app := LinearMap.congr_fun hcomp (WithLp.toLp 2 x); rw [hx_eig] at hcomp_app
      have happly := congrArg e hcomp_app
      change (μ : 𝕜) • xE = ((1 : Matrix p p 𝕜) ⊗ₖ A).toEuclideanLin xE at happly
      exact congrArg WithLp.ofLp happly.symm
    · rintro ⟨y, hy0, hmul⟩; let xE := e.symm (WithLp.toLp 2 y)
      refine ⟨xE.ofLp, fun h0 ↦ hy0 (congrArg WithLp.ofLp (e.symm.injective
        ((WithLp.ofLp_injective 2 h0).trans (map_zero e.symm).symm))), ?_⟩
      have hy_eig : ((1 : Matrix p p 𝕜) ⊗ₖ A).toEuclideanLin (WithLp.toLp 2 y) =
          (μ : 𝕜) • WithLp.toLp 2 y := WithLp.ofLp_injective 2 hmul
      have hcomp_app := LinearMap.congr_fun hcomp xE
      change (A ⊗ₖ (1 : Matrix p p 𝕜)).toEuclideanLin xE =
        e.symm (((1 : Matrix p p 𝕜) ⊗ₖ A).toEuclideanLin (e xE)) at hcomp_app
      rw [e.apply_symm_apply, hy_eig, map_smul] at hcomp_app
      exact congrArg WithLp.ofLp hcomp_app
  rw [hspec, spectrum_real_one_kronecker]

/-- For nonempty `p`, `(A ⊗ₖ (1 : Matrix p p 𝕜)).lambdaMinPos = A.lambdaMinPos`. -/
theorem lambdaMinPos_kronecker_one [Fintype p] [Nonempty p] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : (A ⊗ₖ (1 : Matrix p p 𝕜)).lambdaMinPos = A.lambdaMinPos := by
  rw [lambdaMinPos_def, lambdaMinPos_def, spectrum_real_kronecker_one]

/-- For nonempty `p` and rectangular `M : Matrix m n 𝕜`, `‖M ⊗ₖ (1 : Matrix p p 𝕜)‖ = ‖M‖`. -/
theorem l2_opNorm_kronecker_one [Fintype p] [Nonempty p] [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n 𝕜) : ‖M ⊗ₖ (1 : Matrix p p 𝕜)‖ = ‖M‖ := by
  classical
  rcases isEmpty_or_nonempty n with _ | _
  · have : IsEmpty (n × p) := inferInstance
    rw [Subsingleton.elim (M ⊗ₖ (1 : Matrix p p 𝕜)) 0, Subsingleton.elim M 0]; simp
  · have hgram : (M ⊗ₖ (1 : Matrix p p 𝕜))ᴴ * (M ⊗ₖ (1 : Matrix p p 𝕜)) =
        (Mᴴ * M) ⊗ₖ (1 : Matrix p p 𝕜) := by
      rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
    have hg1 := isGreatest_spectrum_conjTranspose_mul_self (M ⊗ₖ (1 : Matrix p p 𝕜))
    rw [hgram, spectrum_real_kronecker_one] at hg1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hg1.unique (isGreatest_spectrum_conjTranspose_mul_self M))

/-- For nonempty `p`, `(A ⊗ₖ (1 : Matrix p p 𝕜)).posCondNum = A.posCondNum`. -/
theorem posCondNum_kronecker_one [Fintype p] [Nonempty p] [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) : (A ⊗ₖ (1 : Matrix p p 𝕜)).posCondNum = A.posCondNum := by
  rw [posCondNum_def, posCondNum_def, l2_opNorm_kronecker_one, lambdaMinPos_kronecker_one]

/-- For nonempty `p` and rectangular `M : Matrix m n 𝕜`,
`(M ⊗ₖ (1 : Matrix p p 𝕜)).minPosSingularValue = M.minPosSingularValue`. -/
theorem minPosSingularValue_kronecker_one [Fintype p] [Nonempty p] [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n 𝕜) :
    (M ⊗ₖ (1 : Matrix p p 𝕜)).minPosSingularValue = M.minPosSingularValue := by
  classical
  have hcomp := toEuclideanLin_kronecker_one (p := p) M
  let e₁ := prodCommLIE (𝕜 := 𝕜) p n; let e₂ := prodCommLIE (𝕜 := 𝕜) p m
  have hsv : (M ⊗ₖ (1 : Matrix p p 𝕜)).toEuclideanLin.singularValues =
      ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin.singularValues := by
    rw [hcomp]
    exact (LinearMap.singularValues_linearIsometryEquiv_comp e₂.symm
      (((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin ∘ₗ e₁.toLinearIsometry.toLinearMap)).trans
      (LinearMap.singularValues_comp_linearIsometryEquiv
        ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin e₁)
  have hrank : (M ⊗ₖ (1 : Matrix p p 𝕜)).rank = ((1 : Matrix p p 𝕜) ⊗ₖ M).rank := by
    rw [Matrix.rank_eq_finrank_range_toEuclideanLin,
      Matrix.rank_eq_finrank_range_toEuclideanLin, hcomp]
    have hr₁ : LinearMap.range (((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin ∘ₗ
        e₁.toLinearIsometry.toLinearMap) =
        LinearMap.range ((1 : Matrix p p 𝕜) ⊗ₖ M).toEuclideanLin := by
      rw [LinearMap.range_comp, show LinearMap.range e₁.toLinearIsometry.toLinearMap = ⊤ from
        LinearMap.range_eq_top.mpr e₁.surjective, Submodule.map_top]
    rw [LinearMap.range_comp, hr₁]
    exact LinearEquiv.finrank_map_eq e₂.symm.toLinearEquiv _
  rw [minPosSingularValue_def, minPosSingularValue_def, hrank, hsv,
    ← minPosSingularValue_def, ← minPosSingularValue_def]
  exact minPosSingularValue_one_kronecker M

/-- For nonempty `p` and rectangular `M : Matrix m n 𝕜`,
`‖(M ⊗ₖ (1 : Matrix p p 𝕜)).pinv‖ = ‖M.pinv‖`. -/
theorem l2_opNorm_pinv_kronecker_one [Fintype p] [Nonempty p] [Fintype m] [DecidableEq m]
    [Fintype n] (M : Matrix m n 𝕜) :
    ‖(M ⊗ₖ (1 : Matrix p p 𝕜)).pinv‖ = ‖M.pinv‖ := by
  classical
  rw [PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minPosSingularValue,
    PaperLib.Matrix.l2_opNorm_pinv_eq_inv_minPosSingularValue,
    minPosSingularValue_kronecker_one]

end RightIdentityKronecker

end KroneckerSpectralInvariance

end Matrix
