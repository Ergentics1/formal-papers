/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.GramProjection
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.Analysis.InnerProductSpace.BlockPositivity
import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Parrott's Lemma and Continuity of One-Dimensional Projection Extensions

This module develops two Hilbert-space operator-theoretic tools central to complete Pick
interpolation theory over an arbitrary `RCLike 𝕜`:

1. **Positive square root intertwining and Parrott's lemma** for `2 × 2` block operators on
   complete Hilbert spaces `E₁, E₂, F₁, F₂`:
   - `ContinuousLinearMap.comp_posSqrt_eq_posSqrt_comp`: if `0 ≤ A`, `0 ≤ B`, and
     `T ∘L A = B ∘L T`, then `T ∘L A.posSqrt = B.posSqrt ∘L T`, proved by applying the real
     continuous functional calculus commutant theorem to `blockOp A 0 0 B`.
   - `ContinuousLinearMap.comp_defect_posSqrt_eq`: for any contraction `C`,
     `C ∘L (1 - C† ∘L C).posSqrt = (1 - C ∘L C†).posSqrt ∘L C`.
   - `ContinuousLinearMap.exists_blockOp_opNorm_le_one`,
     `ContinuousLinearMap.exists_blockOp_opNorm_le`,
     `ContinuousLinearMap.exists_blockOp_opNorm_le_max`: Parrott's lemma filling the `(1, 2)`
     corner `B` of `blockOp A B C D`, proved via the Julia–Halmos unitary dilation factorization
     `blockOp K₁ 0 0 1 ∘L blockOp D_C (-C†) C D_{C†} ∘L blockOp 1 0 0 K₂` with contractions
     `K₁, K₂` from Douglas factorization.
   - `ContinuousLinearMap.exists_blockOp_22_opNorm_le_one`,
     `ContinuousLinearMap.exists_blockOp_22_opNorm_le`,
     `ContinuousLinearMap.exists_blockOp_22_opNorm_le_max`: Parrott's lemma filling the `(2, 2)`
     corner `D` of `blockOp A B C D`.
   - `Matrix.exists_fromBlocks_toEuclideanLin_opNorm_le_one`,
     `Matrix.exists_fromBlocks_22_toEuclideanLin_opNorm_le_one`: finite-dimensional matrix
     specializations for `Matrix.fromBlocks` with respect to the `ℓ²` operator norm.
2. **Orthogonal projection onto `M ⊔ 𝕜 ∙ v` and operator-norm continuity**:
   - `Submodule.isClosed_sup_span_singleton`, `Submodule.completeSpace_sup_span_singleton`,
     `Submodule.starProjection_sup_span_singleton_eq_add`: for any subspace `M` admitting an
     orthogonal projection and any vector `v`, `M ⊔ 𝕜 ∙ v` is closed (hence complete in a complete
     Hilbert space), admits an orthogonal projection (via
     `PaperLib.Analysis.InnerProductSpace.GramProjection`), and satisfies
     `(M ⊔ 𝕜 ∙ v).starProjection = M.starProjection + (𝕜 ∙ Mᗮ.starProjection v).starProjection`.
   - `Submodule.tendsto_starProjection_sup_span_singleton`: if `γ` tends to `y ∉ M` along a
     filter `l`, then `(M ⊔ 𝕜 ∙ γ t).starProjection` converges to `(M ⊔ 𝕜 ∙ y).starProjection`
     in operator norm.
3. **Non-vacuity and sharpness witnesses** on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `ContinuousLinearMap.posSqrt_blockOp_diag`,
  `ContinuousLinearMap.comp_posSqrt_eq_posSqrt_comp`,
  `ContinuousLinearMap.comp_defect_posSqrt_eq`: block-diagonal square roots and defect
  intertwining.
* `ContinuousLinearMap.opNorm_inlL_comp_add_inrL_comp_le_iff`,
  `ContinuousLinearMap.opNorm_comp_fstL_add_comp_sndL_le_iff`,
  `ContinuousLinearMap.max_opNorm_col_row_le_blockOp`: column and row operator-norm criteria.
* `ContinuousLinearMap.exists_blockOp_opNorm_le_one`,
  `ContinuousLinearMap.exists_blockOp_opNorm_le`,
  `ContinuousLinearMap.exists_blockOp_opNorm_le_max`,
  `ContinuousLinearMap.exists_blockOp_22_opNorm_le_one`,
  `ContinuousLinearMap.exists_blockOp_22_opNorm_le`,
  `ContinuousLinearMap.exists_blockOp_22_opNorm_le_max`: Parrott's lemma for bounded operators.
* `Matrix.exists_fromBlocks_toEuclideanLin_opNorm_le_one`,
  `Matrix.exists_fromBlocks_22_toEuclideanLin_opNorm_le_one`: finite-dimensional matrix versions
  of Parrott's lemma.
* `Submodule.isClosed_sup_span_singleton`, `Submodule.completeSpace_sup_span_singleton`,
  `Submodule.starProjection_sup_span_singleton_eq_add`,
  `Submodule.tendsto_starProjection_sup_span_singleton`: orthogonal projection onto `M ⊔ 𝕜 ∙ v`
  and its operator-norm continuity away from `M`.
* `ContinuousLinearMap.exists_parrott_completion_ne_zero_complex_fin_two`,
  `ContinuousLinearMap.exists_no_parrott_completion_complex_fin_two`,
  `Submodule.exists_not_tendsto_starProjection_sup_span_complex_fin_two`: non-vacuity and
  sharpness witnesses on `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace ContinuousLinearMap

/-! ### Positive square root intertwining and defect operators -/

section PosSqrtIntertwining

variable {𝕜 E₁ E₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂] [CompleteSpace E₂]

private lemma blockOp_diag_nonneg {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) B := by
  have h := (blockOp_nonneg_iff_norm_inner_sq_le hA hB (0 : E₁ →L[𝕜] E₂)).mpr fun x y ↦ by
    simp only [zero_apply, inner_zero_left, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg ((nonneg_iff_isPositive.mp hA).re_inner_nonneg_left x)
      ((nonneg_iff_isPositive.mp hB).re_inner_nonneg_left y)
  simpa only [map_zero] using h

/-- The positive square root of a positive block-diagonal operator `blockOp A 0 0 B` is the
block-diagonal operator `blockOp A.posSqrt 0 0 B.posSqrt`. -/
theorem posSqrt_blockOp_diag {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (blockOp A (0 : E₂ →L[𝕜] E₁) (0 : E₁ →L[𝕜] E₂) B).posSqrt =
      blockOp A.posSqrt 0 0 B.posSqrt := by
  refine ((eq_posSqrt_iff (blockOp_diag_nonneg hA hB)).mpr ?_).symm
  refine ⟨blockOp_diag_nonneg (posSqrt_nonneg A) (posSqrt_nonneg B), ?_⟩
  simp only [blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
    posSqrt_comp_posSqrt hA, posSqrt_comp_posSqrt hB]

section CommutePosSqrt

attribute [local instance] realAlgebra realIsScalarTower

private lemma commute_posSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {P S : H →L[𝕜] H} (hP : 0 ≤ P) (hcomm : Commute P S) :
    Commute P.posSqrt S := by
  rw [posSqrt_eq_sqrt hP, CFC.sqrt_eq_real_sqrt P hP]
  exact hcomm.cfcₙ_real Real.sqrt

end CommutePosSqrt

/-- **Positive square root intertwining.** If `0 ≤ A`, `0 ≤ B`, and `T ∘L A = B ∘L T`, then
`T ∘L A.posSqrt = B.posSqrt ∘L T`. -/
theorem comp_posSqrt_eq_posSqrt_comp {A : E₁ →L[𝕜] E₁} {B : E₂ →L[𝕜] E₂} {T : E₁ →L[𝕜] E₂}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h : T ∘L A = B ∘L T) :
    T ∘L A.posSqrt = B.posSqrt ∘L T := by
  let P : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) := blockOp A 0 0 B
  let S : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × E₂) := blockOp 0 0 T 0
  have hcomm : Commute P S := by
    rw [commute_iff_eq, mul_def, mul_def]
    simp only [P, S, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add, h]
  have hsqrt := commute_posSqrt (blockOp_diag_nonneg hA hB) hcomm
  rw [commute_iff_eq, mul_def, mul_def, posSqrt_blockOp_diag hA hB] at hsqrt
  simp only [S, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add,
    blockOp_eq_iff] at hsqrt
  exact hsqrt.2.2.1.symm

/-- **Defect intertwining identity.** For any contraction `C : E₁ →L[𝕜] E₂` (`‖C‖ ≤ 1`),
`C ∘L (1 - C† ∘L C).posSqrt = (1 - C ∘L C†).posSqrt ∘L C`. -/
theorem comp_defect_posSqrt_eq {C : E₁ →L[𝕜] E₂} (hC : ‖C‖ ≤ 1) :
    C ∘L (1 - C† ∘L C).posSqrt = (1 - C ∘L C†).posSqrt ∘L C := by
  have h1 : 0 ≤ 1 - C† ∘L C := sub_nonneg.mpr (((contraction_blockOp_tfae C).out 1 2).mp hC)
  have h2 : 0 ≤ 1 - C ∘L C† := sub_nonneg.mpr (((contraction_blockOp_tfae C).out 1 3).mp hC)
  refine comp_posSqrt_eq_posSqrt_comp h1 h2 ?_
  ext x
  simp only [comp_apply, sub_apply, one_apply_eq_self, map_sub]

end PosSqrtIntertwining

/-! ### Column/row norm characterizations and Parrott's lemma -/

section Parrott

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace 𝕜 E₂]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [InnerProductSpace 𝕜 F₂]

/-- For `M ≥ 0`, the column operator `x ↦ (A x, C x)` has operator norm at most `M` if and only if
`‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2` for every `x : E₁`. -/
theorem opNorm_inlL_comp_add_inrL_comp_le_iff (A : E₁ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    {M : ℝ} (hM : 0 ≤ M) :
    ‖WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C‖ ≤ M ↔
      ∀ x : E₁, ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
  rw [opNorm_le_iff hM]
  refine forall_congr' fun x ↦ ?_
  have happly : (WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C) x =
      WithLp.toLp 2 (A x, C x) :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
  rw [happly, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)),
    WithLp.prod_norm_sq_eq_of_L2, mul_pow]
  rfl

/-- For `M ≥ 0` on complete Hilbert spaces, the row operator `(x₁, x₂) ↦ C x₁ + D x₂` has operator
norm at most `M` if and only if `‖C† y‖ ^ 2 + ‖D† y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2` for every `y : F₂`. -/
theorem opNorm_comp_fstL_add_comp_sndL_le_iff
    [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₂]
    (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) {M : ℝ} (hM : 0 ≤ M) :
    ‖C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂‖ ≤ M ↔
      ∀ y : F₂, ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2 := by
  rw [← adjoint.norm_map]
  have hadj : (C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂)† =
      WithLp.inlL 2 𝕜 E₁ E₂ ∘L C† + WithLp.inrL 2 𝕜 E₁ E₂ ∘L D† := by
    simp only [map_add, adjoint_comp, WithLp.adjoint_fstL, WithLp.adjoint_sndL]
  rw [hadj, opNorm_inlL_comp_add_inrL_comp_le_iff (C†) (D†) hM]

/-- The operator norm of any block operator `blockOp A B C D` dominates both its first column
`[A; C]` and its second row `[C D]`. -/
theorem max_opNorm_col_row_le_blockOp (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁)
    (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    max ‖WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C‖
        ‖C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂‖ ≤
      ‖blockOp A B C D‖ := by
  refine max_le ?_ ?_
  · have hcol : WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C =
        blockOp A B C D ∘L WithLp.inlL 2 𝕜 E₁ E₂ := by
      ext x
      exact WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by simp)
    rw [hcol]
    calc ‖blockOp A B C D ∘L WithLp.inlL 2 𝕜 E₁ E₂‖
        ≤ ‖blockOp A B C D‖ * ‖WithLp.inlL 2 𝕜 E₁ E₂‖ := opNorm_comp_le _ _
      _ ≤ ‖blockOp A B C D‖ * 1 := by
          gcongr
          exact (WithLp.inlLi 2 𝕜 E₁ E₂).norm_toContinuousLinearMap_le
      _ = ‖blockOp A B C D‖ := mul_one _
  · have hrow : C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂ =
        WithLp.sndL 2 𝕜 F₁ F₂ ∘L blockOp A B C D := by
      ext x; simp
    rw [hrow]
    calc ‖WithLp.sndL 2 𝕜 F₁ F₂ ∘L blockOp A B C D‖
        ≤ ‖WithLp.sndL 2 𝕜 F₁ F₂‖ * ‖blockOp A B C D‖ := opNorm_comp_le _ _
      _ ≤ 1 * ‖blockOp A B C D‖ := by
          gcongr
          exact WithLp.norm_sndL_le_one 2 𝕜 F₁ F₂
      _ = ‖blockOp A B C D‖ := one_mul _

private lemma opNorm_blockOp_diag_le_one {P : E₁ →L[𝕜] F₁} {Q : E₂ →L[𝕜] F₂}
    (hP : ‖P‖ ≤ 1) (hQ : ‖Q‖ ≤ 1) :
    ‖blockOp P (0 : E₂ →L[𝕜] F₁) (0 : E₁ →L[𝕜] F₂) Q‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [blockOp_apply, zero_apply, add_zero, zero_add, WithLp.toLp_fst, WithLp.toLp_snd]
  have h1 : ‖P x.fst‖ ^ 2 ≤ ‖x.fst‖ ^ 2 := by
    have hPx : ‖P x.fst‖ ≤ ‖x.fst‖ := by simpa using P.le_of_opNorm_le hP x.fst
    exact pow_le_pow_left₀ (norm_nonneg _) hPx 2
  have h2 : ‖Q x.snd‖ ^ 2 ≤ ‖x.snd‖ ^ 2 := by
    have hQx : ‖Q x.snd‖ ≤ ‖x.snd‖ := by simpa using Q.le_of_opNorm_le hQ x.snd
    exact pow_le_pow_left₀ (norm_nonneg _) hQx 2
  exact add_le_add h1 h2

private lemma opNorm_blockOp_swap_rows (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁)
    (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    ‖blockOp A B C D‖ = ‖blockOp C D A B‖ := by
  have hnorm : ∀ x : WithLp 2 (E₁ × E₂), ‖blockOp A B C D x‖ = ‖blockOp C D A B x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      WithLp.prod_norm_sq_eq_of_L2]
    simp only [blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, add_comm]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hnorm x]; exact (blockOp C D A B).le_opNorm x
  · refine opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← hnorm x]; exact (blockOp A B C D).le_opNorm x

variable [CompleteSpace E₁] [CompleteSpace E₂] [CompleteSpace F₁] [CompleteSpace F₂]

/-- **Parrott's Lemma (contractive, `(1, 2)` corner).** Let `A : E₁ →L[𝕜] F₁`, `C : E₁ →L[𝕜] F₂`,
and `D : E₂ →L[𝕜] F₂` be bounded operators between complete Hilbert spaces such that both the
column `[A; C]` and the row `[C D]` are contractions (`‖A x‖² + ‖C x‖² ≤ ‖x‖²` for all `x : E₁`
and `‖C† y‖² + ‖D† y‖² ≤ ‖y‖²` for all `y : F₂`). Then there exists `B : E₂ →L[𝕜] F₁` such that
`‖blockOp A B C D‖ ≤ 1`. -/
theorem exists_blockOp_opNorm_le_one (A : E₁ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂)
    (hcol : ∀ x : E₁, ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hrow : ∀ y : F₂, ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ ‖y‖ ^ 2) :
    ∃ B : E₂ →L[𝕜] F₁, ‖blockOp A B C D‖ ≤ 1 := by
  have hC : ‖C‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    linarith [hcol x, sq_nonneg ‖A x‖]
  have hDC_pos : 0 ≤ 1 - C† ∘L C := sub_nonneg.mpr (((contraction_blockOp_tfae C).out 1 2).mp hC)
  have hDCadj_pos : 0 ≤ 1 - C ∘L C† := sub_nonneg.mpr (((contraction_blockOp_tfae C).out 1 3).mp hC)
  set D_C : E₁ →L[𝕜] E₁ := (1 - C† ∘L C).posSqrt
  set D_Cadj : F₂ →L[𝕜] F₂ := (1 - C ∘L C†).posSqrt
  -- Factor `A = K₁ ∘L D_C` with `‖K₁‖ ≤ 1` via Douglas domain factorization.
  have hA_bound : ∀ x : E₁, ‖A x‖ ≤ 1 * ‖D_C x‖ := fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_posSqrt_apply_sq hDC_pos]
    have hre : RCLike.re ⟪(1 - C† ∘L C) x, x⟫_𝕜 = ‖x‖ ^ 2 - ‖C x‖ ^ 2 := by
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq,
        apply_norm_sq_eq_inner_adjoint_left]
    linarith [hcol x]
  obtain ⟨K₁, hK₁_eq, hK₁_norm⟩ :=
    (forall_norm_le_iff_exists_comp_eq A D_C zero_le_one).mp hA_bound
  -- Factor `D = D_Cadj ∘L K₂` with `‖K₂‖ ≤ 1` via Douglas range factorization.
  have hD_bound : ∀ y : F₂, ‖(D†) y‖ ≤ 1 * ‖(D_Cadj†) y‖ := fun y ↦ by
    rw [adjoint_posSqrt, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_posSqrt_apply_sq hDCadj_pos]
    have hre : RCLike.re ⟪(1 - C ∘L C†) y, y⟫_𝕜 = ‖y‖ ^ 2 - ‖(C†) y‖ ^ 2 := by
      simp only [sub_apply, one_apply_eq_self, inner_sub_left, map_sub, inner_self_eq_norm_sq]
      congr 1
      rw [comp_apply, ← adjoint_inner_right, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := 𝕜)]
    linarith [hrow y]
  obtain ⟨K₂, hK₂_eq, hK₂_norm⟩ :=
    ((douglas_range_le_tfae D D_Cadj zero_le_one).out 1 3).mp hD_bound
  -- Julia–Halmos unitary dilation factorization with `B = -(K₁ ∘L C† ∘L K₂)`.
  refine ⟨-(K₁ ∘L C† ∘L K₂), ?_⟩
  let L : WithLp 2 (E₁ × F₂) →L[𝕜] WithLp 2 (F₁ × F₂) := blockOp K₁ 0 0 1
  let J : WithLp 2 (E₁ × F₂) →L[𝕜] WithLp 2 (E₁ × F₂) := blockOp D_C (-C†) C D_Cadj
  let R : WithLp 2 (E₁ × E₂) →L[𝕜] WithLp 2 (E₁ × F₂) := blockOp 1 0 0 K₂
  have hfac : blockOp A (-(K₁ ∘L C† ∘L K₂)) C D = L ∘L J ∘L R := by
    simp only [L, J, R, blockOp_comp_blockOp, comp_zero, zero_comp, add_zero, zero_add]
    rw [blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; simpa using congr($hK₁_eq x).symm
    · ext x; simp
    · ext x; simp
    · ext x; simpa using congr($hK₂_eq x).symm
  -- Verify `J† ∘L J = 1`, hence `‖J‖ ≤ 1`.
  have hDC_adj : D_C† = D_C := adjoint_posSqrt _
  have hDCadj_adj : D_Cadj† = D_Cadj := adjoint_posSqrt _
  have hDC_sq : D_C ∘L D_C = 1 - C† ∘L C := posSqrt_comp_posSqrt hDC_pos
  have hDCadj_sq : D_Cadj ∘L D_Cadj = 1 - C ∘L C† := posSqrt_comp_posSqrt hDCadj_pos
  have hinter : C ∘L D_C = D_Cadj ∘L C := comp_defect_posSqrt_eq hC
  have hinter_adj : D_C ∘L C† = C† ∘L D_Cadj := by
    have h := congrArg adjoint hinter
    simpa only [adjoint_comp, hDC_adj, hDCadj_adj] using h
  have hJJ : J† ∘L J = 1 := by
    simp only [J, adjoint_blockOp, map_neg, hDC_adj, hDCadj_adj, adjoint_adjoint,
      blockOp_comp_blockOp, ← blockOp_one, blockOp_eq_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hDC_sq, sub_add_cancel]
    · rw [comp_neg, hinter_adj, neg_add_cancel]
    · rw [neg_comp, hinter, neg_add_cancel]
    · rw [neg_comp, comp_neg, neg_neg, hDCadj_sq, add_sub_cancel]
  have hJ_norm : ‖J‖ ≤ 1 := by
    refine opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      apply_norm_sq_eq_inner_adjoint_left, hJJ, one_apply_eq_self, inner_self_eq_norm_sq]
  have hL_norm : ‖L‖ ≤ 1 :=
    opNorm_blockOp_diag_le_one hK₁_norm (opNorm_le_bound _ zero_le_one fun _ ↦ by simp)
  have hR_norm : ‖R‖ ≤ 1 :=
    opNorm_blockOp_diag_le_one (opNorm_le_bound _ zero_le_one fun _ ↦ by simp) hK₂_norm
  rw [hfac]
  calc ‖L ∘L J ∘L R‖
      ≤ ‖L‖ * ‖J ∘L R‖ := opNorm_comp_le L (J ∘L R)
    _ ≤ ‖L‖ * (‖J‖ * ‖R‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le J R) (norm_nonneg L)
    _ ≤ 1 * (1 * 1) := by gcongr
    _ = 1 := by norm_num

/-- **Parrott's Lemma (arbitrary bound `M ≥ 0`, `(1, 2)` corner).** If `M ≥ 0`,
`‖A x‖² + ‖C x‖² ≤ M² ‖x‖²` for all `x : E₁`, and `‖C† y‖² + ‖D† y‖² ≤ M² ‖y‖²` for all `y : F₂`,
then there exists `B : E₂ →L[𝕜] F₁` such that `‖blockOp A B C D‖ ≤ M`. -/
theorem exists_blockOp_opNorm_le (A : E₁ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂)
    {M : ℝ} (hM : 0 ≤ M)
    (hcol : ∀ x : E₁, ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2)
    (hrow : ∀ y : F₂, ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2) :
    ∃ B : E₂ →L[𝕜] F₁, ‖blockOp A B C D‖ ≤ M := by
  rcases hM.eq_or_lt with rfl | hMpos
  · have hA0 : A = 0 := by
      ext x
      have hx := hcol x
      simp only [zero_pow two_ne_zero, zero_mul] at hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A x‖, sq_nonneg ‖C x‖]))
    have hC0 : C = 0 := by
      ext x
      have hx := hcol x
      simp only [zero_pow two_ne_zero, zero_mul] at hx
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖A x‖, sq_nonneg ‖C x‖]))
    have hD0 : D = 0 := by
      rw [← adjoint_adjoint D]
      have hDadj : D† = 0 := by
        ext y
        have hy := hrow y
        simp only [zero_pow two_ne_zero, zero_mul] at hy
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp
          (by nlinarith [sq_nonneg ‖(C†) y‖, sq_nonneg ‖(D†) y‖]))
      rw [hDadj, map_zero]
    refine ⟨0, ?_⟩
    rw [hA0, hC0, hD0, blockOp_zero, norm_zero]
  · set c : 𝕜 := ((M⁻¹ : ℝ) : 𝕜)
    have hcol' : ∀ x : E₁, ‖(c • A) x‖ ^ 2 + ‖(c • C) x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
      simp only [smul_apply, norm_smul, c, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hMpos),
        mul_pow, ← mul_add]
      have h := mul_le_mul_of_nonneg_left (hcol x) (sq_nonneg M⁻¹)
      have hinv : M⁻¹ ^ 2 * (M ^ 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by
        field_simp [hMpos.ne']
      exact h.trans_eq hinv
    have hrow' : ∀ y : F₂, ‖((c • C)†) y‖ ^ 2 + ‖((c • D)†) y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y ↦ by
      have hcstar : starRingEnd 𝕜 c = c := RCLike.conj_ofReal M⁻¹
      simp only [map_smulₛₗ, hcstar, smul_apply, norm_smul, c, RCLike.norm_ofReal,
        abs_of_pos (inv_pos.mpr hMpos), mul_pow, ← mul_add]
      have h := mul_le_mul_of_nonneg_left (hrow y) (sq_nonneg M⁻¹)
      have hinv : M⁻¹ ^ 2 * (M ^ 2 * ‖y‖ ^ 2) = ‖y‖ ^ 2 := by
        field_simp [hMpos.ne']
      exact h.trans_eq hinv
    obtain ⟨B', hB'⟩ := exists_blockOp_opNorm_le_one (c • A) (c • C) (c • D) hcol' hrow'
    refine ⟨(M : 𝕜) • B', ?_⟩
    have hscale : blockOp A ((M : 𝕜) • B') C D = (M : 𝕜) • blockOp (c • A) B' (c • C) (c • D) := by
      rw [← blockOp_smul]
      have hMc : (M : 𝕜) * c = 1 := by
        dsimp only [c]
        rw [← RCLike.ofReal_mul, mul_inv_cancel₀ hMpos.ne', RCLike.ofReal_one]
      simp only [smul_smul, hMc, one_smul]
    rw [hscale, norm_smul, RCLike.norm_ofReal, abs_of_pos hMpos]
    exact (mul_le_mul_of_nonneg_left hB' hMpos.le).trans_eq (mul_one M)

/-- **Parrott's Lemma (operator-norm max form, `(1, 2)` corner).** There exists `B : E₂ →L[𝕜] F₁`
such that `‖blockOp A B C D‖` is bounded by the maximum of the norms of the first column `[A; C]`
and the second row `[C D]`. -/
theorem exists_blockOp_opNorm_le_max (A : E₁ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) (D : E₂ →L[𝕜] F₂) :
    ∃ B : E₂ →L[𝕜] F₁, ‖blockOp A B C D‖ ≤
      max ‖WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C‖
          ‖C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂‖ := by
  set M : ℝ := max ‖WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C‖
      ‖C ∘L WithLp.fstL 2 𝕜 E₁ E₂ + D ∘L WithLp.sndL 2 𝕜 E₁ E₂‖
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  exact exists_blockOp_opNorm_le A C D hM
    ((opNorm_inlL_comp_add_inrL_comp_le_iff A C hM).mp (le_max_left _ _))
    ((opNorm_comp_fstL_add_comp_sndL_le_iff C D hM).mp (le_max_right _ _))

/-- **Parrott's Lemma (contractive, `(2, 2)` corner).** Let `A : E₁ →L[𝕜] F₁`, `B : E₂ →L[𝕜] F₁`,
and `C : E₁ →L[𝕜] F₂` be bounded operators between complete Hilbert spaces such that both the
first column `[A; C]` and the first row `[A B]` are contractions. Then there exists
`D : E₂ →L[𝕜] F₂` such that `‖blockOp A B C D‖ ≤ 1`. -/
theorem exists_blockOp_22_opNorm_le_one (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    (hcol : ∀ x : E₁, ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2)
    (hrow : ∀ y : F₁, ‖(A†) y‖ ^ 2 + ‖(B†) y‖ ^ 2 ≤ ‖y‖ ^ 2) :
    ∃ D : E₂ →L[𝕜] F₂, ‖blockOp A B C D‖ ≤ 1 := by
  obtain ⟨D, hD⟩ := exists_blockOp_opNorm_le_one C A B (fun x ↦ by simpa [add_comm] using hcol x)
    hrow
  exact ⟨D, by rwa [opNorm_blockOp_swap_rows]⟩

/-- **Parrott's Lemma (arbitrary bound `M ≥ 0`, `(2, 2)` corner).** If `M ≥ 0`,
`‖A x‖² + ‖C x‖² ≤ M² ‖x‖²` for all `x : E₁`, and `‖A† y‖² + ‖B† y‖² ≤ M² ‖y‖²` for all `y : F₁`,
then there exists `D : E₂ →L[𝕜] F₂` such that `‖blockOp A B C D‖ ≤ M`. -/
theorem exists_blockOp_22_opNorm_le (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂)
    {M : ℝ} (hM : 0 ≤ M)
    (hcol : ∀ x : E₁, ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2)
    (hrow : ∀ y : F₁, ‖(A†) y‖ ^ 2 + ‖(B†) y‖ ^ 2 ≤ M ^ 2 * ‖y‖ ^ 2) :
    ∃ D : E₂ →L[𝕜] F₂, ‖blockOp A B C D‖ ≤ M := by
  obtain ⟨D, hD⟩ := exists_blockOp_opNorm_le C A B hM (fun x ↦ by simpa [add_comm] using hcol x)
    hrow
  exact ⟨D, by rwa [opNorm_blockOp_swap_rows]⟩

/-- **Parrott's Lemma (operator-norm max form, `(2, 2)` corner).** There exists `D : E₂ →L[𝕜] F₂`
such that `‖blockOp A B C D‖` is bounded by the maximum of the norms of the first column `[A; C]`
and the first row `[A B]`. -/
theorem exists_blockOp_22_opNorm_le_max (A : E₁ →L[𝕜] F₁) (B : E₂ →L[𝕜] F₁) (C : E₁ →L[𝕜] F₂) :
    ∃ D : E₂ →L[𝕜] F₂, ‖blockOp A B C D‖ ≤
      max ‖WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C‖
          ‖A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂‖ := by
  set M : ℝ := max ‖WithLp.inlL 2 𝕜 F₁ F₂ ∘L A + WithLp.inrL 2 𝕜 F₁ F₂ ∘L C‖
      ‖A ∘L WithLp.fstL 2 𝕜 E₁ E₂ + B ∘L WithLp.sndL 2 𝕜 E₁ E₂‖
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  exact exists_blockOp_22_opNorm_le A B C hM
    ((opNorm_inlL_comp_add_inrL_comp_le_iff A C hM).mp (le_max_left _ _))
    ((opNorm_comp_fstL_add_comp_sndL_le_iff A B hM).mp (le_max_right _ _))

end Parrott

end ContinuousLinearMap

/-! ### Finite-dimensional matrix specializations of Parrott's lemma -/

namespace Matrix

section MatrixParrott

variable {𝕜 p q m n : Type*} [RCLike 𝕜]
  [Fintype p] [Fintype q] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma opNorm_fromRows_toEuclideanLin_eq (A : Matrix p m 𝕜) (C : Matrix q m 𝕜) :
    ‖(Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap‖ =
      ‖WithLp.inlL 2 𝕜 (EuclideanSpace 𝕜 p) (EuclideanSpace 𝕜 q) ∘L
          A.toEuclideanLin.toContinuousLinearMap +
        WithLp.inrL 2 𝕜 (EuclideanSpace 𝕜 p) (EuclideanSpace 𝕜 q) ∘L
          C.toEuclideanLin.toContinuousLinearMap‖ := by
  let eF : EuclideanSpace 𝕜 (p ⊕ q) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : p ⊕ q ↦ 𝕜)
  have hmap : ∀ x : EuclideanSpace 𝕜 m,
      eF ((Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap x) =
        (WithLp.inlL 2 𝕜 (EuclideanSpace 𝕜 p) (EuclideanSpace 𝕜 q) ∘L
            A.toEuclideanLin.toContinuousLinearMap +
          WithLp.inrL 2 𝕜 (EuclideanSpace 𝕜 p) (EuclideanSpace 𝕜 q) ∘L
            C.toEuclideanLin.toContinuousLinearMap) x := fun x ↦ by
    refine WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 ?_)
      (WithLp.ofLp_injective 2 ?_)
    · change (Matrix.fromRows A C *ᵥ x.ofLp) ∘ Sum.inl = A *ᵥ x.ofLp + 0
      rw [Matrix.fromRows_mulVec, add_zero]
      rfl
    · change (Matrix.fromRows A C *ᵥ x.ofLp) ∘ Sum.inr = 0 + C *ᵥ x.ofLp
      rw [Matrix.fromRows_mulVec, zero_add]
      rfl
  have hnorm : ∀ x : EuclideanSpace 𝕜 m,
      ‖(Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap x‖ =
        ‖(WithLp.inlL 2 𝕜 (EuclideanSpace 𝕜 p) (EuclideanSpace 𝕜 q) ∘L
            A.toEuclideanLin.toContinuousLinearMap +
          WithLp.inrL 2 𝕜 (EuclideanSpace 𝕜 p) (EuclideanSpace 𝕜 q) ∘L
            C.toEuclideanLin.toContinuousLinearMap) x‖ := fun x ↦ by
    rw [← hmap x, eF.norm_map]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hnorm x]; exact ContinuousLinearMap.le_opNorm _ x
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← hnorm x]; exact ContinuousLinearMap.le_opNorm _ x

private lemma opNorm_fromCols_toEuclideanLin_eq (C : Matrix q m 𝕜) (D : Matrix q n 𝕜) :
    ‖(Matrix.fromCols C D).toEuclideanLin.toContinuousLinearMap‖ =
      ‖C.toEuclideanLin.toContinuousLinearMap ∘L
          WithLp.fstL 2 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n) +
        D.toEuclideanLin.toContinuousLinearMap ∘L
          WithLp.sndL 2 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n)‖ := by
  let eE : EuclideanSpace 𝕜 (m ⊕ n) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 m × EuclideanSpace 𝕜 n) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : m ⊕ n ↦ 𝕜)
  have hmap : ∀ x : EuclideanSpace 𝕜 (m ⊕ n),
      (Matrix.fromCols C D).toEuclideanLin.toContinuousLinearMap x =
        (C.toEuclideanLin.toContinuousLinearMap ∘L
            WithLp.fstL 2 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n) +
          D.toEuclideanLin.toContinuousLinearMap ∘L
            WithLp.sndL 2 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n)) (eE x) := fun x ↦ by
    refine WithLp.ofLp_injective 2 ?_
    change Matrix.fromCols C D *ᵥ x.ofLp =
      C *ᵥ (x.ofLp ∘ Sum.inl) + D *ᵥ (x.ofLp ∘ Sum.inr)
    exact Matrix.fromCols_mulVec C D x.ofLp
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [hmap x, ← eE.norm_map x]
    exact ContinuousLinearMap.le_opNorm _ (eE x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    have hz : (C.toEuclideanLin.toContinuousLinearMap ∘L
            WithLp.fstL 2 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n) +
          D.toEuclideanLin.toContinuousLinearMap ∘L
            WithLp.sndL 2 𝕜 (EuclideanSpace 𝕜 m) (EuclideanSpace 𝕜 n)) z =
        (Matrix.fromCols C D).toEuclideanLin.toContinuousLinearMap (eE.symm z) := by
      rw [hmap (eE.symm z), eE.apply_symm_apply]
    rw [hz, ← eE.symm.norm_map z]
    exact ContinuousLinearMap.le_opNorm _ (eE.symm z)

private lemma opNorm_fromBlocks_toEuclideanLin_eq
    (A : Matrix p m 𝕜) (B : Matrix p n 𝕜) (C : Matrix q m 𝕜) (D : Matrix q n 𝕜) :
    ‖(Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap‖ =
      ‖ContinuousLinearMap.blockOp A.toEuclideanLin.toContinuousLinearMap
        B.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
        D.toEuclideanLin.toContinuousLinearMap‖ := by
  let eE : EuclideanSpace 𝕜 (m ⊕ n) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 m × EuclideanSpace 𝕜 n) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : m ⊕ n ↦ 𝕜)
  let eF : EuclideanSpace 𝕜 (p ⊕ q) ≃ₗᵢ[𝕜]
      WithLp 2 (EuclideanSpace 𝕜 p × EuclideanSpace 𝕜 q) :=
    PiLp.sumPiLpEquivProdLpPiLp 2 (fun _ : p ⊕ q ↦ 𝕜)
  have hmap : ∀ x : EuclideanSpace 𝕜 (m ⊕ n),
      eF ((Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap x) =
        ContinuousLinearMap.blockOp A.toEuclideanLin.toContinuousLinearMap
          B.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
          D.toEuclideanLin.toContinuousLinearMap (eE x) := fun x ↦ by
    refine WithLp.ofLp_injective 2 <| Prod.ext (WithLp.ofLp_injective 2 ?_)
      (WithLp.ofLp_injective 2 ?_)
    · change (Matrix.fromBlocks A B C D *ᵥ x.ofLp) ∘ Sum.inl =
        A *ᵥ (x.ofLp ∘ Sum.inl) + B *ᵥ (x.ofLp ∘ Sum.inr)
      rw [Matrix.fromBlocks_mulVec]
      rfl
    · change (Matrix.fromBlocks A B C D *ᵥ x.ofLp) ∘ Sum.inr =
        C *ᵥ (x.ofLp ∘ Sum.inl) + D *ᵥ (x.ofLp ∘ Sum.inr)
      rw [Matrix.fromBlocks_mulVec]
      rfl
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    rw [← eF.norm_map, hmap x, ← eE.norm_map x]
    exact ContinuousLinearMap.le_opNorm _ (eE x)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ ?_
    have hz := hmap (eE.symm z)
    rw [eE.apply_symm_apply] at hz
    rw [← hz, eF.norm_map, ← eE.symm.norm_map z]
    exact ContinuousLinearMap.le_opNorm _ (eE.symm z)

/-- **Finite-dimensional Parrott's lemma (`(1, 2)` block).** Given matrices `A : Matrix p m 𝕜`,
`C : Matrix q m 𝕜`, and `D : Matrix q n 𝕜` whose stacked column `Matrix.fromRows A C` and
concatenated row `Matrix.fromCols C D` are `ℓ²` contractions, there exists `B : Matrix p n 𝕜`
such that `Matrix.fromBlocks A B C D` is an `ℓ²` contraction. -/
theorem exists_fromBlocks_toEuclideanLin_opNorm_le_one
    (A : Matrix p m 𝕜) (C : Matrix q m 𝕜) (D : Matrix q n 𝕜)
    (hcol : ‖(Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    (hrow : ‖(Matrix.fromCols C D).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ∃ B : Matrix p n 𝕜,
      ‖(Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rw [opNorm_fromRows_toEuclideanLin_eq,
    ContinuousLinearMap.opNorm_inlL_comp_add_inrL_comp_le_iff _ _ zero_le_one] at hcol
  rw [opNorm_fromCols_toEuclideanLin_eq,
    ContinuousLinearMap.opNorm_comp_fstL_add_comp_sndL_le_iff _ _ zero_le_one] at hrow
  obtain ⟨Bop, hBop⟩ := ContinuousLinearMap.exists_blockOp_opNorm_le_one
    A.toEuclideanLin.toContinuousLinearMap C.toEuclideanLin.toContinuousLinearMap
    D.toEuclideanLin.toContinuousLinearMap
    (fun x ↦ by simpa only [one_pow, one_mul] using hcol x)
    (fun y ↦ by simpa only [one_pow, one_mul] using hrow y)
  let B : Matrix p n 𝕜 := Matrix.toEuclideanLin.symm Bop.toLinearMap
  have hB : B.toEuclideanLin.toContinuousLinearMap = Bop := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change Matrix.toEuclideanLin B x = Bop x
    simp [B]
  refine ⟨B, ?_⟩
  rw [opNorm_fromBlocks_toEuclideanLin_eq, hB]
  exact hBop

/-- **Finite-dimensional Parrott's lemma (`(2, 2)` block).** Given matrices `A : Matrix p m 𝕜`,
`B : Matrix p n 𝕜`, and `C : Matrix q m 𝕜` whose stacked column `Matrix.fromRows A C` and
concatenated row `Matrix.fromCols A B` are `ℓ²` contractions, there exists `D : Matrix q n 𝕜`
such that `Matrix.fromBlocks A B C D` is an `ℓ²` contraction. -/
theorem exists_fromBlocks_22_toEuclideanLin_opNorm_le_one
    (A : Matrix p m 𝕜) (B : Matrix p n 𝕜) (C : Matrix q m 𝕜)
    (hcol : ‖(Matrix.fromRows A C).toEuclideanLin.toContinuousLinearMap‖ ≤ 1)
    (hrow : ‖(Matrix.fromCols A B).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ∃ D : Matrix q n 𝕜,
      ‖(Matrix.fromBlocks A B C D).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rw [opNorm_fromRows_toEuclideanLin_eq,
    ContinuousLinearMap.opNorm_inlL_comp_add_inrL_comp_le_iff _ _ zero_le_one] at hcol
  rw [opNorm_fromCols_toEuclideanLin_eq,
    ContinuousLinearMap.opNorm_comp_fstL_add_comp_sndL_le_iff _ _ zero_le_one] at hrow
  obtain ⟨Dop, hDop⟩ := ContinuousLinearMap.exists_blockOp_22_opNorm_le_one
    A.toEuclideanLin.toContinuousLinearMap B.toEuclideanLin.toContinuousLinearMap
    C.toEuclideanLin.toContinuousLinearMap
    (fun x ↦ by simpa only [one_pow, one_mul] using hcol x)
    (fun y ↦ by simpa only [one_pow, one_mul] using hrow y)
  let D : Matrix q n 𝕜 := Matrix.toEuclideanLin.symm Dop.toLinearMap
  have hD : D.toEuclideanLin.toContinuousLinearMap = Dop := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    change Matrix.toEuclideanLin D x = Dop x
    simp [D]
  refine ⟨D, ?_⟩
  rw [opNorm_fromBlocks_toEuclideanLin_eq, hD]
  exact hDop

end MatrixParrott

end Matrix

/-! ### Orthogonal projections onto `M ⊔ 𝕜 ∙ v` and operator-norm continuity -/

namespace Submodule

section SupSpanSingleton

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma sup_span_singleton_eq_sup_span_orthogonal (M : Submodule 𝕜 H)
    [M.HasOrthogonalProjection] (v : H) :
    M ⊔ 𝕜 ∙ v = M ⊔ 𝕜 ∙ Mᗮ.starProjection v := by
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
  · rw [span_singleton_le_iff_mem]
    have hmem : M.starProjection v + Mᗮ.starProjection v ∈ M ⊔ 𝕜 ∙ Mᗮ.starProjection v :=
      Submodule.add_mem _ (mem_sup_left (M.starProjection_apply_mem v))
        (mem_sup_right (mem_span_singleton_self _))
    rwa [M.starProjection_add_starProjection_orthogonal] at hmem
  · rw [span_singleton_le_iff_mem, starProjection_orthogonal_val]
    exact Submodule.sub_mem _ (mem_sup_right (mem_span_singleton_self v))
      (mem_sup_left (M.starProjection_apply_mem v))

private lemma add_starProjection_mem_and_sub_mem_orthogonal (M : Submodule 𝕜 H)
    [M.HasOrthogonalProjection] (v x : H) :
    M.starProjection x + (𝕜 ∙ Mᗮ.starProjection v).starProjection x ∈ M ⊔ 𝕜 ∙ v ∧
      x - (M.starProjection x + (𝕜 ∙ Mᗮ.starProjection v).starProjection x) ∈ (M ⊔ 𝕜 ∙ v)ᗮ := by
  set u : H := Mᗮ.starProjection v
  have huM : u ∈ Mᗮ := Mᗮ.starProjection_apply_mem v
  refine ⟨?_, ?_⟩
  · rw [sup_span_singleton_eq_sup_span_orthogonal M v]
    exact Submodule.add_mem _ (mem_sup_left (M.starProjection_apply_mem x))
      (mem_sup_right ((𝕜 ∙ u).starProjection_apply_mem x))
  · rw [sup_span_singleton_eq_sup_span_orthogonal M v, ← inf_orthogonal, Submodule.mem_inf]
    refine ⟨?_, ?_⟩
    · rw [mem_orthogonal']
      intro m hm
      have h1 : ⟪x - M.starProjection x, m⟫_𝕜 = 0 := M.starProjection_inner_eq_zero x m hm
      have h2 : ⟪(𝕜 ∙ u).starProjection x, m⟫_𝕜 = 0 := by
        obtain ⟨c, hc⟩ := mem_span_singleton.mp ((𝕜 ∙ u).starProjection_apply_mem x)
        rw [← hc, inner_smul_left, (mem_orthogonal' M u).mp huM m hm, mul_zero]
      rw [sub_add_eq_sub_sub, inner_sub_left, h1, h2, sub_zero]
    · rw [mem_orthogonal_singleton_iff_inner_left]
      have h1 : ⟪x - (𝕜 ∙ u).starProjection x, u⟫_𝕜 = 0 :=
        (𝕜 ∙ u).starProjection_inner_eq_zero x u (mem_span_singleton_self u)
      have h2 : ⟪M.starProjection x, u⟫_𝕜 = 0 := by
        rw [inner_eq_zero_symm]
        exact (mem_orthogonal' M u).mp huM _ (M.starProjection_apply_mem x)
      rw [show x - (M.starProjection x + (𝕜 ∙ u).starProjection x) =
          (x - (𝕜 ∙ u).starProjection x) - M.starProjection x by abel,
        inner_sub_left, h1, h2, sub_zero]

/-- If `M` admits an orthogonal projection, then `M ⊔ 𝕜 ∙ v` is closed in `H`. -/
theorem isClosed_sup_span_singleton (M : Submodule 𝕜 H) [M.HasOrthogonalProjection] (v : H) :
    IsClosed ((M ⊔ 𝕜 ∙ v : Submodule 𝕜 H) : Set H) := by
  have hset : ((M ⊔ 𝕜 ∙ v : Submodule 𝕜 H) : Set H) =
      {x : H | (M ⊔ 𝕜 ∙ v).starProjection x = x} := by
    ext x
    exact (starProjection_eq_self_iff (K := M ⊔ 𝕜 ∙ v)).symm
  rw [hset]
  exact isClosed_eq (M ⊔ 𝕜 ∙ v).starProjection.continuous continuous_id

/-- In a complete Hilbert space `H`, if `M` admits an orthogonal projection (for example,
`[CompleteSpace M]`), then `M ⊔ 𝕜 ∙ v` is complete. -/
theorem completeSpace_sup_span_singleton [CompleteSpace H] (M : Submodule 𝕜 H)
    [M.HasOrthogonalProjection] (v : H) : CompleteSpace ↥(M ⊔ 𝕜 ∙ v) :=
  (isClosed_sup_span_singleton M v).completeSpace_coe

/-- **Gram–Schmidt orthogonal projection decomposition.** If `M` admits an orthogonal projection,
then for every `v : H`,
`(M ⊔ 𝕜 ∙ v).starProjection = M.starProjection + (𝕜 ∙ Mᗮ.starProjection v).starProjection`. -/
theorem starProjection_sup_span_singleton_eq_add (M : Submodule 𝕜 H) [M.HasOrthogonalProjection]
    (v : H) :
    (M ⊔ 𝕜 ∙ v).starProjection =
      M.starProjection + (𝕜 ∙ Mᗮ.starProjection v).starProjection := by
  ext x
  have h := add_starProjection_mem_and_sub_mem_orthogonal M v x
  exact eq_starProjection_of_mem_orthogonal h.1 h.2

private lemma starProjection_span_singleton_eq_rankOne (v : H) :
    (𝕜 ∙ v).starProjection =
      (((‖v‖ ^ 2 : ℝ) : 𝕜)⁻¹) • InnerProductSpace.rankOne 𝕜 v v := by
  ext x
  rw [starProjection_singleton 𝕜 x, smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
    div_eq_inv_mul]

private lemma tendsto_rankOne_self {ι : Type*} {l : Filter ι} {u : ι → H} {u₀ : H}
    (hu : Tendsto u l (𝓝 u₀)) :
    Tendsto (fun t ↦ InnerProductSpace.rankOne 𝕜 (u t) (u t)) l
      (𝓝 (InnerProductSpace.rankOne 𝕜 u₀ u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun t ↦ ‖u t - u₀‖ * ‖u t‖ + ‖u₀‖ * ‖u t - u₀‖)
    (fun _ ↦ norm_nonneg _) (fun t ↦ ?_) ?_
  · have hsplit : InnerProductSpace.rankOne 𝕜 (u t) (u t) - InnerProductSpace.rankOne 𝕜 u₀ u₀ =
        InnerProductSpace.rankOne 𝕜 (u t - u₀) (u t) +
          InnerProductSpace.rankOne 𝕜 u₀ (u t - u₀) := by
      ext x
      simp only [sub_apply, add_apply,
        InnerProductSpace.rankOne_apply, inner_sub_left, sub_smul, smul_sub]
      abel
    rw [hsplit]
    calc ‖InnerProductSpace.rankOne 𝕜 (u t - u₀) (u t) +
            InnerProductSpace.rankOne 𝕜 u₀ (u t - u₀)‖
        ≤ ‖InnerProductSpace.rankOne 𝕜 (u t - u₀) (u t)‖ +
            ‖InnerProductSpace.rankOne 𝕜 u₀ (u t - u₀)‖ := norm_add_le _ _
      _ = ‖u t - u₀‖ * ‖u t‖ + ‖u₀‖ * ‖u t - u₀‖ := by
          rw [InnerProductSpace.norm_rankOne, InnerProductSpace.norm_rankOne]
  · have hsub : Tendsto (fun t ↦ ‖u t - u₀‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hu
    have hlim := (hsub.mul hu.norm).add ((tendsto_const_nhds (x := ‖u₀‖)).mul hsub)
    simpa only [zero_mul, mul_zero, add_zero] using hlim

/-- **Operator-norm continuity of one-dimensional projection extensions.** Let `M ≤ H` admit an
orthogonal projection (for example `[CompleteSpace M]`). If `γ : ι → H` tends along a filter `l`
to a vector `y ∉ M`, then the orthogonal projections `(M ⊔ 𝕜 ∙ γ t).starProjection` converge to
`(M ⊔ 𝕜 ∙ y).starProjection` in operator norm. -/
theorem tendsto_starProjection_sup_span_singleton {ι : Type*} {l : Filter ι}
    (M : Submodule 𝕜 H) [M.HasOrthogonalProjection] {γ : ι → H} {y : H}
    (hy : y ∉ M) (hγ : Tendsto γ l (𝓝 y)) :
    Tendsto (fun t ↦ (M ⊔ 𝕜 ∙ γ t).starProjection) l (𝓝 (M ⊔ 𝕜 ∙ y).starProjection) := by
  have hu : Tendsto (fun t ↦ Mᗮ.starProjection (γ t)) l (𝓝 (Mᗮ.starProjection y)) :=
    (Mᗮ.starProjection.continuous.tendsto y).comp hγ
  have hu₀_ne : Mᗮ.starProjection y ≠ 0 := by
    intro h0
    rw [starProjection_orthogonal_val, sub_eq_zero, eq_comm, starProjection_eq_self_iff] at h0
    exact hy h0
  have hnorm_ne : ((‖Mᗮ.starProjection y‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := by
    have hpos : 0 < ‖Mᗮ.starProjection y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
    exact_mod_cast hpos.ne'
  have hcoeff : Tendsto (fun t ↦ (((‖Mᗮ.starProjection (γ t)‖ ^ 2 : ℝ) : 𝕜)⁻¹)) l
      (𝓝 (((‖Mᗮ.starProjection y‖ ^ 2 : ℝ) : 𝕜)⁻¹)) := by
    have hsq : Tendsto (fun t ↦ ‖Mᗮ.starProjection (γ t)‖ ^ 2) l
        (𝓝 (‖Mᗮ.starProjection y‖ ^ 2)) := hu.norm.pow 2
    have hcast : Tendsto (fun t ↦ ((‖Mᗮ.starProjection (γ t)‖ ^ 2 : ℝ) : 𝕜)) l
        (𝓝 ((‖Mᗮ.starProjection y‖ ^ 2 : ℝ) : 𝕜)) :=
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto _).comp hsq
    exact hcast.inv₀ hnorm_ne
  have hrank : Tendsto (fun t ↦ InnerProductSpace.rankOne 𝕜 (Mᗮ.starProjection (γ t))
      (Mᗮ.starProjection (γ t))) l
      (𝓝 (InnerProductSpace.rankOne 𝕜 (Mᗮ.starProjection y) (Mᗮ.starProjection y))) :=
    tendsto_rankOne_self hu
  have hsum := (tendsto_const_nhds (x := M.starProjection)).add (hcoeff.smul hrank)
  simp_rw [starProjection_sup_span_singleton_eq_add M,
    starProjection_span_singleton_eq_rankOne (𝕜 := 𝕜)]
  exact hsum

end SupSpanSingleton

end Submodule

/-! ### Non-vacuity and sharpness witnesses on `EuclideanSpace ℂ (Fin 2)` -/

namespace ContinuousLinearMap

section ParrottWitnesses

/-- Positive non-vacuity witness on `EuclideanSpace ℂ (Fin 2)` for Parrott's lemma: there exist
operators `A, C, D` satisfying both contractive column and row bounds such that a contractive
completion `B` exists and every contractive completion is strictly nonzero (`B ≠ 0`). -/
theorem exists_parrott_completion_ne_zero_complex_fin_two :
    ∃ (A C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ x, ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2) ∧
      (∀ y, ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ ‖y‖ ^ 2) ∧
      (∃ B, ‖blockOp A B C D‖ ≤ 1) ∧
      (∀ B, ‖blockOp A B C D‖ ≤ 1 → B ≠ 0) := by
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ((3 / 5 : ℝ) : ℂ) • 1
  let C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ((4 / 5 : ℝ) : ℂ) • 1
  let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := ((3 / 5 : ℝ) : ℂ) • 1
  have hcol : ∀ x : EuclideanSpace ℂ (Fin 2), ‖A x‖ ^ 2 + ‖C x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x ↦ by
    simp only [A, C, smul_apply, one_apply_eq_self, norm_smul, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    nlinarith
  have hrow : ∀ y : EuclideanSpace ℂ (Fin 2), ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y ↦ by
    simp only [C, D, map_smulₛₗ, Complex.conj_ofReal, adjoint_one, smul_apply,
      one_apply_eq_self, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 5)]
    nlinarith
  refine ⟨A, C, D, hcol, hrow, exists_blockOp_opNorm_le_one A C D hcol hrow, fun B hB hB0 ↦ ?_⟩
  subst hB0
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let z : WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
    WithLp.toLp 2 (e₀, e₀)
  have hbound : ‖blockOp A 0 C D z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have h := (blockOp A 0 C D).le_of_opNorm_le hB z
    rw [one_mul] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hz_sq : ‖z‖ ^ 2 = 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [z, WithLp.toLp_fst, WithLp.toLp_snd, he₀]
    norm_num
  have hMz_sq : ‖blockOp A 0 C D z‖ ^ 2 = 58 / 25 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hfst : (blockOp A 0 C D z).fst = ((3 / 5 : ℝ) : ℂ) • e₀ := by
      simp only [z, A, blockOp_apply, zero_apply, add_zero, WithLp.toLp_fst, smul_apply,
        one_apply_eq_self]
    have hsnd : (blockOp A 0 C D z).snd = ((7 / 5 : ℝ) : ℂ) • e₀ := by
      simp only [z, C, D, blockOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, smul_apply,
        one_apply_eq_self, ← add_smul]
      congr 1
      norm_cast
      norm_num
    rw [hfst, hsnd, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, he₀]
    norm_num
  linarith

/-- Negative sharpness witness on `EuclideanSpace ℂ (Fin 2)` for Parrott's lemma: when the row
condition holds but the column `[A; C]` has norm strictly greater than `1`, no completion `B`
makes `blockOp A B C D` a contraction. -/
theorem exists_no_parrott_completion_complex_fin_two :
    ∃ (A C D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      1 < ‖WithLp.inlL 2 ℂ _ _ ∘L A + WithLp.inrL 2 ℂ _ _ ∘L C‖ ∧
      (∀ y, ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ ‖y‖ ^ 2) ∧
      ∀ B, ¬ ‖blockOp A B C D‖ ≤ 1 := by
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let C : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
  let D : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 0
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hcol_gt : 1 < ‖WithLp.inlL 2 ℂ _ _ ∘L A + WithLp.inrL 2 ℂ _ _ ∘L C‖ := by
    by_contra hle
    push Not at hle
    have h := (opNorm_inlL_comp_add_inrL_comp_le_iff A C zero_le_one).mp hle e₀
    simp only [A, C, one_apply_eq_self, he₀] at h
    norm_num at h
  have hrow : ∀ y : EuclideanSpace ℂ (Fin 2), ‖(C†) y‖ ^ 2 + ‖(D†) y‖ ^ 2 ≤ ‖y‖ ^ 2 := fun y ↦ by
    simp [C, D, adjoint_one]
  refine ⟨A, C, D, hcol_gt, hrow, fun B hB ↦ ?_⟩
  have hmax := max_opNorm_col_row_le_blockOp A B C D
  linarith [le_max_left ‖WithLp.inlL 2 ℂ _ _ ∘L A + WithLp.inrL 2 ℂ _ _ ∘L C‖
    ‖C ∘L WithLp.fstL 2 ℂ _ _ + D ∘L WithLp.sndL 2 ℂ _ _‖]

end ParrottWitnesses

end ContinuousLinearMap

namespace Submodule

/-- Sharpness witness on `EuclideanSpace ℂ (Fin 2)` showing that `y ∉ M` cannot be dropped in
`Submodule.tendsto_starProjection_sup_span_singleton`: taking `M = ⊥`, `y = 0 ∈ M`, and
`γ n = (n + 1)⁻¹ • e₀`, we have `γ n → y`, yet `(M ⊔ ℂ ∙ γ n).starProjection` does not converge
to `(M ⊔ ℂ ∙ y).starProjection = 0` in operator norm. -/
theorem exists_not_tendsto_starProjection_sup_span_complex_fin_two :
    ∃ (M : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) (_ : M.HasOrthogonalProjection)
      (γ : ℕ → EuclideanSpace ℂ (Fin 2)) (y : EuclideanSpace ℂ (Fin 2)),
      y ∈ M ∧ Tendsto γ atTop (𝓝 y) ∧
        ¬ Tendsto (fun n ↦ (M ⊔ ℂ ∙ γ n).starProjection) atTop
            (𝓝 (M ⊔ ℂ ∙ y).starProjection) := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at he₀_norm
    norm_num at he₀_norm
  let γ : ℕ → EuclideanSpace ℂ (Fin 2) := fun n ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) • e₀
  have hγ : Tendsto γ atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h0C : Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp h0
    simpa only [zero_smul] using h0C.smul_const e₀
  refine ⟨⊥, inferInstance, γ, 0, Submodule.zero_mem _, hγ, fun hlim ↦ ?_⟩
  have hnorm_lim : Tendsto (fun n ↦ ‖((⊥ : Submodule ℂ _) ⊔ ℂ ∙ γ n).starProjection‖) atTop
      (𝓝 ‖((⊥ : Submodule ℂ _) ⊔ ℂ ∙ (0 : EuclideanSpace ℂ (Fin 2))).starProjection‖) :=
    hlim.norm
  have hbot0 : ((⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) ⊔ ℂ ∙ (0 : _)).starProjection = 0 := by
    simp
  have hconst1 : ∀ n : ℕ, ‖((⊥ : Submodule ℂ _) ⊔ ℂ ∙ γ n).starProjection‖ = 1 := fun n ↦ by
    have hne : ((⊥ : Submodule ℂ _) ⊔ ℂ ∙ γ n) ≠ ⊥ := by
      intro hbot
      have hmem : γ n ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) := by
        rw [← hbot]
        exact mem_sup_right (mem_span_singleton_self _)
      rw [mem_bot] at hmem
      have hcne : ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ) ≠ 0 := by
        have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        exact_mod_cast hpos.ne'
      exact he₀_ne ((smul_eq_zero.mp hmem).resolve_left hcne)
    exact norm_starProjection _ hne
  rw [hbot0, norm_zero] at hnorm_lim
  have hconst_lim : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
    hnorm_lim.congr fun n ↦ hconst1 n
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst_lim
  norm_num at h10

end Submodule
