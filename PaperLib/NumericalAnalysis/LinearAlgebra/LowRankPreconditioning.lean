module

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Low-Rank Preconditioning, Woodbury Inverses, and Orthogonal Range Projectors

This module develops spectral conditioning calculus for real symmetric positive definite matrices,
symmetric Woodbury inversion and low-rank preconditioning bounds, and Moore–Penrose orthogonal
range projectors:

1. **Spectral conditioning calculus** (extending `Matrix.IsSymm.minEigenvalue`,
   `Matrix.IsSymm.maxEigenvalue`, and `Matrix.PosDef.spectralCond`): Loewner monotonicity of
   extremal eigenvalues, subadditivity of `maxEigenvalue`, identity spectral shifts
   `λ_min(1 + A) = 1 + λ_min(A)` and `λ_max(1 + A) = 1 + λ_max(A)`, inverse invariance
   `κ₂(A⁻¹) = κ₂(A)`, orthogonal congruence invariance `κ₂(Qᵀ A Q) = κ₂(A)`, Gram
   commutativity `κ₂(L Lᵀ) = κ₂(Lᵀ L)` and `λ_max(B Bᵀ) = λ_max(Bᵀ B)`, the `1 + S`
   conditioning bound `κ₂(1 + S) ≤ 1 + λ_max(S)` with exact singularity equality
   characterization, the block PSD bound `λ_max(fromBlocks A B Bᵀ C) ≤ λ_max(A) + λ_max(C)`,
   and identification of `λ_max(S)` with `‖S.toEuclideanLin.toContinuousLinearMap‖`.
2. **Symmetric Woodbury matrix identity and low-rank preconditioner spectrum**: positive
   definiteness and exact inverse formula for `D + V * C⁻¹ * Vᵀ` (together with the `C = 1`
   specialization), and spectral conditioning bounds for low-rank preconditioners `P = D + V Vᵀ`
   against `H = D + V Vᵀ + R` (`R ≥ 0`): `P⁻¹/² H P⁻¹/² = 1 + P⁻¹/² R P⁻¹/² ≥ 1`,
   `κ₂(P⁻¹/² H P⁻¹/²) ≤ 1 + λ_max(P⁻¹/² R P⁻¹/²)` bounded above by
   `1 + λ_max(D⁻¹/² R D⁻¹/²)`, with equality iff `¬ IsUnit R.det`.
3. **Orthogonal range projectors via `Matrix.pinv`**: `Matrix.rangeProjector A = A * A.pinv` and
   `Matrix.complRangeProjector A = 1 - A * A.pinv`, symmetry, idempotence, positive
   semidefiniteness, Loewner monotonicity `rangeProjector (A * B) ≤ rangeProjector A`, invariance
   under full-row-rank right factors, block projector formulas and Loewner upper bound for
   `Z = fromRows 1 F`, and Borel measurability of `Matrix.pinv` and `Matrix.rangeProjector` via
   pointwise Tikhonov regularization limits.
4. **Concrete `Fin 2` witnesses**: non-vacuity and sharpness witnesses for the Woodbury inverse,
   orthogonal range projectors, and equality versus strict inequality in
   `PosSemidef.spectralCond_one_add_le`.

## Main declarations

- `Matrix.IsSymm.minEigenvalue_le_of_le`, `Matrix.IsSymm.maxEigenvalue_le_of_le`,
  `Matrix.IsSymm.maxEigenvalue_add_le`, `Matrix.IsSymm.minEigenvalue_one_add`,
  `Matrix.IsSymm.maxEigenvalue_one_add`, `Matrix.PosDef.spectralCond_inv`,
  `Matrix.PosDef.spectralCond_congr_orthogonal`,
  `Matrix.PosDef.spectralCond_mul_transpose_self_eq`,
  `Matrix.PosSemidef.spectralCond_one_add_le`,
  `Matrix.PosSemidef.spectralCond_one_add_eq_iff`,
  `Matrix.PosSemidef.maxEigenvalue_fromBlocks_le_add`,
  `Matrix.PosSemidef.maxEigenvalue_eq_l2_opNorm`.
- `Matrix.PosDef.posDef_add_mul_inv_mul_transpose`, `Matrix.PosDef.woodbury_inv`,
  `Matrix.PosDef.woodbury_inv_one`, `Matrix.PosDef.inv_sqrt_mul_add_mul_inv_sqrt`,
  `Matrix.PosDef.spectralCond_lowRankPrecond_le`,
  `Matrix.PosDef.spectralCond_lowRankPrecond_eq_iff`.
- `Matrix.rangeProjector`, `Matrix.complRangeProjector`, `Matrix.rangeProjector_mul_le`,
  `Matrix.rangeProjector_mul_eq_of_vecMul_injective`,
  `Matrix.rangeProjector_fromRows_one`, `Matrix.complRangeProjector_fromRows_one_le`,
  `Matrix.measurable_pinv`, `Matrix.measurable_rangeProjector`,
  `Matrix.measurable_complRangeProjector`.
- `Matrix.exists_woodbury_inv_witness_fin_two`, `Matrix.exists_rangeProjector_witness_fin_two`,
  `Matrix.exists_spectralCond_one_add_sharpness_witness_fin_two`.
-/

public section

open Filter
open scoped MatrixOrder Topology

namespace Matrix

/-! ### Spectral Conditioning Calculus -/

section SpectralCalculus

variable {I : Type*} [Fintype I]

private lemma dotProduct_self_nonneg (x : I → ℝ) : 0 ≤ dotProduct x x := by
  simpa [dotProduct] using Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma dotProduct_self_pos_of_ne_zero {x : I → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x x := by
  simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := x)).mpr hx

private lemma isSymm_minEigenvalue_congr {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : A = B) : hA.minEigenvalue = hB.minEigenvalue := by
  subst h; rfl

private lemma isSymm_maxEigenvalue_congr {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : A = B) : hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma posDef_spectralCond_congr {A B : Matrix I I ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (h : A = B) : hA.spectralCond = hB.spectralCond := by
  subst h; rfl

private lemma minEigenvalue_of_isEmpty [IsEmpty I] {A : Matrix I I ℝ} (hA : A.IsSymm) :
    hA.minEigenvalue = 0 := by
  rw [IsSymm.minEigenvalue_def, Set.range_eq_empty, Real.sInf_empty]

private lemma maxEigenvalue_of_isEmpty [IsEmpty I] {A : Matrix I I ℝ} (hA : A.IsSymm) :
    hA.maxEigenvalue = 0 := by
  rw [IsSymm.maxEigenvalue_def, Set.range_eq_empty, Real.sSup_empty]

private lemma dotProduct_mulVec_le_of_le {A B : Matrix I I ℝ} (hAB : A ≤ B) (c : I → ℝ) :
    dotProduct c (A *ᵥ c) ≤ dotProduct c (B *ᵥ c) := by
  have h := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg c
  rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at h
  exact h

/-- Loewner monotonicity of `Matrix.IsSymm.minEigenvalue`: if `A ≤ B` (i.e. `(B - A).PosSemidef`),
then `λ_min(A) ≤ λ_min(B)`. -/
theorem IsSymm.minEigenvalue_le_of_le {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hAB : A ≤ B) : hA.minEigenvalue ≤ hB.minEigenvalue := by
  by_cases hne : Nonempty I
  · exact hB.le_minEigenvalue_of_forall_dotProduct_le fun c ↦
      (hA.minEigenvalue_mul_dotProduct_le c).trans (dotProduct_mulVec_le_of_le hAB c)
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [minEigenvalue_of_isEmpty hA, minEigenvalue_of_isEmpty hB]

/-- Loewner monotonicity of `Matrix.IsSymm.maxEigenvalue`: if `A ≤ B` (i.e. `(B - A).PosSemidef`),
then `λ_max(A) ≤ λ_max(B)`. -/
theorem IsSymm.maxEigenvalue_le_of_le {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hAB : A ≤ B) : hA.maxEigenvalue ≤ hB.maxEigenvalue := by
  by_cases hne : Nonempty I
  · exact hA.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦
      (dotProduct_mulVec_le_of_le hAB c).trans (hB.dotProduct_mulVec_le_maxEigenvalue_mul c)
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [maxEigenvalue_of_isEmpty hA, maxEigenvalue_of_isEmpty hB]

/-- Subadditivity of `Matrix.IsSymm.maxEigenvalue`: for symmetric `A, B`,
`λ_max(A + B) ≤ λ_max(A) + λ_max(B)`. -/
theorem IsSymm.maxEigenvalue_add_le {A B : Matrix I I ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (hA.add hB).maxEigenvalue ≤ hA.maxEigenvalue + hB.maxEigenvalue := by
  by_cases hne : Nonempty I
  · refine (hA.add hB).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [add_mulVec, dotProduct_add, add_mul]
    exact add_le_add (hA.dotProduct_mulVec_le_maxEigenvalue_mul c)
      (hB.dotProduct_mulVec_le_maxEigenvalue_mul c)
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [maxEigenvalue_of_isEmpty (hA.add hB), maxEigenvalue_of_isEmpty hA,
      maxEigenvalue_of_isEmpty hB, add_zero]

/-- On a nonempty finite index type, shifting a symmetric matrix by the identity shifts its
smallest eigenvalue by `1`: `λ_min(1 + A) = 1 + λ_min(A)`. -/
theorem IsSymm.minEigenvalue_one_add [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.IsSymm) : (isSymm_one.add hA).minEigenvalue = 1 + hA.minEigenvalue := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := (isSymm_one.add hA).minEigenvalue_mul_dotProduct_le v
    rw [add_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul, smul_eq_mul, hv1,
      mul_one, mul_one] at h
    exact h
  · refine (isSymm_one.add hA).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [add_mulVec, one_mulVec, dotProduct_add, add_mul, one_mul]
    exact add_le_add_right (hA.minEigenvalue_mul_dotProduct_le c) _

/-- On a nonempty finite index type, shifting a symmetric matrix by the identity shifts its
largest eigenvalue by `1`: `λ_max(1 + A) = 1 + λ_max(A)`. -/
theorem IsSymm.maxEigenvalue_one_add [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.IsSymm) : (isSymm_one.add hA).maxEigenvalue = 1 + hA.maxEigenvalue := by
  refine le_antisymm ?_ ?_
  · refine (isSymm_one.add hA).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    rw [add_mulVec, one_mulVec, dotProduct_add, add_mul, one_mul]
    exact add_le_add_right (hA.dotProduct_mulVec_le_maxEigenvalue_mul c) _
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_maxEigenvalue
    have h := (isSymm_one.add hA).dotProduct_mulVec_le_maxEigenvalue_mul v
    rw [add_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul, smul_eq_mul, hv1,
      mul_one, mul_one] at h
    exact h

/-- For a real positive semidefinite matrix `S`, `0 ≤ λ_min(S)`. -/
theorem PosSemidef.minEigenvalue_nonneg {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    0 ≤ hS.isHermitian.isSymm.minEigenvalue := by
  by_cases hne : Nonempty I
  · refine hS.isHermitian.isSymm.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [zero_mul]
    simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg c
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [minEigenvalue_of_isEmpty]

/-- For a real positive semidefinite matrix `S`, `0 ≤ λ_max(S)`. -/
theorem PosSemidef.maxEigenvalue_nonneg {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    0 ≤ hS.isHermitian.isSymm.maxEigenvalue := by
  by_cases hne : Nonempty I
  · exact hS.minEigenvalue_nonneg.trans hS.isHermitian.isSymm.minEigenvalue_le_maxEigenvalue
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [maxEigenvalue_of_isEmpty]

private lemma isSymm_self_mul_transpose_real {p q : Type*} [Fintype q]
    (B : Matrix p q ℝ) : (B * Bᵀ).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma isSymm_transpose_mul_self_real {p q : Type*} [Fintype p]
    (B : Matrix p q ℝ) : (Bᵀ * B).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

private lemma posSemidef_self_mul_transpose_real {p q : Type*} [Fintype q]
    (B : Matrix p q ℝ) : (B * Bᵀ).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B

private lemma posSemidef_transpose_mul_self_real {p q : Type*} [Fintype p]
    (B : Matrix p q ℝ) : (Bᵀ * B).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B

private lemma mulVec_inv_eq_smul_of_mulVec_eq_smul [DecidableEq I] {A : Matrix I I ℝ}
    (hdet : IsUnit A.det) {mu : ℝ} (hmu : mu ≠ 0) {v : I → ℝ} (heig : A *ᵥ v = mu • v) :
    A⁻¹ *ᵥ v = mu⁻¹ • v := by
  have h1 := congrArg (A⁻¹ *ᵥ ·) heig
  rw [mulVec_mulVec, nonsing_inv_mul A hdet, one_mulVec, mulVec_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hmu] using congrArg (mu⁻¹ • ·) h1.symm

private lemma mulVec_eq_smul_of_mulVec_inv_eq_smul [DecidableEq I] {A : Matrix I I ℝ}
    (hdet : IsUnit A.det) {mu : ℝ} (hmu : mu ≠ 0) {w : I → ℝ}
    (heig : A⁻¹ *ᵥ w = mu • w) : A *ᵥ w = mu⁻¹ • w := by
  have h1 := congrArg (A *ᵥ ·) heig
  rw [mulVec_mulVec, mul_nonsing_inv A hdet, one_mulVec, mulVec_smul] at h1
  simpa [smul_smul, inv_mul_cancel₀ hmu] using congrArg (mu⁻¹ • ·) h1.symm

/-- For a real positive definite matrix `A`, `λ_min(A⁻¹) = (λ_max(A))⁻¹` on a nonempty index
type. -/
theorem PosDef.isSymm_minEigenvalue_inv [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) :
    hA.inv.isHermitian.isSymm.minEigenvalue = (hA.isHermitian.isSymm.maxEigenvalue)⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmax_pos : 0 < hA.isHermitian.isSymm.maxEigenvalue := hA.maxEigenvalue_pos
  have hmin_inv_pos : 0 < hA.inv.isHermitian.isSymm.minEigenvalue :=
    hA.inv.isSymm_minEigenvalue_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (hA.inv.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
      (mulVec_inv_eq_smul_of_mulVec_eq_smul hdet hmax_pos.ne' heig)).1
  · obtain ⟨w, hw1, heig⟩ := hA.inv.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have hle := (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne
      (mulVec_eq_smul_of_mulVec_inv_eq_smul hdet hmin_inv_pos.ne' heig)).2
    have h0 := (inv_le_iff_one_le_mul₀ hmin_inv_pos).mp hle
    exact (inv_le_iff_one_le_mul₀ hmax_pos).mpr (by linarith)

/-- For a real positive definite matrix `A`, `λ_max(A⁻¹) = (λ_min(A))⁻¹` on a nonempty index
type. -/
theorem PosDef.isSymm_maxEigenvalue_inv [DecidableEq I] [Nonempty I] {A : Matrix I I ℝ}
    (hA : A.PosDef) :
    hA.inv.isHermitian.isSymm.maxEigenvalue = (hA.isHermitian.isSymm.minEigenvalue)⁻¹ := by
  have hdet : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
  have hmin_pos : 0 < hA.isHermitian.isSymm.minEigenvalue := hA.isSymm_minEigenvalue_pos
  have hmax_inv_pos : 0 < hA.inv.isHermitian.isSymm.maxEigenvalue := hA.inv.maxEigenvalue_pos
  refine le_antisymm ?_ ?_
  · obtain ⟨w, hw1, heig⟩ := hA.inv.isHermitian.isSymm.exists_unit_eigenvector_maxEigenvalue
    have hw_ne : w ≠ 0 := fun h0 ↦ by simp [h0] at hw1
    have hge := (hA.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne
      (mulVec_eq_smul_of_mulVec_inv_eq_smul hdet hmax_inv_pos.ne' heig)).1
    exact (le_inv_comm₀ hmin_pos hmax_inv_pos).mp hge
  · obtain ⟨v, hv1, heig⟩ := hA.isHermitian.isSymm.exists_unit_eigenvector_minEigenvalue
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
    exact (hA.inv.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne
      (mulVec_inv_eq_smul_of_mulVec_eq_smul hdet hmin_pos.ne' heig)).2

/-- Inversion invariance of `Matrix.PosDef.spectralCond`: `κ₂(A⁻¹) = κ₂(A)`. -/
@[simp]
theorem PosDef.spectralCond_inv [DecidableEq I] {A : Matrix I I ℝ} (hA : A.PosDef) :
    hA.inv.spectralCond = hA.spectralCond := by
  by_cases hne : Nonempty I
  · rw [PosDef.spectralCond_def, PosDef.spectralCond_def, hA.isSymm_maxEigenvalue_inv,
      hA.isSymm_minEigenvalue_inv, inv_div_inv]
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [PosDef.spectralCond_def, PosDef.spectralCond_def, minEigenvalue_of_isEmpty,
      minEigenvalue_of_isEmpty, div_zero, div_zero]

/-- Symmetry of a real congruence `Qᵀ * A * Q` when `A` is symmetric. -/
theorem IsSymm.transpose_mul_mul {A : Matrix I I ℝ} (hA : A.IsSymm) (Q : Matrix I I ℝ) :
    (Qᵀ * A * Q).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Positive definiteness of an orthogonal congruence `Qᵀ * A * Q` when `Qᵀ * Q = 1`. -/
theorem PosDef.transpose_mul_mul_of_orthogonal [DecidableEq I] {A Q : Matrix I I ℝ}
    (hA : A.PosDef) (hQ : Qᵀ * Q = 1) : (Qᵀ * A * Q).PosDef := by
  have hQ_inj : Function.Injective Q.mulVec := fun x y hxy ↦ by
    simpa [mulVec_mulVec, hQ] using congrArg (Qᵀ *ᵥ ·) hxy
  simpa only [conjTranspose_eq_transpose_of_trivial] using hA.conjTranspose_mul_mul_same hQ_inj

private lemma dotProduct_mulVec_orthogonal [DecidableEq I] {Q : Matrix I I ℝ} (hQ : Qᵀ * Q = 1)
    (c : I → ℝ) : dotProduct (Q *ᵥ c) (Q *ᵥ c) = dotProduct c c := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQ, one_mulVec]

private lemma quad_transpose_mul_mul (A Q : Matrix I I ℝ) (c : I → ℝ) :
    dotProduct c ((Qᵀ * A * Q) *ᵥ c) = dotProduct (Q *ᵥ c) (A *ᵥ (Q *ᵥ c)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose]

private lemma quad_transpose_mul_mul_orthogonal [DecidableEq I] {A Q : Matrix I I ℝ}
    (hQQ : Q * Qᵀ = 1) (c : I → ℝ) :
    dotProduct (Qᵀ *ᵥ c) ((Qᵀ * A * Q) *ᵥ (Qᵀ *ᵥ c)) = dotProduct c (A *ᵥ c) := by
  rw [quad_transpose_mul_mul, mulVec_mulVec, hQQ, one_mulVec]

/-- Orthogonal congruence invariance of `Matrix.IsSymm.minEigenvalue`: if `Qᵀ * Q = 1`, then
`λ_min(Qᵀ * A * Q) = λ_min(A)`. -/
theorem IsSymm.minEigenvalue_congr_orthogonal [DecidableEq I] {A Q : Matrix I I ℝ}
    (hA : A.IsSymm) (hQ : Qᵀ * Q = 1) :
    (hA.transpose_mul_mul Q).minEigenvalue = hA.minEigenvalue := by
  by_cases hne : Nonempty I
  · have hQQ : Q * Qᵀ = 1 := _root_.mul_eq_one_comm.mp hQ
    refine le_antisymm ?_ ?_
    · refine hA.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have h := (hA.transpose_mul_mul Q).minEigenvalue_mul_dotProduct_le (Qᵀ *ᵥ c)
      rwa [dotProduct_mulVec_orthogonal (by simpa using hQQ) c,
        quad_transpose_mul_mul_orthogonal hQQ c] at h
    · refine (hA.transpose_mul_mul Q).le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
      have h := hA.minEigenvalue_mul_dotProduct_le (Q *ᵥ c)
      rwa [dotProduct_mulVec_orthogonal hQ c, ← quad_transpose_mul_mul A Q c] at h
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [minEigenvalue_of_isEmpty, minEigenvalue_of_isEmpty]

/-- Orthogonal congruence invariance of `Matrix.IsSymm.maxEigenvalue`: if `Qᵀ * Q = 1`, then
`λ_max(Qᵀ * A * Q) = λ_max(A)`. -/
theorem IsSymm.maxEigenvalue_congr_orthogonal [DecidableEq I] {A Q : Matrix I I ℝ}
    (hA : A.IsSymm) (hQ : Qᵀ * Q = 1) :
    (hA.transpose_mul_mul Q).maxEigenvalue = hA.maxEigenvalue := by
  by_cases hne : Nonempty I
  · have hQQ : Q * Qᵀ = 1 := _root_.mul_eq_one_comm.mp hQ
    refine le_antisymm ?_ ?_
    · refine (hA.transpose_mul_mul Q).maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have h := hA.dotProduct_mulVec_le_maxEigenvalue_mul (Q *ᵥ c)
      rwa [dotProduct_mulVec_orthogonal hQ c, ← quad_transpose_mul_mul A Q c] at h
    · refine hA.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have h := (hA.transpose_mul_mul Q).dotProduct_mulVec_le_maxEigenvalue_mul (Qᵀ *ᵥ c)
      rwa [dotProduct_mulVec_orthogonal (by simpa using hQQ) c,
        quad_transpose_mul_mul_orthogonal hQQ c] at h
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [maxEigenvalue_of_isEmpty, maxEigenvalue_of_isEmpty]

/-- Orthogonal congruence invariance of `Matrix.PosDef.spectralCond`: if `Qᵀ * Q = 1`, then
`κ₂(Qᵀ * A * Q) = κ₂(A)`. -/
theorem PosDef.spectralCond_congr_orthogonal [DecidableEq I] {A Q : Matrix I I ℝ}
    (hA : A.PosDef) (hQ : Qᵀ * Q = 1) :
    (hA.transpose_mul_mul_of_orthogonal hQ).spectralCond = hA.spectralCond := by
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def,
    isSymm_maxEigenvalue_congr _ (hA.isHermitian.isSymm.transpose_mul_mul Q) rfl,
    isSymm_minEigenvalue_congr _ (hA.isHermitian.isSymm.transpose_mul_mul Q) rfl,
    hA.isHermitian.isSymm.maxEigenvalue_congr_orthogonal hQ,
    hA.isHermitian.isSymm.minEigenvalue_congr_orthogonal hQ]

/-- For an invertible square real matrix `L`, `L * Lᵀ` is positive definite. -/
theorem posDef_self_mul_transpose_of_isUnit [DecidableEq I] {L : Matrix I I ℝ} (hL : IsUnit L) :
    (L * Lᵀ).PosDef := by
  have hL_inj : Function.Injective Lᵀ.mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_transpose (A := L)).mpr hL)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose, Matrix.mul_one] using
    PosDef.one.conjTranspose_mul_mul_same (B := Lᵀ) hL_inj

/-- For an invertible square real matrix `L`, `Lᵀ * L` is positive definite. -/
theorem posDef_transpose_mul_self_of_isUnit [DecidableEq I] {L : Matrix I I ℝ} (hL : IsUnit L) :
    (Lᵀ * L).PosDef := by
  have hL_inj : Function.Injective L.mulVec := mulVec_injective_iff_isUnit.mpr hL
  simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    PosDef.one.conjTranspose_mul_mul_same (B := L) hL_inj

private lemma maxEigenvalue_mul_transpose_self_le {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) :
    (isSymm_self_mul_transpose_real M).maxEigenvalue ≤
      (isSymm_transpose_mul_self_real M).maxEigenvalue := by
  by_cases hp : Nonempty p
  · have hM := isSymm_self_mul_transpose_real M
    obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    set mu := hM.maxEigenvalue
    have hmu_nn : 0 ≤ mu := (posSemidef_self_mul_transpose_real M).maxEigenvalue_nonneg
    rcases eq_or_lt_of_le hmu_nn with hmu0 | hmupos
    · rw [← hmu0]; exact (posSemidef_transpose_mul_self_real M).maxEigenvalue_nonneg
    · set w := Mᵀ *ᵥ v
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        have h1 : (M * Mᵀ) *ᵥ v = 0 := by
          rw [← mulVec_mulVec]; change M *ᵥ w = 0; rw [h0, mulVec_zero]
        have hv0 : v = 0 := (smul_eq_zero.mp (heig.symm.trans h1)).resolve_left hmupos.ne'
        simp [hv0] at hv1
      have heig_w : (Mᵀ * M) *ᵥ w = mu • w := by
        dsimp [w]; rw [mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec, heig, mulVec_smul]
      exact ((isSymm_transpose_mul_self_real M).eigenvalue_mem_Icc_of_mulVec_eq_smul hw_ne heig_w).2
  · have _ : IsEmpty p := not_nonempty_iff.mp hp
    rw [maxEigenvalue_of_isEmpty]
    exact (posSemidef_transpose_mul_self_real M).maxEigenvalue_nonneg

/-- Commutativity of `maxEigenvalue` for rectangular Gram products:
`λ_max(B * Bᵀ) = λ_max(Bᵀ * B)`. -/
theorem maxEigenvalue_mul_transpose_self_eq {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (h1 : (B * Bᵀ).IsSymm) (h2 : (Bᵀ * B).IsSymm) :
    h1.maxEigenvalue = h2.maxEigenvalue := by
  rw [isSymm_maxEigenvalue_congr h1 (isSymm_self_mul_transpose_real B) rfl,
    isSymm_maxEigenvalue_congr h2 (isSymm_transpose_mul_self_real B) rfl]
  refine le_antisymm (maxEigenvalue_mul_transpose_self_le B) ?_
  simpa only [transpose_transpose] using maxEigenvalue_mul_transpose_self_le Bᵀ

/-- For an invertible square matrix `L`, `L * Lᵀ` and `Lᵀ * L` share the same smallest
eigenvalue. -/
theorem minEigenvalue_mul_transpose_self_eq_of_isUnit [DecidableEq I] {L : Matrix I I ℝ}
    (hL : IsUnit L) :
    (posDef_self_mul_transpose_of_isUnit hL).isHermitian.isSymm.minEigenvalue =
      (posDef_transpose_mul_self_of_isUnit hL).isHermitian.isSymm.minEigenvalue := by
  by_cases hne : Nonempty I
  · have h1 : (L * Lᵀ)⁻¹ = L⁻¹ᵀ * L⁻¹ := by
      rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
    have h2 : (Lᵀ * L)⁻¹ = L⁻¹ * L⁻¹ᵀ := by
      rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
    have hmax := maxEigenvalue_mul_transpose_self_eq L⁻¹
      (isSymm_self_mul_transpose_real L⁻¹) (isSymm_transpose_mul_self_real L⁻¹)
    have hmax_eq :
        (posDef_self_mul_transpose_of_isUnit hL).inv.isHermitian.isSymm.maxEigenvalue =
          (posDef_transpose_mul_self_of_isUnit hL).inv.isHermitian.isSymm.maxEigenvalue := by
      rw [isSymm_maxEigenvalue_congr _ (isSymm_transpose_mul_self_real L⁻¹) h1,
        isSymm_maxEigenvalue_congr _ (isSymm_self_mul_transpose_real L⁻¹) h2, hmax]
    rw [(posDef_self_mul_transpose_of_isUnit hL).isSymm_maxEigenvalue_inv,
      (posDef_transpose_mul_self_of_isUnit hL).isSymm_maxEigenvalue_inv] at hmax_eq
    exact inv_injective hmax_eq
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    rw [minEigenvalue_of_isEmpty, minEigenvalue_of_isEmpty]

/-- Gram commutativity for `Matrix.PosDef.spectralCond`: for any invertible square matrix `L`,
`κ₂(L * Lᵀ) = κ₂(Lᵀ * L)`. -/
theorem PosDef.spectralCond_mul_transpose_self_eq [DecidableEq I] {L : Matrix I I ℝ}
    (hL : IsUnit L) :
    (posDef_self_mul_transpose_of_isUnit hL).spectralCond =
      (posDef_transpose_mul_self_of_isUnit hL).spectralCond := by
  rw [PosDef.spectralCond_def, PosDef.spectralCond_def,
    maxEigenvalue_mul_transpose_self_eq L _ _,
    minEigenvalue_mul_transpose_self_eq_of_isUnit hL]

omit [Fintype I] in
/-- For a positive semidefinite matrix `S`, `1 + S` is positive definite. -/
theorem PosSemidef.posDef_one_add [DecidableEq I] {S : Matrix I I ℝ} (hS : S.PosSemidef) :
    (1 + S).PosDef :=
  PosDef.one.add_posSemidef hS

/-- For a positive semidefinite matrix `S` on a nonempty index type,
`κ₂(1 + S) ≤ 1 + λ_max(S)`. -/
theorem PosSemidef.spectralCond_one_add_le [DecidableEq I] [Nonempty I] {S : Matrix I I ℝ}
    (hS : S.PosSemidef) :
    hS.posDef_one_add.spectralCond ≤ 1 + hS.isHermitian.isSymm.maxEigenvalue := by
  rw [PosDef.spectralCond_def,
    isSymm_maxEigenvalue_congr _ (isSymm_one.add hS.isHermitian.isSymm) rfl,
    isSymm_minEigenvalue_congr _ (isSymm_one.add hS.isHermitian.isSymm) rfl,
    hS.isHermitian.isSymm.maxEigenvalue_one_add, hS.isHermitian.isSymm.minEigenvalue_one_add]
  exact div_le_self (by linarith [hS.maxEigenvalue_nonneg])
    (le_add_of_nonneg_right hS.minEigenvalue_nonneg)

/-- Exact equality characterization in `PosSemidef.spectralCond_one_add_le`: for positive
semidefinite `S` on a nonempty index type, `κ₂(1 + S) = 1 + λ_max(S)` if and only if `S` is
singular (`¬ IsUnit S.det`). -/
theorem PosSemidef.spectralCond_one_add_eq_iff [DecidableEq I] [Nonempty I] {S : Matrix I I ℝ}
    (hS : S.PosSemidef) :
    hS.posDef_one_add.spectralCond = 1 + hS.isHermitian.isSymm.maxEigenvalue ↔
      ¬ IsUnit S.det := by
  have hnum_pos : 0 < 1 + hS.isHermitian.isSymm.maxEigenvalue := by
    linarith [hS.maxEigenvalue_nonneg]
  have hden_pos : 0 < 1 + hS.isHermitian.isSymm.minEigenvalue := by
    linarith [hS.minEigenvalue_nonneg]
  have hmin_zero_iff : hS.isHermitian.isSymm.minEigenvalue = 0 ↔ ¬ IsUnit S.det := by
    rw [← isUnit_iff_isUnit_det, ← hS.posDef_iff_isUnit]
    refine ⟨fun h0 hpd ↦ hpd.isSymm_minEigenvalue_pos.ne' h0, fun hnotpd ↦ ?_⟩
    refine le_antisymm ?_ hS.minEigenvalue_nonneg
    by_contra hlt
    push Not at hlt
    exact hnotpd <| PosDef.of_dotProduct_mulVec_pos hS.isHermitian fun v hv ↦ by
      rw [star_trivial]
      exact (mul_pos hlt (dotProduct_self_pos_of_ne_zero hv)).trans_le
        (hS.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v)
  rw [PosDef.spectralCond_def,
    isSymm_maxEigenvalue_congr _ (isSymm_one.add hS.isHermitian.isSymm) rfl,
    isSymm_minEigenvalue_congr _ (isSymm_one.add hS.isHermitian.isSymm) rfl,
    hS.isHermitian.isSymm.maxEigenvalue_one_add, hS.isHermitian.isSymm.minEigenvalue_one_add,
    ← hmin_zero_iff]
  refine ⟨fun heq ↦ ?_, fun h0 ↦ by rw [h0, add_zero, div_one]⟩
  have hmul := (div_eq_iff hden_pos.ne').mp heq
  nlinarith

/-- **Block PSD maximum-eigenvalue bound (Halko–Martinsson–Tropp Prop. 8.3)**: if the symmetric
block matrix `M = fromBlocks A B Bᵀ C` is positive semidefinite, then `A` and `C` are positive
semidefinite and `λ_max(M) ≤ λ_max(A) + λ_max(C)`. -/
theorem PosSemidef.maxEigenvalue_fromBlocks_le_add {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {C : Matrix n n ℝ}
    (hM : (fromBlocks A B Bᵀ C).PosSemidef) :
    A.PosSemidef ∧ C.PosSemidef ∧
      hM.isHermitian.isSymm.maxEigenvalue ≤
        (hM.submatrix Sum.inl).isHermitian.isSymm.maxEigenvalue +
          (hM.submatrix Sum.inr).isHermitian.isSymm.maxEigenvalue := by
  have hA : A.PosSemidef := hM.submatrix Sum.inl
  have hC : C.PosSemidef := hM.submatrix Sum.inr
  refine ⟨hA, hC, ?_⟩
  by_cases hne : Nonempty (m ⊕ n)
  · set muA := hA.isHermitian.isSymm.maxEigenvalue
    set muC := hC.isHermitian.isSymm.maxEigenvalue
    refine hM.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun z ↦ ?_
    let x : m → ℝ := z ∘ Sum.inl
    let y : n → ℝ := z ∘ Sum.inr
    have hz_eq : z = Sum.elim x y := by ext (i | j) <;> rfl
    have hdot_elim : ∀ (u₁ u₂ : m → ℝ) (v₁ v₂ : n → ℝ),
        dotProduct (Sum.elim u₁ v₁) (Sum.elim u₂ v₂) =
          dotProduct u₁ u₂ + dotProduct v₁ v₂ :=
      fun _ _ _ _ ↦ by simp [dotProduct, Fintype.sum_sum_type]
    have hquad_z : ∀ (t : ℝ),
        dotProduct (Sum.elim (t • x) y) (fromBlocks A B Bᵀ C *ᵥ Sum.elim (t • x) y) =
          t ^ 2 * dotProduct x (A *ᵥ x) + 2 * t * dotProduct x (B *ᵥ y) +
            dotProduct y (C *ᵥ y) := fun t ↦ by
      rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, hdot_elim, dotProduct_add,
        dotProduct_add, mulVec_smul, mulVec_smul, dotProduct_smul, dotProduct_smul,
        smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hcross : dotProduct y (Bᵀ *ᵥ x) = dotProduct x (B *ᵥ y) := by
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
      rw [hcross]; ring
    set a := dotProduct x (A *ᵥ x)
    set b := dotProduct x (B *ᵥ y)
    set c := dotProduct y (C *ᵥ y)
    have ha_nn : 0 ≤ a := by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
    have hc_nn : 0 ≤ c := by simpa only [star_trivial] using hC.dotProduct_mulVec_nonneg y
    have hcs : b ^ 2 ≤ a * c := by
      by_cases ha0 : a = 0
      · have h0 : ∀ t : ℝ, 0 ≤ 2 * t * b + c := fun t ↦ by
          have h := hM.dotProduct_mulVec_nonneg (Sum.elim (t • x) y)
          rw [star_trivial, hquad_z t] at h
          linarith [show t ^ 2 * a = 0 by rw [ha0, mul_zero]]
        have hb0 : b = 0 := by
          by_contra hbne
          have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hbne
          have : 2 * (-(c + 1) / (2 * b)) * b + c = -1 := by field_simp [h2b]; ring
          linarith [h0 (-(c + 1) / (2 * b))]
        rw [hb0, ha0]; norm_num
      · have hapos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
        have h := hM.dotProduct_mulVec_nonneg (Sum.elim ((-b / a) • x) y)
        rw [star_trivial, hquad_z (-b / a)] at h
        have hid : ((-b / a) ^ 2 * a + 2 * (-b / a) * b + c) * a = a * c - b ^ 2 := by
          field_simp [hapos.ne']; ring
        linarith [mul_nonneg h hapos.le]
    have ha_le : a ≤ muA * dotProduct x x :=
      hA.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul x
    have hc_le : c ≤ muC * dotProduct y y :=
      hC.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul y
    have h2b_le : 2 * b ≤ muC * dotProduct x x + muA * dotProduct y y := by
      have h3 : (2 * b) ^ 2 ≤ (muC * dotProduct x x + muA * dotProduct y y) ^ 2 := by
        have hmuA_nn : 0 ≤ muA := hA.maxEigenvalue_nonneg
        have hx_nn : 0 ≤ dotProduct x x := dotProduct_self_nonneg x
        have hprod := mul_le_mul ha_le hc_le hc_nn (mul_nonneg hmuA_nn hx_nn)
        nlinarith [sq_nonneg (muC * dotProduct x x - muA * dotProduct y y)]
      have hrhs_nn : 0 ≤ muC * dotProduct x x + muA * dotProduct y y :=
        add_nonneg (mul_nonneg hC.maxEigenvalue_nonneg (dotProduct_self_nonneg x))
          (mul_nonneg hA.maxEigenvalue_nonneg (dotProduct_self_nonneg y))
      nlinarith [sq_nonneg (2 * b - (muC * dotProduct x x + muA * dotProduct y y))]
    have hquad1 : dotProduct z (fromBlocks A B Bᵀ C *ᵥ z) = a + 2 * b + c := by
      have h1 := hquad_z 1; rw [one_smul, ← hz_eq] at h1; simpa using h1
    change dotProduct z (fromBlocks A B Bᵀ C *ᵥ z) ≤ (muA + muC) * dotProduct z z
    rw [hquad1, hz_eq, hdot_elim]
    linarith
  · have _ : IsEmpty (m ⊕ n) := not_nonempty_iff.mp hne
    rw [maxEigenvalue_of_isEmpty]
    exact add_nonneg hA.maxEigenvalue_nonneg hC.maxEigenvalue_nonneg

/-- For a real positive semidefinite matrix `S`, its largest eigenvalue equals its Euclidean
operator norm `‖S.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem PosSemidef.maxEigenvalue_eq_l2_opNorm [DecidableEq I] {S : Matrix I I ℝ}
    (hS : S.PosSemidef) :
    hS.isHermitian.isSymm.maxEigenvalue = ‖S.toEuclideanLin.toContinuousLinearMap‖ := by
  open scoped Matrix.Norms.L2Operator in
  change hS.isHermitian.isSymm.maxEigenvalue = ‖S‖
  by_cases hne : Nonempty I
  · have hop_eq : ‖S‖ = hS.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ :=
      hS.l2_opNorm_eq_eigenvalues₀_zero
    rw [hop_eq]
    have hcard : 0 < Fintype.card I := Fintype.card_pos
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card I))
    refine le_antisymm ?_ ?_
    · refine hS.isHermitian.isSymm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
      have hcs := real_inner_le_norm
        ((WithLp.equiv 2 (I → ℝ)).symm c)
        ((WithLp.equiv 2 (I → ℝ)).symm (S *ᵥ c))
      have hinner : @inner ℝ (EuclideanSpace ℝ I) _
          ((WithLp.equiv 2 (I → ℝ)).symm c)
          ((WithLp.equiv 2 (I → ℝ)).symm (S *ᵥ c)) = dotProduct c (S *ᵥ c) := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      have hnn : ‖(WithLp.equiv 2 (I → ℝ)).symm c‖ ^ 2 = dotProduct c c := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
      have hop : ‖(WithLp.equiv 2 (I → ℝ)).symm (S *ᵥ c)‖ ≤
          hS.isHermitian.eigenvalues₀ ⟨0, hcard⟩ *
            ‖(WithLp.equiv 2 (I → ℝ)).symm c‖ := by
        rw [← hop_eq]
        exact (S.toEuclideanLin.toContinuousLinearMap).le_opNorm
          ((WithLp.equiv 2 (I → ℝ)).symm c)
      calc dotProduct c (S *ᵥ c)
          ≤ ‖(WithLp.equiv 2 (I → ℝ)).symm c‖ *
              ‖(WithLp.equiv 2 (I → ℝ)).symm (S *ᵥ c)‖ := by rw [← hinner]; exact hcs
        _ ≤ ‖(WithLp.equiv 2 (I → ℝ)).symm c‖ *
              (hS.isHermitian.eigenvalues₀ ⟨0, hcard⟩ *
                ‖(WithLp.equiv 2 (I → ℝ)).symm c‖) :=
            mul_le_mul_of_nonneg_left hop (norm_nonneg _)
        _ = hS.isHermitian.eigenvalues₀ ⟨0, hcard⟩ *
              ‖(WithLp.equiv 2 (I → ℝ)).symm c‖ ^ 2 := by ring
        _ = hS.isHermitian.eigenvalues₀ ⟨0, hcard⟩ * dotProduct c c := by rw [hnn]
    · let i0 : I := e ⟨0, hcard⟩
      let v : I → ℝ := (hS.isHermitian.eigenvectorBasis i0 : I → ℝ)
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have hnorm1 : ‖hS.isHermitian.eigenvectorBasis i0‖ = 1 :=
          hS.isHermitian.eigenvectorBasis.orthonormal.1 i0
        have hvec0 : hS.isHermitian.eigenvectorBasis i0 = 0 := by
          ext k; exact congrFun h0 k
        simp [hvec0] at hnorm1
      have heig : S *ᵥ v = hS.isHermitian.eigenvalues₀ ⟨0, hcard⟩ • v := by
        simpa [v, IsHermitian.eigenvalues, i0, e] using hS.isHermitian.mulVec_eigenvectorBasis i0
      exact (hS.isHermitian.isSymm.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2
  · have _ : IsEmpty I := not_nonempty_iff.mp hne
    have hS0 : S = 0 := Subsingleton.elim S 0
    subst hS0
    rw [maxEigenvalue_of_isEmpty, norm_zero]

end SpectralCalculus

/-! ### Symmetric Woodbury Matrix Identity and Low-Rank Preconditioner Spectrum -/

section WoodburyAndPreconditioning

/-- For `D : Matrix n n ℝ` positive definite, `C : Matrix k k ℝ` positive definite, and any
`V : Matrix n k ℝ`, the low-rank update `D + V * C⁻¹ * Vᵀ` is positive definite. -/
theorem PosDef.posDef_add_mul_inv_mul_transpose {n k : Type*} [Fintype k]
    [DecidableEq k] {D : Matrix n n ℝ} (hD : D.PosDef) {C : Matrix k k ℝ} (hC : C.PosDef)
    (V : Matrix n k ℝ) : (D + V * C⁻¹ * Vᵀ).PosDef := by
  have hpsd : (V * C⁻¹ * Vᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hC.inv.posSemidef.mul_mul_conjTranspose_same V
  exact hD.add_posSemidef hpsd

/-- For `D : Matrix n n ℝ` positive definite, `C : Matrix k k ℝ` positive definite, and any
`V : Matrix n k ℝ`, the capacitance matrix `C + Vᵀ * D⁻¹ * V` is positive definite. -/
theorem PosDef.posDef_woodburyCapacitance {n k : Type*} [Fintype n] [DecidableEq n]
    {D : Matrix n n ℝ} (hD : D.PosDef) {C : Matrix k k ℝ} (hC : C.PosDef) (V : Matrix n k ℝ) :
    (C + Vᵀ * D⁻¹ * V).PosDef := by
  have hpsd : (Vᵀ * D⁻¹ * V).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hD.inv.posSemidef.conjTranspose_mul_mul_same V
  exact hC.add_posSemidef hpsd

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- **Symmetric Woodbury matrix identity**: for positive definite `D : Matrix n n ℝ`,
`C : Matrix k k ℝ`, and any `V : Matrix n k ℝ`, the inverse of `D + V * C⁻¹ * Vᵀ` equals
`D⁻¹ - D⁻¹ * V * (C + Vᵀ * D⁻¹ * V)⁻¹ * Vᵀ * D⁻¹`. -/
theorem PosDef.woodbury_inv [DecidableEq k] {D : Matrix n n ℝ} (hD : D.PosDef)
    {C : Matrix k k ℝ} (hC : C.PosDef) (V : Matrix n k ℝ) :
    (D + V * C⁻¹ * Vᵀ)⁻¹ =
      D⁻¹ - D⁻¹ * V * (C + Vᵀ * D⁻¹ * V)⁻¹ * Vᵀ * D⁻¹ := by
  have hD_det : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD.isUnit
  have hC_det : IsUnit C.det := (isUnit_iff_isUnit_det C).mp hC.isUnit
  have hM_det : IsUnit (C + Vᵀ * D⁻¹ * V).det :=
    (isUnit_iff_isUnit_det _).mp (hD.posDef_woodburyCapacitance hC V).isUnit
  set M := C + Vᵀ * D⁻¹ * V
  refine inv_eq_right_inv ?_
  have h1 :
      D * (D⁻¹ - D⁻¹ * V * M⁻¹ * Vᵀ * D⁻¹) = 1 - V * M⁻¹ * Vᵀ * D⁻¹ := by
    rw [Matrix.mul_sub, mul_nonsing_inv D hD_det]
    congr 1
    calc D * (D⁻¹ * V * M⁻¹ * Vᵀ * D⁻¹)
        = (D * D⁻¹) * (V * M⁻¹ * Vᵀ * D⁻¹) := by simp only [Matrix.mul_assoc]
      _ = V * M⁻¹ * Vᵀ * D⁻¹ := by rw [mul_nonsing_inv D hD_det, Matrix.one_mul]
  have h2 :
      (V * C⁻¹ * Vᵀ) * (D⁻¹ - D⁻¹ * V * M⁻¹ * Vᵀ * D⁻¹) =
        V * M⁻¹ * Vᵀ * D⁻¹ := by
    calc (V * C⁻¹ * Vᵀ) * (D⁻¹ - D⁻¹ * V * M⁻¹ * Vᵀ * D⁻¹)
        = V * C⁻¹ * Vᵀ * D⁻¹ -
            V * C⁻¹ * (Vᵀ * D⁻¹ * V) * M⁻¹ * Vᵀ * D⁻¹ := by
            rw [Matrix.mul_sub]; simp only [Matrix.mul_assoc]
      _ = V * C⁻¹ * (1 - (Vᵀ * D⁻¹ * V) * M⁻¹) * Vᵀ * D⁻¹ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = V * C⁻¹ * (M * M⁻¹ - (Vᵀ * D⁻¹ * V) * M⁻¹) * Vᵀ * D⁻¹ := by
            rw [mul_nonsing_inv M hM_det]
      _ = V * C⁻¹ * ((M - Vᵀ * D⁻¹ * V) * M⁻¹) * Vᵀ * D⁻¹ := by rw [Matrix.sub_mul]
      _ = V * (C⁻¹ * C) * M⁻¹ * Vᵀ * D⁻¹ := by
            dsimp [M]; rw [add_sub_cancel_right]; simp only [Matrix.mul_assoc]
      _ = V * M⁻¹ * Vᵀ * D⁻¹ := by rw [nonsing_inv_mul C hC_det, Matrix.mul_one]
  rw [Matrix.add_mul, h1, h2, sub_add_cancel]

/-- **Unit-capacitance symmetric Woodbury identity**: for positive definite `D : Matrix n n ℝ` and
any `V : Matrix n k ℝ`,
`(D + V * Vᵀ)⁻¹ = D⁻¹ - D⁻¹ * V * (1 + Vᵀ * D⁻¹ * V)⁻¹ * Vᵀ * D⁻¹`. -/
theorem PosDef.woodbury_inv_one [DecidableEq k] {D : Matrix n n ℝ} (hD : D.PosDef)
    (V : Matrix n k ℝ) :
    (D + V * Vᵀ)⁻¹ = D⁻¹ - D⁻¹ * V * (1 + Vᵀ * D⁻¹ * V)⁻¹ * Vᵀ * D⁻¹ := by
  simpa only [inv_one, Matrix.mul_one] using hD.woodbury_inv (PosDef.one (n := k)) V

private lemma inv_sqrt_symm_real (A : Matrix n n ℝ) :
    (CFC.sqrt A)⁻¹ᵀ = (CFC.sqrt A)⁻¹ := by
  have hsymm : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [transpose_nonsing_inv, hsymm]

private lemma inv_sqrt_mul_self_mul_inv_sqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * A * (CFC.sqrt A)⁻¹ = 1 := by
  have hunit : IsUnit (CFC.sqrt A).det :=
    (isUnit_iff_isUnit_det _).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  set S := CFC.sqrt A
  have hsq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  calc S⁻¹ * A * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hsq]
    _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [nonsing_inv_mul S hunit, mul_nonsing_inv S hunit, Matrix.mul_one]

private lemma inv_sqrt_mul_inv_sqrt {A : Matrix n n ℝ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹ = A⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]

/-- Congruence of a positive semidefinite matrix `R` by `(CFC.sqrt A)⁻¹` is positive
semidefinite. -/
theorem PosSemidef.inv_sqrt_conj (A : Matrix n n ℝ) {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    ((CFC.sqrt A)⁻¹ * R * (CFC.sqrt A)⁻¹).PosSemidef := by
  have h :
      (CFC.sqrt A)⁻¹ * R * (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ * R * (CFC.sqrt A)⁻¹ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, inv_sqrt_symm_real A]
  rw [h]
  exact hR.mul_mul_conjTranspose_same (CFC.sqrt A)⁻¹

/-- Congruence of a positive definite matrix `H` by `(CFC.sqrt A)⁻¹` (for positive definite `A`)
is positive definite. -/
theorem PosDef.inv_sqrt_conj {A H : Matrix n n ℝ} (hA : A.PosDef) (hH : H.PosDef) :
    ((CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹).PosDef := by
  have hunit : IsUnit (CFC.sqrt A)⁻¹ :=
    isUnit_nonsing_inv_iff.mpr (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have h :
      (CFC.sqrt A)⁻¹ * H * (CFC.sqrt A)⁻¹ = (CFC.sqrt A)⁻¹ᴴ * H * (CFC.sqrt A)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, inv_sqrt_symm_real A]
  rw [h]
  exact hH.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hunit)

/-- **Preconditioned identity for a low-rank preconditioner**: for `P = D + V * Vᵀ` with `D`
positive definite and `H = P + R`, `P⁻¹/² * H * P⁻¹/² = 1 + P⁻¹/² * R * P⁻¹/²`. -/
theorem PosDef.inv_sqrt_mul_add_mul_inv_sqrt {D : Matrix n n ℝ} (hD : D.PosDef)
    (V : Matrix n k ℝ) (R : Matrix n n ℝ) :
    (CFC.sqrt (D + V * Vᵀ))⁻¹ * (D + V * Vᵀ + R) * (CFC.sqrt (D + V * Vᵀ))⁻¹ =
      1 + (CFC.sqrt (D + V * Vᵀ))⁻¹ * R * (CFC.sqrt (D + V * Vᵀ))⁻¹ := by
  have hP : (D + V * Vᵀ).PosDef := hD.add_posSemidef (posSemidef_self_mul_transpose_real V)
  rw [Matrix.mul_add, Matrix.add_mul, inv_sqrt_mul_self_mul_inv_sqrt hP]

private lemma inv_sqrt_mul_psd_eq_gram {A R : Matrix n n ℝ} (hR : R.PosSemidef) :
    (CFC.sqrt A)⁻¹ * R * (CFC.sqrt A)⁻¹ =
      ((CFC.sqrt A)⁻¹ * CFC.sqrt R) * ((CFC.sqrt A)⁻¹ * CFC.sqrt R)ᵀ := by
  have hSR : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  have hsq : CFC.sqrt R * CFC.sqrt R = R := CFC.sqrt_mul_sqrt_self R hR.nonneg
  rw [transpose_mul, hSR, inv_sqrt_symm_real A]
  calc (CFC.sqrt A)⁻¹ * R * (CFC.sqrt A)⁻¹
      = (CFC.sqrt A)⁻¹ * (CFC.sqrt R * CFC.sqrt R) * (CFC.sqrt A)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt A)⁻¹ * CFC.sqrt R) * (CFC.sqrt R * (CFC.sqrt A)⁻¹) := by
        simp only [Matrix.mul_assoc]

private lemma gram_inv_sqrt_mul_sqrt_eq {A R : Matrix n n ℝ} (hA : A.PosDef) :
    ((CFC.sqrt A)⁻¹ * CFC.sqrt R)ᵀ * ((CFC.sqrt A)⁻¹ * CFC.sqrt R) =
      CFC.sqrt R * A⁻¹ * CFC.sqrt R := by
  have hSR : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  rw [transpose_mul, hSR, inv_sqrt_symm_real A, Matrix.mul_assoc,
    ← Matrix.mul_assoc (CFC.sqrt A)⁻¹, inv_sqrt_mul_inv_sqrt hA, Matrix.mul_assoc]

/-- **Spectral domination of the preconditioned residual by diagonal scaling**: when `D` is
positive definite, `P = D + V * Vᵀ`, and `R` is positive semidefinite,
`λ_max(P⁻¹/² * R * P⁻¹/²) ≤ λ_max(D⁻¹/² * R * D⁻¹/²)`. -/
theorem PosDef.maxEigenvalue_inv_sqrt_precond_le {D : Matrix n n ℝ} (hD : D.PosDef)
    (V : Matrix n k ℝ) {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    (hR.inv_sqrt_conj (D + V * Vᵀ)).isHermitian.isSymm.maxEigenvalue ≤
      (hR.inv_sqrt_conj D).isHermitian.isSymm.maxEigenvalue := by
  set P := D + V * Vᵀ
  have hP : P.PosDef := hD.add_posSemidef (posSemidef_self_mul_transpose_real V)
  have hinv_le : P⁻¹ ≤ D⁻¹ := hD.inv_le_inv <| by
    rw [Matrix.le_iff]
    simpa only [P, add_sub_cancel_left] using posSemidef_self_mul_transpose_real V
  have hSR : (CFC.sqrt R)ᵀ = CFC.sqrt R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian.eq
  rw [isSymm_maxEigenvalue_congr _ (isSymm_self_mul_transpose_real _)
      (inv_sqrt_mul_psd_eq_gram (A := P) hR),
    maxEigenvalue_mul_transpose_self_eq _ _ (isSymm_transpose_mul_self_real _),
    isSymm_maxEigenvalue_congr _ (isSymm_self_mul_transpose_real _)
      (inv_sqrt_mul_psd_eq_gram (A := D) hR),
    maxEigenvalue_mul_transpose_self_eq _ _ (isSymm_transpose_mul_self_real _)]
  refine IsSymm.maxEigenvalue_le_of_le _ _ ?_
  rw [gram_inv_sqrt_mul_sqrt_eq hP, gram_inv_sqrt_mul_sqrt_eq hD, Matrix.le_iff]
  have hdiff : CFC.sqrt R * D⁻¹ * CFC.sqrt R - CFC.sqrt R * P⁻¹ * CFC.sqrt R =
      CFC.sqrt R * (D⁻¹ - P⁻¹) * (CFC.sqrt R)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, hSR, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same (CFC.sqrt R)

/-- **Low-rank preconditioning spectral bound**: for positive definite `D`, low-rank preconditioner
`P = D + V * Vᵀ`, and positive semidefinite residual `R` (so `H = P + R`), on a nonempty index
type:
1. `1 ≤ P⁻¹/² * H * P⁻¹/²`,
2. `κ₂(P⁻¹/² * H * P⁻¹/²) ≤ 1 + λ_max(P⁻¹/² * R * P⁻¹/²)`, and
3. `1 + λ_max(P⁻¹/² * R * P⁻¹/²) ≤ 1 + λ_max(D⁻¹/² * R * D⁻¹/²)`. -/
theorem PosDef.spectralCond_lowRankPrecond_le [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosDef)
    (V : Matrix n k ℝ) {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    let P := D + V * Vᵀ
    let H := P + R
    have hP : P.PosDef := hD.add_posSemidef (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose V)
    have hH : H.PosDef := hP.add_posSemidef hR
    (1 : Matrix n n ℝ) ≤ (CFC.sqrt P)⁻¹ * H * (CFC.sqrt P)⁻¹ ∧
      (hP.inv_sqrt_conj hH).spectralCond ≤
        1 + (hR.inv_sqrt_conj P).isHermitian.isSymm.maxEigenvalue ∧
      1 + (hR.inv_sqrt_conj P).isHermitian.isSymm.maxEigenvalue ≤
        1 + (hR.inv_sqrt_conj D).isHermitian.isSymm.maxEigenvalue := by
  intro P H hP hH
  have hid := hD.inv_sqrt_mul_add_mul_inv_sqrt V R
  have hR_P := hR.inv_sqrt_conj P
  refine ⟨?_, ?_, add_le_add_right (hD.maxEigenvalue_inv_sqrt_precond_le V hR) 1⟩
  · rw [hid, Matrix.le_iff, add_sub_cancel_left]; exact hR_P
  · rw [posDef_spectralCond_congr (hP.inv_sqrt_conj hH) hR_P.posDef_one_add hid]
    exact hR_P.spectralCond_one_add_le

/-- **Singularity equality characterization for low-rank preconditioning**: for positive definite
`D`, `P = D + V * Vᵀ`, and positive semidefinite `R`, on a nonempty index type, equality holds
in `PosDef.spectralCond_lowRankPrecond_le` if and only if `R` is singular (`¬ IsUnit R.det`). -/
theorem PosDef.spectralCond_lowRankPrecond_eq_iff [Nonempty n] {D : Matrix n n ℝ} (hD : D.PosDef)
    (V : Matrix n k ℝ) {R : Matrix n n ℝ} (hR : R.PosSemidef) :
    let P := D + V * Vᵀ
    let H := P + R
    have hP : P.PosDef := hD.add_posSemidef (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose V)
    have hH : H.PosDef := hP.add_posSemidef hR
    (hP.inv_sqrt_conj hH).spectralCond =
        1 + (hR.inv_sqrt_conj P).isHermitian.isSymm.maxEigenvalue ↔
      ¬ IsUnit R.det := by
  intro P H hP hH
  have hid := hD.inv_sqrt_mul_add_mul_inv_sqrt V R
  have hR_P := hR.inv_sqrt_conj P
  rw [posDef_spectralCond_congr (hP.inv_sqrt_conj hH) hR_P.posDef_one_add hid,
    hR_P.spectralCond_one_add_eq_iff]
  refine not_congr ?_
  have hS_unit : IsUnit ((CFC.sqrt P)⁻¹).det :=
    (isUnit_iff_isUnit_det _).mp
      (isUnit_nonsing_inv_iff.mpr (hP.isStrictlyPositive.isUnit_cfcSqrt P))
  rw [det_mul, det_mul, IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hS_unit, h⟩, hS_unit⟩⟩

end WoodburyAndPreconditioning

/-! ### Orthogonal Range Projectors via `Matrix.pinv` -/

section RangeProjectors

variable {m n k : Type*} [Fintype m] [Fintype n]

/-- The **orthogonal range projector** `P_A = A * A.pinv : Matrix m m ℝ` onto the column space
of `A : Matrix m n ℝ`. -/
noncomputable def rangeProjector (A : Matrix m n ℝ) : Matrix m m ℝ :=
  A * A.pinv

/-- Definitional expansion of `Matrix.rangeProjector`. -/
theorem rangeProjector_def (A : Matrix m n ℝ) : A.rangeProjector = A * A.pinv := by
  rfl

/-- The **complementary orthogonal range projector** `I - P_A = 1 - A * A.pinv : Matrix m m ℝ`
onto the orthogonal complement of the column space of `A : Matrix m n ℝ`. -/
noncomputable def complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) : Matrix m m ℝ :=
  1 - A * A.pinv

/-- Definitional expansion of `Matrix.complRangeProjector`. -/
theorem complRangeProjector_def [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector = 1 - A * A.pinv := by
  rfl

/-- Relationship `A.complRangeProjector = 1 - A.rangeProjector`. -/
@[grind =]
theorem complRangeProjector_eq_one_sub [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector = 1 - A.rangeProjector := by
  rfl

/-- The range projector of the zero matrix is zero. -/
@[simp, grind =]
theorem rangeProjector_zero : (0 : Matrix m n ℝ).rangeProjector = 0 := by
  simp [rangeProjector_def]

/-- The complementary range projector of the zero matrix is the identity. -/
@[simp, grind =]
theorem complRangeProjector_zero [DecidableEq m] :
    (0 : Matrix m n ℝ).complRangeProjector = 1 := by
  simp [complRangeProjector_eq_one_sub]

/-- The range projector of the identity matrix is the identity. -/
@[simp, grind =]
theorem rangeProjector_one [DecidableEq m] : (1 : Matrix m m ℝ).rangeProjector = 1 := by
  simp [rangeProjector_def]

/-- The complementary range projector of the identity matrix is zero. -/
@[simp, grind =]
theorem complRangeProjector_one [DecidableEq m] :
    (1 : Matrix m m ℝ).complRangeProjector = 0 := by
  simp [complRangeProjector_eq_one_sub]

/-- Partition of unity: `A.rangeProjector + A.complRangeProjector = 1`. -/
@[simp, grind =]
theorem rangeProjector_add_complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.rangeProjector + A.complRangeProjector = 1 := by
  simp [complRangeProjector_eq_one_sub]

/-- Partition of unity: `A.complRangeProjector + A.rangeProjector = 1`. -/
@[simp, grind =]
theorem complRangeProjector_add_rangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector + A.rangeProjector = 1 := by
  simp [complRangeProjector_eq_one_sub]

/-- `A.rangeProjector` is symmetric. -/
theorem isSymm_rangeProjector (A : Matrix m n ℝ) : A.rangeProjector.IsSymm :=
  (isHermitian_mul_pinv A).isSymm

/-- Transpose simplification `(A.rangeProjector)ᵀ = A.rangeProjector`. -/
@[simp, grind =]
theorem transpose_rangeProjector (A : Matrix m n ℝ) : A.rangeProjectorᵀ = A.rangeProjector :=
  (isSymm_rangeProjector A).eq

/-- `A.complRangeProjector` is symmetric. -/
theorem isSymm_complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector.IsSymm :=
  isSymm_one.sub (isSymm_rangeProjector A)

/-- Transpose simplification `(A.complRangeProjector)ᵀ = A.complRangeProjector`. -/
@[simp, grind =]
theorem transpose_complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjectorᵀ = A.complRangeProjector :=
  (isSymm_complRangeProjector A).eq

/-- Idempotence of `Matrix.rangeProjector`: `P_A * P_A = P_A`. -/
@[simp, grind =]
theorem rangeProjector_mul_self (A : Matrix m n ℝ) :
    A.rangeProjector * A.rangeProjector = A.rangeProjector := by
  rw [rangeProjector_def, ← Matrix.mul_assoc, mul_pinv_mul_self]

/-- Idempotence of `Matrix.complRangeProjector`: `(1 - P_A) * (1 - P_A) = 1 - P_A`. -/
@[simp, grind =]
theorem complRangeProjector_mul_self [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector * A.complRangeProjector = A.complRangeProjector := by
  rw [complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, rangeProjector_mul_self, sub_self, sub_zero]

/-- Orthogonality of `rangeProjector` and `complRangeProjector`: `P_A * (1 - P_A) = 0`. -/
@[simp, grind =]
theorem rangeProjector_mul_complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.rangeProjector * A.complRangeProjector = 0 := by
  rw [complRangeProjector_eq_one_sub, Matrix.mul_sub, Matrix.mul_one, rangeProjector_mul_self,
    sub_self]

/-- Orthogonality of `complRangeProjector` and `rangeProjector`: `(1 - P_A) * P_A = 0`. -/
@[simp, grind =]
theorem complRangeProjector_mul_rangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector * A.rangeProjector = 0 := by
  rw [complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.one_mul, rangeProjector_mul_self,
    sub_self]

/-- `A.rangeProjector` is positive semidefinite. -/
theorem posSemidef_rangeProjector (A : Matrix m n ℝ) : A.rangeProjector.PosSemidef := by
  have h : A.rangeProjector = A.rangeProjectorᵀ * A.rangeProjector := by
    rw [transpose_rangeProjector, rangeProjector_mul_self]
  rw [h]
  exact posSemidef_transpose_mul_self_real A.rangeProjector

/-- `A.complRangeProjector` is positive semidefinite. -/
theorem posSemidef_complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector.PosSemidef := by
  have h : A.complRangeProjector = A.complRangeProjectorᵀ * A.complRangeProjector := by
    rw [transpose_complRangeProjector, complRangeProjector_mul_self]
  rw [h]
  exact posSemidef_transpose_mul_self_real A.complRangeProjector

/-- Loewner upper bound `A.rangeProjector ≤ 1`. -/
theorem rangeProjector_le_one [DecidableEq m] (A : Matrix m n ℝ) : A.rangeProjector ≤ 1 := by
  rw [Matrix.le_iff]
  exact posSemidef_complRangeProjector A

/-- Loewner upper bound `A.complRangeProjector ≤ 1`. -/
theorem complRangeProjector_le_one [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector ≤ 1 := by
  rw [Matrix.le_iff, complRangeProjector_eq_one_sub, sub_sub_cancel]
  exact posSemidef_rangeProjector A

/-- `A.rangeProjector` fixes every column of `A`: `P_A * A = A`. -/
@[simp, grind =]
theorem rangeProjector_mul_eq_self (A : Matrix m n ℝ) : A.rangeProjector * A = A :=
  mul_pinv_mul_self A

/-- `A.complRangeProjector` annihilates `A`: `(1 - P_A) * A = 0`. -/
@[simp, grind =]
theorem complRangeProjector_mul_eq_zero [DecidableEq m] (A : Matrix m n ℝ) :
    A.complRangeProjector * A = 0 := by
  rw [complRangeProjector_eq_one_sub, Matrix.sub_mul, Matrix.one_mul, rangeProjector_mul_eq_self,
    sub_self]

/-- Transpose annihilation: `Aᵀ * (1 - P_A) = 0`. -/
@[simp, grind =]
theorem transpose_mul_complRangeProjector [DecidableEq m] (A : Matrix m n ℝ) :
    Aᵀ * A.complRangeProjector = 0 := by
  have h := congrArg transpose (complRangeProjector_mul_eq_zero A)
  simpa only [transpose_mul, transpose_complRangeProjector, transpose_zero] using h

/-- Loewner monotonicity under right multiplication: `rangeProjector (A * B) ≤ rangeProjector A`.
-/
theorem rangeProjector_mul_le [Fintype k] (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    (A * B).rangeProjector ≤ A.rangeProjector := by
  have hPA : A.rangeProjector * (A * B).rangeProjector = (A * B).rangeProjector := by
    rw [rangeProjector_def (A * B), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      rangeProjector_mul_eq_self]
  have hAP : (A * B).rangeProjector * A.rangeProjector = (A * B).rangeProjector := by
    simpa only [transpose_mul, transpose_rangeProjector] using congrArg transpose hPA
  set D := A.rangeProjector - (A * B).rangeProjector
  have hdiff : D = Dᵀ * D := by
    dsimp [D]
    rw [transpose_sub, transpose_rangeProjector, transpose_rangeProjector, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, rangeProjector_mul_self, rangeProjector_mul_self, hPA, hAP]
    abel
  rw [Matrix.le_iff]
  change D.PosSemidef
  rw [hdiff]
  exact posSemidef_transpose_mul_self_real D

/-- Antitonicity of `complRangeProjector` under right multiplication:
`complRangeProjector A ≤ complRangeProjector (A * B)`. -/
theorem complRangeProjector_le_complRangeProjector_mul [DecidableEq m] [Fintype k]
    (A : Matrix m n ℝ) (B : Matrix n k ℝ) :
    A.complRangeProjector ≤ (A * B).complRangeProjector := by
  rw [complRangeProjector_eq_one_sub, complRangeProjector_eq_one_sub]
  exact sub_le_sub_left (rangeProjector_mul_le A B) 1

/-- For an invertible square matrix `U`, `(A * U).rangeProjector = A.rangeProjector`. -/
theorem rangeProjector_eq_of_isUnit_right [DecidableEq n] (A : Matrix m n ℝ) {U : Matrix n n ℝ}
    (hU : IsUnit U) : (A * U).rangeProjector = A.rangeProjector := by
  have hU_det : IsUnit U.det := (isUnit_iff_isUnit_det U).mp hU
  refine le_antisymm (rangeProjector_mul_le A U) ?_
  have h := rangeProjector_mul_le (A * U) U⁻¹
  rwa [Matrix.mul_assoc, mul_nonsing_inv U hU_det, Matrix.mul_one] at h

/-- When `B.vecMul` is injective (full row rank), right-multiplying by `B` preserves the range
projector: `(A * B).rangeProjector = A.rangeProjector`. -/
theorem rangeProjector_mul_eq_of_vecMul_injective [Fintype k] (A : Matrix m n ℝ)
    {B : Matrix n k ℝ} (hB : Function.Injective B.vecMul) :
    (A * B).rangeProjector = A.rangeProjector := by
  classical
  refine le_antisymm (rangeProjector_mul_le A B) ?_
  have hBB : B * B.pinv = 1 := by
    rw [pinv_eq_of_vecMul_injective hB]
    have hu : IsUnit (B * Bᴴ).det :=
      (isUnit_iff_isUnit_det _).mp ((isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mpr hB)
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hu]
  have h := rangeProjector_mul_le (A * B) B.pinv
  rwa [Matrix.mul_assoc, hBB, Matrix.mul_one] at h

/-- Closed-form formula for the orthogonal range projector of the stacked matrix
`Z = fromRows 1 F`: `P_Z = Z * (1 + Fᵀ * F)⁻¹ * Zᵀ`. -/
theorem rangeProjector_fromRows_one [DecidableEq n] (F : Matrix m n ℝ) :
    (fromRows (1 : Matrix n n ℝ) F).rangeProjector =
      fromRows (1 : Matrix n n ℝ) F * (1 + Fᵀ * F)⁻¹ *
        (fromRows (1 : Matrix n n ℝ) F)ᵀ := by
  set Z : Matrix (n ⊕ m) n ℝ := fromRows (1 : Matrix n n ℝ) F
  have hZ_inj : Function.Injective Z.mulVec := fun x y hxy ↦ by
    ext i
    simpa [Z, mulVec, dotProduct, Matrix.one_apply] using congrFun hxy (Sum.inl i)
  have hgram : Zᴴ * Z = 1 + Fᵀ * F := by
    rw [conjTranspose_eq_transpose_of_trivial]
    simp [Z, transpose_fromRows, fromCols_mul_fromRows]
  rw [rangeProjector_def, pinv_eq_of_mulVec_injective hZ_inj, hgram,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- Exact complementary projector factorization for `Z = fromRows 1 F`:
`complRangeProjector Z = fromRows (-Fᵀ) 1 * (1 + F * Fᵀ)⁻¹ * (fromRows (-Fᵀ) 1)ᵀ`. -/
theorem complRangeProjector_fromRows_one [DecidableEq m] [DecidableEq n] (F : Matrix m n ℝ) :
    (fromRows (1 : Matrix n n ℝ) F).complRangeProjector =
      fromRows (-Fᵀ) (1 : Matrix m m ℝ) * (1 + F * Fᵀ)⁻¹ *
        (fromRows (-Fᵀ) (1 : Matrix m m ℝ))ᵀ := by
  set Z : Matrix (n ⊕ m) n ℝ := fromRows (1 : Matrix n n ℝ) F
  set W : Matrix (n ⊕ m) m ℝ := fromRows (-Fᵀ) (1 : Matrix m m ℝ)
  set G₁ : Matrix n n ℝ := 1 + Fᵀ * F
  set G₂ : Matrix m m ℝ := 1 + F * Fᵀ
  have hG₁_det : IsUnit G₁.det :=
    (isUnit_iff_isUnit_det G₁).mp (posSemidef_transpose_mul_self_real F).posDef_one_add.isUnit
  have hG₂_det : IsUnit G₂.det :=
    (isUnit_iff_isUnit_det G₂).mp (posSemidef_self_mul_transpose_real F).posDef_one_add.isUnit
  set U : Matrix (n ⊕ m) (n ⊕ m) ℝ := fromCols Z W
  have hUtU : Uᵀ * U = fromBlocks G₁ 0 0 G₂ := by
    rw [transpose_fromCols, fromRows_mul_fromCols]
    simp [Z, W, G₁, G₂, transpose_fromRows, fromCols_mul_fromRows, add_comm]
  have hU_left : (fromBlocks G₁⁻¹ 0 0 G₂⁻¹ * Uᵀ) * U = 1 := by
    rw [Matrix.mul_assoc, hUtU, fromBlocks_multiply]
    simp [nonsing_inv_mul G₁ hG₁_det, nonsing_inv_mul G₂ hG₂_det]
  have hU_right : U * (fromBlocks G₁⁻¹ 0 0 G₂⁻¹ * Uᵀ) = 1 :=
    _root_.mul_eq_one_comm.mp hU_left
  have hsum : Z * G₁⁻¹ * Zᵀ + W * G₂⁻¹ * Wᵀ = 1 := by
    have hexp : U * (fromBlocks G₁⁻¹ 0 0 G₂⁻¹ * Uᵀ) =
        Z * G₁⁻¹ * Zᵀ + W * G₂⁻¹ * Wᵀ := by
      dsimp [U]
      rw [← Matrix.mul_assoc, fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
      simp [Matrix.mul_assoc]
    exact hexp.symm.trans hU_right
  rw [complRangeProjector_eq_one_sub, rangeProjector_fromRows_one]
  exact (eq_sub_of_add_eq' hsum).symm

/-- **HMT block complementary projector bound**: for `Z = fromRows 1 F`,
`complRangeProjector Z ≤ fromBlocks (Fᵀ * F) (-Fᵀ) (-F) 1`. -/
theorem complRangeProjector_fromRows_one_le [DecidableEq m] [DecidableEq n] (F : Matrix m n ℝ) :
    (fromRows (1 : Matrix n n ℝ) F).complRangeProjector ≤
      fromBlocks (Fᵀ * F) (-Fᵀ) (-F) (1 : Matrix m m ℝ) := by
  set W : Matrix (n ⊕ m) m ℝ := fromRows (-Fᵀ) (1 : Matrix m m ℝ)
  have h1_le : (1 : Matrix m m ℝ) ≤ 1 + F * Fᵀ := by
    rw [Matrix.le_iff, add_sub_cancel_left]
    exact posSemidef_self_mul_transpose_real F
  have hinv_le : (1 + F * Fᵀ)⁻¹ ≤ 1 := by
    simpa only [inv_one] using PosDef.one.inv_le_inv h1_le
  have hWW : W * Wᵀ = fromBlocks (Fᵀ * F) (-Fᵀ) (-F) (1 : Matrix m m ℝ) := by
    dsimp [W]; rw [transpose_fromRows, fromRows_mul_fromCols]; simp
  rw [complRangeProjector_fromRows_one, ← hWW, Matrix.le_iff]
  have hdiff :
      W * Wᵀ - W * (1 + F * Fᵀ)⁻¹ * Wᵀ = W * (1 - (1 + F * Fᵀ)⁻¹) * Wᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
  rw [hdiff]
  exact (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same W

end RangeProjectors

/-! ### Borel Measurability of `Matrix.pinv` and Orthogonal Range Projectors -/

section Measurability

private lemma measurable_tikhonovMatrix_real {m n : ℕ} (lam : ℝ) :
    Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.tikhonovMatrix lam := by
  have hfun : (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A.tikhonovMatrix lam) =
      fun A ↦ (Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ * Aᵀ := by
    funext A; simp [tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial]
  rw [hfun]
  have htr :
      Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦ Matrix.measurable_apply
  have hgram : Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦ Aᵀ * A :=
    TauCeti.measurable_matrix_mul.comp (htr.prodMk measurable_id)
  have hshift : Measurable fun A : Matrix (Fin m) (Fin n) ℝ ↦
      Aᵀ * A + lam • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    Measurable.of_eval_matrix _ fun _ _ ↦
      (Matrix.measurable_apply.comp hgram).add measurable_const
  exact TauCeti.measurable_matrix_mul.comp ((TauCeti.measurable_matrix_inv.comp hshift).prodMk htr)

/-- **Borel measurability of the Moore–Penrose pseudoinverse**:
`Matrix.pinv : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ` is Borel measurable,
proved as the pointwise limit of Tikhonov regularizations `A.tikhonovMatrix (1 / (k + 1))`. -/
@[fun_prop]
theorem measurable_pinv {m n : ℕ} :
    Measurable (Matrix.pinv : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) ↦
      A.tikhonovMatrix (1 / ((k : ℝ) + 1)) i j)
    (fun k ↦ Matrix.measurable_apply.comp (measurable_tikhonovMatrix_real (1 / ((k : ℝ) + 1))))
    (tendsto_pi_nhds.mpr fun A ↦ ?_)
  have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity))
  exact ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp
    (A.tendsto_tikhonovMatrix_nhdsWithin_zero.comp hseq)

/-- Borel measurability of the orthogonal range projector `Matrix.rangeProjector`. -/
@[fun_prop]
theorem measurable_rangeProjector {m n : ℕ} :
    Measurable
      (Matrix.rangeProjector : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  have hfun : (Matrix.rangeProjector : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ) =
      fun A ↦ A * A.pinv := funext rangeProjector_def
  rw [hfun]
  exact TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_pinv)

/-- Borel measurability of the complementary orthogonal range projector
`Matrix.complRangeProjector`. -/
@[fun_prop]
theorem measurable_complRangeProjector {m n : ℕ} :
    Measurable
      (Matrix.complRangeProjector : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ) := by
  have hfun :
      (Matrix.complRangeProjector : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin m) (Fin m) ℝ) =
      fun A ↦ 1 - A.rangeProjector := funext complRangeProjector_eq_one_sub
  rw [hfun]
  exact Measurable.of_eval_matrix _ fun _ _ ↦
    measurable_const.sub (Matrix.measurable_apply.comp measurable_rangeProjector)

end Measurability

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Concrete `2 × 2` / `2 × 1` witness for the symmetric Woodbury inverse identity
`PosDef.woodbury_inv_one`: with `D = diagonal ![1, 2]` and `V = !![1; 1]`,
`D + V * Vᵀ = !![2, 1; 1, 3]` has exact Woodbury inverse `!![3/5, -1/5; -1/5, 2/5]`. -/
theorem exists_woodbury_inv_witness_fin_two :
    ∃ (D : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      D.PosDef ∧
      (D + V * Vᵀ)⁻¹ = D⁻¹ - D⁻¹ * V * (1 + Vᵀ * D⁻¹ * V)⁻¹ * Vᵀ * D⁻¹ ∧
      (D + V * Vᵀ)⁻¹ = Matrix.of ![![(3 : ℝ) / 5, -1 / 5], ![-1 / 5, 2 / 5]] := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  have hD : D.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hinv : (D + V * Vᵀ)⁻¹ = Matrix.of ![![(3 : ℝ) / 5, -1 / 5], ![-1 / 5, 2 / 5]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [D, V, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead] <;> norm_num
  exact ⟨D, V, hD, hD.woodbury_inv_one V, hinv⟩

/-- Concrete `2 × 1` witness for `Matrix.rangeProjector` and `Matrix.complRangeProjector`: for
`A = !![1; 1]`, `A.rangeProjector = !![1/2, 1/2; 1/2, 1/2]` and
`A.complRangeProjector = !![1/2, -1/2; -1/2, 1/2]` are both nonzero orthogonal projectors. -/
theorem exists_rangeProjector_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 1) ℝ,
      A.rangeProjector = Matrix.of ![![(1 : ℝ) / 2, 1 / 2], ![1 / 2, 1 / 2]] ∧
      A.complRangeProjector = Matrix.of ![![(1 : ℝ) / 2, -1 / 2], ![-1 / 2, 1 / 2]] ∧
      A.rangeProjector ≠ 0 ∧ A.complRangeProjector ≠ 0 := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![1]]
  have hA_inj : Function.Injective A.mulVec := fun x y hxy ↦ by
    ext i; fin_cases i
    simpa [A, mulVec, dotProduct, Fin.sum_univ_one] using congrFun hxy 0
  have hgram_inv : (Aᴴ * A)⁻¹ = Matrix.of ![![(1 : ℝ) / 2]] := by
    refine inv_eq_right_inv ?_
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hP : A.rangeProjector = Matrix.of ![![(1 : ℝ) / 2, 1 / 2], ![1 / 2, 1 / 2]] := by
    rw [rangeProjector_def, pinv_eq_of_mulVec_injective hA_inj, hgram_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Matrix.vecHead]
  have hQ : A.complRangeProjector = Matrix.of ![![(1 : ℝ) / 2, -1 / 2], ![-1 / 2, 1 / 2]] := by
    rw [complRangeProjector_eq_one_sub, hP]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  refine ⟨A, hP, hQ, fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hP.symm.trans h0)
    norm_num at this
  · have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) (hQ.symm.trans h0)
    norm_num at this

private lemma maxEigenvalue_diagonal_fin_two {a b : ℝ} (hab : b ≤ a)
    (hS : (Matrix.diagonal ![a, b]).IsSymm) : hS.maxEigenvalue = a := by
  refine le_antisymm ?_ ?_
  · refine hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
    simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (c 1)]
  · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0; norm_num at this
    have heig : Matrix.diagonal ![a, b] *ᵥ ![1, 0] = a • ![1, 0] := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).2

private lemma minEigenvalue_diagonal_fin_two {a b : ℝ} (hab : b ≤ a)
    (hS : (Matrix.diagonal ![a, b]).IsSymm) : hS.minEigenvalue = b := by
  refine le_antisymm ?_ ?_
  · have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 1; norm_num at this
    have heig : Matrix.diagonal ![a, b] *ᵥ ![0, 1] = b • ![0, 1] := by
      ext i; fin_cases i <;> simp [mulVec_diagonal]
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv heig).1
  · refine hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [sq_nonneg (c 0)]

/-- Concrete `2 × 2` sharpness witness for `PosSemidef.spectralCond_one_add_le`: the rank-1 PSD
matrix `S₁ = diagonal ![3, 0]` attains equality `κ₂(1 + S₁) = 4`, while the nonsingular PSD
matrix `S₂ = diagonal ![3, 1]` achieves strict inequality `κ₂(1 + S₂) = 2 < 4`. -/
theorem exists_spectralCond_one_add_sharpness_witness_fin_two :
    ∃ (S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ) (hS₁ : S₁.PosSemidef)
      (hS₂ : S₂.PosSemidef),
      hS₁.posDef_one_add.spectralCond = 1 + hS₁.isHermitian.isSymm.maxEigenvalue ∧
      hS₁.posDef_one_add.spectralCond = 4 ∧
      hS₂.posDef_one_add.spectralCond < 1 + hS₂.isHermitian.isSymm.maxEigenvalue ∧
      hS₂.posDef_one_add.spectralCond = 2 := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 0]
  let S₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  have hS₁ : S₁.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₂ : S₂.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS₁_max : hS₁.isHermitian.isSymm.maxEigenvalue = 3 :=
    maxEigenvalue_diagonal_fin_two (by norm_num) hS₁.isHermitian.isSymm
  have hS₂_max : hS₂.isHermitian.isSymm.maxEigenvalue = 3 :=
    maxEigenvalue_diagonal_fin_two (by norm_num) hS₂.isHermitian.isSymm
  have hS₂_min : hS₂.isHermitian.isSymm.minEigenvalue = 1 :=
    minEigenvalue_diagonal_fin_two (by norm_num) hS₂.isHermitian.isSymm
  have hS₁_eq : hS₁.posDef_one_add.spectralCond = 1 + hS₁.isHermitian.isSymm.maxEigenvalue :=
    hS₁.spectralCond_one_add_eq_iff.mpr (by simp [S₁, det_diagonal, Fin.prod_univ_two])
  have hS₂_val : hS₂.posDef_one_add.spectralCond = 2 := by
    rw [PosDef.spectralCond_def,
      isSymm_maxEigenvalue_congr _ (isSymm_one.add hS₂.isHermitian.isSymm) rfl,
      isSymm_minEigenvalue_congr _ (isSymm_one.add hS₂.isHermitian.isSymm) rfl,
      hS₂.isHermitian.isSymm.maxEigenvalue_one_add,
      hS₂.isHermitian.isSymm.minEigenvalue_one_add, hS₂_max, hS₂_min]
    norm_num
  refine ⟨S₁, S₂, hS₁, hS₂, hS₁_eq, ?_, ?_, hS₂_val⟩
  · rw [hS₁_eq, hS₁_max]; norm_num
  · rw [hS₂_val, hS₂_max]; norm_num

end Witnesses

end Matrix
