module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Hessenberg
public import PaperLib.NumericalAnalysis.ModelReduction.Deim

import PaperLib.LinearAlgebra.Matrix.Woodbury
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Gappy POD Oblique Projection and Determinant-Based S-Optimal Sampling

Everson--Sirovich's (1995) Gappy Proper Orthogonal Decomposition (Gappy POD) replaces square
empirical interpolation with sketched Euclidean least-squares regression via `Matrix.pinv`,
inducing an unconditionally idempotent oblique projector
$\mathcal{P}_{M, Z} = M (Z^{\mathsf{T}} M)^+ Z^{\mathsf{T}}$ (`Matrix.gappyPodProj`). Coupled with
Shin--Xiu's (2016) determinant-based S-optimality score (`Matrix.sOptScore`) and greedy sensor
selection (`Matrix.sOptIndices`), this module establishes:

1. **Gappy POD projectors**: unconditional idempotence, unique minimum-norm least-squares
   optimality, full-sampled-rank Gram-inverse formula and exactness, right invertible basis-change
   invariance $\mathcal{P}_{Q R, Z} = \mathcal{P}_{Q, Z}$, and DEIM / coordinate-selection
   specializations.
2. **Pythagorean error decomposition and Kato--Szyld spectral bound**: aliasing defect
   `Matrix.gappyPodDefect`, normal equations, exact orthogonal splitting
   $\|b - \widetilde{b}_{Q, Z}(b)\|_2^2 = \|(I - Q Q^{\mathsf{T}}) b\|_2^2 + \|d_{Q, Z}(b)\|_2^2$
   (for all finite reduced dimensions including empty index types), coordinate-selection operator
   norm $\|\mathcal{P}_{Q, E_p}\|_2 = \|(E_p^{\mathsf{T}} Q)^+\|_2$, Szyld error bound, and
   QR-factored corollaries.
3. **Real Gram Hadamard equality and Shin--Xiu S-optimality**: column norms `Matrix.colNorm`,
   Hadamard's Gram inequality and spectral-log equality characterization, `Matrix.sOptScore` in
   $[0, 1]$ with column-scaling invariance and rank/orthogonality characterizations, and rank-one
   row-append Gram determinant updates.
4. **Greedy S-OPT sensor selection**: recursive Shin--Xiu / Lauzon greedy algorithm
   `Matrix.sOptIndicesPrefix` and `Matrix.sOptIndices`, unconditional distinctness, and inductive
   full column rank and strict positivity of `Matrix.sOptScore` across square and oversampled steps.
5. **Concrete `[Nontrivial]` witnesses**: `Fin 2`, `Fin 3`, and `Fin 4` witnesses for
   $0 < \mathcal{S}(A) < 1$, $\mathcal{S}(A) = 1$ on non-unit orthogonal columns,
   $\mathcal{S}(A) = 0$ on nonzero dependent columns, and oversampled Gappy POD ($n = 3$, $p = 2$,
   $N = 4$) with nonzero aliasing defect satisfying the Pythagorean identity.

## Main declarations

- Projectors & invariance: `Matrix.gappyPodCoeff`, `Matrix.gappyPodProj`, `Matrix.gappyPodApprox`,
  `Matrix.gappyPodProj_mul_self`, `Matrix.isLeastSquaresSol_gappyPodCoeff`,
  `Matrix.norm_gappyPodCoeff_le_of_isLeastSquaresSol`,
  `Matrix.norm_eq_norm_gappyPodCoeff_iff_eq`, `Matrix.existsUnique_isLeastSquaresSol_gappyPodCoeff`,
  `Matrix.eq_gappyPodCoeff_of_isLeastSquaresSol`,
  `Matrix.gappyPodCoeff_eq_inv_gram_of_mulVec_injective`, `Matrix.gappyPodProj_mul_isUnit_right`,
  `Matrix.gappyPodProj_eq_deimProj_of_isUnit`, `Matrix.gappyPodProj_deimSelectionMatrix_self`.
- Error & spectral bounds: `Matrix.gappyPodDefect`, `Matrix.normal_eq_gappyPodDefect`,
  `Matrix.qNormSq_one_sub_gappyPodApprox_eq`, `Matrix.norm_sub_gappyPodApprox_sq_eq`,
  `Matrix.qOpNorm_one_gappyPodProj_eq_pinv`, `Matrix.l2_opNorm_gappyPodProj_eq_pinv`,
  `Matrix.qNorm_one_sub_gappyPodApprox_le`, `Matrix.norm_sub_gappyPodApprox_le`,
  `Matrix.norm_sub_gappyPodApprox_mul_isUnit_sq_eq`,
  `Matrix.norm_sub_gappyPodApprox_mul_isUnit_le`.
- Gram Hadamard & S-optimality: `Matrix.colNorm`, `Matrix.det_transpose_mul_self_nonneg`,
  `Matrix.det_transpose_mul_self_le_prod_colNorm_sq`,
  `Matrix.det_transpose_mul_self_eq_prod_colNorm_sq_iff`, `Matrix.sOptScore`,
  `Matrix.sOptScore_mul_diagonal`, `Matrix.sOptScore_eq_zero_iff`, `Matrix.sOptScore_pos_iff`,
  `Matrix.sOptScore_eq_one_iff_pairwise_orthogonal`, `Matrix.det_transpose_mul_self_add_vecMulVec`,
  `Matrix.transpose_mul_self_deimSelectionMatrix_snoc`.
- Greedy S-OPT & witnesses: `Matrix.sOptAvail`, `Matrix.sOptGreedyStep`, `Matrix.sOptIndicesPrefix`,
  `Matrix.sOptIndices`, `Matrix.sOptIndices_injective`,
  `Matrix.linearIndependent_sOptIndicesPrefix`,
  `Matrix.sOptScore_sOptIndicesPrefix_pos`, `Matrix.linearIndependent_sOptIndices`,
  `Matrix.mulVec_injective_sOptIndices`, `Matrix.sOptScore_sOptIndices_pos`,
  `Matrix.sOptScore_strict_between_witness_fin_two`,
  `Matrix.sOptScore_eq_one_nonunit_witness_fin_two`, `Matrix.sOptScore_eq_zero_witness_fin_two`,
  `Matrix.gappyPod_oversampled_pythagorean_witness`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Matrix

/-! ### 1. Gappy POD Sketched Least-Squares Coefficients and Oblique Projectors -/

section GappyPodDefs
variable {ι κ ℓ : Type*} [Fintype ι] [Fintype κ] [Fintype ℓ]

/-- Gappy POD reduced coefficient vector
$\widehat{x}_{M, Z}(b) = (Z^{\mathsf{T}} M)^+ Z^{\mathsf{T}} b$. -/
noncomputable def gappyPodCoeff (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) : κ → ℝ :=
  (Zᵀ * M).pinv *ᵥ (Zᵀ *ᵥ b)

/-- Unfolded definition of `Matrix.gappyPodCoeff`. -/
theorem gappyPodCoeff_def (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    gappyPodCoeff M Z b = (Zᵀ * M).pinv *ᵥ (Zᵀ *ᵥ b) := by rfl

@[simp, grind =] theorem gappyPodCoeff_zero_right (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) :
    gappyPodCoeff M Z 0 = 0 := by rw [gappyPodCoeff_def, mulVec_zero, mulVec_zero]

/-- Additivity of `Matrix.gappyPodCoeff` in the target vector `b`. -/
theorem gappyPodCoeff_add (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b₁ b₂ : ι → ℝ) :
    gappyPodCoeff M Z (b₁ + b₂) = gappyPodCoeff M Z b₁ + gappyPodCoeff M Z b₂ := by
  rw [gappyPodCoeff_def, gappyPodCoeff_def, gappyPodCoeff_def, mulVec_add, mulVec_add]

/-- Scalar homogeneity of `Matrix.gappyPodCoeff` in the target vector `b`. -/
theorem gappyPodCoeff_smul (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (c : ℝ) (b : ι → ℝ) :
    gappyPodCoeff M Z (c • b) = c • gappyPodCoeff M Z b := by
  rw [gappyPodCoeff_def, gappyPodCoeff_def, mulVec_smul, mulVec_smul]

/-- Gappy POD oblique projector $\mathcal{P}_{M, Z} = M (Z^{\mathsf{T}} M)^+ Z^{\mathsf{T}}$. -/
noncomputable def gappyPodProj (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) : Matrix ι ι ℝ :=
  M * (Zᵀ * M).pinv * Zᵀ

/-- Unfolded definition of `Matrix.gappyPodProj`. -/
theorem gappyPodProj_def (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) :
    gappyPodProj M Z = M * (Zᵀ * M).pinv * Zᵀ := by rfl

@[simp, grind =] theorem gappyPodProj_zero_left (Z : Matrix ι ℓ ℝ) :
    gappyPodProj (0 : Matrix ι κ ℝ) Z = 0 := by
  rw [gappyPodProj_def, Matrix.mul_zero, pinv_zero, Matrix.mul_zero, Matrix.zero_mul]

@[simp, grind =] theorem gappyPodProj_zero_right (M : Matrix ι κ ℝ) :
    gappyPodProj M (0 : Matrix ι ℓ ℝ) = 0 := by
  rw [gappyPodProj_def, transpose_zero, Matrix.mul_zero]

/-- Gappy POD reconstruction $\widetilde{b}_{M, Z}(b) = M \widehat{x}_{M, Z}(b)$ of `b : ι → ℝ`. -/
noncomputable def gappyPodApprox (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) : ι → ℝ :=
  M *ᵥ gappyPodCoeff M Z b

/-- Unfolded definition of `Matrix.gappyPodApprox`. -/
theorem gappyPodApprox_def (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    gappyPodApprox M Z b = M *ᵥ gappyPodCoeff M Z b := by rfl

/-- Action identity: `gappyPodApprox M Z b = gappyPodProj M Z *ᵥ b`. -/
theorem gappyPodApprox_eq_gappyPodProj_mulVec (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    gappyPodApprox M Z b = gappyPodProj M Z *ᵥ b := by
  rw [gappyPodApprox_def, gappyPodCoeff_def, gappyPodProj_def, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc]

@[simp, grind =] theorem gappyPodApprox_zero_right (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) :
    gappyPodApprox M Z 0 = 0 := by rw [gappyPodApprox_def, gappyPodCoeff_zero_right, mulVec_zero]

/-- Additivity of `Matrix.gappyPodApprox` in the target vector `b`. -/
theorem gappyPodApprox_add (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b₁ b₂ : ι → ℝ) :
    gappyPodApprox M Z (b₁ + b₂) = gappyPodApprox M Z b₁ + gappyPodApprox M Z b₂ := by
  rw [gappyPodApprox_def, gappyPodCoeff_add, mulVec_add, ← gappyPodApprox_def,
    ← gappyPodApprox_def]

/-- Scalar homogeneity of `Matrix.gappyPodApprox` in the target vector `b`. -/
theorem gappyPodApprox_smul (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (c : ℝ) (b : ι → ℝ) :
    gappyPodApprox M Z (c • b) = c • gappyPodApprox M Z b := by
  rw [gappyPodApprox_def, gappyPodCoeff_smul, mulVec_smul, ← gappyPodApprox_def]

/-- **Unconditional idempotence of the Gappy POD projector** via the second Penrose equation. -/
@[simp, grind =] theorem gappyPodProj_mul_self (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) :
    gappyPodProj M Z * gappyPodProj M Z = gappyPodProj M Z := by
  calc gappyPodProj M Z * gappyPodProj M Z
      = M * ((Zᵀ * M).pinv * (Zᵀ * M) * (Zᵀ * M).pinv) * Zᵀ := by
          simp only [gappyPodProj_def, Matrix.mul_assoc]
    _ = gappyPodProj M Z := by rw [pinv_mul_self_mul_pinv, gappyPodProj_def]

/-- Full-sampled-rank exactness on reduced coordinates when `(Zᵀ * M).mulVec` is injective. -/
theorem gappyPodCoeff_mulVec_self {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZM : Function.Injective (Zᵀ * M).mulVec) (a : κ → ℝ) :
    gappyPodCoeff M Z (M *ᵥ a) = a := by
  classical
  rw [gappyPodCoeff_def, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc,
    pinv_mul_self_of_mulVec_injective hZM, one_mulVec]

/-- **Full-sampled-rank basis exactness**: `gappyPodProj M Z * M = M` when `(Zᵀ * M).mulVec` is
injective. -/
theorem gappyPodProj_mul_left {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZM : Function.Injective (Zᵀ * M).mulVec) : gappyPodProj M Z * M = M := by
  classical
  calc gappyPodProj M Z * M
      = M * ((Zᵀ * M).pinv * (Zᵀ * M)) := by simp only [gappyPodProj_def, Matrix.mul_assoc]
    _ = M := by rw [pinv_mul_self_of_mulVec_injective hZM, Matrix.mul_one]

/-- Full-sampled-rank exactness on $\mathrm{ran}(M)$ when `(Zᵀ * M).mulVec` is injective. -/
theorem gappyPodApprox_mulVec_self {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZM : Function.Injective (Zᵀ * M).mulVec) (a : κ → ℝ) :
    gappyPodApprox M Z (M *ᵥ a) = M *ᵥ a := by
  rw [gappyPodApprox_def, gappyPodCoeff_mulVec_self hZM]
end GappyPodDefs

section GappyPodLeastSquaresAndBasis
variable {ι κ ℓ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [Fintype ℓ]

/-- `WithLp.toLp 2 (gappyPodCoeff M Z b)` is a least-squares minimizer for `Zᵀ * M` and
`WithLp.toLp 2 (Zᵀ *ᵥ b)`. -/
theorem isLeastSquaresSol_gappyPodCoeff (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    (Zᵀ * M).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ b))
      (WithLp.toLp 2 (gappyPodCoeff M Z b)) := by
  classical
  have heq : WithLp.toLp 2 (gappyPodCoeff M Z b) =
      (Zᵀ * M).pinv.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ b)) := WithLp.ofLp_injective 2 rfl
  rw [heq]; exact isLeastSquaresSol_pinv (Zᵀ * M) (WithLp.toLp 2 (Zᵀ *ᵥ b))

/-- `WithLp.toLp 2 (gappyPodCoeff M Z b)` has minimum Euclidean norm among all least-squares
minimizers for `Zᵀ * M` and `WithLp.toLp 2 (Zᵀ *ᵥ b)`. -/
theorem norm_gappyPodCoeff_le_of_isLeastSquaresSol {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    {b : ι → ℝ} {x : EuclideanSpace ℝ κ}
    (hx : (Zᵀ * M).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ b)) x) :
    ‖WithLp.toLp 2 (gappyPodCoeff M Z b)‖ ≤ ‖x‖ := by
  classical
  have heq : WithLp.toLp 2 (gappyPodCoeff M Z b) =
      (Zᵀ * M).pinv.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ b)) := WithLp.ofLp_injective 2 rfl
  rw [heq]; exact norm_pinv_toEuclideanLin_le hx

/-- Among sketched least-squares minimizers for `Zᵀ * M` and `WithLp.toLp 2 (Zᵀ *ᵥ b)`, Euclidean
norm equality with `WithLp.toLp 2 (gappyPodCoeff M Z b)` holds iff `x` equals it. -/
theorem norm_eq_norm_gappyPodCoeff_iff_eq {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    {b : ι → ℝ} {x : EuclideanSpace ℝ κ}
    (hx : (Zᵀ * M).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ b)) x) :
    ‖x‖ = ‖WithLp.toLp 2 (gappyPodCoeff M Z b)‖ ↔ x = WithLp.toLp 2 (gappyPodCoeff M Z b) := by
  classical
  have heq : WithLp.toLp 2 (gappyPodCoeff M Z b) =
      (Zᵀ * M).pinv.toEuclideanLin (WithLp.toLp 2 (Zᵀ *ᵥ b)) := WithLp.ofLp_injective 2 rfl
  rw [heq]; exact norm_eq_norm_pinv_iff_eq hx

/-- **Unique minimum-norm sketched least-squares optimality**: without any rank assumption on `M`
or `Z`, `WithLp.toLp 2 (gappyPodCoeff M Z b)` is the unique least-squares minimizer of minimal
Euclidean norm for `Zᵀ * M` and `WithLp.toLp 2 (Zᵀ *ᵥ b)`. -/
theorem existsUnique_isLeastSquaresSol_gappyPodCoeff (M : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ)
    (b : ι → ℝ) :
    ∃! x : EuclideanSpace ℝ κ,
      (Zᵀ * M).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ b)) x ∧
        ∀ y : EuclideanSpace ℝ κ,
          (Zᵀ * M).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ b)) y → ‖x‖ ≤ ‖y‖ := by
  refine ⟨WithLp.toLp 2 (gappyPodCoeff M Z b),
    ⟨isLeastSquaresSol_gappyPodCoeff M Z b,
      fun _ hy ↦ norm_gappyPodCoeff_le_of_isLeastSquaresSol hy⟩, ?_⟩
  rintro x ⟨hx, hmin⟩
  exact (norm_eq_norm_gappyPodCoeff_iff_eq hx).mp
    (le_antisymm (hmin _ (isLeastSquaresSol_gappyPodCoeff M Z b))
      (norm_gappyPodCoeff_le_of_isLeastSquaresSol hx))

/-- Uniqueness of the Gappy POD least-squares minimizer when `(Zᵀ * M).mulVec` is injective. -/
theorem eq_gappyPodCoeff_of_isLeastSquaresSol {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZM : Function.Injective (Zᵀ * M).mulVec) {b : ι → ℝ} {x : EuclideanSpace ℝ κ}
    (hx : (Zᵀ * M).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ b)) x) :
    x = WithLp.toLp 2 (gappyPodCoeff M Z b) := by
  classical
  have h1 := isLeastSquaresSol_iff_toEuclideanLin_eq.mp hx
  have h2 := isLeastSquaresSol_iff_toEuclideanLin_eq.mp (isLeastSquaresSol_gappyPodCoeff M Z b)
  exact WithLp.ofLp_injective 2 (hZM (congrArg WithLp.ofLp (h1.trans h2.symm)))

/-- **Full-column-rank Gram-inverse formula for `Matrix.gappyPodCoeff`**: when `(Zᵀ * M).mulVec` is
injective, `gappyPodCoeff M Z b = (((Zᵀ * M)ᵀ * (Zᵀ * M))⁻¹ * (Zᵀ * M)ᵀ) *ᵥ (Zᵀ *ᵥ b)`. -/
theorem gappyPodCoeff_eq_inv_gram_of_mulVec_injective {M : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZM : Function.Injective (Zᵀ * M).mulVec) (b : ι → ℝ) :
    gappyPodCoeff M Z b = (((Zᵀ * M)ᵀ * (Zᵀ * M))⁻¹ * (Zᵀ * M)ᵀ) *ᵥ (Zᵀ *ᵥ b) := by
  rw [gappyPodCoeff_def, pinv_eq_of_mulVec_injective hZM, conjTranspose_eq_transpose_of_trivial]

private lemma pinv_mul_isUnit_right {A : Matrix ℓ κ ℝ} {R : Matrix κ κ ℝ}
    (hA : Function.Injective A.mulVec) (hR : IsUnit R) : (A * R).pinv = R⁻¹ * A.pinv := by
  have hApA : A.pinv * A = 1 := pinv_mul_self_of_mulVec_injective hA
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  have hAG : (A * R) * (R⁻¹ * A.pinv) = A * A.pinv := by
    calc (A * R) * (R⁻¹ * A.pinv) = A * (R * R⁻¹) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A * A.pinv := by rw [R.mul_nonsing_inv hRdet, Matrix.mul_one]
  have hGA : (R⁻¹ * A.pinv) * (A * R) = 1 := by
    calc (R⁻¹ * A.pinv) * (A * R) = R⁻¹ * (A.pinv * A) * R := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hApA, Matrix.mul_one, R.nonsing_inv_mul hRdet]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr
    ⟨?_, ?_, hAG ▸ isHermitian_mul_pinv A, hGA ▸ isHermitian_one⟩
  · rw [hAG, ← Matrix.mul_assoc, mul_pinv_mul_self]
  · rw [hGA, Matrix.one_mul]

/-- **Right invertible basis-change invariance of `Matrix.gappyPodProj`**. -/
theorem gappyPodProj_mul_isUnit_right {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ} {R : Matrix κ κ ℝ}
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) (hR : IsUnit R) :
    gappyPodProj (Q * R) Z = gappyPodProj Q Z := by
  have hRdet : IsUnit R.det := (isUnit_iff_isUnit_det R).mp hR
  rw [gappyPodProj_def, gappyPodProj_def, ← Matrix.mul_assoc Zᵀ Q R,
    pinv_mul_isUnit_right hZQ hR]
  calc Q * R * (R⁻¹ * (Zᵀ * Q).pinv) * Zᵀ
      = Q * (R * R⁻¹) * (Zᵀ * Q).pinv * Zᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * (Zᵀ * Q).pinv * Zᵀ := by rw [R.mul_nonsing_inv hRdet, Matrix.mul_one]

/-- **Right invertible basis-change invariance of `Matrix.gappyPodApprox`**. -/
theorem gappyPodApprox_mul_isUnit_right {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ} {R : Matrix κ κ ℝ}
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) (hR : IsUnit R) (b : ι → ℝ) :
    gappyPodApprox (Q * R) Z b = gappyPodApprox Q Z b := by
  rw [gappyPodApprox_eq_gappyPodProj_mulVec, gappyPodApprox_eq_gappyPodProj_mulVec,
    gappyPodProj_mul_isUnit_right hZQ hR]
end GappyPodLeastSquaresAndBasis

section GappyPodSpecializations
variable {ι κ ℓ : Type*} [Fintype ι] [Fintype κ] [Fintype ℓ]

/-- Square nonsingular specialization: `gappyPodProj M Z = deimProj M Z` when `IsUnit (Zᵀ * M)`. -/
theorem gappyPodProj_eq_deimProj_of_isUnit [DecidableEq κ] {M Z : Matrix ι κ ℝ}
    (hZM : IsUnit (Zᵀ * M)) : gappyPodProj M Z = deimProj M Z := by
  rw [gappyPodProj_def, deimProj_def, IsUnit.pinv_eq_inv hZM]

/-- Coordinate-selection self-projection: for injective `p : ℓ → ι`,
`gappyPodProj (deimSelectionMatrix p) (deimSelectionMatrix p)` equals the diagonal mask
`deimSelectionMatrix p * (deimSelectionMatrix p)ᵀ`. -/
theorem gappyPodProj_deimSelectionMatrix_self [DecidableEq ι] {p : ℓ → ι}
    (hp : Function.Injective p) :
    gappyPodProj (deimSelectionMatrix p) (deimSelectionMatrix p) =
      deimSelectionMatrix p * (deimSelectionMatrix p)ᵀ := by
  classical
  rw [gappyPodProj_def, deimSelectionMatrix_transpose_mul_self hp, pinv_one, Matrix.mul_one]
end GappyPodSpecializations

/-! ### 2. Exact Pythagorean Error Decomposition and Kato--Szyld Spectral Bound -/

section GappyPodError
variable {ι κ ℓ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype ℓ]

/-- Gappy POD aliasing defect vector
$d_{Q, Z}(b) = (Z^{\mathsf{T}} Q)^+ Z^{\mathsf{T}} (I - Q Q^{\mathsf{T}}) b$. -/
noncomputable def gappyPodDefect (Q : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) : κ → ℝ :=
  (Zᵀ * Q).pinv *ᵥ (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b))

/-- Unfolded definition of `Matrix.gappyPodDefect`. -/
theorem gappyPodDefect_def (Q : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    gappyPodDefect Q Z b = (Zᵀ * Q).pinv *ᵥ (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b)) := by rfl

/-- `Matrix.gappyPodDefect Q Z b` equals `Matrix.gappyPodCoeff Q Z ((1 - Q * Qᵀ) *ᵥ b)`. -/
theorem gappyPodDefect_eq_gappyPodCoeff (Q : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    gappyPodDefect Q Z b = gappyPodCoeff Q Z ((1 - Q * Qᵀ) *ᵥ b) := by rfl

/-- **Normal equations for `Matrix.gappyPodDefect`**. -/
theorem normal_eq_gappyPodDefect (Q : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ) (b : ι → ℝ) :
    ((Zᵀ * Q)ᵀ * (Zᵀ * Q)) *ᵥ gappyPodDefect Q Z b =
      (Zᵀ * Q)ᵀ *ᵥ (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b)) := by
  simpa only [gappyPodDefect_def, conjTranspose_eq_transpose_of_trivial] using
    conjTranspose_mul_self_mulVec_pinv (Zᵀ * Q) (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b))

/-- `WithLp.toLp 2 (gappyPodDefect Q Z b)` solves the sketched residual least-squares problem. -/
theorem isLeastSquaresSol_gappyPodDefect [DecidableEq κ] (Q : Matrix ι κ ℝ) (Z : Matrix ι ℓ ℝ)
    (b : ι → ℝ) :
    (Zᵀ * Q).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b)))
      (WithLp.toLp 2 (gappyPodDefect Q Z b)) :=
  isLeastSquaresSol_gappyPodCoeff Q Z ((1 - Q * Qᵀ) *ᵥ b)

/-- Unique least-squares characterization of `Matrix.gappyPodDefect` under full sampled rank. -/
theorem isLeastSquaresSol_iff_eq_gappyPodDefect [DecidableEq κ] {Q : Matrix ι κ ℝ}
    {Z : Matrix ι ℓ ℝ} (hZQ : Function.Injective (Zᵀ * Q).mulVec) (b : ι → ℝ)
    (x : EuclideanSpace ℝ κ) :
    (Zᵀ * Q).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b))) x ↔
      x = WithLp.toLp 2 (gappyPodDefect Q Z b) :=
  ⟨eq_gappyPodCoeff_of_isLeastSquaresSol hZQ, fun hx ↦ hx ▸ isLeastSquaresSol_gappyPodDefect Q Z b⟩

/-- Unique existence of the least-squares minimizer `WithLp.toLp 2 (gappyPodDefect Q Z b)`. -/
theorem existsUnique_isLeastSquaresSol_gappyPodDefect [DecidableEq κ] {Q : Matrix ι κ ℝ}
    {Z : Matrix ι ℓ ℝ} (hZQ : Function.Injective (Zᵀ * Q).mulVec) (b : ι → ℝ) :
    ∃! x : EuclideanSpace ℝ κ,
      (Zᵀ * Q).IsLeastSquaresSol (WithLp.toLp 2 (Zᵀ *ᵥ ((1 - Q * Qᵀ) *ᵥ b))) x :=
  ⟨WithLp.toLp 2 (gappyPodDefect Q Z b), isLeastSquaresSol_gappyPodDefect Q Z b,
    fun _ hx ↦ eq_gappyPodCoeff_of_isLeastSquaresSol hZQ hx⟩

/-- Exact reduced-coordinate defect splitting:
`gappyPodCoeff Q Z b = Qᵀ *ᵥ b + gappyPodDefect Q Z b`. -/
theorem gappyPodCoeff_eq_add_gappyPodDefect {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) (b : ι → ℝ) :
    gappyPodCoeff Q Z b = Qᵀ *ᵥ b + gappyPodDefect Q Z b := by
  have hb : b = Q *ᵥ (Qᵀ *ᵥ b) + (1 - Q * Qᵀ) *ᵥ b := by
    rw [sub_mulVec, one_mulVec, mulVec_mulVec, add_sub_cancel]
  conv_lhs => rw [hb]
  rw [gappyPodCoeff_add, gappyPodCoeff_mulVec_self hZQ, ← gappyPodDefect_eq_gappyPodCoeff]

/-- Exact state-space residual splitting when `(Zᵀ * Q).mulVec` is injective. -/
theorem sub_gappyPodApprox_eq_sub_mulVec_gappyPodDefect {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) (b : ι → ℝ) :
    b - gappyPodApprox Q Z b = (1 - Q * Qᵀ) *ᵥ b - Q *ᵥ gappyPodDefect Q Z b := by
  rw [gappyPodApprox_def, gappyPodCoeff_eq_add_gappyPodDefect hZQ, mulVec_add, sub_mulVec,
    one_mulVec, mulVec_mulVec]; abel

/-- Complementary residual factorization:
`(1 - gappyPodProj Q Z) * (1 - Q * Qᵀ) = 1 - gappyPodProj Q Z`. -/
theorem one_sub_gappyPodProj_mul_one_sub_mul_transpose {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) :
    (1 - gappyPodProj Q Z) * (1 - Q * Qᵀ) = 1 - gappyPodProj Q Z := by
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc,
    gappyPodProj_mul_left hZQ, sub_self, sub_zero]

/-- Residual action through `1 - gappyPodProj Q Z` on `(1 - Q * Qᵀ) *ᵥ b`. -/
theorem sub_gappyPodApprox_eq_one_sub_gappyPodProj_mulVec {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) (b : ι → ℝ) :
    b - gappyPodApprox Q Z b = (1 - gappyPodProj Q Z) *ᵥ ((1 - Q * Qᵀ) *ᵥ b) := by
  rw [mulVec_mulVec, one_sub_gappyPodProj_mul_one_sub_mul_transpose hZQ, sub_mulVec, one_mulVec,
    gappyPodApprox_eq_gappyPodProj_mulVec]

/-- **Exact Pythagorean Gappy POD error identity (`qNormSq` form)**, valid for all finite `κ`. -/
theorem qNormSq_one_sub_gappyPodApprox_eq [DecidableEq κ] {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) (hZQ : Function.Injective (Zᵀ * Q).mulVec)
    (b : ι → ℝ) :
    qNormSq (1 : Matrix ι ι ℝ) (b - gappyPodApprox Q Z b) =
      qNormSq (1 : Matrix ι ι ℝ) ((1 - Q * Qᵀ) *ᵥ b) +
        dotProduct (gappyPodDefect Q Z b) (gappyPodDefect Q Z b) := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.mul_one] using (isQOrthonormal_def (1 : Matrix ι ι ℝ) Q).mp hQ
  have horth : qInner (1 : Matrix ι ι ℝ) ((1 - Q * Qᵀ) *ᵥ b)
      (Q *ᵥ gappyPodDefect Q Z b) = 0 := by
    have hQt_res : Qᵀ * (1 - Q * Qᵀ) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul, sub_self]
    rw [qInner_one, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hQt_res, zero_mulVec,
      zero_dotProduct]
  rw [sub_gappyPodApprox_eq_sub_mulVec_gappyPodDefect hZQ, qNormSq_sub isSymm_one, horth,
    mul_zero, sub_zero, hQ.qNormSq_mulVec]

private lemma norm_toLp_sq_eq_dotProduct {α : Type*} [Fintype α] (v : α → ℝ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]

/-- **Exact Pythagorean Gappy POD error identity (`EuclideanSpace` form)**, valid for all finite
`κ`. -/
theorem norm_sub_gappyPodApprox_sq_eq [DecidableEq κ] {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ}
    (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) (hZQ : Function.Injective (Zᵀ * Q).mulVec)
    (b : ι → ℝ) :
    ‖WithLp.toLp 2 (b - gappyPodApprox Q Z b)‖ ^ 2 =
      ‖WithLp.toLp 2 ((1 - Q * Qᵀ) *ᵥ b)‖ ^ 2 +
        ‖WithLp.toLp 2 (gappyPodDefect Q Z b)‖ ^ 2 := by
  simp only [norm_toLp_sq_eq_dotProduct]
  simpa only [qNormSq_one] using qNormSq_one_sub_gappyPodApprox_eq hQ hZQ b

/-- **Coordinate-selection projector norm identity (`qOpNorm` form)**. -/
theorem qOpNorm_one_gappyPodProj_eq_pinv [DecidableEq κ] [DecidableEq ℓ] {Q : Matrix ι κ ℝ}
    (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) {p : ℓ → ι} (hp : Function.Injective p) :
    qOpNorm (1 : Matrix ι ι ℝ) (gappyPodProj Q (deimSelectionMatrix p)) =
      qOpNormFromTo (1 : Matrix ℓ ℓ ℝ) (1 : Matrix κ κ ℝ)
        ((deimSelectionMatrix p)ᵀ * Q).pinv := by
  let E : Matrix ι ℓ ℝ := deimSelectionMatrix p
  let A : Matrix κ ℓ ℝ := (Eᵀ * Q).pinv
  have hpt : ∀ x : ι → ℝ, qNorm (1 : Matrix ι ι ℝ) (gappyPodProj Q E *ᵥ x) =
      qNorm (1 : Matrix κ κ ℝ) ((A * Eᵀ) *ᵥ x) := fun x ↦ by
    rw [gappyPodProj_def, Matrix.mul_assoc, ← mulVec_mulVec, hQ.qNorm_mulVec, qNorm_def,
      qNormSq_one]
  have hred : qOpNorm (1 : Matrix ι ι ℝ) (gappyPodProj Q E) =
      qOpNormFromTo (1 : Matrix ι ι ℝ) (1 : Matrix κ κ ℝ) (A * Eᵀ) := by
    rw [qOpNorm_def, qOpNormFromTo_def, qOpNormFromTo_def]; simp_rw [hpt]
  rw [hred]
  refine le_antisymm ?_ ?_
  · refine qOpNormFromTo_le_of_forall_le (qOpNormFromTo_nonneg _ _ A) fun x ↦ ?_
    rw [← mulVec_mulVec]
    have hEx : qNorm (1 : Matrix ℓ ℓ ℝ) (Eᵀ *ᵥ x) ≤ qNorm (1 : Matrix ι ι ℝ) x := by
      rw [qNorm_def, qNorm_def, qNormSq_one, qNormSq_one]
      exact Real.sqrt_le_sqrt (deimSelectionMatrix_dotProduct_le hp x)
    exact (qNorm_mulVec_le_qOpNormFromTo PosDef.one PosDef.one.posSemidef A (Eᵀ *ᵥ x)).trans
      (mul_le_mul_of_nonneg_left hEx (qOpNormFromTo_nonneg _ _ A))
  · refine qOpNormFromTo_le_of_forall_le (qOpNormFromTo_nonneg _ _ (A * Eᵀ)) fun y ↦ ?_
    have hEtE : Eᵀ * E = 1 := deimSelectionMatrix_transpose_mul_self hp
    have hEq : (A * Eᵀ) *ᵥ (E *ᵥ y) = A *ᵥ y := by
      rw [mulVec_mulVec, Matrix.mul_assoc, hEtE, Matrix.mul_one]
    have hnorm : qNorm (1 : Matrix ι ι ℝ) (E *ᵥ y) = qNorm (1 : Matrix ℓ ℓ ℝ) y := by
      rw [qNorm_def, qNorm_def, qNormSq_one, qNormSq_one, dotProduct_mulVec, ← mulVec_transpose,
        mulVec_mulVec, hEtE, one_mulVec]
    rw [← hEq, ← hnorm]
    exact qNorm_mulVec_le_qOpNormFromTo PosDef.one PosDef.one.posSemidef (A * Eᵀ) (E *ᵥ y)

private lemma qOpNormFromTo_one_eq_l2_opNorm {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (B : Matrix m n ℝ) :
    qOpNormFromTo (1 : Matrix n n ℝ) (1 : Matrix m m ℝ) B = ‖B‖ := by
  refine le_antisymm ?_ ?_
  · refine qOpNormFromTo_le_of_forall_le (norm_nonneg B) fun x ↦ ?_
    rw [qNorm_eq_weightedNorm, qNorm_eq_weightedNorm, weightedNorm_one, weightedNorm_one]
    exact norm_toEuclideanLin_le B (WithLp.toLp 2 x)
  · refine l2_opNorm_le_of_forall_norm_toEuclideanLin_le (qOpNormFromTo_nonneg _ _ B) fun y ↦ ?_
    have h := qNorm_mulVec_le_qOpNormFromTo (PosDef.one (n := n) (R := ℝ))
      (PosDef.one (n := m) (R := ℝ)).posSemidef B y.ofLp
    rwa [qNorm_eq_weightedNorm, qNorm_eq_weightedNorm, weightedNorm_one, weightedNorm_one] at h

/-- **Coordinate-selection projector norm identity (`L2Operator` form)**:
`‖gappyPodProj Q (deimSelectionMatrix p)‖ = ‖((deimSelectionMatrix p)ᵀ * Q).pinv‖`. -/
theorem l2_opNorm_gappyPodProj_eq_pinv [DecidableEq κ] [DecidableEq ℓ] {Q : Matrix ι κ ℝ}
    (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) {p : ℓ → ι} (hp : Function.Injective p) :
    ‖gappyPodProj Q (deimSelectionMatrix p)‖ = ‖((deimSelectionMatrix p)ᵀ * Q).pinv‖ := by
  rw [← qOpNormFromTo_one_eq_l2_opNorm, ← qOpNormFromTo_one_eq_l2_opNorm, ← qOpNorm_def,
    qOpNorm_one_gappyPodProj_eq_pinv hQ hp]

private lemma gappyPodProj_ne_zero_of_isQOrthonormal [DecidableEq κ] [Nonempty κ]
    {Q : Matrix ι κ ℝ} {Z : Matrix ι ℓ ℝ} (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q)
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) : gappyPodProj Q Z ≠ 0 := by
  intro h0
  have hQ0 : Q = 0 := by
    have h := gappyPodProj_mul_left hZQ; rw [h0, Matrix.zero_mul] at h; exact h.symm
  have h10 : (0 : Matrix κ κ ℝ) = 1 := by
    simpa only [hQ0, transpose_zero, Matrix.zero_mul] using
      (isQOrthonormal_def (1 : Matrix ι ι ℝ) Q).mp hQ
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  exact (zero_ne_one (α := ℝ)) (by simpa using congrFun (congrFun h10 k₀) k₀)

/-- **Kato--Szyld spectral error bound for Gappy POD (`qNorm` form)**. -/
theorem qNorm_one_sub_gappyPodApprox_le [DecidableEq κ] [DecidableEq ℓ] [Nonempty κ]
    {Q : Matrix ι κ ℝ} (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) {p : ℓ → ι}
    (hp : Function.Injective p)
    (hZQ : Function.Injective ((deimSelectionMatrix p)ᵀ * Q).mulVec) (b : ι → ℝ) :
    qNorm (1 : Matrix ι ι ℝ) (b - gappyPodApprox Q (deimSelectionMatrix p) b) ≤
      qOpNormFromTo (1 : Matrix ℓ ℓ ℝ) (1 : Matrix κ κ ℝ)
        ((deimSelectionMatrix p)ᵀ * Q).pinv *
          qNorm (1 : Matrix ι ι ℝ) ((1 - Q * Qᵀ) *ᵥ b) := by
  let Z := deimSelectionMatrix p
  have hszyld : qOpNorm (1 : Matrix ι ι ℝ) (1 - gappyPodProj Q Z) ≤
      qOpNorm (1 : Matrix ι ι ℝ) (gappyPodProj Q Z) :=
    qOpNorm_one_sub_le_of_isIdempotentElem PosDef.one (gappyPodProj_mul_self Q Z)
      (gappyPodProj_ne_zero_of_isQOrthonormal hQ hZQ)
  rw [sub_gappyPodApprox_eq_one_sub_gappyPodProj_mulVec hZQ,
    ← qOpNorm_one_gappyPodProj_eq_pinv hQ hp]
  exact (qNorm_mulVec_le_qOpNorm PosDef.one (1 - gappyPodProj Q Z) _).trans
    (mul_le_mul_of_nonneg_right hszyld (qNorm_nonneg _ _))

/-- **Kato--Szyld spectral error bound for Gappy POD (`EuclideanSpace` form)**. -/
theorem norm_sub_gappyPodApprox_le [DecidableEq κ] [DecidableEq ℓ] [Nonempty κ]
    {Q : Matrix ι κ ℝ} (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) {p : ℓ → ι}
    (hp : Function.Injective p)
    (hZQ : Function.Injective ((deimSelectionMatrix p)ᵀ * Q).mulVec) (b : ι → ℝ) :
    ‖WithLp.toLp 2 (b - gappyPodApprox Q (deimSelectionMatrix p) b)‖ ≤
      ‖((deimSelectionMatrix p)ᵀ * Q).pinv‖ *
        ‖WithLp.toLp 2 ((1 - Q * Qᵀ) *ᵥ b)‖ := by
  have h := qNorm_one_sub_gappyPodApprox_le hQ hp hZQ b
  rwa [qNorm_eq_weightedNorm, qNorm_eq_weightedNorm, weightedNorm_one, weightedNorm_one,
    qOpNormFromTo_one_eq_l2_opNorm] at h

/-- **QR-factored Pythagorean Gappy POD error identity** for `M = Q * R` (`IsUnit R`). -/
theorem norm_sub_gappyPodApprox_mul_isUnit_sq_eq [DecidableEq κ] {M Q : Matrix ι κ ℝ}
    {R : Matrix κ κ ℝ} {Z : Matrix ι ℓ ℝ} (hM : M = Q * R)
    (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) (hR : IsUnit R)
    (hZQ : Function.Injective (Zᵀ * Q).mulVec) (b : ι → ℝ) :
    ‖WithLp.toLp 2 (b - gappyPodApprox M Z b)‖ ^ 2 =
      ‖WithLp.toLp 2 ((1 - Q * Qᵀ) *ᵥ b)‖ ^ 2 +
        ‖WithLp.toLp 2 (gappyPodDefect Q Z b)‖ ^ 2 := by
  rw [hM, gappyPodApprox_mul_isUnit_right hZQ hR, norm_sub_gappyPodApprox_sq_eq hQ hZQ]

/-- **QR-factored Kato--Szyld spectral error bound** for `M = Q * R` (`IsUnit R`). -/
theorem norm_sub_gappyPodApprox_mul_isUnit_le [DecidableEq κ] [DecidableEq ℓ] [Nonempty κ]
    {M Q : Matrix ι κ ℝ} {R : Matrix κ κ ℝ} (hM : M = Q * R)
    (hQ : IsQOrthonormal (1 : Matrix ι ι ℝ) Q) (hR : IsUnit R) {p : ℓ → ι}
    (hp : Function.Injective p)
    (hZQ : Function.Injective ((deimSelectionMatrix p)ᵀ * Q).mulVec) (b : ι → ℝ) :
    ‖WithLp.toLp 2 (b - gappyPodApprox M (deimSelectionMatrix p) b)‖ ≤
      ‖((deimSelectionMatrix p)ᵀ * Q).pinv‖ *
        ‖WithLp.toLp 2 ((1 - Q * Qᵀ) *ᵥ b)‖ := by
  rw [hM, gappyPodApprox_mul_isUnit_right hZQ hR]
  exact norm_sub_gappyPodApprox_le hQ hp hZQ b
end GappyPodError

/-! ### 3. Real Gram Hadamard Equality and Shin--Xiu Determinant S-Optimality -/

section ColNorm
variable {ι κ : Type*} [Fintype ι]

/-- Euclidean column norm $\nu_j(A) = \sqrt{A_{\cdot, j}^{\mathsf{T}} A_{\cdot, j}}$ of column
`j`. -/
noncomputable def colNorm (A : Matrix ι κ ℝ) (j : κ) : ℝ :=
  Real.sqrt (dotProduct (A.col j) (A.col j))

/-- Unfolded definition of `Matrix.colNorm`. -/
theorem colNorm_def (A : Matrix ι κ ℝ) (j : κ) :
    colNorm A j = Real.sqrt (dotProduct (A.col j) (A.col j)) := by rfl

/-- `Matrix.colNorm A j` equals `‖WithLp.toLp 2 (A.col j)‖`. -/
theorem colNorm_eq_norm_toLp (A : Matrix ι κ ℝ) (j : κ) :
    colNorm A j = ‖WithLp.toLp 2 (A.col j)‖ := by
  rw [colNorm_def, ← norm_toLp_sq_eq_dotProduct, Real.sqrt_sq (norm_nonneg _)]

/-- Nonnegativity of `Matrix.colNorm`. -/
theorem colNorm_nonneg (A : Matrix ι κ ℝ) (j : κ) : 0 ≤ colNorm A j := Real.sqrt_nonneg _

@[simp, grind =] theorem colNorm_sq (A : Matrix ι κ ℝ) (j : κ) :
    colNorm A j ^ 2 = dotProduct (A.col j) (A.col j) :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (A i j))

@[simp, grind =] theorem colNorm_zero (j : κ) : colNorm (0 : Matrix ι κ ℝ) j = 0 := by
  rw [colNorm_def, show (0 : Matrix ι κ ℝ).col j = 0 by ext; rfl, dotProduct_zero, Real.sqrt_zero]

@[simp, grind =] theorem colNorm_neg (A : Matrix ι κ ℝ) (j : κ) : colNorm (-A) j = colNorm A j := by
  rw [colNorm_eq_norm_toLp, colNorm_eq_norm_toLp]; exact norm_neg (WithLp.toLp 2 (A.col j))

/-- `Matrix.colNorm A j = 0` iff `A.col j = 0`. -/
@[simp, grind =] theorem colNorm_eq_zero_iff {A : Matrix ι κ ℝ} {j : κ} :
    colNorm A j = 0 ↔ A.col j = 0 := by
  rw [colNorm_eq_norm_toLp, norm_eq_zero]
  exact ⟨fun h ↦ congrArg WithLp.ofLp h, fun h ↦ WithLp.ofLp_injective 2 h⟩

/-- Strict positivity `0 < colNorm A j` iff `A.col j ≠ 0`. -/
theorem colNorm_pos_iff {A : Matrix ι κ ℝ} {j : κ} : 0 < colNorm A j ↔ A.col j ≠ 0 :=
  ⟨fun h h0 ↦ h.ne' (colNorm_eq_zero_iff.mpr h0),
    fun h ↦ lt_of_le_of_ne (colNorm_nonneg A j) fun h0 ↦ h (colNorm_eq_zero_iff.mp h0.symm)⟩

/-- Right column scaling by `Matrix.diagonal c` scales `colNorm` by `|c j|`. -/
theorem colNorm_mul_diagonal [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) (c : κ → ℝ) (j : κ) :
    colNorm (A * Matrix.diagonal c) j = |c j| * colNorm A j := by
  have hcol : (A * Matrix.diagonal c).col j = c j • A.col j := by
    ext i; simp [Matrix.mul_diagonal, mul_comm]
  rw [colNorm_eq_norm_toLp, colNorm_eq_norm_toLp, hcol,
    show WithLp.toLp 2 (c j • A.col j) = c j • WithLp.toLp 2 (A.col j) from rfl,
    norm_smul, Real.norm_eq_abs]

private lemma transpose_mul_self_eq_gram (A : Matrix ι κ ℝ) :
    Aᵀ * A = Matrix.gram ℝ (fun j : κ ↦ WithLp.toLp 2 (A.col j)) := by
  ext j₁ j₂; rw [Matrix.mul_apply, Matrix.gram_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Appending a sensor index `ℓ` via `Fin.snoc` updates the sampled Gram matrix by the rank-one
outer product `vecMulVec (U ℓ) (U ℓ)`. -/
theorem transpose_mul_self_deimSelectionMatrix_snoc [DecidableEq ι] {m : ℕ} (p_prev : Fin m → ι)
    (ℓ : ι) (U : Matrix ι κ ℝ) :
    ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ * U)ᵀ *
        ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ * U) =
      ((deimSelectionMatrix p_prev)ᵀ * U)ᵀ * ((deimSelectionMatrix p_prev)ᵀ * U) +
        vecMulVec (U ℓ) (U ℓ) := by
  ext j₁ j₂
  simp only [transpose_deimSelectionMatrix_mul, Matrix.add_apply, Matrix.mul_apply,
    transpose_apply, submatrix_apply, id_eq, vecMulVec_apply]
  rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
end ColNorm

section HadamardAndSOpt
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private lemma det_transpose_mul_self_ne_zero_iff (A : Matrix ι κ ℝ) :
    (Aᵀ * A).det ≠ 0 ↔ LinearIndependent ℝ A.col := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det,
    show Aᵀ * A = Aᴴ * A by rw [conjTranspose_eq_transpose_of_trivial],
    isUnit_conjTranspose_mul_self_iff_mulVec_injective, Matrix.mulVec_injective_iff]

/-- Nonnegativity of any real Gram determinant: `0 ≤ (Aᵀ * A).det`. -/
theorem det_transpose_mul_self_nonneg (A : Matrix ι κ ℝ) : 0 ≤ (Aᵀ * A).det := by
  simpa only [transpose_mul_self_eq_gram, RCLike.re_to_real] using
    Matrix.re_det_gram_nonneg (𝕜 := ℝ) (fun j : κ ↦ WithLp.toLp 2 (A.col j))

/-- **Real Gram Hadamard inequality**: `(Aᵀ * A).det ≤ ∏ j : κ, colNorm A j ^ 2`. -/
theorem det_transpose_mul_self_le_prod_colNorm_sq (A : Matrix ι κ ℝ) :
    (Aᵀ * A).det ≤ ∏ j : κ, colNorm A j ^ 2 := by
  have h := Matrix.re_det_gram_le_prod_norm_sq (𝕜 := ℝ) (fun j : κ ↦ WithLp.toLp 2 (A.col j))
  simpa only [← transpose_mul_self_eq_gram, RCLike.re_to_real, ← colNorm_eq_norm_toLp] using h

/-- **Equality characterization in the real Gram Hadamard inequality**:
`(Aᵀ * A).det = ∏ j : κ, colNorm A j ^ 2` iff some column of `A` is zero or the columns of `A` are
pairwise orthogonal. -/
theorem det_transpose_mul_self_eq_prod_colNorm_sq_iff (A : Matrix ι κ ℝ) :
    (Aᵀ * A).det = ∏ j : κ, colNorm A j ^ 2 ↔
      (∃ j : κ, A.col j = 0) ∨ Pairwise fun i j ↦ dotProduct (A.col i) (A.col j) = 0 := by
  refine ⟨fun hdet ↦ ?_, fun h ↦ ?_⟩
  · by_cases hex : ∃ j : κ, A.col j = 0
    · exact Or.inl hex
    · right; push Not at hex
      have hpos : ∀ j : κ, 0 < colNorm A j := fun j ↦ colNorm_pos_iff.mpr (hex j)
      let d : κ → ℝ := fun j ↦ (colNorm A j)⁻¹
      let B : Matrix ι κ ℝ := A * Matrix.diagonal d
      let C : Matrix κ κ ℝ := Bᵀ * B
      have hC_psd : C.PosSemidef := by
        simpa only [C, conjTranspose_eq_transpose_of_trivial] using
          posSemidef_conjTranspose_mul_self B
      have hB_apply : ∀ r k, B r k = A r k * d k := fun r k ↦ by simp [B, Matrix.mul_diagonal]
      have hC_apply : ∀ i j : κ, C i j = d i * dotProduct (A.col i) (A.col j) * d j := fun i j ↦ by
        rw [show C = Bᵀ * B from rfl, Matrix.mul_apply]
        simp only [transpose_apply, hB_apply, dotProduct, col_apply]
        calc ∑ r : ι, A r i * d i * (A r j * d j)
            = ∑ r : ι, d i * (A r i * A r j) * d j := Finset.sum_congr rfl fun r _ ↦ by ring
          _ = d i * (∑ r : ι, A r i * A r j) * d j := by rw [Finset.mul_sum, Finset.sum_mul]
      have hC_diag : ∀ j : κ, C j j = 1 := fun j ↦ by
        rw [hC_apply, ← colNorm_sq]; have hne := (hpos j).ne'; dsimp only [d]; field_simp [hne]
      have hC_trace : C.trace = Fintype.card κ := by simp [Matrix.trace, hC_diag]
      have hC_det : C.det = 1 := by
        have hC_eq : C = Matrix.diagonal d * (Aᵀ * A) * Matrix.diagonal d := by
          simp only [C, B, transpose_mul, diagonal_transpose, Matrix.mul_assoc]
        have hprod_ne : ∏ j : κ, colNorm A j ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos j).ne'
        have hd_prod : ∏ i : κ, d i = (∏ j : κ, colNorm A j)⁻¹ := by
          dsimp only [d]; rw [Finset.prod_inv_distrib]
        rw [hC_eq, det_mul, det_mul, det_diagonal, hdet, hd_prod, Finset.prod_pow]
        field_simp [hprod_ne]
      let μ : κ → ℝ := hC_psd.isHermitian.eigenvalues
      have hμ_prod : ∏ j : κ, μ j = 1 := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq, hC_det] using
          hC_psd.isHermitian.det_eq_prod_eigenvalues.symm
      have hμ_pos : ∀ j : κ, 0 < μ j := fun j ↦
        lt_of_le_of_ne (hC_psd.eigenvalues_nonneg j) fun h0 ↦
          one_ne_zero (hμ_prod.symm.trans (Finset.prod_eq_zero (Finset.mem_univ j) h0.symm))
      have hμ_sum : ∑ j : κ, μ j = Fintype.card κ := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq, hC_trace] using
          hC_psd.isHermitian.trace_eq_sum_eigenvalues.symm
      have hlog_sum : ∑ j : κ, Real.log (μ j) = 0 := by
        rw [← Real.log_prod (fun j _ ↦ (hμ_pos j).ne'), hμ_prod, Real.log_one]
      have hgap_sum : ∑ j : κ, (μ j - 1 - Real.log (μ j)) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hμ_sum, hlog_sum]; simp
      have hgap_nn : ∀ j ∈ (Finset.univ : Finset κ), 0 ≤ μ j - 1 - Real.log (μ j) := fun j _ ↦ by
        linarith [Real.log_le_sub_one_of_pos (hμ_pos j)]
      have hμ_one : ∀ j : κ, μ j = 1 := fun j ↦ by
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hgap_nn).mp hgap_sum j (Finset.mem_univ j)
        by_contra hj_ne; linarith [Real.log_lt_sub_one_of_pos (hμ_pos j) hj_ne]
      have hdiag_one : Matrix.diagonal (RCLike.ofReal ∘ hC_psd.isHermitian.eigenvalues) =
          (1 : Matrix κ κ ℝ) := by
        ext i j; by_cases hij : i = j
        · subst hij
          simp only [diagonal_apply_eq, Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq,
            one_apply_eq]; exact hμ_one i
        · simp [hij]
      have hC_one : C = 1 := by rw [hC_psd.isHermitian.spectral_theorem, hdiag_one, map_one]
      intro i j hij
      have h0 : C i j = 0 := by rw [hC_one, Matrix.one_apply_ne hij]
      rw [hC_apply] at h0
      exact mul_eq_zero.mp (mul_eq_zero.mp h0 |>.resolve_right (inv_ne_zero (hpos j).ne'))
        |>.resolve_left (inv_ne_zero (hpos i).ne')
  · rcases h with ⟨j₀, hj₀⟩ | horth
    · have hprod0 : ∏ j : κ, colNorm A j ^ 2 = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀)
          (by rw [colNorm_eq_zero_iff.mpr hj₀, zero_pow two_ne_zero])
      rw [hprod0]
      exact le_antisymm (hprod0 ▸ det_transpose_mul_self_le_prod_colNorm_sq A)
        (det_transpose_mul_self_nonneg A)
    · have hdiag : Aᵀ * A = Matrix.diagonal (fun j : κ ↦ colNorm A j ^ 2) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Matrix.mul_apply, colNorm_sq, dotProduct]
        · simpa [Matrix.mul_apply, dotProduct, hij] using horth hij
      rw [hdiag, det_diagonal]

/-- Shin--Xiu's (2016) determinant-based **S-optimality score**
$\mathcal{S}(A) = \bigl(\sqrt{\det(A^{\mathsf{T}} A)} /
\prod_{j \in \kappa} \|A_{\cdot, j}\|_2\bigr)^{1 / |\kappa|}$. -/
noncomputable def sOptScore (A : Matrix ι κ ℝ) : ℝ :=
  (Real.sqrt (Aᵀ * A).det / ∏ j : κ, colNorm A j) ^ (1 / (Fintype.card κ : ℝ))

/-- Unfolded definition of `Matrix.sOptScore`. -/
theorem sOptScore_def (A : Matrix ι κ ℝ) :
    sOptScore A = (Real.sqrt (Aᵀ * A).det / ∏ j : κ, colNorm A j) ^ (1 / (Fintype.card κ : ℝ)) := by
  rfl

private lemma sOptQuot_nonneg (A : Matrix ι κ ℝ) :
    0 ≤ Real.sqrt (Aᵀ * A).det / ∏ j : κ, colNorm A j :=
  div_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg fun j _ ↦ colNorm_nonneg A j)

private lemma sOptQuot_le_one (A : Matrix ι κ ℝ) :
    Real.sqrt (Aᵀ * A).det / ∏ j : κ, colNorm A j ≤ 1 := by
  by_cases hprod : ∏ j : κ, colNorm A j = 0
  · rw [hprod, div_zero]; exact zero_le_one
  · have hpos : 0 < ∏ j : κ, colNorm A j :=
      lt_of_le_of_ne (Finset.prod_nonneg fun j _ ↦ colNorm_nonneg A j) (Ne.symm hprod)
    rw [div_le_one hpos]
    have hsq : Real.sqrt (Aᵀ * A).det ≤ Real.sqrt ((∏ j : κ, colNorm A j) ^ 2) := by
      rw [← Finset.prod_pow]; exact Real.sqrt_le_sqrt (det_transpose_mul_self_le_prod_colNorm_sq A)
    rwa [Real.sqrt_sq hpos.le] at hsq

/-- Nonnegativity of `Matrix.sOptScore`: `0 ≤ sOptScore A`. -/
theorem sOptScore_nonneg (A : Matrix ι κ ℝ) : 0 ≤ sOptScore A :=
  Real.rpow_nonneg (sOptQuot_nonneg A) _

/-- Upper bound `sOptScore A ≤ 1` via Hadamard's Gram determinant inequality. -/
theorem sOptScore_le_one (A : Matrix ι κ ℝ) : sOptScore A ≤ 1 :=
  Real.rpow_le_one (sOptQuot_nonneg A) (sOptQuot_le_one A) (by positivity)

/-- **Column-scaling invariance of `Matrix.sOptScore`** for `∀ j, c j ≠ 0`. -/
theorem sOptScore_mul_diagonal (A : Matrix ι κ ℝ) {c : κ → ℝ} (hc : ∀ j : κ, c j ≠ 0) :
    sOptScore (A * Matrix.diagonal c) = sOptScore A := by
  have hgram : (A * Matrix.diagonal c)ᵀ * (A * Matrix.diagonal c) =
      Matrix.diagonal c * (Aᵀ * A) * Matrix.diagonal c := by
    simp only [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  have hdet : ((A * Matrix.diagonal c)ᵀ * (A * Matrix.diagonal c)).det =
      (∏ j : κ, |c j|) ^ 2 * (Aᵀ * A).det := by
    rw [hgram, det_mul, det_mul, det_diagonal]
    have hsq : (∏ j : κ, c j) ^ 2 = (∏ j : κ, |c j|) ^ 2 := by
      rw [← Finset.prod_pow, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ (sq_abs (c j)).symm
    calc (∏ i : κ, c i) * (Aᵀ * A).det * ∏ i : κ, c i
        = (∏ j : κ, c j) ^ 2 * (Aᵀ * A).det := by ring
      _ = (∏ j : κ, |c j|) ^ 2 * (Aᵀ * A).det := by rw [hsq]
  have habs_nn : 0 ≤ ∏ j : κ, |c j| := Finset.prod_nonneg fun j _ ↦ abs_nonneg (c j)
  have habs_ne : ∏ j : κ, |c j| ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ abs_ne_zero.mpr (hc j)
  have hsqrt : Real.sqrt ((A * Matrix.diagonal c)ᵀ * (A * Matrix.diagonal c)).det =
      (∏ j : κ, |c j|) * Real.sqrt (Aᵀ * A).det := by
    rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq habs_nn]
  have hcol : ∏ j : κ, colNorm (A * Matrix.diagonal c) j =
      (∏ j : κ, |c j|) * ∏ j : κ, colNorm A j := by
    simp_rw [colNorm_mul_diagonal, Finset.prod_mul_distrib]
  rw [sOptScore_def, sOptScore_def, hsqrt, hcol, mul_div_mul_left _ _ habs_ne]

/-- For `[Nonempty κ]`, `sOptScore A = 0` iff the columns of `A` are linearly dependent. -/
theorem sOptScore_eq_zero_iff [Nonempty κ] (A : Matrix ι κ ℝ) :
    sOptScore A = 0 ↔ ¬ LinearIndependent ℝ A.col := by
  have hexp : 1 / (Fintype.card κ : ℝ) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [sOptScore_def, Real.rpow_eq_zero (sOptQuot_nonneg A) hexp, div_eq_zero_iff,
    Real.sqrt_eq_zero (det_transpose_mul_self_nonneg A), Finset.prod_eq_zero_iff]
  refine ⟨?_, fun hdep ↦ Or.inl (by_contra fun hne ↦
    hdep ((det_transpose_mul_self_ne_zero_iff A).mp hne))⟩
  rintro (hdet0 | ⟨j, _, hj0⟩)
  · exact fun hli ↦ (det_transpose_mul_self_ne_zero_iff A).mpr hli hdet0
  · exact fun hli ↦ hli.ne_zero j (colNorm_eq_zero_iff.mp hj0)

/-- For `[Nonempty κ]`, `0 < sOptScore A` iff the columns of `A` are linearly independent. -/
theorem sOptScore_pos_iff [Nonempty κ] (A : Matrix ι κ ℝ) :
    0 < sOptScore A ↔ LinearIndependent ℝ A.col :=
  ⟨fun h ↦ by_contra fun hdep ↦ h.ne' ((sOptScore_eq_zero_iff A).mpr hdep),
    fun hli ↦ lt_of_le_of_ne (sOptScore_nonneg A) fun h0 ↦
      (sOptScore_eq_zero_iff A).mp h0.symm hli⟩

/-- **Shin--Xiu S-optimality attainment**: for `[Nonempty κ]` and nonzero columns
(`∀ j, A.col j ≠ 0`), `sOptScore A = 1` iff the columns of `A` are pairwise orthogonal. -/
theorem sOptScore_eq_one_iff_pairwise_orthogonal [Nonempty κ] {A : Matrix ι κ ℝ}
    (hcol : ∀ j : κ, A.col j ≠ 0) :
    sOptScore A = 1 ↔ Pairwise fun i j ↦ dotProduct (A.col i) (A.col j) = 0 := by
  have hexp_pos : 0 < 1 / (Fintype.card κ : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hprod_pos : 0 < ∏ j : κ, colNorm A j :=
    Finset.prod_pos fun j _ ↦ colNorm_pos_iff.mpr (hcol j)
  have hrpow_one : sOptScore A = 1 ↔ Real.sqrt (Aᵀ * A).det / ∏ j : κ, colNorm A j = 1 := by
    rw [sOptScore_def]
    refine ⟨fun h1 ↦ ?_, fun h1 ↦ by rw [h1, Real.one_rpow]⟩
    have hinv := congrArg (fun z : ℝ ↦ z ^ (1 / (Fintype.card κ : ℝ))⁻¹) h1
    simpa only [Real.rpow_rpow_inv (sOptQuot_nonneg A) hexp_pos.ne', Real.one_rpow] using hinv
  rw [hrpow_one, div_eq_one_iff_eq hprod_pos.ne',
    Real.sqrt_eq_iff_eq_sq (det_transpose_mul_self_nonneg A) hprod_pos.le, ← Finset.prod_pow,
    det_transpose_mul_self_eq_prod_colNorm_sq_iff]
  exact ⟨fun h ↦ h.resolve_left fun ⟨j, hj⟩ ↦ hcol j hj, Or.inr⟩

/-- **Rank-one row-append Gram determinant update** when `IsUnit (Bᵀ * B)`. -/
theorem det_transpose_mul_self_add_vecMulVec {B : Matrix ι κ ℝ} (hB : IsUnit (Bᵀ * B))
    (v : κ → ℝ) :
    (Bᵀ * B + vecMulVec v v).det = (Bᵀ * B).det * (1 + dotProduct v ((Bᵀ * B)⁻¹ *ᵥ v)) :=
  det_add_vecMulVec hB v v
end HadamardAndSOpt

/-! ### 4. Greedy S-Optimal Sensor Selection (`Matrix.sOptIndices`) -/

section GreedySOpt
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Remaining unselected candidate indices `Finset.univ.filter (fun i ↦ i ∉ Set.range p_prev)`. -/
def sOptAvail {m : ℕ} (p_prev : Fin m → ι) : Finset ι :=
  Finset.univ.filter (fun i ↦ i ∉ Set.range p_prev)

/-- Unfolded definition of `Matrix.sOptAvail`. -/
theorem sOptAvail_def {m : ℕ} (p_prev : Fin m → ι) :
    sOptAvail p_prev = Finset.univ.filter (fun i ↦ i ∉ Set.range p_prev) := by rfl

@[simp, grind =] theorem mem_sOptAvail_iff {m : ℕ} {p_prev : Fin m → ι} {i : ι} :
    i ∈ sOptAvail p_prev ↔ i ∉ Set.range p_prev := by simp [sOptAvail_def]

/-- Whenever `m < Fintype.card ι`, `sOptAvail p_prev` is unconditionally nonempty. -/
theorem sOptAvail_nonempty {m : ℕ} (p_prev : Fin m → ι) (hm : m < Fintype.card ι) :
    (sOptAvail p_prev).Nonempty := by
  have hcard : (Finset.univ.image p_prev).card < (Finset.univ : Finset ι).card :=
    lt_of_le_of_lt Finset.card_image_le (by simpa using hm)
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  exact ⟨i, mem_sOptAvail_iff.mpr fun ⟨a, ha⟩ ↦
    hi (ha ▸ Finset.mem_image_of_mem p_prev (Finset.mem_univ a))⟩

/-- One greedy S-OPT selection step from `j + 1` to `j + 2` sensors (`hj : j + 2 ≤ Fintype.card ι`),
maximizing `sOptScore` over `sOptAvail p_prev` on the leading `min (j + 2) p` columns of `Q`. -/
noncomputable def sOptGreedyStep {p j : ℕ} (Q : Matrix ι (Fin p) ℝ) (p_prev : Fin (j + 1) → ι)
    (hj : j + 2 ≤ Fintype.card ι) : Fin (j + 2) → ι :=
  let score := fun ℓ : ι ↦ sOptScore ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ *
    deimPrefixMatrix Q (min (j + 2) p) (Nat.min_le_right (j + 2) p))
  Fin.snoc p_prev ((sOptAvail p_prev).exists_max_image score (sOptAvail_nonempty p_prev hj)).choose

/-- Unfolded definition of `Matrix.sOptGreedyStep`. -/
theorem sOptGreedyStep_def {p j : ℕ} (Q : Matrix ι (Fin p) ℝ) (p_prev : Fin (j + 1) → ι)
    (hj : j + 2 ≤ Fintype.card ι) :
    sOptGreedyStep Q p_prev hj =
      Fin.snoc p_prev ((sOptAvail p_prev).exists_max_image
        (fun ℓ : ι ↦ sOptScore ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ *
          deimPrefixMatrix Q (min (j + 2) p) (Nat.min_le_right (j + 2) p)))
        (sOptAvail_nonempty p_prev hj)).choose := by rfl

private lemma linearIndependent_deimPrefixMatrix_congr {m p k₁ k₂ : ℕ} {Q : Matrix ι (Fin p) ℝ}
    {sel : Fin m → ι} {hk₁ : k₁ ≤ p} {hk₂ : k₂ ≤ p} (h : k₁ = k₂)
    (hli : LinearIndependent ℝ ((deimSelectionMatrix sel)ᵀ * deimPrefixMatrix Q k₁ hk₁).col) :
    LinearIndependent ℝ ((deimSelectionMatrix sel)ᵀ * deimPrefixMatrix Q k₂ hk₂).col := by
  subst h; exact hli

variable [Nonempty ι]

/-- Recursive Shin--Xiu / Lauzon greedy S-OPT sensor prefix `Fin j → ι` (`j ≤ Fintype.card ι`). -/
noncomputable def sOptIndicesPrefix {p : ℕ} (Q : Matrix ι (Fin p) ℝ) :
    (j : ℕ) → j ≤ Fintype.card ι → (Fin j → ι)
  | 0, _ => Fin.elim0
  | 1, _ =>
    if hp : 0 < p then Fin.snoc Fin.elim0 (deimArgmax (fun i ↦ Q i ⟨0, hp⟩))
    else Fin.snoc Fin.elim0 (Finset.univ_nonempty (α := ι)).choose
  | j + 2, hj => sOptGreedyStep Q (sOptIndicesPrefix Q (j + 1) (Nat.le_of_succ_le hj)) hj

@[simp, grind =] theorem sOptIndicesPrefix_zero {p : ℕ} (Q : Matrix ι (Fin p) ℝ)
    (h0 : 0 ≤ Fintype.card ι) : sOptIndicesPrefix Q 0 h0 = Fin.elim0 := by rfl

/-- Single-sensor greedy S-OPT base step when `0 < p`: selects `deimArgmax` of the first column. -/
theorem sOptIndicesPrefix_one_of_pos {p : ℕ} (Q : Matrix ι (Fin p) ℝ) (hp : 0 < p)
    (h1 : 1 ≤ Fintype.card ι) :
    sOptIndicesPrefix Q 1 h1 = Fin.snoc Fin.elim0 (deimArgmax (fun i ↦ Q i ⟨0, hp⟩)) := by
  simp [sOptIndicesPrefix, hp]

/-- Single-sensor greedy S-OPT base step in the degenerate case `p = 0`. -/
theorem sOptIndicesPrefix_one_of_eq_zero {p : ℕ} (Q : Matrix ι (Fin p) ℝ) (hp : p = 0)
    (h1 : 1 ≤ Fintype.card ι) :
    sOptIndicesPrefix Q 1 h1 = Fin.snoc Fin.elim0 (Finset.univ_nonempty (α := ι)).choose := by
  simp [sOptIndicesPrefix, hp]

/-- Inductive step of `Matrix.sOptIndicesPrefix` at prefix length `j + 2`. -/
theorem sOptIndicesPrefix_succ_succ {p : ℕ} (Q : Matrix ι (Fin p) ℝ) (j : ℕ)
    (hj : j + 2 ≤ Fintype.card ι) :
    sOptIndicesPrefix Q (j + 2) hj =
      sOptGreedyStep Q (sOptIndicesPrefix Q (j + 1) (Nat.le_of_succ_le hj)) hj := by rfl

/-- Complete `n`-sensor tuple selected by greedy S-OPT (`n ≤ Fintype.card ι`). -/
noncomputable def sOptIndices {p : ℕ} (Q : Matrix ι (Fin p) ℝ) (n : ℕ) (hn : n ≤ Fintype.card ι) :
    Fin n → ι := sOptIndicesPrefix Q n hn

/-- Unfolded definition of `Matrix.sOptIndices`. -/
theorem sOptIndices_def {p : ℕ} (Q : Matrix ι (Fin p) ℝ) (n : ℕ) (hn : n ≤ Fintype.card ι) :
    sOptIndices Q n hn = sOptIndicesPrefix Q n hn := by rfl

/-- **Unconditional distinctness of greedy S-OPT sensor prefixes**. -/
theorem sOptIndicesPrefix_injective {p : ℕ} (Q : Matrix ι (Fin p) ℝ) :
    ∀ (j : ℕ) (hj : j ≤ Fintype.card ι), Function.Injective (sOptIndicesPrefix Q j hj)
  | 0, _ => fun a _ _ ↦ a.elim0
  | 1, _ => Function.injective_of_subsingleton _
  | j + 2, hj => by
    let hj' : j + 1 ≤ Fintype.card ι := Nat.le_of_succ_le hj
    let p_prev := sOptIndicesPrefix Q (j + 1) hj'
    have hinj_prev : Function.Injective p_prev := sOptIndicesPrefix_injective Q (j + 1) hj'
    let score := fun ℓ : ι ↦ sOptScore ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ *
      deimPrefixMatrix Q (min (j + 2) p) (Nat.min_le_right (j + 2) p))
    let hex := (sOptAvail p_prev).exists_max_image score (sOptAvail_nonempty p_prev hj)
    have hnot_range : hex.choose ∉ Set.range p_prev := mem_sOptAvail_iff.mp hex.choose_spec.1
    have hne : ∀ a : Fin (j + 1), p_prev a ≠ hex.choose := fun a ha ↦ hnot_range ⟨a, ha⟩
    rw [sOptIndicesPrefix_succ_succ, sOptGreedyStep_def]
    intro a b
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' hab ↦ ?_) b
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hne b')
    · refine Fin.lastCases (fun hab ↦ ?_) (fun b' hab ↦ ?_) b
      · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab (hne a')
      · simp only [Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hinj_prev hab)

/-- **Unconditional distinctness of greedy S-OPT sensors**. -/
theorem sOptIndices_injective {p : ℕ} (Q : Matrix ι (Fin p) ℝ) (n : ℕ) (hn : n ≤ Fintype.card ι) :
    Function.Injective (sOptIndices Q n hn) := sOptIndicesPrefix_injective Q n hn

private lemma exists_avail_linearIndependent_succ {p j : ℕ} {Q : Matrix ι (Fin p) ℝ}
    (hQ : LinearIndependent ℝ Q.col) (hj : j + 2 ≤ Fintype.card ι) {p_prev : Fin (j + 1) → ι}
    (hprev : LinearIndependent ℝ ((deimSelectionMatrix p_prev)ᵀ *
      deimPrefixMatrix Q (min (j + 1) p) (Nat.min_le_right (j + 1) p)).col) :
    ∃ ℓ ∈ sOptAvail p_prev, LinearIndependent ℝ ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ *
      deimPrefixMatrix Q (min (j + 2) p) (Nat.min_le_right (j + 2) p)).col := by
  by_cases hjp : j + 2 ≤ p
  · have hmin1 : min (j + 1) p = j + 1 := Nat.min_eq_left (Nat.le_of_succ_le hjp)
    have hmin2 : min (j + 2) p = j + 2 := Nat.min_eq_left hjp
    let U_prev : Matrix ι (Fin (j + 1)) ℝ := deimPrefixMatrix Q (j + 1) (Nat.le_of_succ_le hjp)
    let A_prev : Matrix (Fin (j + 1)) (Fin (j + 1)) ℝ := (deimSelectionMatrix p_prev)ᵀ * U_prev
    have hA_prev_li : LinearIndependent ℝ A_prev.col :=
      linearIndependent_deimPrefixMatrix_congr hmin1 hprev
    have hA_prev_det : IsUnit A_prev.det := (isUnit_iff_isUnit_det A_prev).mp
      (mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hA_prev_li))
    let u : ι → ℝ := fun i ↦ Q i ⟨j + 1, hjp⟩
    let r : ι → ℝ := deimResidual U_prev p_prev u
    have hr_def : r = u - U_prev *ᵥ (A_prev⁻¹ *ᵥ ((deimSelectionMatrix p_prev)ᵀ *ᵥ u)) :=
      deimResidual_def U_prev p_prev u
    have hr_ne : r ≠ 0 := by
      intro h0; rw [hr_def] at h0
      obtain ⟨c, hUc⟩ : ∃ c : Fin (j + 1) → ℝ, u = U_prev *ᵥ c := ⟨_, sub_eq_zero.mp h0⟩
      have hcol : Q.col ⟨j + 1, hjp⟩ =
          ∑ a : Fin (j + 1), c a • Q.col (Fin.castLE (Nat.le_of_succ_le hjp) a) := by
        ext i; simpa [u, U_prev, mulVec, dotProduct, mul_comm] using congrFun hUc i
      have hmem : Q.col ⟨j + 1, hjp⟩ ∈
          Submodule.span ℝ (Q.col '' Set.range (Fin.castLE (Nat.le_of_succ_le hjp))) := by
        rw [hcol]; exact Submodule.sum_mem _ fun a _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨a, rfl⟩, rfl⟩)
      have hnotmem : (⟨j + 1, hjp⟩ : Fin p) ∉ Set.range (Fin.castLE (Nat.le_of_succ_le hjp)) := by
        rintro ⟨a, ha⟩; exact absurd (congrArg Fin.val ha) (Nat.ne_of_lt a.isLt)
      exact hQ.notMem_span_image hnotmem hmem
    let ℓ : ι := deimArgmax r
    have hr_ℓ : r ℓ ≠ 0 := deimArgmax_apply_ne_zero hr_ne
    have hr_prev : (deimSelectionMatrix p_prev)ᵀ *ᵥ r = 0 := by
      rw [hr_def, mulVec_sub, mulVec_mulVec, mulVec_mulVec,
        A_prev.mul_nonsing_inv hA_prev_det, one_mulVec, sub_self]
    have hℓ_avail : ℓ ∈ sOptAvail p_prev := mem_sOptAvail_iff.mpr fun ⟨a, ha⟩ ↦ hr_ℓ <| by
      have h0 := congrFun hr_prev a
      rwa [transpose_deimSelectionMatrix_mulVec, Function.comp_apply, ha] at h0
    refine ⟨ℓ, hℓ_avail, linearIndependent_deimPrefixMatrix_congr (hk₁ := hjp) hmin2.symm ?_⟩
    rw [← Matrix.mulVec_injective_iff]; intro c₁ c₂ hcc
    let c : Fin (j + 2) → ℝ := c₁ - c₂
    have hc0 : ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ *
        deimPrefixMatrix Q (j + 2) hjp) *ᵥ c = 0 := by
      dsimp only [c]; rw [mulVec_sub, hcc, sub_self]
    let c_init : Fin (j + 1) → ℝ := fun b ↦ c b.castSucc
    let c_last : ℝ := c (Fin.last (j + 1))
    let w : ι → ℝ := U_prev *ᵥ c_init + c_last • u
    let p_next : Fin (j + 2) → ι := Fin.snoc p_prev ℓ
    have hlast_eq : Fin.castLE hjp (Fin.last (j + 1)) = ⟨j + 1, hjp⟩ := Fin.ext rfl
    have hw_snoc : ∀ a : Fin (j + 2), w (p_next a) = 0 := fun a ↦ by
      have ha := congrFun hc0 a
      simp only [transpose_deimSelectionMatrix_mul, mulVec, dotProduct, submatrix_apply,
        id_eq, deimPrefixMatrix_apply, Pi.zero_apply] at ha
      rw [Fin.sum_univ_castSucc, hlast_eq] at ha
      simpa [p_next, w, U_prev, c_init, c_last, u, mulVec, dotProduct, mul_comm] using ha
    have hw_prev : A_prev *ᵥ c_init + c_last • ((deimSelectionMatrix p_prev)ᵀ *ᵥ u) = 0 := by
      ext a; have h := hw_snoc a.castSucc
      simp only [p_next, Fin.snoc_castSucc, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
      simp only [A_prev, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, ← mulVec_mulVec,
        transpose_deimSelectionMatrix_mulVec, Function.comp_apply]
      exact h
    have hc_init_eq : c_init = -(c_last • (A_prev⁻¹ *ᵥ ((deimSelectionMatrix p_prev)ᵀ *ᵥ u))) := by
      have h1 := congrArg (A_prev⁻¹ *ᵥ ·) (eq_neg_of_add_eq_zero_left hw_prev)
      simpa only [mulVec_mulVec, A_prev.nonsing_inv_mul hA_prev_det, one_mulVec, mulVec_neg,
        mulVec_smul] using h1
    have hw_last : w ℓ = 0 := by simpa [p_next] using hw_snoc (Fin.last (j + 1))
    have hr_mul : c_last * r ℓ = 0 := by
      have hsub : w ℓ = c_last * r ℓ := by
        simp only [w, hc_init_eq, hr_def, mulVec_neg, mulVec_smul,
          Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      linarith
    have hc_last_zero : c_last = 0 := (mul_eq_zero.mp hr_mul).resolve_right hr_ℓ
    have hc_init_zero : c_init = 0 := by simp [hc_init_eq, hc_last_zero]
    exact sub_eq_zero.mp (funext fun b ↦
      Fin.lastCases hc_last_zero (fun b' ↦ congrFun hc_init_zero b') b)
  · have hmin1 : min (j + 1) p = p := Nat.min_eq_right (by omega)
    have hmin2 : min (j + 2) p = p := Nat.min_eq_right (by omega)
    obtain ⟨ℓ, hℓ⟩ := sOptAvail_nonempty p_prev hj
    refine ⟨ℓ, hℓ, ?_⟩
    have hprev_p : LinearIndependent ℝ ((deimSelectionMatrix p_prev)ᵀ * Q).col := by
      simpa only [deimPrefixMatrix_self] using
        linearIndependent_deimPrefixMatrix_congr (hk₂ := le_rfl) hmin1 hprev
    have hnext_p : LinearIndependent ℝ ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ * Q).col := by
      rw [← Matrix.mulVec_injective_iff] at hprev_p ⊢
      intro c₁ c₂ hcc
      exact hprev_p (funext fun a ↦ by
        simpa [transpose_deimSelectionMatrix_mul, mulVec, dotProduct] using congrFun hcc a.castSucc)
    exact linearIndependent_deimPrefixMatrix_congr (hk₁ := le_rfl) hmin2.symm
      (by simpa only [deimPrefixMatrix_self] using hnext_p)

/-- **Full sampled column rank of greedy S-OPT prefixes** for `0 < p` and
`1 ≤ j ≤ Fintype.card ι`. -/
theorem linearIndependent_sOptIndicesPrefix {p : ℕ} {Q : Matrix ι (Fin p) ℝ}
    (hQ : LinearIndependent ℝ Q.col) (hp : 0 < p) :
    ∀ (j : ℕ), 1 ≤ j → ∀ (hj : j ≤ Fintype.card ι),
      LinearIndependent ℝ ((deimSelectionMatrix (sOptIndicesPrefix Q j hj))ᵀ *
        deimPrefixMatrix Q (min j p) (Nat.min_le_right j p)).col
  | 0, hj1, _ => absurd hj1 (by omega)
  | 1, _, hj => by
    let ℓ₀ := deimArgmax (fun i ↦ Q i ⟨0, hp⟩)
    have hne : Q ℓ₀ ⟨0, hp⟩ ≠ 0 := deimArgmax_apply_ne_zero (hQ.ne_zero (⟨0, hp⟩ : Fin p))
    let A₁ := (deimSelectionMatrix (sOptIndicesPrefix Q 1 hj))ᵀ *
      deimPrefixMatrix Q (min 1 p) (Nat.min_le_right 1 p)
    let k₀ : Fin (min 1 p) := ⟨0, by omega⟩
    have hk₀_all : ∀ b : Fin (min 1 p), b = k₀ := fun b ↦ Fin.ext (by have := b.isLt; omega)
    have hA₁_entry : A₁ 0 k₀ = Q ℓ₀ ⟨0, hp⟩ := by
      simp only [A₁, k₀, ℓ₀, sOptIndicesPrefix_one_of_pos Q hp hj,
        transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq, deimPrefixMatrix_apply,
        show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]; rfl
    rw [← Matrix.mulVec_injective_iff]; intro c₁ c₂ hcc
    have h0 : (A₁ *ᵥ (c₁ - c₂)) 0 = 0 := by rw [mulVec_sub, hcc, sub_self, Pi.zero_apply]
    have hsum : (A₁ *ᵥ (c₁ - c₂)) 0 = A₁ 0 k₀ * (c₁ k₀ - c₂ k₀) := by
      rw [mulVec, dotProduct, Finset.sum_eq_single k₀]
      · rfl
      · intro b _ hb; exact absurd (hk₀_all b) hb
      · exact fun hmem ↦ absurd (Finset.mem_univ k₀) hmem
    rw [hsum, hA₁_entry] at h0
    have hk₀_eq : c₁ k₀ = c₂ k₀ := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hne)
    ext b; rw [hk₀_all b]; exact hk₀_eq
  | j + 2, _, hj => by
    let hj' : j + 1 ≤ Fintype.card ι := Nat.le_of_succ_le hj
    have ih := linearIndependent_sOptIndicesPrefix hQ hp (j + 1) (by omega) hj'
    let p_prev := sOptIndicesPrefix Q (j + 1) hj'
    obtain ⟨ℓ_cand, hℓ_cand, hli_cand⟩ := exists_avail_linearIndependent_succ hQ hj ih
    have : Nonempty (Fin (min (j + 2) p)) := ⟨⟨0, by omega⟩⟩
    let score := fun ℓ : ι ↦ sOptScore ((deimSelectionMatrix (Fin.snoc p_prev ℓ))ᵀ *
      deimPrefixMatrix Q (min (j + 2) p) (Nat.min_le_right (j + 2) p))
    have hpos_cand : 0 < score ℓ_cand := (sOptScore_pos_iff _).mpr hli_cand
    have hmax := ((sOptAvail p_prev).exists_max_image score
      (sOptAvail_nonempty p_prev hj)).choose_spec.2 ℓ_cand hℓ_cand
    rw [sOptIndicesPrefix_succ_succ, sOptGreedyStep_def]
    exact (sOptScore_pos_iff _).mp (lt_of_lt_of_le hpos_cand hmax)

/-- **Strict positivity of `Matrix.sOptScore` across all greedy S-OPT prefixes**. -/
theorem sOptScore_sOptIndicesPrefix_pos {p : ℕ} {Q : Matrix ι (Fin p) ℝ}
    (hQ : LinearIndependent ℝ Q.col) (hp : 0 < p) (j : ℕ) (hj1 : 1 ≤ j)
    (hj : j ≤ Fintype.card ι) :
    0 < sOptScore ((deimSelectionMatrix (sOptIndicesPrefix Q j hj))ᵀ *
      deimPrefixMatrix Q (min j p) (Nat.min_le_right j p)) := by
  have : Nonempty (Fin (min j p)) := ⟨⟨0, by omega⟩⟩
  exact (sOptScore_pos_iff _).mpr (linearIndependent_sOptIndicesPrefix hQ hp j hj1 hj)

/-- **Oversampled full column rank of greedy S-OPT** when `0 < p ≤ n ≤ Fintype.card ι`. -/
theorem linearIndependent_sOptIndices {p n : ℕ} {Q : Matrix ι (Fin p) ℝ}
    (hQ : LinearIndependent ℝ Q.col) (hp : 0 < p) (hpn : p ≤ n) (hn : n ≤ Fintype.card ι) :
    LinearIndependent ℝ ((deimSelectionMatrix (sOptIndices Q n hn))ᵀ * Q).col := by
  simpa only [sOptIndices_def, deimPrefixMatrix_self] using
    linearIndependent_deimPrefixMatrix_congr (hk₂ := le_rfl) (Nat.min_eq_right hpn)
      (linearIndependent_sOptIndicesPrefix hQ hp n (by omega) hn)

/-- **Injectivity of `mulVec` for the greedy S-OPT sampled basis** when
`0 < p ≤ n ≤ Fintype.card ι`. -/
theorem mulVec_injective_sOptIndices {p n : ℕ} {Q : Matrix ι (Fin p) ℝ}
    (hQ : LinearIndependent ℝ Q.col) (hp : 0 < p) (hpn : p ≤ n) (hn : n ≤ Fintype.card ι) :
    Function.Injective ((deimSelectionMatrix (sOptIndices Q n hn))ᵀ * Q).mulVec :=
  Matrix.mulVec_injective_iff.mpr (linearIndependent_sOptIndices hQ hp hpn hn)

/-- **Strict positivity of `Matrix.sOptScore` for the greedy S-OPT sampled basis**. -/
theorem sOptScore_sOptIndices_pos {p n : ℕ} {Q : Matrix ι (Fin p) ℝ}
    (hQ : LinearIndependent ℝ Q.col) (hp : 0 < p) (hpn : p ≤ n) (hn : n ≤ Fintype.card ι) :
    0 < sOptScore ((deimSelectionMatrix (sOptIndices Q n hn))ᵀ * Q) := by
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact (sOptScore_pos_iff _).mpr (linearIndependent_sOptIndices hQ hp hpn hn)
end GreedySOpt

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `Fin 2` witness with linearly independent, non-orthogonal columns satisfying
`0 < sOptScore A` and `sOptScore A < 1`. -/
theorem sOptScore_strict_between_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      LinearIndependent ℝ A.col ∧ ¬ (Pairwise fun i j ↦ dotProduct (A.col i) (A.col j) = 0) ∧
        0 < sOptScore A ∧ sOptScore A < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  have hdetA : A.det = 1 := by simp [A, Matrix.det_fin_two]
  have hdetGram : (Aᵀ * A).det = 1 := by rw [det_mul, det_transpose, hdetA, mul_one]
  have hli : LinearIndependent ℝ A.col :=
    (det_transpose_mul_self_ne_zero_iff A).mp (by rw [hdetGram]; exact one_ne_zero)
  have hnot_orth : ¬ (Pairwise fun i j ↦ dotProduct (A.col i) (A.col j) = 0) := fun horth ↦ by
    have h01 := horth (show (0 : Fin 2) ≠ 1 by decide)
    simp [A, dotProduct, Fin.sum_univ_two] at h01
  have hne_one : sOptScore A ≠ 1 := fun h1 ↦
    hnot_orth ((sOptScore_eq_one_iff_pairwise_orthogonal fun j ↦ hli.ne_zero j).mp h1)
  exact ⟨A, hli, hnot_orth, (sOptScore_pos_iff A).mpr hli,
    lt_of_le_of_ne (sOptScore_le_one A) hne_one⟩

/-- Concrete `Fin 2` witness of pairwise orthogonal, non-unit columns
(`A = (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)`) attaining `sOptScore A = 1`. -/
theorem sOptScore_eq_one_nonunit_witness_fin_two :
    let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    (∀ j : Fin 2, colNorm A j ≠ 0 ∧ colNorm A j ≠ 1) ∧ sOptScore A = 1 := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 2) ℝ := (1 / Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hcol_sq : ∀ j : Fin 2, colNorm A j ^ 2 = 2⁻¹ := fun j ↦ by
    fin_cases j <;> simp [A, colNorm_sq, dotProduct, Fin.sum_univ_two, hinv_sq]
  have hcol_ne : ∀ j : Fin 2, A.col j ≠ 0 := fun j h0 ↦ by
    have h := hcol_sq j; rw [colNorm_eq_zero_iff.mpr h0] at h; norm_num at h
  refine ⟨fun j ↦ ⟨fun h0 ↦ hcol_ne j (colNorm_eq_zero_iff.mp h0), fun h1 ↦ ?_⟩, ?_⟩
  · have h := hcol_sq j; rw [h1] at h; norm_num at h
  · refine (sOptScore_eq_one_iff_pairwise_orthogonal hcol_ne).mpr fun i j hij ↦ ?_
    fin_cases i <;> fin_cases j <;> simp_all [A, dotProduct, Fin.sum_univ_two]

/-- Concrete `Fin 2` witness with nonzero linearly dependent columns where `sOptScore A = 0`. -/
theorem sOptScore_eq_zero_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : Fin 2, A.col j ≠ 0) ∧ ¬ LinearIndependent ℝ A.col ∧ sOptScore A = 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 0]]
  have hcol : ∀ j : Fin 2, A.col j ≠ 0 := by
    intro j; fin_cases j <;> intro h <;> simpa [A] using congrFun h 0
  have hdet : (Aᵀ * A).det = 0 := by
    have hA0 : A.det = 0 := by simp [A, Matrix.det_fin_two]
    rw [det_mul, det_transpose, hA0, mul_zero]
  have hdep : ¬ LinearIndependent ℝ A.col :=
    fun hli ↦ (det_transpose_mul_self_ne_zero_iff A).mpr hli hdet
  exact ⟨A, hcol, hdep, (sOptScore_eq_zero_iff A).mpr hdep⟩

/-- Concrete oversampled Gappy POD witness (`N = 4`, `n = 3`, `p = 2`) with `IsQOrthonormal 1 Q`,
injective sensor map, full sampled column rank, nonzero `gappyPodDefect`, and exact Pythagorean
error decomposition (`4 = 2 + 2`). -/
theorem gappyPod_oversampled_pythagorean_witness :
    ∃ (Q : Matrix (Fin 4) (Fin 2) ℝ) (p : Fin 3 → Fin 4) (b : Fin 4 → ℝ),
      IsQOrthonormal (1 : Matrix (Fin 4) (Fin 4) ℝ) Q ∧ Function.Injective p ∧
        Function.Injective ((deimSelectionMatrix p)ᵀ * Q).mulVec ∧
        gappyPodDefect Q (deimSelectionMatrix p) b ≠ 0 ∧
        ‖WithLp.toLp 2 (b - gappyPodApprox Q (deimSelectionMatrix p) b)‖ ^ 2 = 4 ∧
        ‖WithLp.toLp 2 ((1 - Q * Qᵀ) *ᵥ b)‖ ^ 2 +
          ‖WithLp.toLp 2 (gappyPodDefect Q (deimSelectionMatrix p) b)‖ ^ 2 = 4 := by
  let Q : Matrix (Fin 4) (Fin 2) ℝ :=
    (1 / 2 : ℝ) • Matrix.of ![![1, 1], ![1, -1], ![1, 1], ![1, -1]]
  let p : Fin 3 → Fin 4 := ![0, 1, 2]
  let Z : Matrix (Fin 4) (Fin 3) ℝ := deimSelectionMatrix p
  let b : Fin 4 → ℝ := ![0, 0, 0, 2]
  have hQ : IsQOrthonormal (1 : Matrix (Fin 4) (Fin 4) ℝ) Q := by
    rw [isQOrthonormal_def, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Q, Matrix.mul_apply, Fin.sum_univ_four]
  have hp : Function.Injective p := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hZQ : Function.Injective (Zᵀ * Q).mulVec := by
    intro c₁ c₂ hcc
    have hc0 : (Zᵀ * Q) *ᵥ (c₁ - c₂) = 0 := by rw [mulVec_sub, hcc, sub_self]
    have h0 := congrFun hc0 0
    have h1 := congrFun hc0 1
    simp only [Z, p, Q, transpose_deimSelectionMatrix_mul, submatrix_apply, id_eq, mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.sub_apply,
      Pi.zero_apply] at h0 h1
    have hc0_eq : c₁ 0 = c₂ 0 := by linarith
    have hc1_eq : c₁ 1 = c₂ 1 := by linarith
    ext j; fin_cases j
    · exact hc0_eq
    · exact hc1_eq
  have hZb : Zᵀ *ᵥ b = 0 := by
    ext j; fin_cases j <;> simp [Z, p, b, transpose_deimSelectionMatrix_mulVec]
  have hcoeff0 : gappyPodCoeff Q Z b = 0 := by rw [gappyPodCoeff_def, hZb, mulVec_zero]
  have happrox0 : gappyPodApprox Q Z b = 0 := by rw [gappyPodApprox_def, hcoeff0, mulVec_zero]
  have hQtb : (Qᵀ *ᵥ b) 0 = 1 := by norm_num [Q, b, mulVec, dotProduct, Fin.sum_univ_four]
  have hdef_ne : gappyPodDefect Q Z b ≠ 0 := by
    intro h0
    have hadd := gappyPodCoeff_eq_add_gappyPodDefect hZQ b
    rw [hcoeff0, h0, add_zero] at hadd
    have h := congrFun hadd 0; simp only [Pi.zero_apply] at h; linarith [hQtb]
  have hnorm_lhs : ‖WithLp.toLp 2 (b - gappyPodApprox Q Z b)‖ ^ 2 = 4 := by
    rw [happrox0, sub_zero, norm_toLp_sq_eq_dotProduct]
    norm_num [b, dotProduct, Fin.sum_univ_four]
  have hpyth := norm_sub_gappyPodApprox_sq_eq hQ hZQ b
  exact ⟨Q, p, b, hQ, hp, hZQ, hdef_ne, hnorm_lhs, hpyth.symm.trans hnorm_lhs⟩
end Witnesses

end Matrix
