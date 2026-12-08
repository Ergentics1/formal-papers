module

public import PaperLib.Probability.SpikedSampleCovariance.ProductSpiked.SpikedTruncation
public import PaperLib.Probability.SpikedSampleCovariance.SecularReduction
public import PaperLib.Probability.SpikedSampleCovariance.WalkCounting

import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Matrix Operator-Norm Perturbation and High-Moment Trace Bounds

This module collects two foundational operator-norm tools for spiked sample covariance matrices:

1. **Deterministic matrix operator-norm bounds** (`namespace Matrix`): Schur's test
   (`l2_opNorm_le_sqrt_mul_of_row_col_sum`), constant-matrix bound (`l2_opNorm_const_le`), and
   bilinear perturbation inequalities for `companionSampleCovariance` and
   `anisotropicSampleCovariance`.
2. **High-moment trace and tail operator-norm bounds** (`namespace ProbabilityTheory`): combining
   the bipartite closed-walk counting bounds in `WalkCounting` with entrywise independence gives
   `integral_trace_sampleCovariance_pow_le` and `measure_l2_opNorm_sampleCovariance_gt_le`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

section MatrixOpNormBounds

/-- **Schur's test** for real rectangular matrices: if every row `ℓ¹`-sum is at most `R` and every
column `ℓ¹`-sum is at most `C`, then the Euclidean operator norm satisfies `‖M‖ ≤ √(R * C)`. -/
theorem l2_opNorm_le_sqrt_mul_of_row_col_sum {p n : ℕ}
    (M : Matrix (Fin p) (Fin n) ℝ) {R C : ℝ} (hR0 : 0 ≤ R) (hC0 : 0 ≤ C)
    (hrow : ∀ i : Fin p, ∑ j : Fin n, |M i j| ≤ R)
    (hcol : ∀ j : Fin n, ∑ i : Fin p, |M i j| ≤ C) :
    ‖M‖ ≤ Real.sqrt (R * C) := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖(Matrix.toEuclideanLin M) x‖ ^ 2 ≤ R * C * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hrow_cs : ∀ i : Fin p,
        ‖((Matrix.toEuclideanLin M) x).ofLp i‖ ^ 2 ≤
          R * ∑ j : Fin n, |M i j| * ‖x.ofLp j‖ ^ 2 := fun i ↦ by
      have hval : ((Matrix.toEuclideanLin M) x).ofLp i = ∑ j : Fin n, M i j * x.ofLp j := rfl
      rw [hval, Real.norm_eq_abs, sq_abs]
      have habs : (∑ j : Fin n, M i j * x.ofLp j) ^ 2 ≤
          (∑ j : Fin n, (Real.sqrt |M i j|) * (Real.sqrt |M i j| * |x.ofLp j|)) ^ 2 := by
        have hle : |∑ j : Fin n, M i j * x.ofLp j| ≤
            ∑ j : Fin n, Real.sqrt |M i j| * (Real.sqrt |M i j| * |x.ofLp j|) := by
          calc |∑ j : Fin n, M i j * x.ofLp j|
              ≤ ∑ j : Fin n, |M i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, Real.sqrt |M i j| * (Real.sqrt |M i j| * |x.ofLp j|) :=
                Finset.sum_congr rfl fun j _ ↦ by
                  rw [abs_mul, ← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
        have hnn : 0 ≤ ∑ j : Fin n,
            Real.sqrt |M i j| * (Real.sqrt |M i j| * |x.ofLp j|) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j : Fin n ↦ Real.sqrt |M i j|)
        (fun j : Fin n ↦ Real.sqrt |M i j| * |x.ofLp j|)
      have h1 : ∑ j : Fin n, (Real.sqrt |M i j|) ^ 2 = ∑ j : Fin n, |M i j| :=
        Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (abs_nonneg _)
      have h2 : ∑ j : Fin n, (Real.sqrt |M i j| * |x.ofLp j|) ^ 2 =
          ∑ j : Fin n, |M i j| * ‖x.ofLp j‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [mul_pow, Real.sq_sqrt (abs_nonneg _), Real.norm_eq_abs, sq_abs]
      rw [h1, h2] at hcs
      refine (habs.trans hcs).trans ?_
      exact mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    calc ∑ i : Fin p, ‖((Matrix.toEuclideanLin M) x).ofLp i‖ ^ 2
        ≤ ∑ i : Fin p, R * ∑ j : Fin n, |M i j| * ‖x.ofLp j‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow_cs i
      _ = R * ∑ j : Fin n, (∑ i : Fin p, |M i j|) * ‖x.ofLp j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
      _ ≤ R * ∑ j : Fin n, C * ‖x.ofLp j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)) hR0
      _ = R * C * ∑ j : Fin n, ‖x.ofLp j‖ ^ 2 := by rw [← Finset.mul_sum, mul_assoc]
  have hle_sq : ‖(Matrix.toEuclideanLin M) x‖ ^ 2 ≤ (Real.sqrt (R * C) * ‖x‖) ^ 2 := by
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hR0 hC0)]
  exact le_of_sq_le_sq hle_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Symmetric Schur's test: if every row and every column `ℓ¹`-sum is at most `R`, then `‖M‖ ≤ R`.
-/
theorem l2_opNorm_le_of_row_col_sum {p n : ℕ}
    (M : Matrix (Fin p) (Fin n) ℝ) {R : ℝ} (hR0 : 0 ≤ R)
    (hrow : ∀ i : Fin p, ∑ j : Fin n, |M i j| ≤ R)
    (hcol : ∀ j : Fin n, ∑ i : Fin p, |M i j| ≤ R) :
    ‖M‖ ≤ R := by
  calc ‖M‖ ≤ Real.sqrt (R * R) := l2_opNorm_le_sqrt_mul_of_row_col_sum M hR0 hR0 hrow hcol
    _ = R := Real.sqrt_mul_self hR0

/-- Operator-norm bound for a constant `p × n` real matrix. -/
theorem l2_opNorm_const_le {p n : ℕ} (c : ℝ) :
    ‖Matrix.of (fun (_ : Fin p) (_ : Fin n) ↦ c)‖ ≤ Real.sqrt ((p : ℝ) * (n : ℝ)) * |c| := by
  refine (l2_opNorm_le_sqrt_sum_sq _).trans ?_
  simp only [Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]

/-- Operator-norm perturbation bound for `companionSampleCovariance A Z` when `Z` is perturbed. -/
theorem l2_opNorm_companionSampleCovariance_sub_le {p n : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) (Z₁ Z₂ : Matrix (Fin p) (Fin n) ℝ) :
    ‖companionSampleCovariance A Z₁ - companionSampleCovariance A Z₂‖ ≤
      ‖A‖ * ‖(Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂)‖ *
        (‖(Real.sqrt (n : ℝ))⁻¹ • Z₁‖ + ‖(Real.sqrt (n : ℝ))⁻¹ • Z₂‖) := by
  let Y₁ : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt (n : ℝ))⁻¹ • Z₁
  let Y₂ : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt (n : ℝ))⁻¹ • Z₂
  have hrewrite : ∀ Z : Matrix (Fin p) (Fin n) ℝ,
      companionSampleCovariance A Z =
        ((Real.sqrt (n : ℝ))⁻¹ • Z)ᵀ * A * ((Real.sqrt (n : ℝ))⁻¹ • Z) := fun Z ↦ by
    rw [companionSampleCovariance_def, Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  rw [hrewrite Z₁, hrewrite Z₂]
  have hdiff : Y₁ᵀ * A * Y₁ - Y₂ᵀ * A * Y₂ =
      (Y₁ - Y₂)ᵀ * A * Y₁ + Y₂ᵀ * A * (Y₁ - Y₂) := by
    simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    abel
  change ‖Y₁ᵀ * A * Y₁ - Y₂ᵀ * A * Y₂‖ ≤
    ‖A‖ * ‖(Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂)‖ * (‖Y₁‖ + ‖Y₂‖)
  rw [hdiff, show (Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂) = Y₁ - Y₂ by simp [Y₁, Y₂, smul_sub]]
  have hT : ∀ M : Matrix (Fin p) (Fin n) ℝ, ‖Mᵀ‖ = ‖M‖ := fun M ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have h1 : ‖(Y₁ - Y₂)ᵀ * A * Y₁‖ ≤ ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₁‖ := by
    calc ‖(Y₁ - Y₂)ᵀ * A * Y₁‖
        ≤ ‖(Y₁ - Y₂)ᵀ * A‖ * ‖Y₁‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(Y₁ - Y₂)ᵀ‖ * ‖A‖) * ‖Y₁‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₁‖ := by rw [hT]; ring
  have h2 : ‖Y₂ᵀ * A * (Y₁ - Y₂)‖ ≤ ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₂‖ := by
    calc ‖Y₂ᵀ * A * (Y₁ - Y₂)‖
        ≤ ‖Y₂ᵀ * A‖ * ‖Y₁ - Y₂‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Y₂ᵀ‖ * ‖A‖) * ‖Y₁ - Y₂‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ = ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₂‖ := by rw [hT]; ring
  calc ‖(Y₁ - Y₂)ᵀ * A * Y₁ + Y₂ᵀ * A * (Y₁ - Y₂)‖
      ≤ ‖(Y₁ - Y₂)ᵀ * A * Y₁‖ + ‖Y₂ᵀ * A * (Y₁ - Y₂)‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₁‖ + ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₂‖ := add_le_add h1 h2
    _ = ‖A‖ * ‖Y₁ - Y₂‖ * (‖Y₁‖ + ‖Y₂‖) := by ring

/-- Operator-norm perturbation bound for `anisotropicSampleCovariance A Z` when `Z` is perturbed. -/
theorem l2_opNorm_anisotropicSampleCovariance_sub_le {p n : ℕ}
    {A : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (Z₁ Z₂ : Matrix (Fin p) (Fin n) ℝ) :
    ‖anisotropicSampleCovariance A Z₁ - anisotropicSampleCovariance A Z₂‖ ≤
      ‖A‖ * ‖(Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂)‖ *
        (‖(Real.sqrt (n : ℝ))⁻¹ • Z₁‖ + ‖(Real.sqrt (n : ℝ))⁻¹ • Z₂‖) := by
  let S := CFC.sqrt A
  have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).1
  have hS_T : Sᵀ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hS_norm_sq : ‖S‖ * ‖S‖ = ‖A‖ := by
    have h1 := Matrix.l2_opNorm_conjTranspose_mul_self S
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hS_T, hS_sq] at h1
    exact h1.symm
  let Y₁ : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt (n : ℝ))⁻¹ • Z₁
  let Y₂ : Matrix (Fin p) (Fin n) ℝ := (Real.sqrt (n : ℝ))⁻¹ • Z₂
  have hrew : ∀ Z : Matrix (Fin p) (Fin n) ℝ,
      anisotropicSampleCovariance A Z =
        S * ((Real.sqrt (n : ℝ))⁻¹ • Z) * (((Real.sqrt (n : ℝ))⁻¹ • Z)ᵀ) * S := fun Z ↦ by
    rw [anisotropicSampleCovariance_eq_self_mul_transpose A Z]
    simp only [S, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, Matrix.transpose_mul,
      hS_T, Matrix.mul_assoc]
  rw [hrew Z₁, hrew Z₂]
  have hdiff : S * Y₁ * Y₁ᵀ * S - S * Y₂ * Y₂ᵀ * S =
      S * (Y₁ - Y₂) * Y₁ᵀ * S + S * Y₂ * (Y₁ - Y₂)ᵀ * S := by
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
    abel
  change ‖S * Y₁ * Y₁ᵀ * S - S * Y₂ * Y₂ᵀ * S‖ ≤
    ‖A‖ * ‖(Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂)‖ * (‖Y₁‖ + ‖Y₂‖)
  rw [hdiff, show (Real.sqrt (n : ℝ))⁻¹ • (Z₁ - Z₂) = Y₁ - Y₂ by simp [Y₁, Y₂, smul_sub]]
  have hT : ∀ M : Matrix (Fin p) (Fin n) ℝ, ‖Mᵀ‖ = ‖M‖ := fun M ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose M
  have h1 : ‖S * (Y₁ - Y₂) * Y₁ᵀ * S‖ ≤ ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₁‖ := by
    calc ‖S * (Y₁ - Y₂) * Y₁ᵀ * S‖
        ≤ ‖S * (Y₁ - Y₂) * Y₁ᵀ‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S * (Y₁ - Y₂)‖ * ‖Y₁ᵀ‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖S‖ * ‖Y₁ - Y₂‖) * ‖Y₁ᵀ‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = (‖S‖ * ‖S‖) * ‖Y₁ - Y₂‖ * ‖Y₁‖ := by rw [hT]; ring
      _ = ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₁‖ := by rw [hS_norm_sq]
  have h2 : ‖S * Y₂ * (Y₁ - Y₂)ᵀ * S‖ ≤ ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₂‖ := by
    calc ‖S * Y₂ * (Y₁ - Y₂)ᵀ * S‖
        ≤ ‖S * Y₂ * (Y₁ - Y₂)ᵀ‖ * ‖S‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖S * Y₂‖ * ‖(Y₁ - Y₂)ᵀ‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ ((‖S‖ * ‖Y₂‖) * ‖(Y₁ - Y₂)ᵀ‖) * ‖S‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
            (norm_nonneg _)
      _ = (‖S‖ * ‖S‖) * ‖Y₁ - Y₂‖ * ‖Y₂‖ := by rw [hT]; ring
      _ = ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₂‖ := by rw [hS_norm_sq]
  calc ‖S * (Y₁ - Y₂) * Y₁ᵀ * S + S * Y₂ * (Y₁ - Y₂)ᵀ * S‖
      ≤ ‖S * (Y₁ - Y₂) * Y₁ᵀ * S‖ + ‖S * Y₂ * (Y₁ - Y₂)ᵀ * S‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₁‖ + ‖A‖ * ‖Y₁ - Y₂‖ * ‖Y₂‖ := add_le_add h1 h2
    _ = ‖A‖ * ‖Y₁ - Y₂‖ * (‖Y₁‖ + ‖Y₂‖) := by ring

end MatrixOpNormBounds

end Matrix

namespace ProbabilityTheory

section HighMomentOpNormBounds

private lemma canonWalk_cast_w_val {m v₁ v₂ : ℕ} (h : v₁ = v₂) (cw : CanonWalk m v₁)
    (t : Fin (2 * m + 1)) : ((h ▸ cw : CanonWalk m v₂).w t).val = (cw.w t).val := by
  subst h; rfl

/-- **High-moment trace expectation bound**: for any `p × n` matrix `W` of independent mean-0,
variance-1 random variables bounded pointwise by `|W ω i j| ≤ B` (`1 ≤ B`), if `p ≤ K * n`
(`1 ≤ K`) and `(m + 1) ^ 4 * B ^ 2 / n ≤ 1 / 2` (`1 ≤ m`), then
`E[tr((n⁻¹ W Wᵀ)^m)] ≤ 2 * K * n * (16 * K) ^ m`. -/
theorem integral_trace_sampleCovariance_pow_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n m K : ℕ}
    (hn : 0 < n) (hm : 0 < m) (hK : 1 ≤ K) (hpK : p ≤ K * n)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} {B : ℝ} (hB1 : 1 ≤ B)
    (hind : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ W ω ij.1 ij.2) P)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ W ω i j) P)
    (hmean : ∀ i j, ∫ ω, W ω i j ∂P = 0)
    (hvar : ∀ i j, ∫ ω, (W ω i j) ^ 2 ∂P = 1)
    (hbdd : ∀ ω i j, |W ω i j| ≤ B)
    (hstep : ((m + 1 : ℝ) ^ 4 * B ^ 2) / (n : ℝ) ≤ 1 / 2) :
    ∫ ω, Matrix.trace (((((n : ℝ)⁻¹ • (W ω * (W ω)ᵀ)) ^ m))) ∂P ≤
      2 * (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m := by
  have hscale : ∀ ω, Matrix.trace ((((n : ℝ)⁻¹ • (W ω * (W ω)ᵀ)) ^ m)) =
      ((n : ℝ) ^ m)⁻¹ * Matrix.trace ((W ω * (W ω)ᵀ) ^ m) := fun ω ↦ by
    rw [smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow]
  simp_rw [hscale, integral_const_mul, trace_mul_transpose_pow_eq_sum_walks hm]
  have hint_walk : ∀ ij : (Fin m → Fin p) × (Fin m → Fin n),
      Integrable (fun ω ↦ ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2) P := by
    intro ij
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod _ fun s _ ↦ hmeas _ _) (B ^ (2 * m))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    calc ∏ s : Fin (2 * m), |W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2|
        ≤ ∏ _s : Fin (2 * m), B :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun s _ ↦ hbdd ω _ _)
      _ = B ^ (2 * m) := by simp
  rw [integral_finsetSum _ fun ij _ ↦ hint_walk ij]
  have hwalk_exp : ∀ ij : (Fin m → Fin p) × (Fin m → Fin n),
      (∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P) =
      ∏ e ∈ Finset.image (walkEdge hm ij) Finset.univ,
        ∫ ω, (W ω e.1 e.2) ^
          (Finset.univ.filter (fun s : Fin (2 * m) ↦ walkEdge hm ij s = e)).card ∂P := by
    intro ij
    let E := Finset.image (walkEdge hm ij) Finset.univ
    let mult (e : Fin p × Fin n) : ℕ :=
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ walkEdge hm ij s = e)).card
    have hgroup : ∀ ω, (∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2) =
        ∏ e : E, (W ω e.1.1 e.1.2) ^ mult e.1 := fun ω ↦ by
      rw [Finset.prod_coe_sort E (fun e ↦ (W ω e.1 e.2) ^ mult e)]
      symm
      calc ∏ e ∈ E, (W ω e.1 e.2) ^ mult e
          = ∏ e ∈ E, ∏ _s ∈ Finset.univ.filter (fun s : Fin (2 * m) ↦ walkEdge hm ij s = e),
              W ω e.1 e.2 := by simp [mult]
        _ = ∏ e ∈ E, ∏ s ∈ Finset.univ.filter (fun s : Fin (2 * m) ↦ walkEdge hm ij s = e),
              W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 :=
            Finset.prod_congr rfl fun e _ ↦ Finset.prod_congr rfl fun s hs ↦ by
              rw [(Finset.mem_filter.mp hs).2]
        _ = ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 := by
            rw [← Finset.prod_fiberwise_of_maps_to (g := walkEdge hm ij) (t := E)
              (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s))]
    simp_rw [hgroup]
    have hind_E : iIndepFun (fun e : E ↦ fun ω ↦ (W ω e.1.1 e.1.2) ^ mult e.1) P :=
      (hind.precomp Subtype.val_injective).comp (fun e x ↦ x ^ mult e.1)
        (fun e ↦ (continuous_pow _).measurable)
    rw [hind_E.integral_fun_prod_eq_prod_integral (fun e ↦ (hmeas e.1.1 e.1.2).pow (mult e.1))]
    exact Finset.prod_coe_sort E (fun e ↦ ∫ ω, (W ω e.1 e.2) ^ mult e ∂P)
  let Valid := Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
    isValidWalk hm ij)
  have hsum_valid :
      (∑ ij : (Fin m → Fin p) × (Fin m → Fin n),
        ∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P) =
      ∑ ij ∈ Valid,
        ∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ij _ hnot ↦ ?_
    rw [hwalk_exp ij]
    simp only [Valid, Finset.mem_filter, Finset.mem_univ, true_and, isValidWalk_iff,
      not_forall, not_le] at hnot
    obtain ⟨s, hs⟩ := hnot
    have hpos : 0 < (Finset.univ.filter (fun t : Fin (2 * m) ↦
        walkEdge hm ij t = walkEdge hm ij s)).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    have h1 : (Finset.univ.filter (fun t : Fin (2 * m) ↦
        walkEdge hm ij t = walkEdge hm ij s)).card = 1 := by omega
    refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ s)) ?_
    simp only [h1, pow_one]
    exact hmean _ _
  rw [hsum_valid]
  have hvalid_bound : ∀ ij (hij : ij ∈ Valid),
      (∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P) ≤
        B ^ (2 * (m + 1 - (canonicalizeWalk hm ij (Finset.mem_filter.mp hij).2).1)) := by
    intro ij hij
    have hmult : isValidWalk hm ij := (Finset.mem_filter.mp hij).2
    let E := Finset.image (walkEdge hm ij) Finset.univ
    let mult (e : Fin p × Fin n) : ℕ :=
      (Finset.univ.filter (fun s : Fin (2 * m) ↦ walkEdge hm ij s = e)).card
    have hsum_mult : ∑ e ∈ E, mult e = 2 * m := by
      have h := Finset.card_eq_sum_card_fiberwise (f := walkEdge hm ij) (s := Finset.univ)
        (t := E) (fun s _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ s))
      simpa [mult] using h.symm
    have hge2 : ∀ e ∈ E, 2 ≤ mult e := fun e he ↦ by
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he; exact hmult s
    have hE_ge : (canonicalizeWalk hm ij hmult).1 - 1 ≤ E.card :=
      canonicalizeWalk_edge_card_ge hm ij hmult
    rw [hwalk_exp ij]
    have hprod_le : |∏ e ∈ E, ∫ ω, (W ω e.1 e.2) ^ mult e ∂P| ≤ B ^ (2 * m - 2 * E.card) := by
      rw [Finset.abs_prod]
      calc ∏ e ∈ E, |∫ ω, (W ω e.1 e.2) ^ mult e ∂P|
          ≤ ∏ e ∈ E, B ^ (mult e - 2) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e he ↦ ?_
            have hge := hge2 e he
            calc |∫ ω, (W ω e.1 e.2) ^ mult e ∂P|
                ≤ ∫ ω, |(W ω e.1 e.2) ^ mult e| ∂P := abs_integral_le_integral_abs
              _ ≤ ∫ ω, B ^ (mult e - 2) * (W ω e.1 e.2) ^ 2 ∂P := by
                  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
                    ((Integrable.of_bound ((hmeas e.1 e.2).pow 2) (B ^ 2) (ae_of_all _ fun ω ↦ by
                      dsimp only [Pi.pow_apply]
                      rw [Real.norm_eq_abs, abs_pow]
                      exact pow_le_pow_left₀ (abs_nonneg _) (hbdd ω _ _) 2)).const_mul _)
                    (ae_of_all _ fun ω ↦ ?_)
                  dsimp only
                  rw [abs_pow]
                  have hsplit : mult e = (mult e - 2) + 2 := by omega
                  conv_lhs => rw [hsplit, pow_add]
                  rw [sq_abs]
                  exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (abs_nonneg _) (hbdd ω _ _) _) (sq_nonneg _)
              _ = B ^ (mult e - 2) := by rw [integral_const_mul, hvar, mul_one]
        _ = B ^ (∑ e ∈ E, (mult e - 2)) := Finset.prod_pow_eq_pow_sum _ _ _
        _ = B ^ (2 * m - 2 * E.card) := by
            congr 1
            have hsub_sum : ∑ e ∈ E, (mult e - 2) + 2 * E.card = ∑ e ∈ E, mult e := by
              calc (∑ e ∈ E, (mult e - 2)) + 2 * E.card
                  = ∑ e ∈ E, ((mult e - 2) + 2) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
                _ = ∑ e ∈ E, mult e :=
                    Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel (hge2 e he)
            omega
    have hv_pos := canonicalizeWalk_v_pos hm ij hmult
    have hexp_le : 2 * m - 2 * E.card ≤
        2 * (m + 1 - (canonicalizeWalk hm ij hmult).1) := by omega
    exact (le_abs_self _).trans (hprod_le.trans (pow_le_pow_right₀ hB1 hexp_le))
  let validOfV (v : ℕ) : Finset ((Fin m → Fin p) × (Fin m → Fin n)) :=
    Valid.filter (fun ij ↦
      if h : isValidWalk hm ij then (canonicalizeWalk hm ij h).1 = v else False)
  have hsum_le :
      (∑ ij ∈ Valid,
        ∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P) ≤
      ∑ v ∈ Finset.Icc 1 (m + 1),
        (16 ^ m * (m + 1) ^ (4 * (m + 1 - v)) * (K * n) ^ v : ℝ) *
          B ^ (2 * (m + 1 - v)) := by
    have hV_sub : Valid ⊆ (Finset.Icc 1 (m + 1)).biUnion validOfV := by
      intro ij hij
      have hmult : isValidWalk hm ij := (Finset.mem_filter.mp hij).2
      refine Finset.mem_biUnion.mpr ⟨(canonicalizeWalk hm ij hmult).1,
        Finset.mem_Icc.mpr ⟨canonicalizeWalk_v_pos hm ij hmult,
          (canonicalizeWalk hm ij hmult).2.2⟩,
        Finset.mem_filter.mpr ⟨hij, by simp [hmult]⟩⟩
    calc (∑ ij ∈ Valid,
            ∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P)
        ≤ ∑ ij ∈ Valid,
            if h : ij ∈ Valid then
              B ^ (2 * (m + 1 - (canonicalizeWalk hm ij (Finset.mem_filter.mp h).2).1))
            else 0 :=
          Finset.sum_le_sum fun ij hij ↦ by
            simp only [hij, ↓reduceDIte]
            exact hvalid_bound ij hij
      _ = ∑ v ∈ Finset.Icc 1 (m + 1),
            ((validOfV v).card : ℝ) * B ^ (2 * (m + 1 - v)) := by
          symm
          have hfiber_sum : ∀ v ∈ Finset.Icc 1 (m + 1),
              ((validOfV v).card : ℝ) * B ^ (2 * (m + 1 - v)) =
              ∑ ij ∈ validOfV v,
                if h : ij ∈ Valid then
                  B ^ (2 * (m + 1 - (canonicalizeWalk hm ij (Finset.mem_filter.mp h).2).1))
                else 0 := fun v _ ↦ by
            rw [← nsmul_eq_mul, ← Finset.sum_const]
            refine Finset.sum_congr rfl fun ij hij ↦ ?_
            have hijV : ij ∈ Valid := (Finset.mem_filter.mp hij).1
            have hmult : isValidWalk hm ij := (Finset.mem_filter.mp hijV).2
            have hv_eq : (canonicalizeWalk hm ij hmult).1 = v := by
              have h2 := (Finset.mem_filter.mp hij).2
              simpa [hmult] using h2
            simp [hijV, hv_eq]
          rw [Finset.sum_congr rfl hfiber_sum, ← Finset.sum_biUnion]
          · congr 1
            exact Finset.Subset.antisymm
              (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _) hV_sub
          · intro v₁ _ v₂ _ hne
            refine Finset.disjoint_left.mpr fun ij h1 h2 ↦ ?_
            have hmult : isValidWalk hm ij :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
            have hv1 : (canonicalizeWalk hm ij hmult).1 = v₁ := by
              simpa [hmult] using (Finset.mem_filter.mp h1).2
            have hv2 : (canonicalizeWalk hm ij hmult).1 = v₂ := by
              simpa [hmult] using (Finset.mem_filter.mp h2).2
            exact hne (hv1.symm.trans hv2)
      _ ≤ ∑ v ∈ Finset.Icc 1 (m + 1),
            (16 ^ m * (m + 1) ^ (4 * (m + 1 - v)) * (K * n) ^ v : ℝ) *
              B ^ (2 * (m + 1 - v)) := by
          refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hv_le : v ≤ m + 1 := (Finset.mem_Icc.mp hv).2
          have hVv_card : (validOfV v).card ≤ Nat.card (CanonWalk m v) * (K * n) ^ v := by
            let S_cw : Finset (CanonWalk m v) := Set.Finite.toFinset (Set.toFinite Set.univ)
            have hVv_sub : validOfV v ⊆ S_cw.biUnion (fun cw ↦
                Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
                  hasCanonWalk hm cw ij)) := by
              intro ij hij
              have hijV : ij ∈ Valid := (Finset.mem_filter.mp hij).1
              have hmult : isValidWalk hm ij := (Finset.mem_filter.mp hijV).2
              have hv_eq : (canonicalizeWalk hm ij hmult).1 = v := by
                simpa [hmult] using (Finset.mem_filter.mp hij).2
              let cw0 : CanonWalk m v := hv_eq ▸ (canonicalizeWalk hm ij hmult).2.1
              refine Finset.mem_biUnion.mpr ⟨cw0, by simp [S_cw], ?_⟩
              rw [@Finset.mem_filter _ _ (instDecidableHasCanonWalk hm cw0)]
              refine ⟨Finset.mem_univ _, ?_⟩
              rw [hasCanonWalk_def]
              simp only [hmult, ↓reduceDIte]
              exact ⟨hv_eq, fun t ↦ (canonWalk_cast_w_val hv_eq _ t).symm⟩
            calc (validOfV v).card
                ≤ ∑ cw ∈ S_cw, (Finset.univ.filter (fun ij : (Fin m → Fin p) × (Fin m → Fin n) ↦
                    hasCanonWalk hm cw ij)).card :=
                  (Finset.card_le_card hVv_sub).trans Finset.card_biUnion_le
              _ ≤ ∑ _cw ∈ S_cw, (K * n) ^ v :=
                  Finset.sum_le_sum fun cw _ ↦ card_walks_of_canonWalk_le hm cw hK hpK
              _ = S_cw.card * (K * n) ^ v := by rw [Finset.sum_const, smul_eq_mul]
              _ = Nat.card (CanonWalk m v) * (K * n) ^ v := by
                  congr 1
                  rw [← Fintype.card_coe S_cw, ← Nat.card_eq_fintype_card]
                  exact Nat.card_eq_of_bijective (fun x : S_cw ↦ x.1)
                    ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, by simp [S_cw]⟩, rfl⟩⟩
          have hbound_nat : (validOfV v).card ≤
              16 ^ m * (m + 1) ^ (4 * (m + 1 - v)) * (K * n) ^ v :=
            hVv_card.trans (Nat.mul_le_mul_right _
              ((card_canonWalk_le m v).trans
                (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hv_le _))))
          exact_mod_cast hbound_nat
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hK_ge1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  calc ((n : ℝ) ^ m)⁻¹ *
        ∑ ij ∈ Valid,
          ∫ ω, ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 ∂P
      ≤ ((n : ℝ) ^ m)⁻¹ * ∑ v ∈ Finset.Icc 1 (m + 1),
          (16 ^ m * (m + 1) ^ (4 * (m + 1 - v)) * (K * n) ^ v : ℝ) *
            B ^ (2 * (m + 1 - v)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m *
          ∑ r ∈ Finset.range (m + 1), ((1 / 2 : ℝ)) ^ r := by
        rw [Finset.mul_sum, Finset.mul_sum]
        have hreindex :
            (∑ v ∈ Finset.Icc 1 (m + 1),
              ((n : ℝ) ^ m)⁻¹ *
                ((16 ^ m * (m + 1) ^ (4 * (m + 1 - v)) * (K * n) ^ v : ℝ) *
                  B ^ (2 * (m + 1 - v)))) =
            ∑ r ∈ Finset.range (m + 1),
              ((n : ℝ) ^ m)⁻¹ *
                ((16 ^ m * (m + 1) ^ (4 * r) * (K * n) ^ (m + 1 - r) : ℝ) *
                  B ^ (2 * r)) := by
          refine Finset.sum_bij (fun v _ ↦ m + 1 - v)
            (fun v hv ↦ by rw [Finset.mem_Icc] at hv; rw [Finset.mem_range]; omega)
            (fun v₁ hv₁ v₂ hv₂ heq ↦ by rw [Finset.mem_Icc] at hv₁ hv₂; omega)
            (fun r hr ↦ ⟨m + 1 - r, by
              rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega, by
              rw [Finset.mem_range] at hr; omega⟩)
            (fun v hv ↦ by
              rw [Finset.mem_Icc] at hv
              have hvv : m + 1 - (m + 1 - v) = v := by omega
              rw [hvv])
        rw [hreindex]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hKv : (K : ℝ) ^ (m + 1 - r) ≤ (K : ℝ) ^ (m + 1) :=
          pow_le_pow_right₀ hK_ge1 (by omega)
        have hnv : ((n : ℝ) ^ m)⁻¹ * (n : ℝ) ^ (m + 1 - r) = (n : ℝ) * ((n : ℝ) ^ r)⁻¹ := by
          have h1 : (n : ℝ) ^ (m + 1 - r) * (n : ℝ) ^ r = (n : ℝ) * (n : ℝ) ^ m := by
            rw [← pow_add, show m + 1 - r + r = m + 1 by omega, pow_succ']
          field_simp [hn_pos.ne']
          linarith
        have hstep_r : (((m + 1 : ℝ) ^ 4 * B ^ 2) / (n : ℝ)) ^ r ≤ (1 / 2 : ℝ) ^ r :=
          pow_le_pow_left₀ (by positivity) hstep r
        have hpow_rewrite :
            ((m + 1 : ℝ) ^ (4 * r) * B ^ (2 * r)) * ((n : ℝ) ^ r)⁻¹ =
              (((m + 1 : ℝ) ^ 4 * B ^ 2) / (n : ℝ)) ^ r := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv]
        calc ((n : ℝ) ^ m)⁻¹ *
              ((16 ^ m * (m + 1) ^ (4 * r) * (K * n) ^ (m + 1 - r) : ℝ) * B ^ (2 * r))
            = (16 : ℝ) ^ m * (K : ℝ) ^ (m + 1 - r) *
                (((n : ℝ) ^ m)⁻¹ * (n : ℝ) ^ (m + 1 - r)) *
                ((m + 1 : ℝ) ^ (4 * r) * B ^ (2 * r)) := by
              rw [mul_pow]; ring
          _ = (16 : ℝ) ^ m * (K : ℝ) ^ (m + 1 - r) * (n : ℝ) *
                (((m + 1 : ℝ) ^ (4 * r) * B ^ (2 * r)) * ((n : ℝ) ^ r)⁻¹) := by
              rw [hnv]; ring
          _ ≤ (16 : ℝ) ^ m * (K : ℝ) ^ (m + 1) * (n : ℝ) * (1 / 2 : ℝ) ^ r := by
              rw [hpow_rewrite]
              refine mul_le_mul ?_ hstep_r (by positivity) (by positivity)
              refine mul_le_mul_of_nonneg_right ?_ hn_pos.le
              exact mul_le_mul_of_nonneg_left hKv (by positivity)
          _ = (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m * (1 / 2 : ℝ) ^ r := by
              rw [mul_pow, pow_succ]; ring
    _ ≤ 2 * (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m := by
        have hgeom : ∑ r ∈ Finset.range (m + 1), ((1 / 2 : ℝ)) ^ r ≤ 2 := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 1) := by positivity
          have heq : ((1 / 2 : ℝ) ^ (m + 1) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (m + 1) := by ring
          linarith
        nlinarith [show (0 : ℝ) ≤ (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m by positivity]

/-- **Coarse operator-norm tail bound** from the high-moment trace inequality: under the hypotheses
of `integral_trace_sampleCovariance_pow_le`,
`P {ω | 32 * K < ‖n⁻¹ • (W ω * (W ω)ᵀ)‖} ≤ ENNReal.ofReal (2 * K * n * 2⁻¹ ^ m)`. -/
theorem measure_l2_opNorm_sampleCovariance_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p n m K : ℕ}
    (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) (hK : 1 ≤ K) (hpK : p ≤ K * n)
    {W : Ω → Matrix (Fin p) (Fin n) ℝ} {B : ℝ} (hB1 : 1 ≤ B)
    (hind : iIndepFun (fun ij : Fin p × Fin n ↦ fun ω ↦ W ω ij.1 ij.2) P)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ W ω i j) P)
    (hmean : ∀ i j, ∫ ω, W ω i j ∂P = 0)
    (hvar : ∀ i j, ∫ ω, (W ω i j) ^ 2 ∂P = 1)
    (hbdd : ∀ ω i j, |W ω i j| ≤ B)
    (hstep : ((m + 1 : ℝ) ^ 4 * B ^ 2) / (n : ℝ) ≤ 1 / 2) :
    P {ω | (32 * (K : ℝ)) < ‖((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)‖} ≤
      ENNReal.ofReal (2 * (K : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  have htr_ge : ∀ ω, ‖((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)‖ ^ m ≤
      Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m) := fun ω ↦ by
    let M : Matrix (Fin p) (Fin p) ℝ := ((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)
    have hM_psd : M.PosSemidef := by
      have hWW : (W ω * (W ω)ᵀ).PosSemidef := by
        simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
          Matrix.posSemidef_self_mul_conjTranspose (W ω)
      exact hWW.smul (inv_nonneg.mpr (Nat.cast_nonneg n))
    have hspec : (M ^ m).trace = ∑ i : Fin p, (hM_psd.isHermitian.eigenvalues i) ^ m := by
      have hpow_spec : M ^ m =
          (hM_psd.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) *
          Matrix.diagonal (hM_psd.isHermitian.eigenvalues ^ m) *
          star (hM_psd.isHermitian.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) := by
        have hst := congrArg (· ^ m) hM_psd.isHermitian.spectral_theorem
        rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.diagonal_pow] at hst
        simpa [RCLike.ofReal_real_eq_id, Function.comp_id] using hst
      rw [hpow_spec, Matrix.trace_mul_cycle,
        Unitary.star_mul_self_of_mem hM_psd.isHermitian.eigenvectorUnitary.2, Matrix.one_mul,
        Matrix.trace_diagonal]
      simp only [Pi.pow_apply]
    rw [hspec]
    have hne : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
    change ‖M‖ ^ m ≤ ∑ i : Fin p, hM_psd.isHermitian.eigenvalues i ^ m
    rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hM_psd.isHermitian]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin p,
        ‖hM_psd.isHermitian.eigenvalues‖ = ‖hM_psd.isHermitian.eigenvalues i₀‖ := by
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin p ↦ ‖hM_psd.isHermitian.eigenvalues i‖) Finset.univ_nonempty
      refine ⟨i₀, le_antisymm ?_ (norm_le_pi_norm _ i₀)⟩
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ hi₀ i (Finset.mem_univ i)
    rw [hi₀, Real.norm_of_nonneg (hM_psd.eigenvalues_nonneg i₀)]
    exact Finset.single_le_sum (fun i _ ↦ pow_nonneg (hM_psd.eigenvalues_nonneg i) m)
      (Finset.mem_univ i₀)
  have htr_nn : ∀ ω, 0 ≤ Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m) := fun ω ↦
    (pow_nonneg (norm_nonneg _) m).trans (htr_ge ω)
  have htr_int : Integrable (fun ω ↦ Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m)) P := by
    have hscale : ∀ ω, Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m) =
        ((n : ℝ) ^ m)⁻¹ * ∑ ij : (Fin m → Fin p) × (Fin m → Fin n),
          ∏ s : Fin (2 * m), W ω (walkEdge hm ij s).1 (walkEdge hm ij s).2 := fun ω ↦ by
      rw [smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow,
        trace_mul_transpose_pow_eq_sum_walks hm]
    simp_rw [hscale]
    refine (integrable_finsetSum _ fun ij _ ↦ ?_).const_mul _
    refine Integrable.of_bound
      (Finset.aestronglyMeasurable_fun_prod _ fun s _ ↦ hmeas _ _) (B ^ (2 * m))
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun s _ ↦ hbdd ω _ _)).trans_eq (by simp)
  have hsub : {ω | (32 * (K : ℝ)) < ‖((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)‖} ⊆
      {ω | (32 * (K : ℝ)) ^ m ≤ Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m)} := by
    intro ω hω
    exact (pow_le_pow_left₀ (by positivity) (le_of_lt hω) m).trans (htr_ge ω)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ htr_nn) htr_int
    ((32 * (K : ℝ)) ^ m)
  have hexp := integral_trace_sampleCovariance_pow_le hn hm hK hpK hB1 hind hmeas hmean hvar
    hbdd hstep
  have hreal_le : P.real {ω | (32 * (K : ℝ)) ^ m ≤
      Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m)} ≤
      2 * (K : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    have hpos : (0 : ℝ) < (32 * (K : ℝ)) ^ m := by positivity
    have hmul := hmarkov.trans hexp
    have hrew : (32 * (K : ℝ)) ^ m * (2 * (K : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ m) =
        2 * (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m := by
      have h1 : (32 * (K : ℝ)) ^ m * (2 : ℝ)⁻¹ ^ m = (16 * (K : ℝ)) ^ m := by
        rw [← mul_pow]; congr 1; ring
      calc (32 * (K : ℝ)) ^ m * (2 * (K : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ m)
          = 2 * (K : ℝ) * (n : ℝ) * ((32 * (K : ℝ)) ^ m * (2 : ℝ)⁻¹ ^ m) := by ring
        _ = 2 * (K : ℝ) * (n : ℝ) * (16 * (K : ℝ)) ^ m := by rw [h1]
    have hstep1 : (32 * (K : ℝ)) ^ m *
        P.real {ω | (32 * (K : ℝ)) ^ m ≤ Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m)} ≤
        (32 * (K : ℝ)) ^ m * (2 * (K : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ m) := by
      rw [hrew]; exact hmul
    exact le_of_mul_le_mul_left hstep1 hpos
  calc P {ω | (32 * (K : ℝ)) < ‖((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)‖}
      ≤ P {ω | (32 * (K : ℝ)) ^ m ≤ Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m)} :=
        measure_mono hsub
    _ = ENNReal.ofReal (P.real {ω | (32 * (K : ℝ)) ^ m ≤
          Matrix.trace ((((n : ℝ)⁻¹) • (W ω * (W ω)ᵀ)) ^ m)}) := by
        simp [Measure.real, measure_ne_top]
    _ ≤ ENNReal.ofReal (2 * (K : ℝ) * (n : ℝ) * (2 : ℝ)⁻¹ ^ m) :=
        ENNReal.ofReal_le_ofReal hreal_le

end HighMomentOpNormBounds

end ProbabilityTheory
