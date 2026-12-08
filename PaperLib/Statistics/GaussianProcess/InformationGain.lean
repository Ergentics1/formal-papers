/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ReproducingKernel.ProductKernel
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import PaperLib.Statistics.GaussianProcess.Calibration
public import PaperLib.Statistics.GaussianProcess.SquaredExponential

import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.NumericalAnalysis.Approximation.Kernel
import PaperLib.Statistics.Sequential.EllipticalPotential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.CompProd

/-!
# Gaussian Process Posterior Ridge Identities and Maximal Information Gain

This module develops posterior predictive moments for zero-mean Gaussian process regression under
additive isotropic Gaussian noise, reproducing-kernel Hilbert space (RKHS) ridge identities,
one-step Schur determinant and inverse quadratic-form recursions, Shannon mutual information of
finite Gaussian process evaluations, and the cumulative predictive variance and width bounds of
Srinivas, Krause, Kakade, and Seeger (2012).

## Main declarations

* `ProbabilityTheory.gpPostMean`, `ProbabilityTheory.gpPostVar`, `ProbabilityTheory.gpPostStd`:
  posterior predictive mean, variance, and standard deviation of `k : X → X → ℝ` at noise `σ : ℝ`.
* `ProbabilityTheory.rkhs_norm_sub_kerFun_sq_add_eq_gpPostVar`,
  `ProbabilityTheory.abs_sub_gpPostMean_le_norm_mul_gpPostStd`,
  `ProbabilityTheory.sq_mul_gpPostMean_le_gpPostVar_mul_quadForm`: RKHS ridge variance identity,
  noiseless interpolation bias bound, and observation-noise Cauchy--Schwarz inequality.
* `ProbabilityTheory.det_one_add_inv_sq_smul_gramMatrix_succ`,
  `ProbabilityTheory.quadForm_nuggetMatrix_inv_succ`: one-step Schur determinant and regularized
  inverse quadratic-form recursions on `Fin (n + 1)`.
* `ProbabilityTheory.gpSampleInfoGain`, `ProbabilityTheory.gpMaxInfoGain`,
  `ProbabilityTheory.gpSampleInfoGain_eq_sum`,
  `ProbabilityTheory.mutualInfoRV_add_multivariateGaussian`,
  `ProbabilityTheory.IsMeanCovGaussianProcess.mutualInfoRV_toLp_add`: sample and maximal GP
  information gain, telescopic decomposition, and exact KL mutual information identities.
* `ProbabilityTheory.sum_min_one_gpPostVar_le_sample`, `ProbabilityTheory.sum_gpPostVar_le_sample`,
  `ProbabilityTheory.sum_gpPostStd_le_sample`, `ProbabilityTheory.sum_gpPostStd_le_max`: capped
  variance sums, Srinivas width-sum bounds, and concrete sharpness witnesses.
-/

public section

open Finset MeasureTheory Matrix Real
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

namespace ProbabilityTheory

open PaperLib.ProbabilityTheory

/-! ### 1. Posterior predictive mean, variance, standard deviation, and kriging bridges -/

section PosteriorDefs

variable {X : Type*}

/-- Posterior predictive mean $\mu_n(z) = k_x(z)^\top (K_x + \sigma^2 I_\iota)^{-1} y$. -/
noncomputable def gpPostMean (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → ℝ) (z : X) : ℝ :=
  RKHS.kernelVec k x z ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ y)

/-- Definitional equation for `ProbabilityTheory.gpPostMean`. -/
theorem gpPostMean_def (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y : ι → ℝ) (z : X) :
    gpPostMean k σ x y z =
      RKHS.kernelVec k x z ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ y) := by rfl

/-- With an empty observation index set, `gpPostMean` vanishes. -/
@[simp, grind =]
theorem gpPostMean_empty (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (x : ι → X) (y : ι → ℝ) (z : X) : gpPostMean k σ x y z = 0 := by simp [gpPostMean]

/-- At the zero observation vector, `gpPostMean` vanishes. -/
@[simp, grind =]
theorem gpPostMean_zero_obs (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : X) : gpPostMean k σ x 0 z = 0 := by simp [gpPostMean]

/-- Additivity of `gpPostMean` in the observation vector `y`. -/
theorem gpPostMean_add (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y₁ y₂ : ι → ℝ) (z : X) :
    gpPostMean k σ x (y₁ + y₂) z = gpPostMean k σ x y₁ z + gpPostMean k σ x y₂ z := by
  simp [gpPostMean, mulVec_add, dotProduct_add]

/-- Scalar homogeneity of `gpPostMean` in the observation vector `y`. -/
theorem gpPostMean_smul (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (c : ℝ) (y : ι → ℝ) (z : X) :
    gpPostMean k σ x (c • y) z = c * gpPostMean k σ x y z := by
  simp [gpPostMean, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Linearity of `gpPostMean` under subtraction in `y`. -/
theorem gpPostMean_sub (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (y₁ y₂ : ι → ℝ) (z : X) :
    gpPostMean k σ x (y₁ - y₂) z = gpPostMean k σ x y₁ z - gpPostMean k σ x y₂ z := by
  simp [gpPostMean, mulVec_sub, dotProduct_sub]

private lemma isSymm_gramMatrix_of_symm {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a)
    {ι : Type*} (x : ι → X) : (RKHS.gramMatrix k x).IsSymm := by
  ext i j; simp [hk (x j) (x i)]

private lemma isSymm_inv_nuggetMatrix_of_symm {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a)
    (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹.IsSymm := by
  have hM := isSymm_nuggetMatrix (isSymm_gramMatrix_of_symm hk x) (σ ^ 2)
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hM.eq]

private lemma dotProduct_mulVec_of_isSymm {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (u v : ι → ℝ) : u ⬝ᵥ (A *ᵥ v) = (A *ᵥ u) ⬝ᵥ v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : A i j = A j i := by simpa [Matrix.IsSymm] using congrFun (congrFun hA j) i
  rw [hij]; ring

/-- For symmetric `k`, `gpPostMean` equals zero-prior `simpleKrigingMean`. -/
theorem gpPostMean_eq_simpleKrigingMean {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a) (σ : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (y : ι → ℝ) (z : X) :
    gpPostMean k σ x y z =
      simpleKrigingMean (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))
        (RKHS.kernelVec k x z) y 0 := by
  rw [gpPostMean_def, simpleKrigingMean_def, zero_smul, sub_zero, zero_add,
    dotProduct_mulVec_of_isSymm (isSymm_inv_nuggetMatrix_of_symm hk σ x), dotProduct_comm]

/-- For symmetric `k`, `gpPostMean` equals the `0`-entry of zero-prior `simpleKrigingPredMean`. -/
theorem gpPostMean_eq_simpleKrigingPredMean {k : X → X → ℝ} (hk : ∀ a b, k a b = k b a) (σ : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (y : ι → ℝ) (z : X) :
    gpPostMean k σ x y z =
      simpleKrigingPredMean (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))
        (Matrix.replicateRow (Fin 1) (RKHS.kernelVec k x z)) y 0 0 0 := by
  have hM := isSymm_nuggetMatrix (isSymm_gramMatrix_of_symm hk x) (σ ^ 2)
  rw [gpPostMean_eq_simpleKrigingMean hk, ← simpleKrigingPredMean_replicateRow_apply hM]; rfl

/-- Posterior predictive variance $\sigma_n^2(z) = k(z, z) - k_x(z)^\top M_x^{-1} k_x(z)$. -/
noncomputable def gpPostVar (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : X) : ℝ :=
  k z z - RKHS.kernelVec k x z ⬝ᵥ
    ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ RKHS.kernelVec k x z)

/-- Definitional equation for `ProbabilityTheory.gpPostVar`. -/
theorem gpPostVar_def (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : X) :
    gpPostVar k σ x z = k z z - RKHS.kernelVec k x z ⬝ᵥ
      ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ RKHS.kernelVec k x z) := by rfl

/-- With an empty observation index set, `gpPostVar` equals the prior variance `k z z`. -/
@[simp, grind =]
theorem gpPostVar_empty (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (x : ι → X) (z : X) : gpPostVar k σ x z = k z z := by simp [gpPostVar]

/-- `gpPostVar` coincides with the `(0, 0)` entry of `simpleKrigingPredCov` on `Fin 1`. -/
theorem gpPostVar_eq_simpleKrigingPredCov (k : X → X → ℝ) (σ : ℝ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (z : X) :
    gpPostVar k σ x z =
      simpleKrigingPredCov (Matrix.of fun (_ _ : Fin 1) ↦ k z z)
        (Matrix.replicateRow (Fin 1) (RKHS.kernelVec k x z))
        (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2)) 0 0 := by
  rw [gpPostVar_def, simpleKrigingPredCov_apply, Matrix.of_apply]
  congr 1
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.replicateRow_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Posterior predictive standard deviation $\sigma_n(z) = \sqrt{\sigma_n^2(z)}$. -/
noncomputable def gpPostStd (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : X) : ℝ := Real.sqrt (gpPostVar k σ x z)

/-- Definitional equation for `ProbabilityTheory.gpPostStd`. -/
theorem gpPostStd_def (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : X) : gpPostStd k σ x z = Real.sqrt (gpPostVar k σ x z) := by rfl

/-- Posterior predictive standard deviation is nonnegative. -/
theorem gpPostStd_nonneg (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) (z : X) : 0 ≤ gpPostStd k σ x z := Real.sqrt_nonneg _

/-- With an empty observation index set, `gpPostStd` equals $\sqrt{k(z, z)}$. -/
@[simp, grind =]
theorem gpPostStd_empty (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (x : ι → X) (z : X) : gpPostStd k σ x z = Real.sqrt (k z z) := by simp [gpPostStd]

end PosteriorDefs

/-! ### 2. RKHS ridge identity, noiseless bias bound, and noise Cauchy--Schwarz inequality -/

section RKHSRidge

variable {X : Type*}

private lemma symm_of_posSemidef {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (a b : X) :
    k a b = k b a := by
  simpa using hk.isHermitian.apply b a

private lemma posSemidef_gramMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {ι : Type*} (x : ι → X) : (RKHS.gramMatrix k x).PosSemidef := by
  have h : RKHS.gramMatrix k x = (Matrix.of k).submatrix x x := by ext i j; simp
  rw [h]; exact hk.submatrix x

/-- Equivalence between `Matrix.PosSemidef k` and `RKHS.IsPsdKernel k` on `X`. -/
theorem posSemidef_iff_isPsdKernel {k : X → X → ℝ} :
    Matrix.PosSemidef k ↔ RKHS.IsPsdKernel k := by
  rw [RKHS.isPsdKernel_iff]
  refine ⟨fun hk ↦ ⟨symm_of_posSemidef hk, fun _ z ↦ posSemidef_gramMatrix hk z⟩, fun hk ↦ ?_⟩
  refine IsCovarianceKernel.posSemidef fun I ↦ ?_
  simpa [RKHS.gramMatrix_def] using
    (RKHS.isPsdKernel_iff.mpr hk).posSemidef_gramMatrix Subtype.val

private lemma inner_kerFun_one_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) (a b : X) :
    ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = k b a := by
  simp [hker]

private lemma inner_sum_kerFun {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) (hsymm : ∀ a b, k a b = k b a)
    {ι : Type*} [Fintype ι] (x : ι → X) (a b : ι → ℝ) :
    ⟪∑ i, a i • RKHS.kerFun H (x i) 1, ∑ j, b j • RKHS.kerFun H (x j) 1⟫_ℝ =
      a ⬝ᵥ (RKHS.gramMatrix k x *ᵥ b) := by
  rw [sum_inner, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, inner_kerFun_one_eq hker, hsymm (x j) (x i),
    RKHS.gramMatrix_apply]
  ring

private lemma posSemidef_of_rkhs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) : Matrix.PosSemidef k := by
  have hsymm : ∀ a b, k a b = k b a := fun a b ↦ by
    rw [← inner_kerFun_one_eq hker b a, real_inner_comm, inner_kerFun_one_eq hker]
  rw [posSemidef_iff_isPsdKernel, RKHS.isPsdKernel_iff]
  refine ⟨hsymm, fun T z ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun c ↦ ?_⟩⟩
  · ext i j; simp [hsymm (z j) (z i)]
  · simp only [star_trivial, ← inner_sum_kerFun hker hsymm z c c, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

private lemma mulVec_inv_nuggetMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (v : ι → ℝ) :
    nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2) *ᵥ
      ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ v) = v := by
  set M := nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2)
  have hpos :=
    posDef_nuggetMatrix_of_posSemidef (posSemidef_gramMatrix hk x) (sq_pos_of_ne_zero hσ)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'),
    Matrix.one_mulVec]

/-- **RKHS ridge variance decomposition**: for $\sigma \neq 0$ and dual ridge weights
$w = (K_x + \sigma^2 I_\iota)^{-1} k_x(z)$, the squared RKHS approximation residual plus
$\sigma^2 \|w\|_2^2$ equals `gpPostVar k σ x z`. -/
theorem rkhs_norm_sub_kerFun_sq_add_eq_gpPostVar {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (z : X) :
    let w := (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ RKHS.kernelVec k x z
    ‖RKHS.kerFun H z 1 - ∑ i, w i • RKHS.kerFun H (x i) 1‖ ^ 2 + σ ^ 2 * (w ⬝ᵥ w) =
      gpPostVar k σ x z := by
  intro w
  have hk := posSemidef_of_rkhs hker
  have hsymm := symm_of_posSemidef hk
  have hMw : nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2) *ᵥ w = RKHS.kernelVec k x z :=
    mulVec_inv_nuggetMatrix hk hσ x (RKHS.kernelVec k x z)
  have hdot := congrArg (w ⬝ᵥ ·) hMw
  rw [nuggetMatrix_def, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_comm w (RKHS.kernelVec k x z)] at hdot
  have hcross : ⟪RKHS.kerFun H z 1, ∑ i, w i • RKHS.kerFun H (x i) 1⟫_ℝ =
      RKHS.kernelVec k x z ⬝ᵥ w := by
    rw [inner_sum, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_kerFun_one_eq hker, hsymm (x i) z, RKHS.kernelVec_apply,
      mul_comm]
  have hvar : gpPostVar k σ x z = k z z - RKHS.kernelVec k x z ⬝ᵥ w := gpPostVar_def k σ x z
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, inner_kerFun_one_eq hker, hcross,
    ← real_inner_self_eq_norm_sq, inner_sum_kerFun hker hsymm x w w, hvar]
  linarith

/-- Posterior predictive variance is nonnegative for positive-semidefinite `k` and `σ ≠ 0`. -/
theorem gpPostVar_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (z : X) :
    0 ≤ gpPostVar k σ x z := by
  let _ : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
  rw [← rkhs_norm_sub_kerFun_sq_add_eq_gpPostVar (H := hk.KolmogorovSpace)
    hk.rkhs_kernel_one hσ x z]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- Posterior predictive variance is bounded above by the prior diagonal `k z z`. -/
theorem gpPostVar_le_diag {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (z : X) :
    gpPostVar k σ x z ≤ k z z := by
  have hpos :=
    posDef_nuggetMatrix_of_posSemidef (posSemidef_gramMatrix hk x) (sq_pos_of_ne_zero hσ)
  have hquad : 0 ≤ RKHS.kernelVec k x z ⬝ᵥ
      ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ RKHS.kernelVec k x z) := by
    simpa using hpos.inv.posSemidef.dotProduct_mulVec_nonneg (RKHS.kernelVec k x z)
  rw [gpPostVar_def]; linarith

/-- `gpPostStd k σ x z ^ 2` recovers `gpPostVar k σ x z` when `k` is PSD and `σ ≠ 0`. -/
theorem sq_gpPostStd {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (z : X) :
    gpPostStd k σ x z ^ 2 = gpPostVar k σ x z :=
  Real.sq_sqrt (gpPostVar_nonneg hk hσ x z)

/-- **Noiseless RKHS ridge bias bound**: `|f z - gpPostMean k σ x (f ∘ x) z| ≤ ‖f‖ * gpPostStd`. -/
theorem abs_sub_gpPostMean_le_norm_mul_gpPostStd {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {k : X → X → ℝ}
    (hker : ∀ a b : X, RKHS.kernel H a b 1 = k a b) {σ : ℝ} (hσ : σ ≠ 0) (f : H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (z : X) :
    |f z - gpPostMean k σ x (fun i ↦ f (x i)) z| ≤ ‖f‖ * gpPostStd k σ x z := by
  have hk := posSemidef_of_rkhs hker
  have hinv := isSymm_inv_nuggetMatrix_of_symm (symm_of_posSemidef hk) σ x
  set w := (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ RKHS.kernelVec k x z
  have hmean : gpPostMean k σ x (fun i ↦ f (x i)) z = ∑ i, w i * f (x i) := by
    rw [gpPostMean_def, dotProduct_mulVec_of_isSymm hinv]; rfl
  have hinner : f z - gpPostMean k σ x (fun i ↦ f (x i)) z =
      ⟪f, RKHS.kerFun H z 1 - ∑ i, w i • RKHS.kerFun H (x i) 1⟫_ℝ := by
    rw [hmean, inner_sub_right, inner_sum]; simp [real_inner_smul_right]
  have hw0 : 0 ≤ σ ^ 2 * (w ⬝ᵥ w) :=
    mul_nonneg (sq_nonneg σ) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  have hle : ‖RKHS.kerFun H z 1 - ∑ i, w i • RKHS.kerFun H (x i) 1‖ ≤ gpPostStd k σ x z :=
    Real.le_sqrt_of_sq_le (by linarith [rkhs_norm_sub_kerFun_sq_add_eq_gpPostVar hker hσ x z])
  rw [hinner]
  exact (abs_real_inner_le_norm f _).trans (mul_le_mul_of_nonneg_left hle (norm_nonneg f))

/-- Regularized quadratic form dominance $\sigma^2 \varepsilon^\top M_x^{-1} \varepsilon \le
\|\varepsilon\|_2^2$. -/
theorem sub_sq_mul_quadForm_nuggetMatrix_inv_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε : ι → ℝ) :
    0 ≤ ε ⬝ᵥ ε - σ ^ 2 * (ε ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ ε)) := by
  set K := RKHS.gramMatrix k x
  set u := (nuggetMatrix K (σ ^ 2))⁻¹ *ᵥ ε
  have hMu : nuggetMatrix K (σ ^ 2) *ᵥ u = ε := mulVec_inv_nuggetMatrix hk hσ x ε
  rw [nuggetMatrix_def, add_mulVec, smul_mulVec, one_mulVec] at hMu
  have hK0 : 0 ≤ u ⬝ᵥ (K *ᵥ u) := by
    simpa [K] using (posSemidef_gramMatrix hk x).dotProduct_mulVec_nonneg u
  have hKu0 : 0 ≤ (K *ᵥ u) ⬝ᵥ (K *ᵥ u) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hid : ε ⬝ᵥ ε - σ ^ 2 * (ε ⬝ᵥ u) = σ ^ 2 * (u ⬝ᵥ (K *ᵥ u)) + (K *ᵥ u) ⬝ᵥ (K *ᵥ u) := by
    simp only [← hMu, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_comm (K *ᵥ u) u]
    ring
  rw [hid]; exact add_nonneg (mul_nonneg (sq_nonneg σ) hK0) hKu0

private lemma sq_add_le_add_mul_add {P Q A B C D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (hP : P ^ 2 ≤ A * C) (hQ : Q ^ 2 ≤ B * D) :
    (P + Q) ^ 2 ≤ (A + B) * (C + D) := by
  have hP' : |P| ≤ Real.sqrt A * Real.sqrt C := by
    rw [← Real.sqrt_mul hA]; exact Real.abs_le_sqrt hP
  have hQ' : |Q| ≤ Real.sqrt B * Real.sqrt D := by
    rw [← Real.sqrt_mul hB]; exact Real.abs_le_sqrt hQ
  have hsq : (P + Q) ^ 2 ≤ (Real.sqrt A * Real.sqrt C + Real.sqrt B * Real.sqrt D) ^ 2 := by
    rw [← sq_abs (P + Q)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le P Q).trans (add_le_add hP' hQ')) 2
  have hlag : (A + B) * (C + D) - (Real.sqrt A * Real.sqrt C + Real.sqrt B * Real.sqrt D) ^ 2 =
      (Real.sqrt A * Real.sqrt D - Real.sqrt B * Real.sqrt C) ^ 2 := by
    nlinarith [Real.sq_sqrt hA, Real.sq_sqrt hB, Real.sq_sqrt hC, Real.sq_sqrt hD]
  linarith [sq_nonneg (Real.sqrt A * Real.sqrt D - Real.sqrt B * Real.sqrt C)]

/-- **Observation-noise Cauchy--Schwarz inequality**:
$(\sigma \mu_{x, \varepsilon}(z))^2 \le \sigma_x^2(z) (\|\varepsilon\|_2^2 - \sigma^2
\varepsilon^\top M_x^{-1} \varepsilon)$. -/
theorem sq_mul_gpPostMean_le_gpPostVar_mul_quadForm {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) (ε : ι → ℝ)
    (z : X) :
    (σ * gpPostMean k σ x ε z) ^ 2 ≤
      gpPostVar k σ x z *
        (ε ⬝ᵥ ε - σ ^ 2 * (ε ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ ε))) := by
  let _ : RKHS ℝ hk.KolmogorovSpace X ℝ := hk.rkhs
  have hker := hk.rkhs_kernel_one
  have hsymm := symm_of_posSemidef hk
  set K := RKHS.gramMatrix k x
  set w := (nuggetMatrix K (σ ^ 2))⁻¹ *ᵥ RKHS.kernelVec k x z
  set u := (nuggetMatrix K (σ ^ 2))⁻¹ *ᵥ ε
  set r : hk.KolmogorovSpace :=
    RKHS.kerFun hk.KolmogorovSpace z 1 - ∑ i, w i • RKHS.kerFun hk.KolmogorovSpace (x i) 1
  set v : hk.KolmogorovSpace := ∑ j, u j • RKHS.kerFun hk.KolmogorovSpace (x j) 1
  have hu_eq : nuggetMatrix K (σ ^ 2) *ᵥ u = ε := mulVec_inv_nuggetMatrix hk hσ x ε
  rw [nuggetMatrix_def, add_mulVec, smul_mulVec, one_mulVec] at hu_eq
  have hv_sq : ‖v‖ ^ 2 = u ⬝ᵥ (K *ᵥ u) := by
    rw [← real_inner_self_eq_norm_sq, inner_sum_kerFun hker hsymm x u u]
  have hrv : ⟪r, v⟫_ℝ = RKHS.kernelVec k x z ⬝ᵥ u - w ⬝ᵥ (K *ᵥ u) := by
    rw [inner_sub_left, inner_sum, inner_sum_kerFun hker hsymm x w u, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_smul_right, inner_kerFun_one_eq hker, hsymm (x j) z, RKHS.kernelVec_apply,
      mul_comm]
  have hdecomp : ⟪r, σ • v⟫_ℝ + ∑ i, (σ * w i) * (K *ᵥ u) i = σ * gpPostMean k σ x ε z := by
    have hsum_w : (∑ i, (σ * w i) * (K *ᵥ u) i) = σ * (w ⬝ᵥ (K *ᵥ u)) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [real_inner_smul_right, hrv, hsum_w, gpPostMean_def]; ring
  have hP : ⟪r, σ • v⟫_ℝ ^ 2 ≤ ‖r‖ ^ 2 * ‖σ • v‖ ^ 2 := by
    rw [← sq_abs ⟪r, σ • v⟫_ℝ, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm r (σ • v)) 2
  have hQ := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ σ * w i) (fun i ↦ (K *ᵥ u) i)
  have hAB : ‖r‖ ^ 2 + ∑ i, (σ * w i) ^ 2 = gpPostVar k σ x z := by
    have hw_sum : (∑ i, (σ * w i) ^ 2) = σ ^ 2 * (w ⬝ᵥ w) := by
      rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hw_sum]; exact rkhs_norm_sub_kerFun_sq_add_eq_gpPostVar hker hσ x z
  have hCD : ‖σ • v‖ ^ 2 + ∑ i, (K *ᵥ u) i ^ 2 = ε ⬝ᵥ ε - σ ^ 2 * (ε ⬝ᵥ u) := by
    have hsv : ‖σ • v‖ ^ 2 = σ ^ 2 * (u ⬝ᵥ (K *ᵥ u)) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv_sq]
    have hKu : (∑ i, (K *ᵥ u) i ^ 2) = (K *ᵥ u) ⬝ᵥ (K *ᵥ u) := by simp [dotProduct, sq]
    rw [hsv, hKu]
    simp only [← hu_eq, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, dotProduct_comm (K *ᵥ u) u]
    ring
  rw [← hdecomp, ← hAB, ← hCD]
  exact sq_add_le_add_mul_add (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hP hQ

end RKHSRidge

/-! ### 3. One-step block Schur determinant and inverse quadratic-form recursions -/

section BlockRecursion

variable {X : Type*}

/-- For positive-semidefinite `k`, $I_\iota + \sigma^{-2} K_x$ is positive definite. -/
theorem posDef_one_add_inv_sq_smul_gramMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (σ : ℝ) {ι : Type*} [DecidableEq ι] (x : ι → X) :
    (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).PosDef :=
  Matrix.PosDef.one.add_posSemidef ((posSemidef_gramMatrix hk x).smul (sq_nonneg σ⁻¹))

/-- For positive-semidefinite `k`, $\det(I_\iota + \sigma^{-2} K_x) > 0$. -/
theorem det_one_add_inv_sq_smul_gramMatrix_pos {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    0 < (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).det :=
  (posDef_one_add_inv_sq_smul_gramMatrix hk σ x).det_pos

/-- **One-step Schur determinant recursion** for nugget Gram matrices on `Fin (n + 1)`. -/
theorem det_nuggetMatrix_gramMatrix_succ {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (x : Fin (n + 1) → X) :
    (nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2)).det =
      (nuggetMatrix (RKHS.gramMatrix k (x ∘ Fin.castSucc)) (σ ^ 2)).det *
        (σ ^ 2 + gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))) := by
  have hsymm := symm_of_posSemidef hk
  set x₀ := x ∘ Fin.castSucc
  set z := x (Fin.last n)
  set M := nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2)
  set M₀ := nuggetMatrix (RKHS.gramMatrix k x₀) (σ ^ 2)
  set v := RKHS.kernelVec k x₀ z
  set w := M₀⁻¹ *ᵥ v
  have hM₀w : M₀ *ᵥ w = v := mulVec_inv_nuggetMatrix hk hσ x₀ v
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
  let C : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j ↦ v j
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ k z z + σ ^ 2
  let W : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ ↦ w i
  have hcast : ∀ i : Fin n, finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin 1) = Fin.castSucc i :=
    fun _ ↦ rfl
  have hlast_eq : finSumFinEquiv (Sum.inr 0 : Fin n ⊕ Fin 1) = Fin.last n := by ext; simp
  have hsub : M.submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks M₀ B C D := by
    ext p q
    cases p with
    | inl i =>
      cases q with
      | inl j =>
        rw [Matrix.submatrix_apply, hcast i, hcast j]; simp [M, M₀, x₀, Matrix.one_apply]
      | inr j =>
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [Matrix.submatrix_apply, hcast i, hlast_eq]
        simp [M, B, v, x₀, z, Matrix.one_apply_ne (Fin.castSucc_ne_last i), hsymm (x i.castSucc) z]
    | inr i =>
      obtain rfl : i = 0 := Subsingleton.elim i 0
      cases q with
      | inl j =>
        rw [Matrix.submatrix_apply, hlast_eq, hcast j]
        simp [M, C, v, x₀, z, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      | inr j =>
        obtain rfl : j = 0 := Subsingleton.elim j 0
        rw [Matrix.submatrix_apply, hlast_eq]; simp [M, D, z]
  have hMW : M₀ * W = B := by
    ext i j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simpa [W, B, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hM₀w i
  have helim : Matrix.fromBlocks M₀ B C D *
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) (-W) 0 (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      Matrix.fromBlocks M₀ 0 C (D - C * W) := by
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg, hMW, neg_add_cancel,
      sub_eq_add_neg]
    congr 1; abel
  have hdet_elim := congrArg Matrix.det helim
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one,
    mul_one, Matrix.det_fromBlocks_zero₁₂] at hdet_elim
  have hschur : (D - C * W).det = σ ^ 2 + gpPostVar k σ x₀ z := by
    rw [Matrix.det_fin_one]
    simp only [D, C, W, gpPostVar_def, Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply,
      dotProduct]
    ring
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv M, hsub, hdet_elim, hschur]

private lemma one_add_inv_sq_smul_gramMatrix_eq (k : X → X → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [DecidableEq ι] (y : ι → X) :
    1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k y = σ⁻¹ ^ 2 • nuggetMatrix (RKHS.gramMatrix k y) (σ ^ 2) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, nuggetMatrix_apply]
  field_simp [hσ]; ring

/-- **One-step normalized determinant recursion** on `Fin (n + 1)` for `σ ≠ 0`. -/
theorem det_one_add_inv_sq_smul_gramMatrix_succ {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (x : Fin (n + 1) → X) :
    (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).det =
      (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k (x ∘ Fin.castSucc)).det *
        (1 + σ⁻¹ ^ 2 * gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))) := by
  rw [one_add_inv_sq_smul_gramMatrix_eq k hσ x,
    one_add_inv_sq_smul_gramMatrix_eq k hσ (x ∘ Fin.castSucc), Matrix.det_smul, Matrix.det_smul,
    Fintype.card_fin, Fintype.card_fin, det_nuggetMatrix_gramMatrix_succ hk hσ x, pow_succ]
  have hcancel : σ⁻¹ ^ 2 * σ ^ 2 = 1 := by field_simp [hσ]
  calc (σ⁻¹ ^ 2) ^ n * σ⁻¹ ^ 2 *
        ((nuggetMatrix (RKHS.gramMatrix k (x ∘ Fin.castSucc)) (σ ^ 2)).det *
          (σ ^ 2 + gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))))
      = (σ⁻¹ ^ 2) ^ n * (nuggetMatrix (RKHS.gramMatrix k (x ∘ Fin.castSucc)) (σ ^ 2)).det *
          (σ⁻¹ ^ 2 * σ ^ 2 + σ⁻¹ ^ 2 * gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))) := by
        ring
    _ = (σ⁻¹ ^ 2) ^ n * (nuggetMatrix (RKHS.gramMatrix k (x ∘ Fin.castSucc)) (σ ^ 2)).det *
          (1 + σ⁻¹ ^ 2 * gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))) := by rw [hcancel]

/-- **One-step inverse quadratic-form recursion** on `Fin (n + 1)` for `σ ≠ 0`. -/
theorem quadForm_nuggetMatrix_inv_succ {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {n : ℕ} (x : Fin (n + 1) → X) (ε : Fin (n + 1) → ℝ) :
    ε ⬝ᵥ ((nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2))⁻¹ *ᵥ ε) =
      (ε ∘ Fin.castSucc) ⬝ᵥ
          ((nuggetMatrix (RKHS.gramMatrix k (x ∘ Fin.castSucc)) (σ ^ 2))⁻¹ *ᵥ
            (ε ∘ Fin.castSucc)) +
        (ε (Fin.last n) -
          gpPostMean k σ (x ∘ Fin.castSucc) (ε ∘ Fin.castSucc) (x (Fin.last n))) ^ 2 /
          (σ ^ 2 + gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last n))) := by
  have hsymm := symm_of_posSemidef hk
  set x₀ := x ∘ Fin.castSucc
  set z := x (Fin.last n)
  set ε₀ := ε ∘ Fin.castSucc
  set ε_last := ε (Fin.last n)
  set M := nuggetMatrix (RKHS.gramMatrix k x) (σ ^ 2)
  set M₀ := nuggetMatrix (RKHS.gramMatrix k x₀) (σ ^ 2)
  set v := RKHS.kernelVec k x₀ z
  set w := M₀⁻¹ *ᵥ v
  set u₀ := M₀⁻¹ *ᵥ ε₀
  set s := σ ^ 2 + gpPostVar k σ x₀ z
  have hs_pos : 0 < s :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hσ) (gpPostVar_nonneg hk hσ x₀ z)
  set α := (ε_last - gpPostMean k σ x₀ ε₀ z) / s
  let q : Fin (n + 1) → ℝ := Fin.lastCases α (u₀ - α • w)
  have hM₀w : M₀ *ᵥ w = v := mulVec_inv_nuggetMatrix hk hσ x₀ v
  have hM₀u : M₀ *ᵥ u₀ = ε₀ := mulVec_inv_nuggetMatrix hk hσ x₀ ε₀
  have hMq : M *ᵥ q = ε := by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, q, Fin.lastCases_last,
        Fin.lastCases_castSucc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hoff : ∀ i : Fin n, M (Fin.last n) (Fin.castSucc i) = v i := fun i ↦ by
        simp [M, v, x₀, z, Matrix.one_apply_ne (Fin.castSucc_ne_last i).symm]
      have hdiag : M (Fin.last n) (Fin.last n) = k z z + σ ^ 2 := by simp [M, z]
      simp_rw [hoff, hdiag]
      have hsum_eq : (∑ i : Fin n, v i * (u₀ i - α * w i)) =
          gpPostMean k σ x₀ ε₀ z - α * (v ⬝ᵥ w) := by
        rw [gpPostMean_def, dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs_mul : s * α = ε_last - gpPostMean k σ x₀ ε₀ z := mul_div_cancel₀ _ hs_pos.ne'
      have hs_def : s = σ ^ 2 + (k z z - v ⬝ᵥ w) := by dsimp only [s, v, w]; rw [gpPostVar_def]
      calc (∑ i : Fin n, v i * (u₀ i - α * w i)) + (k z z + σ ^ 2) * α
          = gpPostMean k σ x₀ ε₀ z + (σ ^ 2 + (k z z - v ⬝ᵥ w)) * α := by rw [hsum_eq]; ring
        _ = gpPostMean k σ x₀ ε₀ z + s * α := by rw [← hs_def]
        _ = ε_last := by linarith
    · intro i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, q, Fin.lastCases_last,
        Fin.lastCases_castSucc]
      have hinit : ∀ l : Fin n, M (Fin.castSucc i) (Fin.castSucc l) = M₀ i l := fun _ ↦ by
        simp [M, M₀, x₀, Matrix.one_apply]
      have hlast : M (Fin.castSucc i) (Fin.last n) = v i := by
        simp [M, v, x₀, z, Matrix.one_apply_ne (Fin.castSucc_ne_last i), hsymm (x i.castSucc) z]
      simp_rw [hinit, hlast]
      have hmul : (∑ l : Fin n, M₀ i l * (u₀ - α • w) l) = (M₀ *ᵥ (u₀ - α • w)) i := rfl
      rw [hmul, mulVec_sub, mulVec_smul, hM₀u, hM₀w]; simp [ε₀]; ring
  have hinv_ε : M⁻¹ *ᵥ ε = q := by
    have hpos :=
      posDef_nuggetMatrix_of_posSemidef (posSemidef_gramMatrix hk x) (sq_pos_of_ne_zero hσ)
    rw [← hMq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hpos.det_pos.ne'), Matrix.one_mulVec]
  have hsymm_inv : ε₀ ⬝ᵥ w = gpPostMean k σ x₀ ε₀ z := by
    rw [gpPostMean_def, dotProduct_mulVec_of_isSymm (isSymm_inv_nuggetMatrix_of_symm hsymm σ x₀),
      dotProduct_comm]
  rw [hinv_ε, dotProduct, Fin.sum_univ_castSucc]
  simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc]
  have hinit_dot : (∑ i : Fin n, ε (Fin.castSucc i) * (u₀ - α • w) i) =
      ε₀ ⬝ᵥ u₀ - α * (ε₀ ⬝ᵥ w) := by
    rw [dotProduct, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [ε₀]; ring
  rw [hinit_dot, hsymm_inv]; simp only [α, ε_last]; field_simp [hs_pos.ne']; ring

end BlockRecursion

/-! ### 4. Sample & maximal information gain and Gaussian channel mutual information -/

section InformationGain

variable {X : Type*}

/-- Finite-sample GP information gain
$\gamma(x) = \frac{1}{2} \log \det(I_\iota + \sigma^{-2} K_x)$. -/
noncomputable def gpSampleInfoGain (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (x : ι → X) : ℝ :=
  2⁻¹ * Real.log (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).det

/-- Definitional equation for `ProbabilityTheory.gpSampleInfoGain`. -/
theorem gpSampleInfoGain_def (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → X) :
    gpSampleInfoGain k σ x = 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).det := by rfl

/-- On an empty index set, `gpSampleInfoGain` vanishes. -/
@[simp, grind =]
theorem gpSampleInfoGain_empty (k : X → X → ℝ) (σ : ℝ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    [IsEmpty ι] (x : ι → X) : gpSampleInfoGain k σ x = 0 := by simp [gpSampleInfoGain]

/-- `gpSampleInfoGain` is invariant under bijective reindexing of sample sites. -/
theorem gpSampleInfoGain_submatrix_equiv (k : X → X → ℝ) (σ : ℝ) {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (x : ι → X) :
    gpSampleInfoGain k σ (x ∘ e) = gpSampleInfoGain k σ x := by
  have hsub : 1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k (x ∘ e) =
      (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).submatrix e e := by
    ext i j; simp [Matrix.one_apply, e.injective.eq_iff]
  rw [gpSampleInfoGain_def, gpSampleInfoGain_def, hsub, Matrix.det_submatrix_equiv_self]

/-- **Telescopic information-gain identity (Srinivas et al., Lemma 5.3)**. -/
theorem gpSampleInfoGain_eq_sum {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    (x : ℕ → X) (T : ℕ) :
    gpSampleInfoGain k σ (fun i : Fin T ↦ x i) =
      2⁻¹ * ∑ t ∈ Finset.range T,
        Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) := by
  induction T with
  | zero => simp
  | succ t ih =>
    have hdet_pos := det_one_add_inv_sq_smul_gramMatrix_pos hk σ (fun i : Fin t ↦ x i)
    have hvar_pos : 0 < 1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t) :=
      add_pos_of_pos_of_nonneg one_pos
        (mul_nonneg (sq_nonneg σ⁻¹) (gpPostVar_nonneg hk hσ (fun i : Fin t ↦ x i) (x t)))
    have hinit : ((fun i : Fin (t + 1) ↦ x i) ∘ Fin.castSucc) = fun i : Fin t ↦ x i := rfl
    rw [gpSampleInfoGain_def, det_one_add_inv_sq_smul_gramMatrix_succ hk hσ, hinit, Fin.val_last,
      Real.log_mul hdet_pos.ne' hvar_pos.ne', mul_add, ← gpSampleInfoGain_def, ih,
      Finset.sum_range_succ, mul_add]

/-- Nonnegativity of `gpSampleInfoGain` for positive-semidefinite `k` and `σ ≠ 0`. -/
theorem gpSampleInfoGain_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    0 ≤ gpSampleInfoGain k σ x := by
  by_cases hι : IsEmpty ι
  · exact (gpSampleInfoGain_empty k σ x).ge
  · rw [not_isEmpty_iff] at hι
    let i₀ : ι := Classical.arbitrary ι
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    let xSeq : ℕ → X := fun n ↦ if h : n < Fintype.card ι then x (e ⟨n, h⟩) else x i₀
    have heq : (fun i : Fin (Fintype.card ι) ↦ xSeq i) = x ∘ e := by
      ext i; dsimp only [xSeq]; split_ifs with h
      · rfl
      · exact absurd i.isLt h
    rw [← gpSampleInfoGain_submatrix_equiv k σ e x, ← heq, gpSampleInfoGain_eq_sum hk hσ]
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    have hnn :=
      mul_nonneg (sq_nonneg σ⁻¹) (gpPostVar_nonneg hk hσ (fun i : Fin t ↦ xSeq i) (xSeq t))
    exact Real.log_nonneg (by linarith)

/-- For positive-semidefinite `k` and `σ ≠ 0`, $1 \le \det(I_\iota + \sigma^{-2} K_x)$. -/
theorem one_le_det_one_add_inv_sq_smul_gramMatrix {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → X) :
    1 ≤ (1 + σ⁻¹ ^ 2 • RKHS.gramMatrix k x).det := by
  have h := mul_nonneg zero_le_two (gpSampleInfoGain_nonneg hk hσ x)
  have h2 : (2 : ℝ) * 2⁻¹ = 1 := by norm_num
  rw [gpSampleInfoGain_def, ← mul_assoc, h2, one_mul] at h
  exact (Real.log_nonneg_iff (det_one_add_inv_sq_smul_gramMatrix_pos hk σ x)).mp h

/-- Appending an observation site on `Fin (t + 1)` never decreases `gpSampleInfoGain`. -/
theorem gpSampleInfoGain_castSucc_le {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) {t : ℕ} (x : Fin (t + 1) → X) :
    gpSampleInfoGain k σ (x ∘ Fin.castSucc) ≤ gpSampleInfoGain k σ x := by
  have hdet_pos := det_one_add_inv_sq_smul_gramMatrix_pos hk σ (x ∘ Fin.castSucc)
  have hnn :=
    mul_nonneg (sq_nonneg σ⁻¹) (gpPostVar_nonneg hk hσ (x ∘ Fin.castSucc) (x (Fin.last t)))
  have hterm :
      0 ≤ 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (x ∘ Fin.castSucc) (x (Fin.last t))) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  rw [gpSampleInfoGain_def k σ x, det_one_add_inv_sq_smul_gramMatrix_succ hk hσ x,
    Real.log_mul hdet_pos.ne' (by linarith), mul_add, ← gpSampleInfoGain_def]
  exact le_add_of_nonneg_right hterm

private lemma awgn_mutualInfoRV_eq_ofReal {α Ω ι : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {U : Ω → α} (hU : AEMeasurable U P)
    {g : α → EuclideanSpace ℝ ι} (hg : Measurable g) {m : EuclideanSpace ℝ ι}
    {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (hF : HasLaw (fun ω ↦ g (U ω)) (multivariateGaussian m K) P)
    {E : Ω → EuclideanSpace ℝ ι} {σ : ℝ} (hσ : σ ≠ 0)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun U E P) :
    InformationTheory.mutualInfoRV (fun ω ↦ g (U ω) + E ω) U P =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + σ⁻¹ ^ 2 • K).det) := by
  let S₁ : Matrix ι ι ℝ := σ ^ 2 • (1 : Matrix ι ι ℝ)
  let S₂ : Matrix ι ι ℝ := nuggetMatrix K (σ ^ 2)
  let ν_E : Measure (EuclideanSpace ℝ ι) := multivariateGaussian 0 S₁
  have hP_prob : IsProbabilityMeasure P := ⟨by
    calc P Set.univ = P (E ⁻¹' Set.univ) := rfl
      _ = (P.map E) Set.univ :=
          (Measure.map_apply_of_aemeasurable hE.aemeasurable MeasurableSet.univ).symm
      _ = 1 := by rw [hE.map_eq]; exact measure_univ⟩
  let μ_U : Measure α := P.map U
  have hμ_U_prob : IsProbabilityMeasure μ_U := ⟨by
    rw [Measure.map_apply_of_aemeasurable hU MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hadd_meas : Measurable (fun p : α × EuclideanSpace ℝ ι ↦ g p.1 + p.2) :=
    (hg.comp measurable_fst).add measurable_snd
  have hpair_meas : Measurable (fun p : α × EuclideanSpace ℝ ι ↦ (p.1, g p.1 + p.2)) :=
    measurable_fst.prodMk hadd_meas
  have hY_aemeas : AEMeasurable (fun ω ↦ g (U ω) + E ω) P :=
    AEMeasurable.add (f := fun ω ↦ g (U ω)) (g := E) (hg.comp_aemeasurable hU) hE.aemeasurable
  let κ : Kernel α (EuclideanSpace ℝ ι) :=
    Kernel.map (Kernel.id ×ₖ Kernel.const α ν_E) (fun p ↦ g p.1 + p.2)
  have _ : IsMarkovKernel κ :=
    Kernel.IsMarkovKernel.map (Kernel.id ×ₖ Kernel.const α ν_E) hadd_meas
  have hκ_apply : ∀ a : α, κ a = multivariateGaussian (g a) S₁ := fun a ↦ by
    rw [Kernel.map_apply _ hadd_meas, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hadd_meas (measurable_prodMk_left (x := a))]
    simp [ν_E, Function.comp_def, map_const_add_multivariateGaussian]
  have hjoint : P.map (fun ω ↦ (U ω, g (U ω) + E ω)) = μ_U ⊗ₘ κ := by
    have hcomp : P.map (fun ω ↦ (U ω, g (U ω) + E ω)) =
        (P.map (fun ω ↦ (U ω, E ω))).map (fun p ↦ (p.1, g p.1 + p.2)) := by
      rw [AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable (hU.prodMk hE.aemeasurable)]
      rfl
    have hprod : P.map (fun ω ↦ (U ω, E ω)) = μ_U.prod ν_E := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU hE.aemeasurable).mp hindep, hE.map_eq]
    rw [hcomp, hprod]
    ext s hs
    rw [Measure.map_apply hpair_meas hs, Measure.compProd_apply hs,
      Measure.prod_apply (hpair_meas hs)]
    refine lintegral_congr fun a ↦ ?_
    rw [hκ_apply a, ← add_zero (g a), ← map_const_add_multivariateGaussian (g a) 0 S₁,
      Measure.map_apply (measurable_const_add (g a)) (measurable_prodMk_left hs)]
    rfl
  have hY_law : HasLaw (fun ω ↦ g (U ω) + E ω) (multivariateGaussian m S₂) P := by
    have hsum := (hindep.comp hg measurable_id).hasLaw_add_multivariateGaussian hF hE hK
      (Matrix.PosSemidef.one.smul (sq_nonneg σ))
    simpa [S₂, nuggetMatrix_def, Pi.add_def] using hsum
  have hκ_comp : κ ∘ₘ μ_U = multivariateGaussian m S₂ := by
    rw [← Measure.snd_compProd, ← hjoint, Measure.snd_map_prodMk₀ hU hY_aemeas, hY_law.map_eq]
  have hS₁ : S₁.PosDef := by
    simpa [S₁, Matrix.smul_one_eq_diagonal] using
      (Matrix.PosDef.diagonal fun _ : ι ↦ sq_pos_of_ne_zero hσ)
  have hS₂ : S₂.PosDef := posDef_nuggetMatrix_of_posSemidef hK (sq_pos_of_ne_zero hσ)
  let φ : EuclideanSpace ℝ ι → ℝ := fun y ↦
    2⁻¹ * (Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace +
      ⟪y - m, S₂⁻¹.toEuclideanLin (y - m)⟫_ℝ)
  have hsymm_quad : ∀ y : EuclideanSpace ℝ ι,
      ⟪m - y, S₂⁻¹.toEuclideanLin (m - y)⟫_ℝ = ⟪y - m, S₂⁻¹.toEuclideanLin (y - m)⟫_ℝ := fun y ↦ by
    have h : m - y = -(y - m) := by abel
    rw [h, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have hkl_eq : ∀ a : α,
      InformationTheory.klDiv (κ a) (κ ∘ₘ μ_U) = ENNReal.ofReal (φ (g a)) := fun a ↦ by
    rw [hκ_apply a, hκ_comp, InformationTheory.klDiv_multivariateGaussian (g a) m hS₁ hS₂,
      hsymm_quad (g a)]
  have hφ_nonneg : ∀ y : EuclideanSpace ℝ ι, 0 ≤ φ y := fun y ↦ by
    have h := InformationTheory.toReal_klDiv_multivariateGaussian y m hS₁ hS₂
    rw [hsymm_quad y] at h
    have h0 : 0 ≤ (InformationTheory.klDiv
        (multivariateGaussian y S₁) (multivariateGaussian m S₂)).toReal := ENNReal.toReal_nonneg
    rwa [h] at h0
  have hmap_g : μ_U.map g = multivariateGaussian m K := by
    rw [← hF.map_eq, AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hU]; rfl
  have hφ_int : Integrable φ (multivariateGaussian m K) :=
    ((integrable_const _).add (InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      IsGaussian.memLp_two_id S₂⁻¹ m)).const_mul _
  have hφ_meas : Measurable φ := (by fun_prop : Continuous φ).measurable
  have hint_eq : ∫ y, φ y ∂multivariateGaussian m K = 2⁻¹ * Real.log (1 + σ⁻¹ ^ 2 • K).det := by
    have hquad := InformationTheory.integral_inner_toEuclideanLin_sub_eq_trace_add
      (P := multivariateGaussian m K) IsGaussian.memLp_two_id hS₂.inv.isHermitian m
    rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian m hK,
      sub_self, map_zero, inner_zero_right, add_zero] at hquad
    have hq_int := InformationTheory.integrable_inner_toEuclideanLin_sub_of_memLp_two
      (P := multivariateGaussian m K) IsGaussian.memLp_two_id S₂⁻¹ m
    change ∫ y, 2⁻¹ * ((Real.log (S₂.det / S₁.det) - (Fintype.card ι : ℝ) + (S₂⁻¹ * S₁).trace) +
        ⟪y - m, S₂⁻¹.toEuclideanLin (y - m)⟫_ℝ) ∂multivariateGaussian m K = _
    rw [integral_const_mul, integral_add (integrable_const _) hq_int, integral_const,
      probReal_univ, one_smul, hquad]
    have htrace : (S₂⁻¹ * S₁).trace + (S₂⁻¹ * K).trace = (Fintype.card ι : ℝ) := by
      have hsum_mat : S₁ + K = S₂ := by rw [add_comm]; rfl
      rw [← Matrix.trace_add, ← Matrix.mul_add, hsum_mat,
        Matrix.nonsing_inv_mul S₂ (isUnit_iff_ne_zero.mpr hS₂.det_pos.ne'), Matrix.trace_one]
    have hdet_ratio : S₂.det / S₁.det = (1 + σ⁻¹ ^ 2 • K).det := by
      have hscale : 1 + σ⁻¹ ^ 2 • K = σ⁻¹ ^ 2 • S₂ := by
        ext i j
        simp only [S₂, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, nuggetMatrix_apply]
        field_simp [hσ]; ring
      have hS₁_det : S₁.det = (σ ^ 2) ^ Fintype.card ι := by simp [S₁]
      rw [hS₁_det, hscale, Matrix.det_smul, inv_pow, ← pow_mul, mul_comm 2, pow_mul, div_eq_mul_inv]
      ring
    rw [hdet_ratio]; linarith
  rw [InformationTheory.mutualInfoRV_comm hY_aemeas hU, InformationTheory.mutualInfoRV_def, hjoint,
    ← PaperLib.InformationTheory.channelMutualInfo_def,
    InformationTheory.channelMutualInfo_eq_lintegral_klDiv]
  simp_rw [hkl_eq]
  have hlint : ∫⁻ a, ENNReal.ofReal (φ (g a)) ∂μ_U =
      ∫⁻ y, ENNReal.ofReal (φ y) ∂multivariateGaussian m K := by
    rw [← hmap_g]
    exact (lintegral_map (f := fun y ↦ ENNReal.ofReal (φ y))
      (ENNReal.measurable_ofReal.comp hφ_meas) hg).symm
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hφ_int (Filter.Eventually.of_forall hφ_nonneg),
    hint_eq]

/-- **Exact Gaussian vector mutual information identity**:
$I_P(F_\iota + E; F_\iota) = \mathrm{ofReal}(\gamma(x))$. -/
theorem mutualInfoRV_add_multivariateGaussian {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {k : X → X → ℝ} (hk : Matrix.PosSemidef k)
    {σ : ℝ} (hσ : σ ≠ 0) (x : ι → X) {m : EuclideanSpace ℝ ι}
    {F_ι E : Ω → EuclideanSpace ℝ ι}
    (hF : HasLaw F_ι (multivariateGaussian m (RKHS.gramMatrix k x)) P)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun F_ι E P) :
    InformationTheory.mutualInfoRV (fun ω ↦ F_ι ω + E ω) F_ι P =
      ENNReal.ofReal (gpSampleInfoGain k σ x) := by
  rw [gpSampleInfoGain_def]
  exact awgn_mutualInfoRV_eq_ofReal hF.aemeasurable measurable_id
    (posSemidef_gramMatrix hk x) hF hσ hE hindep

/-- Real-valued telescopic mutual information decomposition on `Fin T` (Srinivas et al.,
Lemma 5.3). -/
theorem toReal_mutualInfoRV_add_multivariateGaussian_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    (x : ℕ → X) {T : ℕ} {m : EuclideanSpace ℝ (Fin T)}
    {F_T E : Ω → EuclideanSpace ℝ (Fin T)}
    (hF : HasLaw F_T (multivariateGaussian m (RKHS.gramMatrix k (fun i : Fin T ↦ x i))) P)
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin T) (Fin T) ℝ))) P)
    (hindep : IndepFun F_T E P) :
    (InformationTheory.mutualInfoRV (fun ω ↦ F_T ω + E ω) F_T P).toReal =
      2⁻¹ * ∑ t ∈ Finset.range T,
        Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) := by
  rw [mutualInfoRV_add_multivariateGaussian hk hσ (fun i : Fin T ↦ x i) hF hE hindep,
    ENNReal.toReal_ofReal (gpSampleInfoGain_nonneg hk hσ (fun i : Fin T ↦ x i)),
    gpSampleInfoGain_eq_sum hk hσ x T]

/-- **Path-space GP mutual information identity (Srinivas et al., Lemma 5.3)**: the mutual
information between noisy finite-site observations $Y_i = F(x_i) + E_i$ and the full sample path
$z \mapsto F(z)$ equals $\mathrm{ofReal}(\gamma(x))$. -/
theorem IsMeanCovGaussianProcess.mutualInfoRV_toLp_add {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {P : Measure Ω} {F : X → Ω → ℝ} {m : X → ℝ} {k : X → X → ℝ}
    (hF : IsMeanCovGaussianProcess F m k P) (hF_meas : ∀ z, Measurable (F z))
    {σ : ℝ} (hσ : σ ≠ 0) (x : ι → X) {E : Ω → EuclideanSpace ℝ ι}
    (hE : HasLaw E (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix ι ι ℝ))) P)
    (hindep : IndepFun (fun ω z ↦ F z ω) E P) :
    InformationTheory.mutualInfoRV
        (fun ω ↦ WithLp.toLp 2 (fun i ↦ F (x i) ω) + E ω) (fun ω z ↦ F z ω) P =
      ENNReal.ofReal (gpSampleInfoGain k σ x) := by
  have hk : Matrix.PosSemidef k := IsCovarianceKernel.posSemidef hF.isCovarianceKernel
  have hU_meas : Measurable (fun ω z ↦ F z ω) := Measurable.of_eval hF_meas
  let eLp : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℝ).symm
  let g : (X → ℝ) → EuclideanSpace ℝ ι := fun f ↦ eLp (fun i ↦ f (x i))
  have hg_meas : Measurable g :=
    eLp.continuous.measurable.comp (Measurable.of_eval fun i ↦ measurable_pi_apply (x i))
  have hF_law : HasLaw (fun ω ↦ g (F · ω))
      (multivariateGaussian (WithLp.toLp 2 fun i ↦ m (x i)) (RKHS.gramMatrix k x)) P := by
    rw [RKHS.gramMatrix_def]; exact hF.hasLaw_toLp x
  rw [gpSampleInfoGain_def]
  exact awgn_mutualInfoRV_eq_ofReal hU_meas.aemeasurable hg_meas (posSemidef_gramMatrix hk x)
    hF_law hσ hE hindep

/-- Maximal information gain $\gamma_t = \sup_{x \in X^t} \gamma(x)$ over `t`-point designs. -/
noncomputable def gpMaxInfoGain (k : X → X → ℝ) (σ : ℝ) (t : ℕ) : ℝ :=
  sSup (Set.range fun x : Fin t → X ↦ gpSampleInfoGain k σ x)

/-- Definitional equation for `ProbabilityTheory.gpMaxInfoGain`. -/
theorem gpMaxInfoGain_def (k : X → X → ℝ) (σ : ℝ) (t : ℕ) :
    gpMaxInfoGain k σ t = sSup (Set.range fun x : Fin t → X ↦ gpSampleInfoGain k σ x) := by rfl

/-- At horizon `t = 0`, `gpMaxInfoGain` vanishes. -/
@[simp, grind =]
theorem gpMaxInfoGain_zero (k : X → X → ℝ) (σ : ℝ) : gpMaxInfoGain k σ 0 = 0 := by
  have hrange : Set.range (fun x : Fin 0 → X ↦ gpSampleInfoGain k σ x) = {0} := by
    ext r
    simp only [Set.mem_range, gpSampleInfoGain_empty, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨Fin.elim0, hr.symm⟩⟩
  rw [gpMaxInfoGain_def, hrange, csSup_singleton]

/-- Under `∀ z, k z z ≤ C`, every `t`-point sample information gain satisfies
$\gamma(x) \le \frac{t}{2} \log(1 + \sigma^{-2} C)$. -/
theorem gpSampleInfoGain_le_mul_log {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C) {t : ℕ} (x : Fin t → X) :
    gpSampleInfoGain k σ x ≤ (t : ℝ) / 2 * Real.log (1 + σ⁻¹ ^ 2 * C) := by
  cases t with
  | zero => simp
  | succ n =>
    let xSeq : ℕ → X := fun s ↦ if h : s < n + 1 then x ⟨s, h⟩ else x 0
    have heq : (fun i : Fin (n + 1) ↦ xSeq i) = x := by
      ext i; dsimp only [xSeq]; split_ifs with h
      · rfl
      · exact absurd i.isLt h
    rw [← heq, gpSampleInfoGain_eq_sum hk hσ xSeq (n + 1)]
    have hsum : ∑ s ∈ Finset.range (n + 1),
        Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin s ↦ xSeq i) (xSeq s)) ≤
        ∑ _ ∈ Finset.range (n + 1), Real.log (1 + σ⁻¹ ^ 2 * C) := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have h0 := gpPostVar_nonneg hk hσ (fun i : Fin s ↦ xSeq i) (xSeq s)
      have hle := (gpPostVar_le_diag hk hσ (fun i : Fin s ↦ xSeq i) (xSeq s)).trans (hC (xSeq s))
      exact Real.log_le_log (by linarith [mul_nonneg (sq_nonneg σ⁻¹) h0])
        (by nlinarith [sq_nonneg σ⁻¹])
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    linarith

/-- Under `∀ z, k z z ≤ C`, the range of `gpSampleInfoGain` on `Fin t → X` is bounded above. -/
theorem bddAbove_range_gpSampleInfoGain {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C) (t : ℕ) :
    BddAbove (Set.range fun x : Fin t → X ↦ gpSampleInfoGain k σ x) :=
  ⟨(t : ℝ) / 2 * Real.log (1 + σ⁻¹ ^ 2 * C),
    by rintro _ ⟨x, rfl⟩; exact gpSampleInfoGain_le_mul_log hk hσ hC x⟩

/-- Under `∀ z, k z z ≤ C`, every `t`-point sample information gain is at most `gpMaxInfoGain`. -/
theorem le_gpMaxInfoGain {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {C : ℝ} (hC : ∀ z, k z z ≤ C) {t : ℕ} (x : Fin t → X) :
    gpSampleInfoGain k σ x ≤ gpMaxInfoGain k σ t :=
  le_csSup (bddAbove_range_gpSampleInfoGain hk hσ hC t) ⟨x, rfl⟩

/-- Explicit upper bound $\gamma_t \le \frac{t}{2} \log(1 + \sigma^{-2} C)$ for `0 ≤ C`. -/
theorem gpMaxInfoGain_le_mul_log {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C) (hC₀ : 0 ≤ C) (t : ℕ) :
    gpMaxInfoGain k σ t ≤ (t : ℝ) / 2 * Real.log (1 + σ⁻¹ ^ 2 * C) := by
  by_cases hne : (Set.range fun x : Fin t → X ↦ gpSampleInfoGain k σ x).Nonempty
  · exact csSup_le hne fun _ ⟨x, hx⟩ ↦ hx ▸ gpSampleInfoGain_le_mul_log hk hσ hC x
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [gpMaxInfoGain_def, hne, Real.sSup_empty]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by nlinarith [sq_nonneg σ⁻¹]))

/-- Nonnegativity of `gpMaxInfoGain k σ t` under `∀ z, k z z ≤ C`. -/
theorem gpMaxInfoGain_nonneg {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ} (hσ : σ ≠ 0)
    {C : ℝ} (hC : ∀ z, k z z ≤ C) (t : ℕ) :
    0 ≤ gpMaxInfoGain k σ t := by
  by_cases hX : Nonempty X
  · obtain ⟨z₀⟩ := hX
    exact (gpSampleInfoGain_nonneg hk hσ (fun _ : Fin t ↦ z₀)).trans
      (le_gpMaxInfoGain hk hσ hC (fun _ : Fin t ↦ z₀))
  · cases t with
    | zero => simp
    | succ n =>
      have _ : IsEmpty (Fin (n + 1) → X) := ⟨fun f ↦ hX ⟨f 0⟩⟩
      rw [gpMaxInfoGain_def, Set.range_eq_empty, Real.sSup_empty]

/-- Monotonicity of `t ↦ gpMaxInfoGain k σ t` on nonempty `X` under `∀ z, k z z ≤ C`. -/
theorem gpMaxInfoGain_mono [Nonempty X] {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C) :
    Monotone (gpMaxInfoGain k σ) := by
  refine monotone_nat_of_le_succ fun t ↦ csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  let z₀ : X := Classical.arbitrary X
  let x' : Fin (t + 1) → X := Fin.lastCases z₀ x
  have hx' : x' ∘ Fin.castSucc = x := by ext i; simp [x']
  rw [← hx']
  exact (gpSampleInfoGain_castSucc_le hk hσ x').trans (le_gpMaxInfoGain hk hσ hC x')

end InformationGain

/-! ### 5. Capped variance sums, Srinivas width-sum bounds, and sharpness witnesses -/

section WidthBounds

variable {X : Type*}

/-- Concavity secant bound $v \le \frac{B}{\log(1 + B)} \log(1 + v)$ for $0 \le v \le B$ and
$B > 0$. -/
theorem le_div_log_one_add_mul_log_one_add {B v : ℝ} (hB : 0 < B) (hv₀ : 0 ≤ v) (hvB : v ≤ B) :
    v ≤ (B / Real.log (1 + B)) * Real.log (1 + v) := by
  have hlogB : 0 < Real.log (1 + B) := Real.log_pos (by linarith)
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (1 + B)))
    (sub_nonneg.mpr ((div_le_one hB).mpr hvB)) (div_nonneg hv₀ hB.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one,
    Real.exp_log (by linarith : 0 < 1 + B)] at hconv
  have hrhs : 1 - v / B + v / B * (1 + B) = 1 + v := by field_simp [hB.ne']; ring
  rw [hrhs] at hconv
  have hlog := Real.log_le_log (Real.exp_pos _) hconv
  rw [Real.log_exp] at hlog
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogB]
  calc v * Real.log (1 + B) = B * (v / B * Real.log (1 + B)) := by field_simp [hB.ne']
    _ ≤ B * Real.log (1 + v) := mul_le_mul_of_nonneg_left hlog hB.le

/-- Sharp logarithmic upper bound $\min(1, u) \le \log(1 + u) / \log 2$ for $u \ge 0$. -/
theorem min_one_le_log_one_add_div_log_two {u : ℝ} (hu : 0 ≤ u) :
    min 1 u ≤ Real.log (1 + u) / Real.log 2 := by
  by_cases hu1 : 1 ≤ u
  · rw [min_eq_left hu1, le_div_iff₀ (Real.log_pos one_lt_two), one_mul]
    exact Real.log_le_log zero_lt_two (by linarith)
  · push Not at hu1
    rw [min_eq_right hu1.le]
    have h := le_div_log_one_add_mul_log_one_add zero_lt_one hu hu1.le
    norm_num at h
    simpa [div_eq_inv_mul, mul_comm] using h

/-- **Sharp capped posterior-variance sum bound (sample form)**. -/
theorem sum_min_one_gpPostVar_le_sample {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) ≤
      (2 / Real.log 2) * gpSampleInfoGain k σ (fun i : Fin T ↦ x i) := by
  have hlog2 := (Real.log_pos one_lt_two).ne'
  have hsum : ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) ≤
      ∑ t ∈ Finset.range T,
        Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) / Real.log 2 :=
    Finset.sum_le_sum fun t _ ↦ min_one_le_log_one_add_div_log_two
      (mul_nonneg (sq_nonneg σ⁻¹) (gpPostVar_nonneg hk hσ (fun i : Fin t ↦ x i) (x t)))
  rw [← Finset.sum_div] at hsum
  refine hsum.trans_eq ?_
  rw [gpSampleInfoGain_eq_sum hk hσ x T]; field_simp [hlog2]

/-- **Sharp capped posterior-variance sum bound (maximal form)**. -/
theorem sum_min_one_gpPostVar_le_max {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) ≤
      (2 / Real.log 2) * gpMaxInfoGain k σ T :=
  (sum_min_one_gpPostVar_le_sample hk hσ x T).trans
    (mul_le_mul_of_nonneg_left (le_gpMaxInfoGain hk hσ hC (fun i : Fin T ↦ x i))
      (div_nonneg zero_le_two (Real.log_pos one_lt_two).le))

/-- Rational-constant capped posterior-variance sum bound $\le 4 \gamma_T$. -/
theorem sum_min_one_gpPostVar_le_four_mul_max {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) {C : ℝ} (hC : ∀ z, k z z ≤ C) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) ≤
      4 * gpMaxInfoGain k σ T := by
  have hsum : ∑ t ∈ Finset.range T, min 1 (σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) ≤
      ∑ t ∈ Finset.range T,
        2 * Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) :=
    Finset.sum_le_sum fun t _ ↦ min_one_le_two_mul_log_one_add
      (mul_nonneg (sq_nonneg σ⁻¹) (gpPostVar_nonneg hk hσ (fun i : Fin t ↦ x i) (x t)))
  rw [← Finset.mul_sum] at hsum
  have hsample : 2 * ∑ t ∈ Finset.range T,
      Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) =
      4 * gpSampleInfoGain k σ (fun i : Fin T ↦ x i) := by
    rw [gpSampleInfoGain_eq_sum hk hσ x T]; ring
  exact (hsum.trans_eq hsample).trans
    (mul_le_mul_of_nonneg_left (le_gpMaxInfoGain hk hσ hC (fun i : Fin T ↦ x i)) (by positivity))

/-- **Cumulative GP posterior variance bound (Srinivas et al., Lemma 5.4, sample form)**. -/
theorem sum_gpPostVar_le_sample {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) ≤
      (2 / Real.log (1 + σ⁻¹ ^ 2)) * gpSampleInfoGain k σ (fun i : Fin T ↦ x i) := by
  have hB : 0 < σ⁻¹ ^ 2 := sq_pos_of_ne_zero (inv_ne_zero hσ)
  have hlog_pos : 0 < Real.log (1 + σ⁻¹ ^ 2) := Real.log_pos (by linarith)
  have hterm : ∀ t : ℕ, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) /
        Real.log (1 + σ⁻¹ ^ 2) := fun t ↦ by
    have hv₀ := gpPostVar_nonneg hk hσ (fun i : Fin t ↦ x i) (x t)
    have hv₁ := (gpPostVar_le_diag hk hσ (fun i : Fin t ↦ x i) (x t)).trans (hk₁ (x t))
    have hsec := le_div_log_one_add_mul_log_one_add hB (mul_nonneg hB.le hv₀)
      (by nlinarith : σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t) ≤ σ⁻¹ ^ 2)
    have hmul := mul_le_mul_of_nonneg_left hsec (sq_pos_of_ne_zero hσ).le
    have hcancel : σ ^ 2 * σ⁻¹ ^ 2 = 1 := by field_simp [hσ]
    calc gpPostVar k σ (fun i : Fin t ↦ x i) (x t)
        = σ ^ 2 * (σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ σ ^ 2 * (σ⁻¹ ^ 2 / Real.log (1 + σ⁻¹ ^ 2) *
          Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t))) := hmul
      _ = Real.log (1 + σ⁻¹ ^ 2 * gpPostVar k σ (fun i : Fin t ↦ x i) (x t)) /
          Real.log (1 + σ⁻¹ ^ 2) := by field_simp [hσ, hlog_pos.ne']
  refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq ?_
  rw [← Finset.sum_div, gpSampleInfoGain_eq_sum hk hσ x T]; field_simp [hlog_pos.ne']

/-- **Cumulative GP posterior variance bound (Srinivas et al., Lemma 5.4, maximal form)**. -/
theorem sum_gpPostVar_le_max {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) ≤
      (2 / Real.log (1 + σ⁻¹ ^ 2)) * gpMaxInfoGain k σ T := by
  have hlog_pos : 0 < Real.log (1 + σ⁻¹ ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_ne_zero (inv_ne_zero hσ)])
  exact (sum_gpPostVar_le_sample hk hσ hk₁ x T).trans
    (mul_le_mul_of_nonneg_left (le_gpMaxInfoGain hk hσ hk₁ (fun i : Fin T ↦ x i))
      (div_nonneg zero_le_two hlog_pos.le))

/-- **Cumulative GP predictive width bound (Srinivas et al., Lemma 5.4, sample form)**. -/
theorem sum_gpPostStd_le_sample {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.sqrt (2 * (T : ℝ) * gpSampleInfoGain k σ (fun i : Fin T ↦ x i) /
        Real.log (1 + σ⁻¹ ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ ↦ (1 : ℝ))
    (fun t ↦ gpPostStd k σ (fun i : Fin t ↦ x i) (x t))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ^ 2 =
      ∑ t ∈ Finset.range T, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) :=
    Finset.sum_congr rfl fun t _ ↦ sq_gpPostStd hk hσ (fun i : Fin t ↦ x i) (x t)
  rw [hsq] at hcs
  have hvar :=
    mul_le_mul_of_nonneg_left (sum_gpPostVar_le_sample hk hσ hk₁ x T) (Nat.cast_nonneg T)
  calc (∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t)) ^ 2
      ≤ (T : ℝ) * ∑ t ∈ Finset.range T, gpPostVar k σ (fun i : Fin t ↦ x i) (x t) := hcs
    _ ≤ (T : ℝ) * ((2 / Real.log (1 + σ⁻¹ ^ 2)) *
          gpSampleInfoGain k σ (fun i : Fin T ↦ x i)) := hvar
    _ = 2 * (T : ℝ) * gpSampleInfoGain k σ (fun i : Fin T ↦ x i) /
          Real.log (1 + σ⁻¹ ^ 2) := by ring

/-- **Cumulative GP predictive width bound (Srinivas et al., Lemma 5.4, maximal form)**. -/
theorem sum_gpPostStd_le_max {k : X → X → ℝ} (hk : Matrix.PosSemidef k) {σ : ℝ}
    (hσ : σ ≠ 0) (hk₁ : ∀ z, k z z ≤ 1) (x : ℕ → X) (T : ℕ) :
    ∑ t ∈ Finset.range T, gpPostStd k σ (fun i : Fin t ↦ x i) (x t) ≤
      Real.sqrt (2 * (T : ℝ) * gpMaxInfoGain k σ T / Real.log (1 + σ⁻¹ ^ 2)) := by
  have hlog_pos : 0 < Real.log (1 + σ⁻¹ ^ 2) :=
    Real.log_pos (by linarith [sq_pos_of_ne_zero (inv_ne_zero hσ)])
  refine (sum_gpPostStd_le_sample hk hσ hk₁ x T).trans (Real.sqrt_le_sqrt ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_gpMaxInfoGain hk hσ hk₁ (fun i : Fin T ↦ x i)) (by positivity))
    hlog_pos.le

end WidthBounds

/-! ### 6. Concrete squared-exponential witness and unit-kernel sharpness -/

section Witnesses

variable {X : Type*}

/-- Nontrivial two-step witness on `EuclideanSpace ℝ (Fin 2)` with `squaredExpKernel 1 1`. -/
theorem exists_squaredExp_gpSampleInfoGain_fin_two_witness :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      let k := (squaredExpKernel 1 1 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      x 0 ≠ x 1 ∧
      0 < gpPostVar k 1 (fun i : Fin 1 ↦ x i) (x 1) ∧
      gpPostVar k 1 (fun i : Fin 1 ↦ x i) (x 1) < 1 ∧
      0 < gpSampleInfoGain k 1 (fun i : Fin 2 ↦ x i) ∧
      ∑ t ∈ Finset.range 2, gpPostStd k 1 (fun i : Fin t ↦ x i) (x t) ≤
        Real.sqrt (4 * gpMaxInfoGain k 1 2 / Real.log 2) := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦
    if t = 0 then 0 else EuclideanSpace.single 0 1
  refine ⟨x, ?_⟩
  intro k
  have hk : Matrix.PosSemidef k := posSemidef_squaredExpKernel zero_le_one one_ne_zero
  have hk₁ : ∀ z, k z z ≤ 1 := fun z ↦ (squaredExpKernel_self 1 1 z).le
  have h01 : x 0 ≠ x 1 := fun h ↦ by simpa [x] using congrArg (fun v ↦ v 0) h
  have hM_inv :
      (nuggetMatrix (RKHS.gramMatrix k (fun i : Fin 1 ↦ x i)) (1 ^ 2))⁻¹ 0 0 = 2⁻¹ := by
    have hM : nuggetMatrix (RKHS.gramMatrix k (fun i : Fin 1 ↦ x i)) (1 ^ 2) =
        Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [k, squaredExpKernel_self]; norm_num
    have hmul : (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ)) *
        (Matrix.of fun (_ _ : Fin 1) ↦ (2⁻¹ : ℝ)) = 1 := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [Matrix.mul_apply]
    rw [hM, Matrix.inv_eq_right_inv hmul]; rfl
  have hk10_pos : 0 < k (x 1) (x 0) := squaredExpKernel_pos zero_lt_one 1 (x 1) (x 0)
  have hk10_le : k (x 1) (x 0) ≤ 1 := squaredExpKernel_le zero_le_one 1 (x 1) (x 0)
  have hvar_eq : gpPostVar k 1 (fun i : Fin 1 ↦ x i) (x 1) = 1 - 2⁻¹ * k (x 1) (x 0) ^ 2 := by
    simp only [gpPostVar_def, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Fin.isValue,
      Fin.val_zero, RKHS.kernelVec_apply, hM_inv, k, squaredExpKernel_self]
    ring
  have hvar_pos : 0 < gpPostVar k 1 (fun i : Fin 1 ↦ x i) (x 1) := by rw [hvar_eq]; nlinarith
  have hvar_lt : gpPostVar k 1 (fun i : Fin 1 ↦ x i) (x 1) < 1 := by
    rw [hvar_eq]; nlinarith [sq_pos_of_pos hk10_pos]
  have hinfo_pos : 0 < gpSampleInfoGain k 1 (fun i : Fin 2 ↦ x i) := by
    rw [gpSampleInfoGain_eq_sum hk one_ne_zero x 2, Finset.sum_range_succ, Finset.sum_range_one]
    have ht0 : gpPostVar k 1 (fun i : Fin 0 ↦ x i) (x 0) = 1 := by simp [k, squaredExpKernel_self]
    have hlog0 : 0 < Real.log (1 + (1 : ℝ)⁻¹ ^ 2 * gpPostVar k 1 (fun i : Fin 0 ↦ x i) (x 0)) := by
      rw [ht0]; norm_num; exact Real.log_pos one_lt_two
    have hlog1 : 0 < Real.log (1 + (1 : ℝ)⁻¹ ^ 2 * gpPostVar k 1 (fun i : Fin 1 ↦ x i) (x 1)) :=
      Real.log_pos (by linarith)
    linarith
  have hwidth := sum_gpPostStd_le_max hk one_ne_zero hk₁ x 2
  norm_num at hwidth
  exact ⟨h01, hvar_pos, hvar_lt, hinfo_pos, hwidth⟩

/-- **Exact sharpness at `T = 1`, `σ = 1` for unit-diagonal kernels**: both the `(2 / Real.log 2)`
capped variance bound and the Srinivas width bound hold with exact equality (`= 1`), and omitting
the `Real.log 2` denominator strictly violates both bounds. -/
theorem gpMaxInfoGain_unit_diag_one_sharp [Nonempty X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hk₁ : ∀ z, k z z = 1) (x : ℕ → X) :
    gpMaxInfoGain k 1 1 = 2⁻¹ * Real.log 2 ∧
      gpMaxInfoGain k 1 1 ≤ gpMaxInfoGain k 1 2 ∧
      (∑ t ∈ Finset.range 1, min 1 ((1 : ℝ)⁻¹ ^ 2 * gpPostVar k 1 (fun i : Fin t ↦ x i) (x t))) =
        (2 / Real.log 2) * gpMaxInfoGain k 1 1 ∧
      2 * gpMaxInfoGain k 1 1 <
        ∑ t ∈ Finset.range 1, min 1 ((1 : ℝ)⁻¹ ^ 2 * gpPostVar k 1 (fun i : Fin t ↦ x i) (x t)) ∧
      (∑ t ∈ Finset.range 1, gpPostStd k 1 (fun i : Fin t ↦ x i) (x t)) =
        Real.sqrt (2 * (1 : ℝ) * gpMaxInfoGain k 1 1 / Real.log (1 + (1 : ℝ)⁻¹ ^ 2)) ∧
      Real.sqrt (2 * (1 : ℝ) * gpMaxInfoGain k 1 1) <
        ∑ t ∈ Finset.range 1, gpPostStd k 1 (fun i : Fin t ↦ x i) (x t) := by
  have hsample : ∀ y : Fin 1 → X, gpSampleInfoGain k 1 y = 2⁻¹ * Real.log 2 := fun y ↦ by
    have hmat : 1 + (1 : ℝ)⁻¹ ^ 2 • RKHS.gramMatrix k y =
        Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ) := by
      ext i j
      obtain rfl : i = 0 := Subsingleton.elim i 0
      obtain rfl : j = 0 := Subsingleton.elim j 0
      simp [hk₁ (y 0)]; norm_num
    rw [gpSampleInfoGain_def, hmat, Matrix.det_fin_one, Matrix.of_apply]
  have hmax : gpMaxInfoGain k 1 1 = 2⁻¹ * Real.log 2 := by
    let z₀ : X := Classical.arbitrary X
    have hrange :
        Set.range (fun y : Fin 1 → X ↦ gpSampleInfoGain k 1 y) = {2⁻¹ * Real.log 2} := by
      ext r
      simp only [Set.mem_range, hsample, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hr⟩ ↦ hr.symm, fun hr ↦ ⟨fun _ ↦ z₀, hr.symm⟩⟩
    rw [gpMaxInfoGain_def, hrange, csSup_singleton]
  have hmono : gpMaxInfoGain k 1 1 ≤ gpMaxInfoGain k 1 2 :=
    gpMaxInfoGain_mono hk one_ne_zero (fun z ↦ (hk₁ z).le) (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt_one : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hcap_lhs : (∑ t ∈ Finset.range 1,
      min 1 ((1 : ℝ)⁻¹ ^ 2 * gpPostVar k 1 (fun i : Fin t ↦ x i) (x t))) = 1 := by
    simp [hk₁ (x 0)]
  have hstd_lhs : (∑ t ∈ Finset.range 1, gpPostStd k 1 (fun i : Fin t ↦ x i) (x t)) = 1 := by
    simp [hk₁ (x 0)]
  refine ⟨hmax, hmono, ?_, ?_, ?_, ?_⟩
  · rw [hcap_lhs, hmax]; field_simp [hlog2_pos.ne']
  · rw [hcap_lhs, hmax]; linarith
  · rw [hstd_lhs, hmax]
    have h1 : 1 + (1 : ℝ)⁻¹ ^ 2 = 2 := by norm_num
    have h2 : 2 * (1 : ℝ) * (2⁻¹ * Real.log 2) / Real.log 2 = 1 := by field_simp [hlog2_pos.ne']
    rw [h1, h2, Real.sqrt_one]
  · rw [hstd_lhs, hmax]
    have hmul : 2 * (1 : ℝ) * (2⁻¹ * Real.log 2) = Real.log 2 := by ring
    rw [hmul, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hlog2_pos.le hlog2_lt_one

end Witnesses

end ProbabilityTheory
