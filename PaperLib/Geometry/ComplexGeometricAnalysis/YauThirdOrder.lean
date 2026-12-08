/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.CalabiThirdOrder
public import PaperLib.Geometry.ComplexGeometricAnalysis.ManifoldSchauder

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Compactness.Compact
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Yau's Global Third-Order Estimate and `C^{2,α}` A Priori Bound

This module completes the global a priori estimate chain for the complex Monge–Ampère equation
`τ^n = e^F σ^n` (`τ = σ + i∂∂̄ φ`) on a compact connected Kähler manifold `(M, σ)`:

1. **Matrix and tensor norm bounds** (`norm_entry_le_and_inv_le_of_posDef_bounds`,
   `calabiInner_self_re_ge_of_bounds`, `norm_fderiv_le_of_wirtDel_bound`): two-sided Hermitian
   bounds control matrix entries, inverse entries, the Calabi inner product, and real gradients.
2. **Global Calabi `C³` bound** (`yau_calabiS_bound`): maximizing `S + B * Q` on compact `M` and
   combining `laplaceBeltrami_calabiS_ge_at_normal` with `laplaceBeltrami_kahlerTrace_ge_coercive`
   gives a uniform global bound `calabiS hσ hτ x ≤ C_S`.
3. **Cover and atlas gradient bounds for `Q = tr_σ τ`** (`yau_grad_kahlerTrace_cover_bound`,
   `exists_atlas_grad_bound_of_cover`): `S ≤ C_S` bounds `‖D‖`, hence `‖Γ̃‖`, `‖∂H̃‖`, and `‖∇Q‖`
   uniformly on both the holomorphic cover and every smooth atlas chart.
4. **Global `C^{2,α}` a priori bound** (`norm_ofSmooth_zero_le_of_c1_bounds`,
   `yau_c2_holder_bound`): combining the `C¹` bound on `Δ_σ φ = 2 (Q - n)` with
   `zero_mean_schauder_estimate` yields uniform `‖φ‖_{2,α} ≤ C_{2,α}` and uniform two-sided
   ellipticity for all zero-mean solutions.
-/

public section

noncomputable section

open Bundle Complex Filter Metric Set Topology
open scoped ComplexOrder ContDiff Manifold Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Matrix entry, Calabi tensor coercivity, and Wirtinger gradient bounds -/

section MatrixTensorBounds

private lemma norm_unitary_diag_conj_entry_le {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℂ} (hU : U * star U = 1)
    {d : Fin n → ℝ} {B : ℝ} (hd_nn : ∀ j, 0 ≤ d j) (hd_le : ∀ j, d j ≤ B) (hB_nn : 0 ≤ B)
    (a b : Fin n) :
    ‖(U * Matrix.diagonal (fun j ↦ (d j : ℂ)) * star U) a b‖ ≤ B := by
  have hrow (r : Fin n) : ∑ j : Fin n, ‖U r j‖ ^ 2 = 1 := by
    have h1 := congrArg Complex.re (congrFun (congrFun hU r) r)
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hent : (U * Matrix.diagonal (fun j ↦ (d j : ℂ)) * star U) a b =
      ∑ j : Fin n, U a j * (d j : ℂ) * star (U b j) := by
    simp [Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hent]
  calc ‖∑ j : Fin n, U a j * (d j : ℂ) * star (U b j)‖
      ≤ ∑ j : Fin n, ‖U a j * (d j : ℂ) * star (U b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, B * ((‖U a j‖ ^ 2 + ‖U b j‖ ^ 2) / 2) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd_nn j), norm_star]
        have hsq : ‖U a j‖ * ‖U b j‖ ≤ (‖U a j‖ ^ 2 + ‖U b j‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖U a j‖ - ‖U b j‖)]
        have h1 : ‖U a j‖ * d j * ‖U b j‖ = d j * (‖U a j‖ * ‖U b j‖) := by ring
        rw [h1]
        exact mul_le_mul (hd_le j) hsq (by positivity) hB_nn
    _ = B * ((∑ j : Fin n, ‖U a j‖ ^ 2 + ∑ j : Fin n, ‖U b j‖ ^ 2) / 2) := by
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
    _ = B := by rw [hrow a, hrow b]; ring

/-- Two-sided quadratic-form bounds `μ_min I ≤ H ≤ μ_max I` on a Hermitian positive-definite matrix
imply uniform entry bounds `‖H a b‖ ≤ μ_max` and `‖H⁻¹ a b‖ ≤ μ_min⁻¹`. -/
theorem norm_entry_le_and_inv_le_of_posDef_bounds {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) {μ_min μ_max : ℝ} (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hbd : ∀ v : Fin n → ℂ,
      μ_min * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re ∧
      (star v ⬝ᵥ (H *ᵥ v)).re ≤ μ_max * (star v ⬝ᵥ v).re) :
    (∀ a b : Fin n, ‖H a b‖ ≤ μ_max) ∧ (∀ a b : Fin n, ‖H⁻¹ a b‖ ≤ μ_min⁻¹) := by
  let hHerm := hH.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hHerm.eigenvectorUnitary
  let μ : Fin n → ℝ := hHerm.eigenvalues
  have hμ_pos : ∀ j, 0 < μ j := hH.eigenvalues_pos
  have hU_mul : U * star U = 1 := Unitary.mul_star_self_of_mem hHerm.eigenvectorUnitary.2
  have hU_star : star U * U = 1 := Unitary.star_mul_self_of_mem hHerm.eigenvectorUnitary.2
  have hspec : H = U * Matrix.diagonal (fun j ↦ (μ j : ℂ)) * star U := by
    have hs := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U, μ, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hs
  have hμ_bd (j : Fin n) : μ_min ≤ μ j ∧ μ j ≤ μ_max := by
    let v : Fin n → ℂ := fun k ↦ U k j
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hU_star j) j)
      simpa [v, Matrix.mul_apply, dotProduct, Matrix.star_apply, Matrix.one_apply_eq] using h1
    have hv_eq : v = (hHerm.eigenvectorBasis j : Fin n → ℂ) := rfl
    have hHv : H *ᵥ v = (μ j : ℂ) • v := by
      rw [hv_eq, hHerm.mulVec_eigenvectorBasis j]
      ext k; simp [Complex.real_smul, μ]
    have hquad : (star v ⬝ᵥ (H *ᵥ v)).re = μ j := by
      rw [hHv, dotProduct_smul, smul_eq_mul, Complex.mul_re]
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.ofReal_re, Complex.ofReal_im, hv_norm, him]; ring
    have hbv := hbd v
    rw [hv_norm, hquad, mul_one, mul_one] at hbv
    exact hbv
  have hH_inv : H⁻¹ = U * Matrix.diagonal (fun j ↦ (((μ j)⁻¹ : ℝ) : ℂ)) * star U := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hspec]
    calc (U * Matrix.diagonal (fun j ↦ (μ j : ℂ)) * star U) *
            (U * Matrix.diagonal (fun j ↦ (((μ j)⁻¹ : ℝ) : ℂ)) * star U)
        = U * Matrix.diagonal (fun j ↦ (μ j : ℂ)) * (star U * U) *
            Matrix.diagonal (fun j ↦ (((μ j)⁻¹ : ℝ) : ℂ)) * star U := by
            simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun j ↦ (μ j : ℂ)) *
            Matrix.diagonal (fun j ↦ (((μ j)⁻¹ : ℝ) : ℂ))) * star U := by
          rw [hU_star, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * 1 * star U := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul,
              mul_inv_cancel₀ (hμ_pos i).ne', Complex.ofReal_one]
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul]
  refine ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩
  · rw [hspec]
    exact norm_unitary_diag_conj_entry_le hU_mul (fun j ↦ (hμ_pos j).le)
      (fun j ↦ (hμ_bd j).2) (hμ_min.le.trans hμ_le) a b
  · rw [hH_inv]
    refine norm_unitary_diag_conj_entry_le hU_mul (fun j ↦ inv_nonneg.mpr (hμ_pos j).le)
      (fun j ↦ ?_) (inv_nonneg.mpr hμ_min.le) a b
    rw [inv_le_inv₀ (hμ_pos j) hμ_min]
    exact (hμ_bd j).1

/-- Coercivity of the pointwise Calabi inner product `calabiInner H X X` under two-sided bounds
`μ_min I ≤ H ≤ μ_max I`. -/
theorem calabiInner_self_re_ge_of_bounds {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) {μ_min μ_max : ℝ} (hμ_min : 0 < μ_min) (hμ_le : μ_min ≤ μ_max)
    (hbd : ∀ v : Fin n → ℂ,
      μ_min * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re ∧
      (star v ⬝ᵥ (H *ᵥ v)).re ≤ μ_max * (star v ⬝ᵥ v).re)
    (X : Fin n → Fin n → Fin n → ℂ) :
    μ_min * μ_max⁻¹ ^ 2 * (∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n, ‖X k c b‖ ^ 2) ≤
      (calabiInner H X X).re := by
  let hHerm := hH.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hHerm.eigenvectorUnitary
  let μ : Fin n → ℝ := hHerm.eigenvalues
  have hμ_pos : ∀ j, 0 < μ j := hH.eigenvalues_pos
  have hμ_max_pos : 0 < μ_max := lt_of_lt_of_le hμ_min hμ_le
  have hU_star : star U * U = 1 := Unitary.star_mul_self_of_mem hHerm.eigenvectorUnitary.2
  have hU_mul : U * star U = 1 := Unitary.mul_star_self_of_mem hHerm.eigenvectorUnitary.2
  have hU_unit : IsUnit U.det := by
    have h1 : (star U).det * U.det = 1 := by rw [← Matrix.det_mul, hU_star, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one h1)
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have h1_unit : IsUnit (1 : Matrix (Fin n) (Fin n) ℂ).det := by
    rw [Matrix.det_one]; exact isUnit_one
  let Dmat : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun j ↦ (μ j : ℂ)
  have hUHU : Uᴴ * H * U = Dmat := by
    have hs := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hspec : H = U * Dmat * star U := by
      simpa [U, Dmat, μ, Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hs
    rw [hspec, ← Matrix.star_eq_conjTranspose]
    calc star U * (U * Dmat * star U) * U
        = (star U * U) * Dmat * (star U * U) := by simp only [Matrix.mul_assoc]
      _ = Dmat := by rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hU1U : Uᴴ * (1 : Matrix (Fin n) (Fin n) ℂ) * U = 1 := by
    rw [Matrix.mul_one, ← Matrix.star_eq_conjTranspose, hU_star]
  have hμ_bd (j : Fin n) : μ_min ≤ μ j ∧ μ j ≤ μ_max := by
    let v : Fin n → ℂ := fun k ↦ U k j
    have hv_norm : (star v ⬝ᵥ v).re = 1 := by
      have h1 := congrArg Complex.re (congrFun (congrFun hU_star j) j)
      simpa [v, Matrix.mul_apply, dotProduct, Matrix.star_apply, Matrix.one_apply_eq] using h1
    have hv_eq : v = (hHerm.eigenvectorBasis j : Fin n → ℂ) := rfl
    have hHv : H *ᵥ v = (μ j : ℂ) • v := by
      rw [hv_eq, hHerm.mulVec_eigenvectorBasis j]
      ext k; simp [Complex.real_smul, μ]
    have hquad : (star v ⬝ᵥ (H *ᵥ v)).re = μ j := by
      rw [hHv, dotProduct_smul, smul_eq_mul, Complex.mul_re]
      have him : (star v ⬝ᵥ v).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [Complex.ofReal_re, Complex.ofReal_im, hv_norm, him]; ring
    have hbv := hbd v
    rw [hv_norm, hquad, mul_one, mul_one] at hbv
    exact hbv
  let X_V : Fin n → Fin n → Fin n → ℂ := fun k c b ↦
    ∑ γ : Fin n, ∑ δ : Fin n, ∑ β : Fin n, U⁻¹ k γ * X γ δ β * U δ c * U β b
  have hcalH : (calabiInner H X X).re = (calabiInner Dmat X_V X_V).re := by
    have h1 := calabiInner_conj_transform hH_unit hU_unit X X
    dsimp only at h1
    rw [hUHU] at h1
    exact congrArg Complex.re h1.symm
  have hcal1 : (calabiInner 1 X X).re = (calabiInner 1 X_V X_V).re := by
    have h1 := calabiInner_conj_transform h1_unit hU_unit X X
    dsimp only at h1
    rw [hU1U] at h1
    exact congrArg Complex.re h1.symm
  have h1_diag : (1 : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun _ : Fin n ↦ ((1 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hsum_X : (calabiInner 1 X X).re =
      ∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n, ‖X k c b‖ ^ 2 := by
    rw [h1_diag, calabiInner_self_re_diagonal (fun _ ↦ zero_lt_one)]
    simp
  have hsum_XV : (calabiInner 1 X_V X_V).re =
      ∑ k : Fin n, ∑ c : Fin n, ∑ b : Fin n, ‖X_V k c b‖ ^ 2 := by
    rw [h1_diag, calabiInner_self_re_diagonal (fun _ ↦ zero_lt_one)]
    simp
  rw [hcalH, calabiInner_self_re_diagonal hμ_pos, ← hsum_X, hcal1, hsum_XV]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  have hcoeff : μ_min * μ_max⁻¹ ^ 2 ≤ μ k * (μ c)⁻¹ * (μ b)⁻¹ := by
    have hc : μ_max⁻¹ ≤ (μ c)⁻¹ := by rw [inv_le_inv₀ hμ_max_pos (hμ_pos c)]; exact (hμ_bd c).2
    have hb : μ_max⁻¹ ≤ (μ b)⁻¹ := by rw [inv_le_inv₀ hμ_max_pos (hμ_pos b)]; exact (hμ_bd b).2
    have h1 : μ_min * μ_max⁻¹ ≤ μ k * (μ c)⁻¹ :=
      mul_le_mul (hμ_bd k).1 hc (inv_nonneg.mpr hμ_max_pos.le) (hμ_pos k).le
    have h2 : μ_min * μ_max⁻¹ * μ_max⁻¹ ≤ μ k * (μ c)⁻¹ * (μ b)⁻¹ :=
      mul_le_mul h1 hb (inv_nonneg.mpr hμ_max_pos.le)
        (mul_nonneg (hμ_pos k).le (inv_nonneg.mpr (hμ_pos c).le))
    linarith [show μ_min * μ_max⁻¹ ^ 2 = μ_min * μ_max⁻¹ * μ_max⁻¹ by ring]
  exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)

/-- Controlling all holomorphic Wirtinger derivatives `∂_p g` of a real-valued differentiable
function `g : (Fin n → ℂ) → ℝ` controls its full real Fréchet derivative `‖fderiv ℝ g z‖`. -/
theorem norm_fderiv_le_of_wirtDel_bound {n : ℕ} {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) {B : ℝ} (hB_nn : 0 ≤ B)
    (hwirt : ∀ p : Fin n, ‖wirtDel (fun u ↦ (g u : ℂ)) z p‖ ≤ B) :
    ‖fderiv ℝ g z‖ ≤ 4 * (n : ℝ) * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_decomp : v = ∑ p : Fin n, ((v p).re • stdReVec p + (v p).im • stdImVec p) := by
    ext q
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, stdReVec_apply, stdImVec_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single q]
    · simp [Complex.re_add_im]
    · intro p _ hpq; simp [Ne.symm hpq]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  have hre_bd (p : Fin n) : |fderiv ℝ g z (stdReVec p)| ≤ 2 * B := by
    have h1 : wirtDel (fun u ↦ (g u : ℂ)) z p =
        (2⁻¹ : ℂ) * ((fderiv ℝ g z (stdReVec p) : ℂ) -
          Complex.I * (fderiv ℝ g z (stdImVec p) : ℂ)) := by
      simp only [wirtDel_def, fderiv_ofReal_apply hg, smul_eq_mul]
    have hre : (wirtDel (fun u ↦ (g u : ℂ)) z p).re = (2⁻¹ : ℝ) * fderiv ℝ g z (stdReVec p) := by
      rw [h1]; simp
    have h2 : |(2⁻¹ : ℝ) * fderiv ℝ g z (stdReVec p)| ≤ B := by
      rw [← hre]; exact (Complex.abs_re_le_norm _).trans (hwirt p)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h2
    linarith
  have him_bd (p : Fin n) : |fderiv ℝ g z (stdImVec p)| ≤ 2 * B := by
    have h1 : wirtDel (fun u ↦ (g u : ℂ)) z p =
        (2⁻¹ : ℂ) * ((fderiv ℝ g z (stdReVec p) : ℂ) -
          Complex.I * (fderiv ℝ g z (stdImVec p) : ℂ)) := by
      simp only [wirtDel_def, fderiv_ofReal_apply hg, smul_eq_mul]
    have him : (wirtDel (fun u ↦ (g u : ℂ)) z p).im = -((2⁻¹ : ℝ) * fderiv ℝ g z (stdImVec p)) := by
      rw [h1]; simp
    have h2 : |-((2⁻¹ : ℝ) * fderiv ℝ g z (stdImVec p))| ≤ B := by
      rw [← him]; exact (Complex.abs_im_le_norm _).trans (hwirt p)
    rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)] at h2
    linarith
  have heval : fderiv ℝ g z v =
      ∑ p : Fin n, ((v p).re * fderiv ℝ g z (stdReVec p) +
        (v p).im * fderiv ℝ g z (stdImVec p)) := by
    conv_lhs => rw [hv_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [Real.norm_eq_abs, heval]
  calc |∑ p : Fin n, ((v p).re * fderiv ℝ g z (stdReVec p) +
          (v p).im * fderiv ℝ g z (stdImVec p))|
      ≤ ∑ p : Fin n, |(v p).re * fderiv ℝ g z (stdReVec p) +
          (v p).im * fderiv ℝ g z (stdImVec p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p : Fin n, (4 * B * ‖v‖) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hvr : |(v p).re| ≤ ‖v‖ := (Complex.abs_re_le_norm (v p)).trans (norm_le_pi_norm v p)
        have hvi : |(v p).im| ≤ ‖v‖ := (Complex.abs_im_le_norm (v p)).trans (norm_le_pi_norm v p)
        have h1 : |(v p).re * fderiv ℝ g z (stdReVec p)| ≤ ‖v‖ * (2 * B) := by
          rw [abs_mul]; exact mul_le_mul hvr (hre_bd p) (abs_nonneg _) (norm_nonneg v)
        have h2 : |(v p).im * fderiv ℝ g z (stdImVec p)| ≤ ‖v‖ * (2 * B) := by
          rw [abs_mul]; exact mul_le_mul hvi (him_bd p) (abs_nonneg _) (norm_nonneg v)
        linarith [abs_add_le ((v p).re * fderiv ℝ g z (stdReVec p))
          ((v p).im * fderiv ℝ g z (stdImVec p))]
    _ = 4 * (n : ℝ) * B * ‖v‖ := by simp; ring

end MatrixTensorBounds

/-! ### Part 2: Global Calabi third-order a priori bound `S ≤ C_S` -/

section GlobalCalabiSBound

/-- **Yau's global third-order `C³` estimate**: on a compact connected Kähler manifold `(M, σ)` of
complex dimension `n ≥ 1`, any solution `τ = σ + i∂∂̄ φ` of `τ^n = e^F σ^n` with `|F| ≤ M_F` and
cover `C³` norm `≤ C_F` satisfies a uniform global bound `calabiS hσ hτ x ≤ C_S`, together with the
`C²` trace bound and uniform two-sided ellipticity on `cov`. -/
theorem yau_calabiS_bound {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    (cov : HolomorphicCover E M n) {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {c₀ C₀ C_H : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hCH : 1 ≤ C_H)
    (hcov_bounds : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      (∀ v : Fin n → ℂ,
        c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re) ∧
      (∀ k ≤ 3, ∀ a b : Fin n,
        ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat (cov.pullbackForm σ i)) w a b) z.1‖ ≤ C_H))
    {M_F C_F : ℝ} (hMF_nn : 0 ≤ M_F) (hCF_nn : 0 ≤ C_F) :
    ∃ C_Q C_S : ℝ, 0 < C_Q ∧ 0 < C_S ∧
      let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hτ : (σ.perturbedForm φ).IsKahlerForm E)
        (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        (∀ x, |F x| ≤ M_F) →
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ∀ k ≤ 3, ‖iteratedFDeriv ℝ k
            (extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))) z.1‖ ≤ C_F) →
        (∀ x, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x) →
        (∀ x : M, kahlerTrace hσ (σ.perturbedForm φ) x ≤ C_Q) ∧
        (∀ x : M, calabiS hσ hτ x ≤ C_S) ∧
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ∀ v : Fin n → ℂ,
            (c₀ * C_ell⁻¹) * (star v ⬝ᵥ v).re ≤
              (star v ⬝ᵥ (hermMat (cov.pullbackForm (σ.perturbedForm φ) i) z *ᵥ v)).re ∧
            (star v ⬝ᵥ (hermMat (cov.pullbackForm (σ.perturbedForm φ) i) z *ᵥ v)).re ≤
              (C₀ * C_ell) * (star v ⬝ᵥ v).re) := by
  classical
  obtain ⟨C_Q, hCQ_pos, hc2⟩ :=
    yau_c2_bound hn_pos hn cov hσ hc₀ hC₀ hCH hcov_bounds hMF_nn hCF_nn
  obtain ⟨C_geom, C_fun, hCgeom_pos, hCfun_pos, hnormal⟩ :=
    PaperLib.exists_simultaneous_kahler_normal_coords cov hσ
      (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2) (by norm_num : (3 : ℝ) / 2 ≤ 2) hc₀ hCH hcov_bounds
  let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
  have hCell_ge1 : 1 ≤ C_ell := le_max_left _ _
  have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one hCell_ge1
  let B_F : ℝ := C_fun * C_F
  have hBF_nn : 0 ≤ B_F := by positivity
  let C₁ : ℝ := calabiLaplaceC1 n C_ell C_geom B_F
  let C₂ : ℝ := calabiLaplaceC2 n C_ell C_geom B_F
  have hC₁_nn : 0 ≤ C₁ := calabiLaplaceC1_nonneg hCell_pos.le hCgeom_pos.le hBF_nn
  have hC₂_nn : 0 ≤ C₂ := calabiLaplaceC2_nonneg hCell_pos.le hCgeom_pos.le hBF_nn
  let B : ℝ := (C₁ + 1) * C_ell / 4
  have hB_pos : 0 < B := by positivity
  let K_Q : ℝ := 4 * (n : ℝ) * B_F + 4 * (n : ℝ) ^ 2 * (1 + C_ell ^ 2) * C_geom
  have hKQ_nn : 0 ≤ K_Q := by positivity
  let C_S : ℝ := C₂ + B * K_Q + B * C_Q + 1
  have hCS_pos : 0 < C_S := by positivity
  refine ⟨C_Q, C_S, hCQ_pos, hCS_pos, fun φ hτ F hF_bd hF_c3 hMA ↦ ?_⟩
  obtain ⟨hQ_le, hell⟩ := hc2 φ hτ F hF_bd hF_c3 hMA
  refine ⟨hQ_le, ?_, hell⟩
  let τ := σ.perturbedForm φ
  let S_sm : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨calabiS hσ hτ, contMDiff_calabiS hσ hτ⟩
  let Q_sm : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨kahlerTrace hσ τ, contMDiff_kahlerTrace hσ τ⟩
  let G : M → ℝ := fun x ↦ S_sm x + B * Q_sm x
  have hG_cont : Continuous G :=
    S_sm.contMDiff.continuous.add (continuous_const.mul Q_sm.contMDiff.continuous)
  obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.continuousOn
  obtain ⟨W, w₀, Ψ, hΨ, lam, hw₀, hΨ_w₀, hlam_pos, hH0, hHt0, hdelH, hdelBarH, _, hH_c3,
    hfun_c3⟩ := hnormal x₀ τ hτ
  let hΨR := (hΨ.restrictScalars ℝ).contMDiff
  let σ₂ := SmoothForm.mpullback Ψ hΨR σ
  let τ₂ := SmoothForm.mpullback Ψ hΨR τ
  let hσ₂ := hσ.mpullback_of_isLocalDiffeomorph hΨ
  let hτ₂ := hτ.mpullback_of_isLocalDiffeomorph hΨ
  let F₂ : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun w : W ↦ F (Ψ w))
  have hF₂_cd : ContDiffAt ℝ 3 F₂ 0 := by
    rw [← hw₀]
    exact (contDiffAt_extZero_of_contMDiffAt (k := ∞)
      (F.contMDiff.comp hΨR w₀)).of_le (by simp)
  have hMA_W (w : W) :
      (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re := by
    have h1 := det_hermMat_eq_exp_mul_det_of_wedgePow hσ.invariant hτ.invariant hMA hΨ w
    simpa [F₂, extZero_of_mem _ w.2] using h1
  have hlam_sum : ∑ j : Fin n, lam j ≤ C_Q := by
    have htr := congrArg Complex.re (kahlerTrace_eq_trace_inv_hermMat_mul hσ₂ hτ₂.invariant w₀)
    have h1inv : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hH0, h1inv, Matrix.one_mul, hHt0, Matrix.trace_diagonal, Complex.re_sum,
      Complex.ofReal_re] at htr
    have heq : ∑ j : Fin n, lam j = kahlerTrace hσ τ x₀ := by
      rw [← hΨ_w₀, ← kahlerTrace_mpullback_holo hσ hτ.invariant hΨ w₀]
      simpa using htr.symm
    rw [heq]; exact hQ_le x₀
  have hlam_prod : Real.exp (-M_F) ≤ ∏ j : Fin n, lam j := by
    have hdet := hMA_W w₀
    rw [hHt0, hH0, Matrix.det_diagonal, Matrix.det_one, Complex.one_re, mul_one,
      ← Complex.ofReal_prod, Complex.ofReal_re] at hdet
    have hF0 : F₂ w₀.1 = F x₀ := by simp [F₂, hΨ_w₀]
    rw [hdet, hF0]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hF_bd x₀)).1])
  have hlam_bd : ∀ j : Fin n, C_ell⁻¹ ≤ lam j ∧ lam j ≤ C_ell :=
    (eigenvalues_bounds_of_trace_le_and_det_ge hlam_pos hlam_sum hlam_prod).2
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ := kahlerRiemannianBundle hτ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hS_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (S_sm : M → ℝ) := S_sm.contMDiff.of_le (by simp)
  have hQ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (Q_sm : M → ℝ) := Q_sm.contMDiff.of_le (by simp)
  have hBQ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (B • (Q_sm : M → ℝ)) := hQ_c2.const_smul B
  have hG_eq : G = (S_sm : M → ℝ) + B • (Q_sm : M → ℝ) := rfl
  have hG_lap_nonpos : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) G x₀ ≤ 0 :=
    TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax (hS_c2.add hBQ_c2).contMDiffAt
      (hx₀_max.isLocalMax Filter.univ_mem)
  rw [hG_eq, TauCeti.Manifold.laplaceBeltrami_add 𝓘(ℝ, E) hS_c2 hBQ_c2 x₀,
    TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) B hQ_c2 x₀] at hG_lap_nonpos
  set lapS : ℝ :=
    (let _ := kahlerRiemannianBundle hτ₂
     let _ := kahlerSmoothRiemannianBundle hτ₂
     let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
     let S₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
       ⟨calabiSChart hσ₂ hτ₂, contMDiff_calabiSChart hσ₂ hτ₂⟩
     TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) S₂ w₀)
  set lapQ : ℝ :=
    (let _ := kahlerRiemannianBundle hτ₂
     let _ := kahlerSmoothRiemannianBundle hτ₂
     let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
     let Q₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
       ⟨kahlerTrace hσ₂ τ₂, contMDiff_kahlerTrace hσ₂ τ₂⟩
     TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) Q₂ w₀)
  have hlap_S_pull : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) S_sm x₀ = lapS := by
    rw [← hΨ_w₀, ← laplaceBeltrami_comp_holomorphic hτ hΨ S_sm w₀]
    have hcomp_eq : (S_sm.comp ⟨Ψ, hΨR⟩ : W → ℝ) = calabiSChart hσ₂ hτ₂ := funext fun w ↦
      calabiS_comp_holo hn hσ hτ hΨ w
    dsimp only [lapS]; rw [hcomp_eq]; rfl
  have hlap_Q_pull : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) Q_sm x₀ = lapQ := by
    rw [← hΨ_w₀, ← laplaceBeltrami_comp_holomorphic hτ hΨ Q_sm w₀]
    have hcomp_eq : (Q_sm.comp ⟨Ψ, hΨR⟩ : W → ℝ) = kahlerTrace hσ₂ τ₂ := funext fun w ↦
      (kahlerTrace_mpullback_holo hσ hτ.invariant hΨ w).symm
    dsimp only [lapQ]; rw [hcomp_eq]; rfl
  have hS_ge : -(C₁ * calabiSChart hσ₂ hτ₂ w₀ + C₂) ≤ lapS :=
    laplaceBeltrami_calabiS_ge_at_normal hw₀ hσ₂ hτ₂ hlam_pos hCell_ge1 hlam_bd hH0
      hHt0 hdelH hdelBarH hF₂_cd hMA_W hCgeom_pos.le hBF_nn (hH_c3 2 (by omega))
      (hH_c3 3 (by omega)) (hfun_c3 F C_F hCF_nn hF_c3 2 (by omega))
      (hfun_c3 F C_F hCF_nn hF_c3 3 (by omega))
  have hQ_ge : 4 * C_ell⁻¹ * calabiSChart hσ₂ hτ₂ w₀ - K_Q ≤ lapQ := by
    have h1 := laplaceBeltrami_kahlerTrace_ge_coercive hw₀ hσ₂ hτ₂ hlam_pos hCell_ge1 hlam_bd
      hH0 hHt0 hdelH hdelBarH (hH_c3 2 (by omega)) (hF₂_cd.of_le (by norm_num))
      (hfun_c3 F C_F hCF_nn hF_c3 2 (by omega)) hMA_W
    rwa [← calabiSChart_at_normal hw₀ hσ₂ hτ₂ hlam_pos hHt0 hdelH] at h1
  have hsum_nonpos : lapS + B * lapQ ≤ 0 := by
    rw [← hlap_S_pull, ← hlap_Q_pull]
    exact hG_lap_nonpos
  have hBQ_ge : (C₁ + 1) * calabiSChart hσ₂ hτ₂ w₀ - B * K_Q ≤ B * lapQ := by
    have hmul := mul_le_mul_of_nonneg_left hQ_ge hB_pos.le
    have hB_eq : B * (4 * C_ell⁻¹ * calabiSChart hσ₂ hτ₂ w₀ - K_Q) =
        (C₁ + 1) * calabiSChart hσ₂ hτ₂ w₀ - B * K_Q := by
      dsimp only [B]
      field_simp [hCell_pos.ne']
    rwa [hB_eq] at hmul
  have hS0_le : calabiS hσ hτ x₀ ≤ C₂ + B * K_Q := by
    have hS0_eq : calabiSChart hσ₂ hτ₂ w₀ = calabiS hσ hτ x₀ := by
      rw [← hΨ_w₀]; exact (calabiS_comp_holo hn hσ hτ hΨ w₀).symm
    rw [hS0_eq] at hS_ge hBQ_ge
    linarith
  intro x
  have hGx : calabiS hσ hτ x + B * kahlerTrace hσ τ x ≤
      calabiS hσ hτ x₀ + B * kahlerTrace hσ τ x₀ := hx₀_max (mem_univ x)
  have hQx_pos : 0 < kahlerTrace hσ τ x := kahlerTrace_pos_of_isKahler hn_pos hn hσ hτ x
  have hQx0_le : kahlerTrace hσ τ x₀ ≤ C_Q := hQ_le x₀
  nlinarith

end GlobalCalabiSBound

/-! ### Part 3: Cover and smooth-atlas gradient bounds for `kahlerTrace hσ τ` -/

section CoverAndAtlasGradientBounds

/-- On every chart of a holomorphic cover `cov`, two-sided ellipticity and a global bound
`calabiS hσ hτ ≤ C_S` yield a uniform `C¹` gradient bound on `Q = kahlerTrace hσ τ`. -/
theorem yau_grad_kahlerTrace_cover_bound {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (hn : Module.finrank ℂ E = n) (cov : HolomorphicCover E M n)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hτ : τ.IsKahlerForm E)
    {c₀ C₀ C_H C_ell C_S : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hc₀_le : c₀ ≤ C₀)
    (hCH_nn : 0 ≤ C_H) (hCell_ge1 : 1 ≤ C_ell)
    (hcov_σ : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      (∀ v : Fin n → ℂ,
        c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re) ∧
      (∀ k ≤ 3, ∀ a b : Fin n,
        ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat (cov.pullbackForm σ i)) w a b) z.1‖ ≤ C_H))
    (hcov_τ : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      ∀ v : Fin n → ℂ,
        (c₀ * C_ell⁻¹) * (star v ⬝ᵥ v).re ≤
          (star v ⬝ᵥ (hermMat (cov.pullbackForm τ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm τ i) z *ᵥ v)).re ≤
          (C₀ * C_ell) * (star v ⬝ᵥ v).re)
    (hS_bd : ∀ x : M, calabiS hσ hτ x ≤ C_S)
    (i : Fin cov.count) (z : cov.dom i) (hz : ‖z.1‖ ≤ (3 : ℝ) / 2) :
    let μ_min := c₀ * C_ell⁻¹
    let μ_max := C₀ * C_ell
    let C_D := Real.sqrt (C_S * μ_min⁻¹ * μ_max ^ 2)
    let C_Γσ := (n : ℝ) * c₀⁻¹ * C_H
    let C_Γτ := C_D + C_Γσ
    ‖fderiv ℝ (extZero (F := ℝ) (fun y : cov.dom i ↦ kahlerTrace hσ τ (cov.chart i y))) z.1‖ ≤
      4 * (n : ℝ) ^ 4 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ) := by
  dsimp only
  have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one hCell_ge1
  let μ_min : ℝ := c₀ * C_ell⁻¹
  let μ_max : ℝ := C₀ * C_ell
  have hμ_min_pos : 0 < μ_min := by positivity
  have hμ_max_pos : 0 < μ_max := by positivity
  have hμ_le : μ_min ≤ μ_max := by
    have hinv : C_ell⁻¹ ≤ C_ell := by
      calc C_ell⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hCell_ge1
        _ ≤ C_ell := hCell_ge1
    exact mul_le_mul hc₀_le hinv (inv_nonneg.mpr hCell_pos.le) hC₀.le
  let C_D : ℝ := Real.sqrt (C_S * μ_min⁻¹ * μ_max ^ 2)
  let C_Γσ : ℝ := (n : ℝ) * c₀⁻¹ * C_H
  let C_Γτ : ℝ := C_D + C_Γσ
  have hCD_nn : 0 ≤ C_D := Real.sqrt_nonneg _
  have hCΓσ_nn : 0 ≤ C_Γσ := by positivity
  have hCΓτ_nn : 0 ≤ C_Γτ := by positivity
  let σi := cov.pullbackForm σ i
  let τi := cov.pullbackForm τ i
  have hσi : σi.IsKahlerForm (Fin n → ℂ) := cov.pullbackForm_isKahler hσ i
  have hτi : τi.IsKahlerForm (Fin n → ℂ) := cov.pullbackForm_isKahler hτ i
  have hH_inv_bd : ∀ a b : Fin n, ‖(hermMat σi z)⁻¹ a b‖ ≤ c₀⁻¹ :=
    (norm_entry_le_and_inv_le_of_posDef_bounds (hermMat_posDef hσi z) hc₀ hc₀_le
      (hcov_σ i z hz).1).2
  have hHt_bd : ∀ a b : Fin n, ‖hermMat τi z a b‖ ≤ μ_max :=
    (norm_entry_le_and_inv_le_of_posDef_bounds (hermMat_posDef hτi z) hμ_min_pos hμ_le
      (hcov_τ i z hz)).1
  have hD_bd (k c b : Fin n) : ‖calabiTensorD hσi hτi z k c b‖ ≤ C_D := by
    have hS_z : calabiSChart hσi hτi z ≤ C_S := by
      have hS_eq : calabiSChart hσi hτi z = calabiS hσ hτ (cov.chart i z) :=
        (calabiS_comp_holo hn hσ hτ (cov.chart_isLocalDiffeomorph i) z).symm
      rw [hS_eq]
      exact hS_bd (cov.chart i z)
    have hcoer := calabiInner_self_re_ge_of_bounds (hermMat_posDef hτi z) hμ_min_pos hμ_le
      (hcov_τ i z hz) (calabiTensorD hσi hτi z)
    rw [← calabiSChart_def hσi hτi z] at hcoer
    have hterm_le : ‖calabiTensorD hσi hτi z k c b‖ ^ 2 ≤
        ∑ k' : Fin n, ∑ c' : Fin n, ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k' c' b'‖ ^ 2 := by
      have h1 : ‖calabiTensorD hσi hτi z k c b‖ ^ 2 ≤
          ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k c b'‖ ^ 2 :=
        Finset.single_le_sum (f := fun b' : Fin n ↦ ‖calabiTensorD hσi hτi z k c b'‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)
      have h2 : ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k c b'‖ ^ 2 ≤
          ∑ c' : Fin n, ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k c' b'‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun c' : Fin n ↦ ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k c' b'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ c)
      have h3 : ∑ c' : Fin n, ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k c' b'‖ ^ 2 ≤
          ∑ k' : Fin n, ∑ c' : Fin n, ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k' c' b'‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun k' : Fin n ↦
            ∑ c' : Fin n, ∑ b' : Fin n, ‖calabiTensorD hσi hτi z k' c' b'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k)
      linarith
    have hsq : ‖calabiTensorD hσi hτi z k c b‖ ^ 2 ≤ C_S * μ_min⁻¹ * μ_max ^ 2 := by
      have hprod_pos : 0 < μ_min * μ_max⁻¹ ^ 2 := by positivity
      have hmul : μ_min * μ_max⁻¹ ^ 2 * ‖calabiTensorD hσi hτi z k c b‖ ^ 2 ≤ C_S :=
        (mul_le_mul_of_nonneg_left hterm_le hprod_pos.le).trans (hcoer.trans hS_z)
      have h1 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ μ_min⁻¹ * μ_max ^ 2)
      have hsimp : μ_min⁻¹ * μ_max ^ 2 * (μ_min * μ_max⁻¹ ^ 2 *
          ‖calabiTensorD hσi hτi z k c b‖ ^ 2) = ‖calabiTensorD hσi hτi z k c b‖ ^ 2 := by
        field_simp [hμ_min_pos.ne', hμ_max_pos.ne']
      linarith
    calc ‖calabiTensorD hσi hτi z k c b‖
        = Real.sqrt (‖calabiTensorD hσi hτi z k c b‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ C_D := Real.sqrt_le_sqrt hsq
  have hchrσ_bd (k c b : Fin n) : ‖chrExt σi z.1 k c b‖ ≤ C_Γσ := by
    rw [chrExt_def]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : Fin n, ‖(extZero (hermMat σi) z.1)⁻¹ k a *
            wirtDel (fun u ↦ extZero (hermMat σi) u a b) z.1 c‖
        ≤ ∑ _a : Fin n, (c₀⁻¹ * C_H) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [norm_mul, extZero_of_mem _ z.2]
          have hw : ‖wirtDel (fun u ↦ extZero (hermMat σi) u a b) z.1 c‖ ≤ C_H :=
            (norm_wirtDel_le ((contDiffAt_extZero_hermMat_entry σi z a b).of_le (by simp)) c).trans
              ((hcov_σ i z hz).2 1 (by omega) a b)
          exact mul_le_mul (hH_inv_bd k a) hw (norm_nonneg _) (inv_nonneg.mpr hc₀.le)
      _ = C_Γσ := by simp [C_Γσ]; ring
  have hchrτ_bd (k c b : Fin n) : ‖chrExt τi z.1 k c b‖ ≤ C_Γτ := by
    have heq : chrExt τi z.1 k c b = calabiTensorD hσi hτi z k c b + chrExt σi z.1 k c b := by
      rw [calabiTensorD_eq_chrExt_sub hσi hτi z k c b]; ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add (hD_bd k c b) (hchrσ_bd k c b))
  let Qi : (Fin n → ℂ) → ℝ :=
    extZero (F := ℝ) (fun y : cov.dom i ↦ kahlerTrace hσ τ (cov.chart i y))
  have hQi_diff : DifferentiableAt ℝ Qi z.1 := by
    have hmd : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞
        (fun y : cov.dom i ↦ kahlerTrace hσ τ (cov.chart i y)) z :=
      (contMDiff_kahlerTrace hσ τ (cov.chart i z)).comp z
        ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff.contMDiffAt
    exact (contDiffAt_extZero_of_contMDiffAt hmd).differentiableAt (by simp)
  have hQi_wirt (p : Fin n) :
      ‖wirtDel (fun u ↦ (Qi u : ℂ)) z.1 p‖ ≤
        (n : ℝ) ^ 3 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ) := by
    have hev : (fun u ↦ (Qi u : ℂ)) =ᶠ[𝓝 z.1]
        fun u ↦ ∑ a : Fin n, ∑ b : Fin n,
          (extZero (hermMat σi) u)⁻¹ a b * extZero (hermMat τi) u b a := by
      filter_upwards [(cov.dom i).isOpen.mem_nhds z.2] with u hu
      let u' : cov.dom i := ⟨u, hu⟩
      have h1 : Qi u = kahlerTrace hσi τi u' := by
        simp only [Qi, extZero_of_mem _ hu]
        exact (kahlerTrace_mpullback_holo hσ hτ.invariant (cov.chart_isLocalDiffeomorph i) u').symm
      rw [h1, kahlerTrace_eq_trace_inv_hermMat_mul hσi hτi.invariant u', Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, extZero_of_mem _ hu]
      rfl
    have hdetσ : (extZero (hermMat σi) z.1).det ≠ 0 := by
      rw [extZero_of_mem _ z.2]; exact (hermMat_posDef hσi z).det_pos.ne'
    have hinv_d (a b : Fin n) :
        DifferentiableAt ℝ (fun u ↦ (extZero (hermMat σi) u)⁻¹ a b) z.1 :=
      (contDiffAt_matrix_inv_entry (N := 1)
        (fun r s ↦ (contDiffAt_extZero_hermMat_entry σi z r s).of_le (by simp))
        hdetσ a b).differentiableAt one_ne_zero
    have hHt_d (a b : Fin n) :
        DifferentiableAt ℝ (fun u ↦ extZero (hermMat τi) u a b) z.1 :=
      (contDiffAt_extZero_hermMat_entry τi z a b).differentiableAt (by simp)
    let f_ab (a b : Fin n) (u : Fin n → ℂ) : ℂ :=
      (extZero (hermMat σi) u)⁻¹ a b * extZero (hermMat τi) u b a
    let f_a (a : Fin n) (u : Fin n → ℂ) : ℂ := ∑ b : Fin n, f_ab a b u
    rw [wirtDel_congr_of_eventuallyEq hev p]
    have hsum_a : wirtDel (fun u ↦ ∑ a : Fin n, f_a a u) z.1 p =
        ∑ a : Fin n, wirtDel (f_a a) z.1 p :=
      wirtDel_sum Finset.univ (fun a _ ↦ DifferentiableAt.fun_sum fun b _ ↦
        (hinv_d a b).mul (hHt_d b a)) p
    change ‖wirtDel (fun u ↦ ∑ a : Fin n, f_a a u) z.1 p‖ ≤ _
    rw [hsum_a]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a : Fin n, ‖wirtDel (f_a a) z.1 p‖
        ≤ ∑ _a : Fin n, ((n : ℝ) ^ 2 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ)) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          have hsum_b : wirtDel (f_a a) z.1 p = ∑ b : Fin n, wirtDel (f_ab a b) z.1 p :=
            wirtDel_sum Finset.univ (fun b _ ↦ (hinv_d a b).mul (hHt_d b a)) p
          rw [hsum_b]
          refine (norm_sum_le _ _).trans ?_
          calc ∑ b : Fin n, ‖wirtDel (f_ab a b) z.1 p‖
              ≤ ∑ _b : Fin n, ((n : ℝ) * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ)) := by
                refine Finset.sum_le_sum fun b _ ↦ ?_
                have hmul_ab : wirtDel (f_ab a b) z.1 p =
                    wirtDel (fun u ↦ (extZero (hermMat σi) u)⁻¹ a b) z.1 p *
                      extZero (hermMat τi) z.1 b a +
                    (extZero (hermMat σi) z.1)⁻¹ a b *
                      wirtDel (fun u ↦ extZero (hermMat τi) u b a) z.1 p :=
                  wirtDel_mul (hinv_d a b) (hHt_d b a) p
                rw [hmul_ab,
                  wirtDel_inv_extZero_hermMat_eq_neg_sum_chrExt hσi z a b p,
                  wirtDel_extZero_hermMat_eq_sum_chrExt hτi z b a p,
                  extZero_of_mem _ z.2, extZero_of_mem _ z.2]
                have hterm1 : ‖(-∑ m : Fin n, chrExt σi z.1 a p m * (hermMat σi z)⁻¹ m b) *
                    hermMat τi z b a‖ ≤ (n : ℝ) * C_Γσ * c₀⁻¹ * μ_max := by
                  rw [norm_mul, norm_neg]
                  have hsum1 : ‖∑ m : Fin n, chrExt σi z.1 a p m * (hermMat σi z)⁻¹ m b‖ ≤
                      (n : ℝ) * C_Γσ * c₀⁻¹ := by
                    refine (norm_sum_le _ _).trans ?_
                    calc ∑ m : Fin n, ‖chrExt σi z.1 a p m * (hermMat σi z)⁻¹ m b‖
                        ≤ ∑ _m : Fin n, (C_Γσ * c₀⁻¹) := Finset.sum_le_sum fun m _ ↦ by
                          rw [norm_mul]
                          exact mul_le_mul (hchrσ_bd a p m) (hH_inv_bd m b) (norm_nonneg _) hCΓσ_nn
                      _ = (n : ℝ) * C_Γσ * c₀⁻¹ := by simp; ring
                  exact mul_le_mul hsum1 (hHt_bd b a) (norm_nonneg _) (by positivity)
                have hterm2 : ‖(hermMat σi z)⁻¹ a b *
                    ∑ m : Fin n, hermMat τi z b m * chrExt τi z.1 m p a‖ ≤
                      c₀⁻¹ * ((n : ℝ) * μ_max * C_Γτ) := by
                  rw [norm_mul]
                  have hsum2 : ‖∑ m : Fin n, hermMat τi z b m * chrExt τi z.1 m p a‖ ≤
                      (n : ℝ) * μ_max * C_Γτ := by
                    refine (norm_sum_le _ _).trans ?_
                    calc ∑ m : Fin n, ‖hermMat τi z b m * chrExt τi z.1 m p a‖
                        ≤ ∑ _m : Fin n, (μ_max * C_Γτ) := Finset.sum_le_sum fun m _ ↦ by
                          rw [norm_mul]
                          exact mul_le_mul (hHt_bd b m) (hchrτ_bd m p a) (norm_nonneg _)
                            hμ_max_pos.le
                      _ = (n : ℝ) * μ_max * C_Γτ := by simp; ring
                  exact mul_le_mul (hH_inv_bd a b) hsum2 (norm_nonneg _) (inv_nonneg.mpr hc₀.le)
                have htri := norm_add_le
                  ((-∑ m : Fin n, chrExt σi z.1 a p m * (hermMat σi z)⁻¹ m b) * hermMat τi z b a)
                  ((hermMat σi z)⁻¹ a b * ∑ m : Fin n, hermMat τi z b m * chrExt τi z.1 m p a)
                linarith
            _ = (n : ℝ) ^ 2 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ) := by simp; ring
      _ = (n : ℝ) ^ 3 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ) := by simp; ring
  calc ‖fderiv ℝ Qi z.1‖
      ≤ 4 * (n : ℝ) * ((n : ℝ) ^ 3 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ)) :=
        norm_fderiv_le_of_wirtDel_bound hQi_diff (by positivity) hQi_wirt
    _ = 4 * (n : ℝ) ^ 4 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ) := by ring

/-- Purely geometric transition gradient bound from a `HolomorphicCover` to a `ManifoldAtlas`:
there exists `M_tr ≥ 0` (depending only on `cov` and `A`) such that any smooth function `g : M → ℝ`
with gradient `≤ L` on `‖z‖ ≤ 3/2` in every cover chart has gradient `≤ L * M_tr` on every atlas
ball `A.chartBall j`. -/
theorem exists_atlas_grad_bound_of_cover {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {n : ℕ} (cov : HolomorphicCover E M n) (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) :
    ∃ M_tr : ℝ, 0 ≤ M_tr ∧
      ∀ (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {L : ℝ}, 0 ≤ L →
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ‖fderiv ℝ (extZero (F := ℝ) (fun w : cov.dom i ↦ g (cov.chart i w))) z.1‖ ≤ L) →
        ∀ (j : Fin A.count), ∀ y ∈ A.chartBall j,
          ‖fderiv ℝ (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) y‖ ≤ L * M_tr := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let covInv (i : Fin cov.count) (x : M) : Fin n → ℂ :=
    (cov.radius i)⁻¹ • cov.linEquiv.symm
      (chartAt E (cov.basePt i) x - chartAt E (cov.basePt i) (cov.basePt i))
  let ψ (j : Fin A.count) (i : Fin cov.count) : EuclideanSpace ℝ (Fin d) → Fin n → ℂ :=
    fun y ↦ covInv i (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y)
  have hloc (j : Fin A.count) (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ A.chartClosedBall j) :
      ∃ (i : Fin cov.count) (r : ℝ) (M_loc : ℝ), 0 < r ∧ 0 ≤ M_loc ∧
        Metric.ball y r ⊆ A.chartBall2 j ∧
        (∀ y' ∈ Metric.ball y r,
          TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y' ∈
            (chartAt E (cov.basePt i)).source ∧
          ‖ψ j i y'‖ < (3 : ℝ) / 2 ∧
          DifferentiableAt ℝ (ψ j i) y' ∧
          ‖fderiv ℝ (ψ j i) y'‖ ≤ M_loc) := by
    let x := TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y
    obtain ⟨i, z₀, hz₀_lt, hchart_z₀⟩ := cov.cover x
    let e₀ := chartAt E (cov.basePt i)
    have hx_src : x ∈ e₀.source := by
      rw [← hchart_z₀]
      exact e₀.map_target (cov.maps_to_target i z₀)
    have hψ_y : ψ j i y = z₀.1 := by
      change (cov.radius i)⁻¹ • cov.linEquiv.symm (e₀ x - e₀ (cov.basePt i)) = z₀.1
      rw [← hchart_z₀, e₀.right_inv (cov.maps_to_target i z₀), add_sub_cancel_right,
        cov.linEquiv.symm_apply_apply, inv_smul_smul₀ (cov.radius_pos i).ne']
    let W : Set (EuclideanSpace ℝ (Fin d)) :=
      A.chartBall2 j ∩
        TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' e₀.source ∩
        ψ j i ⁻¹' Metric.ball (0 : Fin n → ℂ) ((3 : ℝ) / 2)
    have hchartInv_md : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, E) ∞
        (TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) (A.chartBall2 j) :=
      TauCeti.Manifold.contMDiffOn_chartInv (A.mapsTo_chartBall2 j)
    let W₀ : Set (EuclideanSpace ℝ (Fin d)) :=
      A.chartBall2 j ∩
        TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) ⁻¹' e₀.source
    have hW₀_open : IsOpen W₀ :=
      hchartInv_md.continuousOn.isOpen_inter_preimage (A.isOpen_chartBall2 j) e₀.open_source
    have hψ_cd_W₀ : ContDiffOn ℝ ∞ (ψ j i) W₀ := by
      have he₀_md : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e₀ e₀.source :=
        contMDiffOn_chart (I := 𝓘(ℝ, E))
      have haff : ContDiff ℝ ∞
          (fun v : E ↦ (cov.radius i)⁻¹ • cov.linEquiv.symm (v - e₀ (cov.basePt i))) := by
        let L : E →L[ℝ] (Fin n → ℂ) := cov.linEquiv.symm.toContinuousLinearMap.restrictScalars ℝ
        have hc : ContDiff ℝ ∞ (fun _ : E ↦ (cov.radius i)⁻¹) := contDiff_const
        exact hc.smul (L.contDiff.comp (contDiff_id.sub contDiff_const))
      exact (haff.contMDiff.comp_contMDiffOn
        (he₀_md.comp (hchartInv_md.mono inter_subset_left) inter_subset_right)).contDiffOn
    have hW_open : IsOpen W :=
      hψ_cd_W₀.continuousOn.isOpen_inter_preimage hW₀_open Metric.isOpen_ball
    have hy_W : y ∈ W :=
      ⟨⟨A.chartClosedBall_subset_chartBall2 j hy, hx_src⟩, by
        simpa [Metric.mem_ball, dist_zero_right, hψ_y] using hz₀_lt.trans (by norm_num)⟩
    obtain ⟨ρ, hρ_pos, hcl⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hW_open.mem_nhds hy_W)
    have hψ_cd_W : ContDiffOn ℝ 1 (ψ j i) W := (hψ_cd_W₀.mono inter_subset_left).of_le (by simp)
    have hfderiv_cont : ContinuousOn (fderiv ℝ (ψ j i)) (Metric.closedBall y ρ) :=
      (hψ_cd_W.continuousOn_fderiv_of_isOpen hW_open le_rfl).mono hcl
    obtain ⟨B₀, hB₀⟩ :=
      ((isCompact_closedBall y ρ).image_of_continuousOn hfderiv_cont.norm).bddAbove
    refine ⟨i, ρ, max 0 B₀, hρ_pos, le_max_left _ _,
      fun y' hy' ↦ (hcl (Metric.ball_subset_closedBall hy')).1.1, fun y' hy' ↦ ?_⟩
    have hy'_W : y' ∈ W := hcl (Metric.ball_subset_closedBall hy')
    refine ⟨hy'_W.1.2, by simpa [Metric.mem_ball, dist_zero_right] using hy'_W.2,
      (hψ_cd_W.contDiffAt (hW_open.mem_nhds hy'_W)).differentiableAt one_ne_zero,
      (hB₀ ⟨y', Metric.ball_subset_closedBall hy', rfl⟩).trans (le_max_right _ _)⟩
  have hchart_bd (j : Fin A.count) : ∃ M_j : ℝ, 0 ≤ M_j ∧
      ∀ (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {L : ℝ}, 0 ≤ L →
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ‖fderiv ℝ (extZero (F := ℝ) (fun w : cov.dom i ↦ g (cov.chart i w))) z.1‖ ≤ L) →
        ∀ y ∈ A.chartBall j,
          ‖fderiv ℝ (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) y‖ ≤ L * M_j := by
    let K : Set (EuclideanSpace ℝ (Fin d)) := A.chartClosedBall j
    choose i_pt r_pt M_pt hr_pos hM_nn hball_sub hprops using fun p : K ↦ hloc j p.1 p.2
    have hcov : K ⊆ ⋃ p : K, Metric.ball p.1 (r_pt p) := fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
    obtain ⟨t, ht⟩ := (A.isCompact_chartClosedBall j).elim_finite_subcover
      (fun p : K ↦ Metric.ball p.1 (r_pt p)) (fun _ ↦ Metric.isOpen_ball) hcov
    have h0 : A.chartOrigin j ∈ K := by
      rw [show K = A.chartClosedBall j from rfl, A.mem_chartClosedBall, dist_self]
      exact (A.radius_pos j).le
    have htne : t.Nonempty := by
      obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (ht h0)
      exact ⟨p, hp⟩
    let M_j : ℝ := t.sup' htne M_pt
    have hMj_nn : 0 ≤ M_j := by
      obtain ⟨p, hp, _⟩ := mem_iUnion₂.mp (ht h0)
      exact (hM_nn p).trans (Finset.le_sup' M_pt hp)
    refine ⟨M_j, hMj_nn, fun g L hL hg_bd y hy ↦ ?_⟩
    obtain ⟨p, hp_mem, hy_ball⟩ := mem_iUnion₂.mp (ht (A.chartBall_subset_chartClosedBall j hy))
    let i := i_pt p
    obtain ⟨hy_src, hψ_lt, hψ_diff, hψ_norm⟩ := hprops p y hy_ball
    have hψ_dom : ψ j i y ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by linarith)
    let z : cov.dom i := ⟨ψ j i y, hψ_dom⟩
    let G_i : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun w : cov.dom i ↦ g (cov.chart i w))
    have hG_i_diff : DifferentiableAt ℝ G_i z.1 := by
      have hmd : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : cov.dom i ↦ g (cov.chart i w)) z :=
        (g.contMDiff (cov.chart i z)).comp z
          ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff.contMDiffAt
      exact (contDiffAt_extZero_of_contMDiffAt hmd).differentiableAt (by simp)
    have hev : (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) =ᶠ[𝓝 y]
        (G_i ∘ ψ j i) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy_ball] with y' hy'
      obtain ⟨hy'_src, hψ'_lt, _, _⟩ := hprops p y' hy'
      have hψ'_dom : ψ j i y' ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by linarith)
      let w' : cov.dom i := ⟨ψ j i y', hψ'_dom⟩
      have hchart_w' :
          cov.chart i w' = TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j) y' := by
        simp only [HolomorphicCover.chart_apply, w', ψ, covInv,
          smul_inv_smul₀ (cov.radius_pos i).ne', cov.linEquiv.apply_symm_apply, sub_add_cancel]
        exact (chartAt E (cov.basePt i)).left_inv hy'_src
      simp only [Function.comp_apply, G_i, extZero_of_mem _ hψ'_dom]
      exact congrArg g hchart_w'.symm
    rw [hev.fderiv_eq, fderiv_comp y hG_i_diff hψ_diff]
    have hle_Mj : M_pt p ≤ M_j := Finset.le_sup' M_pt hp_mem
    calc ‖(fderiv ℝ G_i (ψ j i y)).comp (fderiv ℝ (ψ j i) y)‖
        ≤ ‖fderiv ℝ G_i z.1‖ * ‖fderiv ℝ (ψ j i) y‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ L * M_j := mul_le_mul (hg_bd i z hψ_lt.le) (hψ_norm.trans hle_Mj) (norm_nonneg _) hL
  choose M_j hMj_nn hMj_bd using hchart_bd
  let M_tr : ℝ := ∑ j : Fin A.count, M_j j
  refine ⟨M_tr, Finset.sum_nonneg fun j _ ↦ hMj_nn j, fun g L hL hg_bd j y hy ↦ ?_⟩
  have hle : M_j j ≤ M_tr :=
    Finset.single_le_sum (fun k _ ↦ hMj_nn k) (Finset.mem_univ j)
  exact (hMj_bd j g hL hg_bd y hy).trans (mul_le_mul_of_nonneg_left hle hL)

end CoverAndAtlasGradientBounds

/-! ### Part 4: Global `C^{2,α}` a priori bound for the complex Monge–Ampère equation -/

section GlobalC2HolderBound

/-- On a `ManifoldAtlas`, uniform `C⁰` and `C¹` bounds on a smooth function `g : M → ℝ` control
its global `ManifoldCkHolder 0 A α` norm linearly in `(M, L)`. -/
theorem norm_ofSmooth_zero_le_of_c1_bounds {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M) {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ C_A : ℝ, 0 ≤ C_A ∧
      ∀ (g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {M_g L_g : ℝ}, 0 ≤ M_g → 0 ≤ L_g →
        (∀ x : M, |g x| ≤ M_g) →
        (∀ (j : Fin A.count), ∀ y ∈ A.chartBall j,
          ‖fderiv ℝ (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) y‖ ≤ L_g) →
        ‖TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 0) A hα1 g‖ ≤
          C_A * (L_g + 9 * M_g) := by
  classical
  have hpart : ∀ j : Fin A.count, ∃ N : ℝ≥0,
      ∀ i ≤ 1, ∀ y, ‖iteratedFDeriv ℝ i (A.partitionChart j) y‖ ≤ (N : ℝ) := fun j ↦
    A.exists_bound_iteratedFDeriv_partitionChart j 1
  choose N hN using hpart
  let C_A : ℝ := ∑ j : Fin A.count, (N j : ℝ)
  refine ⟨C_A, Finset.sum_nonneg fun j _ ↦ NNReal.coe_nonneg (N j),
    fun g M_g L_g hMg_nn hLg_nn hMg hLg ↦ ?_⟩
  let u := TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 0) A hα1 g
  refine u.norm_le (by positivity) fun j ↦ ?_
  let f : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)
  have hf_cd : ContDiffOn ℝ 1 f (A.chartBall j) :=
    ((g.contMDiff.comp_contMDiffOn
      (TauCeti.Manifold.contMDiffOn_chartInv (A.mapsTo_chartBall j))).contDiffOn).of_le (by simp)
  let M_nn : ℝ≥0 := ⟨M_g, hMg_nn⟩
  let L_nn : ℝ≥0 := ⟨L_g, hLg_nn⟩
  have hfb0 : ∀ y ∈ A.chartBall j, ‖iteratedFDeriv ℝ 0 f y‖ ≤ (M_nn : ℝ) := fun y _ ↦ by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    exact hMg _
  have hfb1 : ∀ y ∈ A.chartBall j, ‖iteratedFDeriv ℝ 1 f y‖ ≤ (L_nn : ℝ) := fun y hy ↦ by
    rw [norm_iteratedFDeriv_one]
    exact hLg j y hy
  have hfH : HolderOnWith (L_nn + 2 * M_nn) α (iteratedFDeriv ℝ 0 f) (A.chartBall j) :=
    hf_cd.holderOnWith_iteratedFDeriv_of_lt (A.isOpen_chartBall j) (A.convex_chartBall j)
      zero_lt_one hα1 hfb0 hfb1
  let v := CkHolderSpace.cutoff (k := 0) (hf_cd.of_le (by simp))
    ((A.contDiff_partitionChart j).of_le (by simp))
    (A.isOpen_chartBall j) (A.convex_chartBall j)
    ((A.tsupport_partitionChart_subset j).trans (A.chartSupport_subset_chartBall j))
    hα1 (fun i hi y hy ↦ by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; exact hfb0 y hy)
    (hN j) hfH
  have huv : u.chart j = v := CkHolderSpace.ext fun y ↦ by
    rw [u.chart_apply_eq_loc j y, A.loc_eq_partitionChart_mul,
      CkHolderSpace.cutoff_apply, smul_eq_mul]
    simp only [u, f, TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply, Function.comp_apply]
  have hle_CA : (N j : ℝ) ≤ C_A :=
    Finset.single_le_sum (fun r _ ↦ NNReal.coe_nonneg (N r)) (Finset.mem_univ j)
  have hv_le := CkHolderSpace.norm_cutoff_le (k := 0) (hf_cd.of_le (by simp))
    ((A.contDiff_partitionChart j).of_le (by simp))
    (A.isOpen_chartBall j) (A.convex_chartBall j)
    ((A.tsupport_partitionChart_subset j).trans (A.chartSupport_subset_chartBall j))
    hα1 (fun i hi y hy ↦ by obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi; exact hfb0 y hy)
    (hN j) hfH
  rw [huv]
  calc ‖v‖ ≤ (2 : ℝ) ^ 0 * (N j : ℝ) *
          (((L_nn + 2 * M_nn : ℝ≥0) : ℝ) + ((0 : ℕ) + 7 : ℝ) * (M_nn : ℝ)) := hv_le
    _ = (N j : ℝ) * (L_g + 9 * M_g) := by
        have h1 : ((L_nn + 2 * M_nn : ℝ≥0) : ℝ) = L_g + 2 * M_g := by
          push_cast [L_nn, M_nn]; rfl
        have h2 : (M_nn : ℝ) = M_g := rfl
        rw [h1, h2]
        simp only [pow_zero, one_mul, Nat.cast_zero, zero_add]
        ring
    _ ≤ C_A * (L_g + 9 * M_g) := mul_le_mul_of_nonneg_right hle_CA (by positivity)

/-- **Yau's global `C^{2,α}` a priori estimate**: on a compact connected Kähler manifold `(M, σ)`
of complex dimension `n ≥ 1`, given uniform `C⁰` and cover `C³` bounds `(M_F, C_F)` on `F`, there
exist uniform constants `C_2α > 0` and `C_ell ≥ 1` such that every smooth zero-mean solution `φ` of
`(σ + i∂∂̄ φ)^n = e^F σ^n` satisfies `‖φ‖_{2,α} ≤ C_2α` and uniform two-sided ellipticity
`(c₀ * C_ell⁻¹) I ≤ H_{σ_φ} ≤ (C₀ * C_ell) I` on every chart of `cov`. -/
theorem yau_c2_holder_bound {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M]
    {n : ℕ} (hn_pos : 1 ≤ n) (hn : Module.finrank ℂ E = n)
    (cov : HolomorphicCover E M n) (A : TauCeti.Manifold.ManifoldAtlas 𝓘(ℝ, E) M)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {c₀ C₀ C_H : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hCH : 1 ≤ C_H)
    (hcov_bounds : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
      (∀ v : Fin n → ℂ,
        c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re) ∧
      (∀ k ≤ 3, ∀ a b : Fin n,
        ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat (cov.pullbackForm σ i)) w a b) z.1‖ ≤ C_H))
    {M_F C_F : ℝ} (hMF_nn : 0 ≤ M_F) (hCF_nn : 0 ≤ C_F) :
    let _ := kahlerRiemannianBundle hσ
    let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
    let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
    ∃ C_2α C_ell : ℝ, 0 < C_2α ∧ 1 ≤ C_ell ∧
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯), (σ.perturbedForm φ).IsKahlerForm E →
        TauCeti.Manifold.avgCLM 2 A α
          (TauCeti.Manifold.ManifoldCkHolder.ofSmooth A hα1.le φ) = 0 →
        ∀ (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        (∀ x, |F x| ≤ M_F) →
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ∀ k ≤ 3, ‖iteratedFDeriv ℝ k
            (extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))) z.1‖ ≤ C_F) →
        (∀ x, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x) →
        ‖TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 2) A hα1.le φ‖ ≤ C_2α ∧
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ∀ v : Fin n → ℂ,
            (c₀ * C_ell⁻¹) * (star v ⬝ᵥ v).re ≤
              (star v ⬝ᵥ (hermMat (cov.pullbackForm (σ.perturbedForm φ) i) z *ᵥ v)).re ∧
            (star v ⬝ᵥ (hermMat (cov.pullbackForm (σ.perturbedForm φ) i) z *ᵥ v)).re ≤
              (C₀ * C_ell) * (star v ⬝ᵥ v).re) := by
  let _ := kahlerRiemannianBundle hσ
  let _ := Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E)) (n := ∞)
  dsimp only
  have hc₀_le : c₀ ≤ C₀ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨i, z, hz_lt, _⟩ := cov.cover x
    let v : Fin n → ℂ := Pi.single ⟨0, hn_pos⟩ (1 : ℂ)
    have hv : (star v ⬝ᵥ v).re = 1 := by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
      · simp [v]
      · intro k _ hk; simp [v, Pi.single_eq_of_ne hk]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hb := (hcov_bounds i z (by linarith)).1 v
    rw [hv, mul_one, mul_one] at hb
    exact hb.1.trans hb.2
  obtain ⟨C_Q, C_S, hCQ_pos, hCS_pos, hc3⟩ :=
    yau_calabiS_bound hn_pos hn cov hσ hc₀ hC₀ hCH hcov_bounds hMF_nn hCF_nn
  obtain ⟨M_tr, hMtr_nn, htr_bd⟩ := exists_atlas_grad_bound_of_cover cov A
  obtain ⟨C_A, hCA_nn, hc0_bd⟩ := norm_ofSmooth_zero_le_of_c1_bounds A hα1.le
  obtain ⟨C_sch, hCsch_nn, hsch⟩ :=
    PaperLib.Geometry.ComplexGeometricAnalysis.zero_mean_schauder_estimate A hα hα1
  let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
  have hCell_ge1 : 1 ≤ C_ell := le_max_left _ _
  let μ_min : ℝ := c₀ * C_ell⁻¹
  let μ_max : ℝ := C₀ * C_ell
  let C_D : ℝ := Real.sqrt (C_S * μ_min⁻¹ * μ_max ^ 2)
  let C_Γσ : ℝ := (n : ℝ) * c₀⁻¹ * C_H
  let C_Γτ : ℝ := C_D + C_Γσ
  let L_Q : ℝ := 4 * (n : ℝ) ^ 4 * c₀⁻¹ * μ_max * (C_Γσ + C_Γτ)
  have hLQ_nn : 0 ≤ L_Q := by
    have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one hCell_ge1
    have hCD_nn : 0 ≤ C_D := Real.sqrt_nonneg _
    have hCΓσ_nn : 0 ≤ C_Γσ := by positivity
    have hCΓτ_nn : 0 ≤ C_Γτ := by positivity
    have hμ_max_nn : 0 ≤ μ_max := by positivity
    positivity
  let C_2α : ℝ := C_sch * (C_A * (2 * (L_Q * M_tr) + 9 * (2 * (C_Q + (n : ℝ))))) + 1
  have hC2α_pos : 0 < C_2α := by positivity
  refine ⟨C_2α, C_ell, hC2α_pos, hCell_ge1, fun φ hτ havg F hF_bd hF_c3 hMA ↦ ?_⟩
  obtain ⟨hQ_le, hS_le, hell⟩ := hc3 φ hτ F hF_bd hF_c3 hMA
  refine ⟨?_, hell⟩
  let τ := σ.perturbedForm φ
  let Q_sm : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨kahlerTrace hσ τ, contMDiff_kahlerTrace hσ τ⟩
  let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ 2 * (Q_sm x - (n : ℝ)),
      (contMDiff_const.mul (Q_sm.contMDiff.sub contMDiff_const))⟩
  have hlap_eq :
      TauCeti.Manifold.laplaceBeltramiCLM A hα1.le
        (TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 2) A hα1.le φ) =
      TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 0) A hα1.le g := by
    ext x
    rw [TauCeti.Manifold.laplaceBeltramiCLM_apply,
      TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply]
    have hco : (TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 2) A hα1.le φ : M → ℝ) = φ :=
      funext (TauCeti.Manifold.ManifoldCkHolder.ofSmooth_apply A hα1.le φ)
    rw [hco]
    have htr_dd := kahlerTrace_realIDelDelBar hσ φ x
    have htr_σ : kahlerTrace hσ σ x = (n : ℝ) := kahlerTrace_self_eq_finrank hn hσ x
    have htr_τ : kahlerTrace hσ τ x =
        kahlerTrace hσ σ x + kahlerTrace hσ (realIDelDelBar E φ) x := by
      dsimp only [τ]
      rw [SmoothTwoForm.perturbedForm_def, kahlerTrace_add]
    change TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x = 2 * (kahlerTrace hσ τ x - (n : ℝ))
    dsimp only at htr_dd
    linarith
  have hg_c0 (x : M) : |g x| ≤ 2 * (C_Q + (n : ℝ)) := by
    have hQp : 0 < kahlerTrace hσ τ x := kahlerTrace_pos_of_isKahler hn_pos hn hσ hτ x
    have hQl : kahlerTrace hσ τ x ≤ C_Q := hQ_le x
    change |2 * (kahlerTrace hσ τ x - (n : ℝ))| ≤ 2 * (C_Q + (n : ℝ))
    rw [abs_le]
    constructor <;> linarith
  have hQ_cov_grad (i : Fin cov.count) (z : cov.dom i) (hz : ‖z.1‖ ≤ (3 : ℝ) / 2) :
      ‖fderiv ℝ (extZero (F := ℝ) (fun w : cov.dom i ↦ Q_sm (cov.chart i w))) z.1‖ ≤ L_Q :=
    yau_grad_kahlerTrace_cover_bound hn cov hσ hτ hc₀ hC₀ hc₀_le (by linarith) hCell_ge1
      hcov_bounds hell hS_le i z hz
  have hQ_atlas_grad := htr_bd Q_sm hLQ_nn hQ_cov_grad
  have hg_atlas_grad (j : Fin A.count) (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (hy : y ∈ A.chartBall j) :
      ‖fderiv ℝ (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) y‖ ≤
        2 * (L_Q * M_tr) := by
    let qj := Q_sm ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)
    have hqj_diff : DifferentiableAt ℝ qj y := by
      have hcd : ContDiffOn ℝ ∞ qj (A.chartBall j) :=
        (Q_sm.contMDiff.comp_contMDiffOn
          (TauCeti.Manifold.contMDiffOn_chartInv (A.mapsTo_chartBall j))).contDiffOn
      exact (hcd.contDiffAt ((A.isOpen_chartBall j).mem_nhds hy)).differentiableAt (by simp)
    have hfd : fderiv ℝ (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j)) y =
        (2 : ℝ) • fderiv ℝ qj y := by
      have hhas : HasFDerivAt (g ∘ TauCeti.Manifold.chartInv (I := 𝓘(ℝ, E)) (A.center j))
          ((2 : ℝ) • fderiv ℝ qj y) y := by
        have h1 : HasFDerivAt (fun x ↦ (2 : ℝ) * (qj x - (n : ℝ)))
            ((2 : ℝ) • fderiv ℝ qj y) y :=
          (hqj_diff.hasFDerivAt.sub_const (n : ℝ)).const_mul (2 : ℝ)
        exact h1
      exact hhas.fderiv
    rw [hfd, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hQ_atlas_grad j y hy) (by norm_num)
  have hg_norm : ‖TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 0) A hα1.le g‖ ≤
      C_A * (2 * (L_Q * M_tr) + 9 * (2 * (C_Q + (n : ℝ)))) :=
    hc0_bd g (by positivity) (by positivity) hg_c0 hg_atlas_grad
  calc ‖TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 2) A hα1.le φ‖
      ≤ C_sch * ‖TauCeti.Manifold.laplaceBeltramiCLM A hα1.le
          (TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 2) A hα1.le φ)‖ :=
        hsch _ havg
    _ = C_sch * ‖TauCeti.Manifold.ManifoldCkHolder.ofSmooth (k := 0) A hα1.le g‖ := by
        rw [hlap_eq]
    _ ≤ C_sch * (C_A * (2 * (L_Q * M_tr) + 9 * (2 * (C_Q + (n : ℝ))))) :=
        mul_le_mul_of_nonneg_left hg_norm hCsch_nn
    _ ≤ C_2α := by linarith

end GlobalC2HolderBound

end TauCeti

end
