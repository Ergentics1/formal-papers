/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.AubinYauBootstrap

import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerLinearPde
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Openness Along the Aubin–Yau Continuity Path

This module establishes the openness half of the continuity method for the complex Monge–Ampère
equation `log((σ + i∂∂̄ φ)^n / σ^n) = φ + t f` on compact connected Hausdorff Kähler manifolds.

On a small `C^{2,α}` ball around a smooth solution `φ₀` at parameter `t₀`, the nonlinear chart
Monge–Ampère operator `Φ : ManifoldC2Holder 𝒜 α → ManifoldHolder 𝒜 α` is strictly Fréchet
differentiable at `u₀ = ofSmooth φ₀` with derivative the linear isomorphism
`halfLaplacianSubEquiv 𝒜 hτ₀ : ManifoldC2Holder 𝒜 α ≃L[ℝ] ManifoldHolder 𝒜 α`. The Banach inverse
function theorem yields `C^{2,α}` solutions for all `t` in an open ball around `t₀`, which
bootstrap to `C^∞` via `contMDiff_infty_of_mongeAmpere_chartC2Holder`.

## Main results

- `TauCeti.SmoothTwoForm.IsKahler.posDef_of_quad_lower`:
  a Hermitian matrix with a positive quadratic lower bound is positive definite.
- `TauCeti.SmoothTwoForm.IsKahler.isHermitian_perturbedChartHerm`:
  chartwise Hermitian symmetry of the perturbed complex Hessian matrix.
- `TauCeti.SmoothTwoForm.IsKahler.perturbedChartHerm_log_det_ratio_chartIndep`:
  chart independence of `log (det H_u / det H_σ)`.
- `TauCeti.SmoothTwoForm.IsKahler.exists_open_nhds_mongeAmpere_solution`:
  openness of the set of parameters `t ∈ ℝ` admitting a smooth solution of the continuity equation.
-/

public section
noncomputable section

open Filter Manifold Metric Module Set TauCeti TauCeti.PDE Topology
open scoped ComplexOrder ContDiff Matrix NNReal TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm.IsKahler

section MatrixAndChartHelpers

/-- A Hermitian matrix with a positive quadratic lower bound is positive definite. -/
theorem posDef_of_quad_lower {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {lam : ℝ} (hlam : 0 < lam)
    (hquad : ∀ v : Fin n → ℂ, lam * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ H *ᵥ v).re) :
    H.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨hH, fun v hv ↦ ?_⟩
  have hex : ∃ i₀ : Fin n, v i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hS : 0 < ∑ i : Fin n, ‖v i‖ ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hi₀))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖v i‖) (Finset.mem_univ i₀))
  exact Complex.pos_iff.2
    ⟨lt_of_lt_of_le (mul_pos hlam hS) (hquad v), (isHermitian_quad_im_eq_zero hH v).symm⟩

/-- Elementary inverse entry bound for a Hermitian matrix with quadratic lower bound `lam > 0`. -/
private lemma posDef_inv_entry_norm_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {lam : ℝ} (hlam : 0 < lam)
    (hquad : ∀ v : Fin n → ℂ, lam * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ H *ᵥ v).re)
    (i j : Fin n) :
    ‖H⁻¹ i j‖ ≤ lam⁻¹ := by
  have hpos : H.PosDef := posDef_of_quad_lower hH hlam hquad
  have hdet_u : IsUnit H.det :=
    IsUnit.mk0 H.det fun h0 ↦ (posDef_det_re_pos_and_im_zero hpos).1.ne' (by simp [h0])
  let w : Fin n → ℂ := H⁻¹ *ᵥ Pi.single j (1 : ℂ)
  have hHw : H *ᵥ w = Pi.single j (1 : ℂ) := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet_u, Matrix.one_mulVec]
  have hre : (star w ⬝ᵥ H *ᵥ w).re = (w j).re := by
    rw [hHw, dotProduct_single, mul_one, Pi.star_apply, Complex.star_def, Complex.conj_re]
  let S : ℝ := ∑ r : Fin n, ‖w r‖ ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ sq_nonneg _
  have h1 : lam * S ≤ ‖w j‖ := by
    have hq := hquad w
    rw [hre] at hq
    exact hq.trans (Complex.re_le_norm (w j))
  have hwj_sq : ‖w j‖ ^ 2 ≤ S :=
    Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖w r‖) (Finset.mem_univ j)
  have hwi_sq : ‖w i‖ ^ 2 ≤ S :=
    Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖w r‖) (Finset.mem_univ i)
  have hwi_eq : w i = H⁻¹ i j := by
    dsimp only [w]; simp [Matrix.mulVec_single]
  rw [← hwi_eq]
  have hlamS_nn : 0 ≤ lam * S := mul_nonneg hlam.le hS_nn
  have hsq : (lam * S) ^ 2 ≤ S := (pow_le_pow_left₀ hlamS_nn h1 2).trans hwj_sq
  by_cases hS0 : S = 0
  · have h0 : ‖w i‖ ^ 2 ≤ 0 := hS0 ▸ hwi_sq
    have hwi0 : ‖w i‖ = 0 := by nlinarith [sq_nonneg ‖w i‖]
    rw [hwi0]; exact inv_nonneg.2 hlam.le
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hlam2S : lam ^ 2 * S ≤ 1 := by
      have : lam ^ 2 * S * S ≤ 1 * S := by nlinarith
      exact le_of_mul_le_mul_right this hS_pos
    have hlam2w : (lam * ‖w i‖) ^ 2 ≤ 1 := by
      have : lam ^ 2 * ‖w i‖ ^ 2 ≤ lam ^ 2 * S := mul_le_mul_of_nonneg_left hwi_sq (sq_nonneg _)
      nlinarith
    have hlamw : lam * ‖w i‖ ≤ 1 := by nlinarith [mul_nonneg hlam.le (norm_nonneg (w i))]
    have hle : ‖w i‖ ≤ 1 / lam := (le_div_iff₀' hlam).2 hlamw
    rwa [one_div] at hle

/-- Resolvent identity `A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹` for invertible matrices. -/
private lemma matrix_inv_sub_inv_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
  calc A⁻¹ - B⁻¹ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
        rw [Matrix.mul_nonsing_inv _ hB, Matrix.nonsing_inv_mul _ hA, Matrix.mul_one,
          Matrix.one_mul]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- `C⁰` and `C^{0,α}` chart bounds on `complexHessianOfBilin (D² w_k)` for all
`w : ManifoldC2Holder 𝒜 α`. -/
private lemma exists_chart_complexHessian_bounds {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)
    {α : ℝ≥0} (hα1 : α ≤ 1) :
    ∃ C_H : ℝ≥0, ∀ (w : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N),
      let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
      let wk : RealModel m → ℝ := fun η ↦ w (𝒜.chartInv k η)
      ContDiffOn ℝ 2 wk S ∧
      (∀ ξ ∈ S, ∀ a b : Fin (m + 1),
        ‖complexHessianOfBilin (fderiv ℝ (fderiv ℝ wk) ξ) a b‖ ≤ (C_H : ℝ) * ‖w‖) ∧
      (∀ a b : Fin (m + 1),
        HolderOnWith (C_H * ‖w‖₊) α
          (fun ξ ↦ complexHessianOfBilin (fderiv ℝ (fderiv ℝ wk) ξ) a b) S) := by
  have hex (k : Fin 𝒜.N) := exists_chart_transition_bounds 𝒜 k hα1
  choose Ck hCk using hex
  let C_tr : ℝ≥0 := ∑ k : Fin 𝒜.N, Ck k
  have hCk_le (k : Fin 𝒜.N) : Ck k ≤ C_tr :=
    Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)
  refine ⟨2 * C_tr, fun w k ↦ ?_⟩
  intro S wk
  obtain ⟨hcd2, -, -, hD2_bd, -, -, hD2_hol⟩ := hCk k w
  have hsum_le : ∑ j : Fin 𝒜.N,
      (‖(w.comp j).iteratedFDeriv 1‖ + ‖(w.comp j).iteratedFDeriv 2‖) ≤ ‖w‖ := by
    rw [w.norm_eq]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [CkHolderSpace.norm_eq, Fin.sum_univ_three]
    linarith [norm_nonneg ((w.comp j).iteratedFDeriv 0),
      NNReal.coe_nonneg (nnHolderNorm α (iteratedFDeriv ℝ 2 (w.comp j : RealModel m → ℝ)))]
  refine ⟨hcd2, fun ξ hξ a b ↦ ?_, fun a b ↦ ?_⟩
  · have hnorm_eq : ‖fderiv ℝ (fderiv ℝ wk) ξ‖ = ‖iteratedFDeriv ℝ 2 wk ξ‖ := by
      rw [← continuousMultilinearCurryFin2_iteratedFDeriv_two]
      exact (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.norm_map_of_map_zero
        (map_zero _) _
    calc ‖complexHessianOfBilin (fderiv ℝ (fderiv ℝ wk) ξ) a b‖
        ≤ 2 * ‖fderiv ℝ (fderiv ℝ wk) ξ‖ := complexHessianOfBilin_entry_norm_le _ a b
      _ = 2 * ‖iteratedFDeriv ℝ 2 wk ξ‖ := by rw [hnorm_eq]
      _ ≤ 2 * ((Ck k : ℝ) * ∑ j : Fin 𝒜.N,
            (‖(w.comp j).iteratedFDeriv 1‖ + ‖(w.comp j).iteratedFDeriv 2‖)) := by
          gcongr; exact hD2_bd ξ hξ
      _ ≤ 2 * ((C_tr : ℝ) * ‖w‖) := by
          gcongr
          · exact_mod_cast hCk_le k
      _ = ((2 * C_tr : ℝ≥0) : ℝ) * ‖w‖ := by push_cast; ring
  · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, ← Matrix.sub_apply, ← complexHessianOfBilin_sub]
    have hnorm_eq : ‖fderiv ℝ (fderiv ℝ wk) x - fderiv ℝ (fderiv ℝ wk) y‖ =
        dist (iteratedFDeriv ℝ 2 wk x) (iteratedFDeriv ℝ 2 wk y) := by
      rw [← dist_eq_norm, ← continuousMultilinearCurryFin2_iteratedFDeriv_two,
        ← continuousMultilinearCurryFin2_iteratedFDeriv_two]
      exact (continuousMultilinearCurryFin2 ℝ (RealModel m) ℝ).isometry.dist_eq _ _
    calc ‖complexHessianOfBilin (fderiv ℝ (fderiv ℝ wk) x - fderiv ℝ (fderiv ℝ wk) y) a b‖
        ≤ 2 * ‖fderiv ℝ (fderiv ℝ wk) x - fderiv ℝ (fderiv ℝ wk) y‖ :=
          complexHessianOfBilin_entry_norm_le _ a b
      _ = 2 * dist (iteratedFDeriv ℝ 2 wk x) (iteratedFDeriv ℝ 2 wk y) := by rw [hnorm_eq]
      _ ≤ 2 * (((Ck k * ‖w‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr; exact hD2_hol.dist_le hx hy
      _ ≤ 2 * (((C_tr * ‖w‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ)) := by
          gcongr; exact_mod_cast hCk_le k
      _ = ((2 * C_tr * ‖w‖₊ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring

/-- `perturbedChartHerm 𝒜 σ u k ξ` is Hermitian for every `u : ManifoldC2Holder 𝒜 α` on
`ball (𝒜.center k) (3 * 𝒜.rad k / 4)`. -/
theorem isHermitian_perturbedChartHerm {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1) (u : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N)
    {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
    (perturbedChartHerm 𝒜 σ u k ξ).IsHermitian := by
  obtain ⟨C_H, hCH⟩ := exists_chart_complexHessian_bounds 𝒜 hα1
  have hcd2 := (hCH u k).1
  have hsymm : ∀ x y, fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ x y =
      fderiv ℝ (fderiv ℝ (fun η ↦ u (𝒜.chartInv k η))) ξ y x :=
    ((hcd2.contDiffAt (isOpen_ball.mem_nhds hξ)).isSymmSndFDerivAt (by norm_num)).eq
  have hz : (realCoordEquiv b).symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall
      (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ))
  rw [perturbedChartHerm_def]
  exact (chartHerm_isHermitian b hσ.invariant (𝒜.pt k) hz).add
    (complexHessianOfBilin_isHermitian hsymm)

/-- Linearity of `perturbedChartHerm` in the potential `u`. -/
private lemma perturbedChartHerm_sub {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
    {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) {α : ℝ≥0} (hα1 : α ≤ 1)
    (u v : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N)
    {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
    perturbedChartHerm 𝒜 σ u k ξ - perturbedChartHerm 𝒜 σ v k ξ =
      complexHessianOfBilin
        (fderiv ℝ (fderiv ℝ (fun η ↦ (u - v) (𝒜.chartInv k η))) ξ) := by
  obtain ⟨C_H, hCH⟩ := exists_chart_complexHessian_bounds 𝒜 hα1
  have hu2 := (hCH u k).1
  have hv2 := (hCH v k).1
  have hev : fderiv ℝ (fun η ↦ (u - v) (𝒜.chartInv k η)) =ᶠ[𝓝 ξ]
      fun η ↦ fderiv ℝ (fun ζ ↦ u (𝒜.chartInv k ζ)) η -
        fderiv ℝ (fun ζ ↦ v (𝒜.chartInv k ζ)) η := by
    filter_upwards [isOpen_ball.mem_nhds hξ] with η hη
    have hfun : (fun ζ ↦ (u - v) (𝒜.chartInv k ζ)) =
        fun ζ ↦ u (𝒜.chartInv k ζ) - v (𝒜.chartInv k ζ) :=
      funext fun ζ ↦ ManifoldC2Holder.sub_apply u v (𝒜.chartInv k ζ)
    rw [hfun]
    exact fderiv_fun_sub
      ((hu2.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hη))
      ((hv2.differentiableOn (by norm_num)).differentiableAt (isOpen_ball.mem_nhds hη))
  have hfd2 : fderiv ℝ (fderiv ℝ (fun η ↦ (u - v) (𝒜.chartInv k η))) ξ =
      fderiv ℝ (fderiv ℝ (fun ζ ↦ u (𝒜.chartInv k ζ))) ξ -
        fderiv ℝ (fderiv ℝ (fun ζ ↦ v (𝒜.chartInv k ζ))) ξ := by
    rw [hev.fderiv_eq]
    exact fderiv_fun_sub
      (((hu2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ))
      (((hv2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hξ))
  rw [perturbedChartHerm_def, perturbedChartHerm_def, add_sub_add_left_eq_sub,
    ← complexHessianOfBilin_sub, hfd2]

/-- Chart-overlap invariance of `log det(H_u) - log det(H_σ)` for any `C²` potential `u` with
positive definite chart Hessians on `k` and `j`. -/
private lemma perturbedChartHerm_log_det_ratio_chartIndep {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 u)
    {k j : Fin 𝒜.N} {ξ : RealModel m}
    (hξ : ξ ∈ ball (𝒜.center k) (𝒜.rad k))
    (hj : 𝒜.chartInv k ξ ∈ chartPreimage b (𝒜.pt j) (𝒜.rad j))
    (hpos_j : (perturbedChartHerm 𝒜 σ u j (𝒜.chartMap j (𝒜.chartInv k ξ))).PosDef) :
    Real.log (perturbedChartHerm 𝒜 σ u k ξ).det.re -
      Real.log (chartHerm b σ (𝒜.pt k) ((realCoordEquiv b).symm ξ)).det.re =
    Real.log (perturbedChartHerm 𝒜 σ u j (𝒜.chartMap j (𝒜.chartInv k ξ))).det.re -
      Real.log (chartHerm b σ (𝒜.pt j)
        ((realCoordEquiv b).symm (𝒜.chartMap j (𝒜.chartInv k ξ)))).det.re := by
  let L := realCoordEquiv b
  let z := L.symm ξ
  let η := 𝒜.chartMap j (𝒜.chartInv k ξ)
  have hz : z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
    𝒜.symm_mem_target k (ball_subset_closedBall hξ)
  have hx_eq : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z = 𝒜.chartInv k ξ := (𝒜.chartInv_def k ξ).symm
  have hx_j : (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).source := by
    rw [hx_eq]; exact 𝒜.mem_source_of_mem_chartPreimage j hj
  have hTz : extChartAt 𝓘(ℝ, E) (𝒜.pt j) ((extChartAt 𝓘(ℝ, E) (𝒜.pt k)).symm z) = L.symm η := by
    rw [hx_eq]; dsimp only [η]; rw [𝒜.chartMap_def, L.symm_apply_apply]
  obtain ⟨hu_cc, hP_unit⟩ := perturbedChartHerm_coordChange 𝒜 hσ hu hξ hj
  obtain ⟨hσ_cc, -⟩ := chartHerm_coordChange b hσ.invariant hz hx_j
  rw [hTz] at hσ_cc
  let P := LinearMap.toMatrix b b
    (fderiv ℂ (extChartAt 𝓘(ℂ, E) (𝒜.pt j) ∘ (extChartAt 𝓘(ℂ, E) (𝒜.pt k)).symm) z).toLinearMap
  have hP_det_ne : P.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det P).1 hP_unit |>.ne_zero
  have hc_pos : 0 < Complex.normSq P.det := Complex.normSq_pos.2 hP_det_ne
  have hscale (H : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (hH : H.PosDef) :
      (Pᵀ * H * P.map star).det.re = Complex.normSq P.det * H.det.re := by
    have hH_det := posDef_det_re_pos_and_im_zero hH
    have hHeq : H.det = (H.det.re : ℂ) := Complex.ext rfl (by simp [hH_det.2])
    have hstar : (P.map star).det = star P.det := by
      have h1 : (P.map (starRingEnd ℂ)).det = (starRingEnd ℂ) P.det :=
        (RingHom.map_det (starRingEnd ℂ) P).symm
      simpa only [Complex.star_def] using h1
    have hdet : (Pᵀ * H * P.map star).det = ((Complex.normSq P.det * H.det.re : ℝ) : ℂ) := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hstar, hHeq]
      have hns : P.det * star P.det = (Complex.normSq P.det : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc P.det * (H.det.re : ℂ) * star P.det
          = (P.det * star P.det) * (H.det.re : ℂ) := by ring
        _ = (Complex.normSq P.det : ℂ) * (H.det.re : ℂ) := by rw [hns]
        _ = ((Complex.normSq P.det * H.det.re : ℝ) : ℂ) := by push_cast; rfl
    rw [hdet, Complex.ofReal_re]
  have hη_tgt : L.symm η ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt j)).target :=
    𝒜.symm_mem_target j (ball_subset_closedBall (𝒜.chartMap_mem_ball_of_mem_chartPreimage j hj))
  have hσ_j_pos : (chartHerm b σ (𝒜.pt j) (L.symm η)).PosDef :=
    chartHerm_posDef b hσ (𝒜.pt j) hη_tgt
  have hu_pos_re := (posDef_det_re_pos_and_im_zero hpos_j).1
  have hσ_pos_re := (posDef_det_re_pos_and_im_zero hσ_j_pos).1
  rw [hu_cc, hσ_cc, hscale _ hpos_j, hscale _ hσ_j_pos,
    Real.log_mul hc_pos.ne' hu_pos_re.ne', Real.log_mul hc_pos.ne' hσ_pos_re.ne']
  ring

/-- Local `PosDef` stability: in a small `ManifoldC2Holder` ball around a smooth Kähler potential
`φ₀`, every `perturbedChartHerm 𝒜 σ u k ξ` satisfies a uniform positive quadratic lower bound
`lam₀ / 2` on every `3/4`-radius ball. -/
private lemma exists_ball_perturbedChartHerm_quad_lower {m : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    [T2Space M] [Nonempty M]
    {b : Basis (Fin (m + 1)) ℂ E} (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hτ₀ : (σ.perturbedForm φ₀).IsKahlerForm E) :
    ∃ (lam₀ ε₀ : ℝ), 0 < lam₀ ∧ 0 < ε₀ ∧
      ∀ (u : ManifoldC2Holder 𝒜 α),
        u ∈ ball (ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ₀ hα1) ε₀ →
        ∀ (k : Fin 𝒜.N), ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
          (∀ v : Fin (m + 1) → ℂ,
            (lam₀ / 2) * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ perturbedChartHerm 𝒜 σ u k ξ *ᵥ v).re) ∧
          (perturbedChartHerm 𝒜 σ u k ξ).PosDef := by
  let L := realCoordEquiv b
  let u₀ := ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ₀ hα1
  have hN_ne : (Finset.univ : Finset (Fin 𝒜.N)).Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨k₀, -⟩ := 𝒜.cover_quarter x₀
    exact ⟨k₀, Finset.mem_univ k₀⟩
  have hlam_k (k : Fin 𝒜.N) : ∃ lam > 0,
      ∀ ξ ∈ closedBall (𝒜.center k) (3 * 𝒜.rad k / 4),
        ∀ v : Fin (m + 1) → ℂ,
          lam * ∑ i, ‖v i‖ ^ 2 ≤
            (star v ⬝ᵥ chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ) *ᵥ v).re := by
    have hsub : closedBall (𝒜.center k) (3 * 𝒜.rad k / 4) ⊆
        L.symm ⁻¹' (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target := fun ξ hξ ↦
      𝒜.symm_mem_target k (closedBall_subset_closedBall (by linarith [𝒜.rad_pos k]) hξ)
    have hcont (i j : Fin (m + 1)) :
        ContinuousOn (fun ξ ↦ chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ) i j)
          (closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)) :=
      ((contDiffOn_chartHerm_entry b (σ.perturbedForm φ₀) (𝒜.pt k) i j).continuousOn.comp
        L.symm.continuous.continuousOn hsub)
    obtain ⟨lam, Lam, hlam, -, hq⟩ := exists_uniform_quad_bounds_of_continuousOn_posDef
      (isCompact_closedBall _ _) ⟨𝒜.center k, mem_closedBall_self (by linarith [𝒜.rad_pos k])⟩
      hcont fun ξ hξ ↦ chartHerm_posDef b hτ₀ (𝒜.pt k) (hsub hξ)
    exact ⟨lam, hlam, fun ξ hξ v ↦ (hq ξ hξ v).1⟩
  choose lam_k hlam_k_pos hlam_k_bd using hlam_k
  let lam₀ : ℝ := Finset.univ.inf' hN_ne lam_k
  have hlam₀_pos : 0 < lam₀ := (Finset.lt_inf'_iff _).2 fun k _ ↦ hlam_k_pos k
  obtain ⟨C_H, hCH⟩ := exists_chart_complexHessian_bounds 𝒜 hα1
  let ε₀ : ℝ := lam₀ / (4 * ((C_H : ℝ) * ((m : ℝ) + 1) + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨lam₀, ε₀, hlam₀_pos, hε₀_pos, fun u hu k ξ hξ ↦ ?_⟩
  have hξ_r : ξ ∈ ball (𝒜.center k) (𝒜.rad k) :=
    ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ
  have hu₀_eq : perturbedChartHerm 𝒜 σ u₀ k ξ =
      chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ) := by
    have hfun : (fun η ↦ u₀ (𝒜.chartInv k η)) = fun η ↦ φ₀ (𝒜.chartInv k η) :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply φ₀ hα1 _
    rw [← perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ φ₀ k hξ_r,
      perturbedChartHerm_def, perturbedChartHerm_def, hfun]
  have hdiff : perturbedChartHerm 𝒜 σ u k ξ - perturbedChartHerm 𝒜 σ u₀ k ξ =
      complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun η ↦ (u - u₀) (𝒜.chartInv k η))) ξ) :=
    perturbedChartHerm_sub 𝒜 σ hα1 u u₀ k hξ
  have hnorm_u : ‖u - u₀‖ < ε₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hu
  have hquad (v : Fin (m + 1) → ℂ) :
      (lam₀ / 2) * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ perturbedChartHerm 𝒜 σ u k ξ *ᵥ v).re := by
    have h0 : lam₀ * ∑ i, ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ perturbedChartHerm 𝒜 σ u₀ k ξ *ᵥ v).re := by
      rw [hu₀_eq]
      exact (mul_le_mul_of_nonneg_right (Finset.inf'_le lam_k (Finset.mem_univ k))
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).trans
        (hlam_k_bd k ξ (ball_subset_closedBall hξ) v)
    let Δ := perturbedChartHerm 𝒜 σ u k ξ - perturbedChartHerm 𝒜 σ u₀ k ξ
    have hsplit : (star v ⬝ᵥ perturbedChartHerm 𝒜 σ u k ξ *ᵥ v).re =
        (star v ⬝ᵥ perturbedChartHerm 𝒜 σ u₀ k ξ *ᵥ v).re + (star v ⬝ᵥ Δ *ᵥ v).re := by
      have hsum : perturbedChartHerm 𝒜 σ u k ξ = perturbedChartHerm 𝒜 σ u₀ k ξ + Δ := by
        dsimp only [Δ]; abel
      rw [hsum, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    have hΔ_bd : |(star v ⬝ᵥ Δ *ᵥ v).re| ≤ (lam₀ / 2) * ∑ i, ‖v i‖ ^ 2 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      have hdot : star v ⬝ᵥ Δ *ᵥ v = ∑ i, ∑ j, star (v i) * (Δ i j * v j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      rw [hdot]
      calc ‖∑ i : Fin (m + 1), ∑ j : Fin (m + 1), star (v i) * (Δ i j * v j)‖
          ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖star (v i) * (Δ i j * v j)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _)
        _ ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              ((C_H : ℝ) * ‖u - u₀‖) * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul, norm_mul, norm_star]
            have hΔij : ‖Δ i j‖ ≤ (C_H : ℝ) * ‖u - u₀‖ := by
              dsimp only [Δ]; rw [hdiff]; exact (hCH (u - u₀) k).2.1 ξ hξ i j
            have ham : ‖v i‖ * ‖v j‖ ≤ (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 := by
              nlinarith [sq_nonneg (‖v i‖ - ‖v j‖)]
            calc ‖v i‖ * (‖Δ i j‖ * ‖v j‖)
                = ‖Δ i j‖ * (‖v i‖ * ‖v j‖) := by ring
              _ ≤ ((C_H : ℝ) * ‖u - u₀‖) * ((‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2) :=
                  mul_le_mul hΔij ham (by positivity) (by positivity)
        _ = ((C_H : ℝ) * ‖u - u₀‖) * (((m : ℝ) + 1) * ∑ i : Fin (m + 1), ‖v i‖ ^ 2) := by
            simp_rw [← Finset.mul_sum]
            congr 1
            have h1 : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / 2 =
                (∑ i : Fin (m + 1), ∑ _j : Fin (m + 1), ‖v i‖ ^ 2 / 2) +
                (∑ _i : Fin (m + 1), ∑ j : Fin (m + 1), ‖v j‖ ^ 2 / 2) := by
              simp_rw [add_div, Finset.sum_add_distrib]
            rw [h1]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← Finset.sum_div, ← Finset.mul_sum]
            push_cast; ring
        _ ≤ (lam₀ / 2) * ∑ i : Fin (m + 1), ‖v i‖ ^ 2 := by
            have hfac : ((C_H : ℝ) * ‖u - u₀‖) * ((m : ℝ) + 1) ≤ lam₀ / 2 := by
              have hle : ((C_H : ℝ) * ((m : ℝ) + 1)) * ‖u - u₀‖ ≤
                  ((C_H : ℝ) * ((m : ℝ) + 1) + 1) * ε₀ :=
                mul_le_mul (by linarith) hnorm_u.le (norm_nonneg _) (by positivity)
              have hval : ((C_H : ℝ) * ((m : ℝ) + 1) + 1) * ε₀ = lam₀ / 4 := by
                dsimp only [ε₀]; field_simp
              linarith
            have hS_nn : 0 ≤ ∑ i : Fin (m + 1), ‖v i‖ ^ 2 :=
              Finset.sum_nonneg fun i _ ↦ sq_nonneg _
            nlinarith
    have hneg := (abs_le.1 hΔ_bd).1
    linarith
  exact ⟨hquad, posDef_of_quad_lower (isHermitian_perturbedChartHerm 𝒜 hσ hα1 u k hξ)
    (half_pos hlam₀_pos) hquad⟩

/-- A positive definite complex matrix has invertible determinant. -/
private lemma posDef_isUnit_det {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) :
    IsUnit H.det :=
  IsUnit.mk0 H.det fun h0 ↦ (posDef_det_re_pos_and_im_zero hH).1.ne' (by simp [h0])

end MatrixAndChartHelpers

section Openness

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {b : Basis (Fin (m + 1)) ℂ E}

/-- Pairwise `C⁰` and `C^{0,α}` quadratic remainder bound for the chart Monge–Ampère operator on
a small ball around a smooth Kähler potential `φ₀`. -/
private lemma pair_remainder_bound
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ₀ : (σ.perturbedForm φ₀).IsKahlerForm E)
    {lam₀ ε₀ : ℝ} (hlam₀_pos : 0 < lam₀) (hε₀_pos : 0 < ε₀)
    (hball_pos : ∀ u ∈ ball (ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ₀ hα1.le) ε₀,
      ∀ (k : Fin 𝒜.N), ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
        (∀ v : Fin (m + 1) → ℂ, (lam₀ / 2) * ∑ i, ‖v i‖ ^ 2 ≤
          (star v ⬝ᵥ perturbedChartHerm 𝒜 σ u k ξ *ᵥ v).re) ∧
        (perturbedChartHerm 𝒜 σ u k ξ).PosDef)
    {C_H : ℝ≥0}
    (hCH : ∀ (w : ManifoldC2Holder 𝒜 α) (k : Fin 𝒜.N),
      let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
      let wk : RealModel m → ℝ := fun η ↦ w (𝒜.chartInv k η)
      ContDiffOn ℝ 2 wk S ∧
      (∀ ξ ∈ S, ∀ a c : Fin (m + 1),
        ‖complexHessianOfBilin (fderiv ℝ (fderiv ℝ wk) ξ) a c‖ ≤ (C_H : ℝ) * ‖w‖) ∧
      (∀ a c : Fin (m + 1),
        HolderOnWith (C_H * ‖w‖₊) α
          (fun ξ ↦ complexHessianOfBilin (fderiv ℝ (fderiv ℝ wk) ξ) a c) S)) :
    let u₀ := ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ₀ hα1.le
    let Lin := halfLaplacianSubEquiv 𝒜 hτ₀ hα0 hα1
    ∃ C_rem0 C_remH : ℝ≥0,
      ∀ (v w : ManifoldC2Holder 𝒜 α), v ∈ ball u₀ ε₀ → w ∈ ball u₀ ε₀ → ∀ (k : Fin 𝒜.N),
        let S := ball (𝒜.center k) (3 * 𝒜.rad k / 4)
        let Rk : RealModel m → ℝ := fun ξ ↦
          (Real.log (perturbedChartHerm 𝒜 σ v k ξ).det.re -
            Real.log (perturbedChartHerm 𝒜 σ w k ξ).det.re) -
          ((Lin (v - w)) (𝒜.chartInv k ξ) + (v - w) (𝒜.chartInv k ξ))
        (∀ ξ ∈ S, |Rk ξ| ≤ (C_rem0 : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖) ∧
        HolderOnWith (C_remH * (‖v - u₀‖₊ + ‖w - u₀‖₊) * ‖v - w‖₊) α Rk S := by
  intro u₀ Lin
  let L := realCoordEquiv b
  let τ₀ := σ.perturbedForm φ₀
  have hsum_int : ∀ {κ : Type} (s : Finset κ) (g : κ → ℝ → ℝ),
      (∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume 0 1) →
      IntervalIntegrable (fun t ↦ ∑ i ∈ s, g i t) MeasureTheory.volume 0 1 := fun s g hg ↦ by
    have h := IntervalIntegrable.sum s hg
    have heq : (∑ i ∈ s, g i) = fun t ↦ ∑ i ∈ s, g i t := by funext t; exact Finset.sum_apply t s g
    rwa [heq] at h
  have hcont_sum : ∀ {κ : Type} [DecidableEq κ] (s : Finset κ) (g : κ → ℝ → ℂ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun t ↦ ∑ i ∈ s, g i t) := by
    intro κ _ s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hcont_prod : ∀ {κ : Type} [DecidableEq κ] (s : Finset κ) (g : κ → ℝ → ℂ),
      (∀ i ∈ s, Continuous (g i)) → Continuous (fun t ↦ ∏ i ∈ s, g i t) := by
    intro κ _ s g hg
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hH0_hol_ex (k : Fin 𝒜.N) (a c : Fin (m + 1)) :
      ∃ K : ℝ≥0, HolderOnWith K α (fun ξ ↦ chartHerm b τ₀ (𝒜.pt k) (L.symm ξ) a c)
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
    have hcd : ContDiffOn ℝ 1 (fun ξ ↦ chartHerm b τ₀ (𝒜.pt k) (L.symm ξ) a c)
        (ball (𝒜.center k) (𝒜.rad k)) :=
      ((contDiffOn_chartHerm_entry b τ₀ (𝒜.pt k) a c).comp L.symm.contDiff.contDiffOn
        fun ξ hξ ↦ 𝒜.symm_mem_target k (ball_subset_closedBall hξ)).of_le (by simp)
    have hcont : ContinuousOn
        (fun ξ ↦ ‖fderiv ℝ (fun η ↦ chartHerm b τ₀ (𝒜.pt k) (L.symm η) a c) ξ‖)
        (closedBall (𝒜.center k) (3 * 𝒜.rad k / 4)) := by
      have hsub : closedBall (𝒜.center k) (3 * 𝒜.rad k / 4) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
        closedBall_subset_ball (by linarith [𝒜.rad_pos k])
      refine ((hcd.continuousOn_fderivWithin isOpen_ball.uniqueDiffOn le_rfl).mono
        hsub).norm.congr fun ξ hξ ↦ ?_
      dsimp only; rw [fderivWithin_of_isOpen isOpen_ball (hsub hξ)]
    obtain ⟨Mfd, hMfd⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hcont
    let M0 : ℝ≥0 := max Mfd.toNNReal 1
    let D0 : ℝ≥0 := ⟨2 * 𝒜.rad k, by linarith [𝒜.rad_pos k]⟩
    refine ⟨M0 * D0 ^ (1 - (α : ℝ)), HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    have hsub : closedBall (𝒜.center k) (3 * 𝒜.rad k / 4) ⊆ ball (𝒜.center k) (𝒜.rad k) :=
      closedBall_subset_ball (by linarith [𝒜.rad_pos k])
    have hlip : dist (chartHerm b τ₀ (𝒜.pt k) (L.symm x) a c)
        (chartHerm b τ₀ (𝒜.pt k) (L.symm y) a c) ≤ (M0 : ℝ) * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      refine (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
        (fun z hz ↦ (hcd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hsub hz)))
        (fun z hz ↦ ?_) (ball_subset_closedBall hy) (ball_subset_closedBall hx)
      have h1 := hMfd z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans ((Real.le_coe_toNNReal Mfd).trans (by exact_mod_cast le_max_left _ _))
    have hdD : dist x y ≤ D0 := by
      have d1 : dist x (𝒜.center k) < 3 * 𝒜.rad k / 4 := mem_ball.1 hx
      have d2 : dist y (𝒜.center k) < 3 * 𝒜.rad k / 4 := mem_ball.1 hy
      have htri := dist_triangle_right x y (𝒜.center k)
      change dist x y ≤ 2 * 𝒜.rad k; linarith [𝒜.rad_pos k]
    by_cases h0 : dist x y = 0
    · rw [h0] at hlip ⊢; rw [mul_zero] at hlip; exact hlip.trans (by positivity)
    · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      have h1a : 0 ≤ 1 - (α : ℝ) := sub_nonneg.2 (by exact_mod_cast hα1.le)
      calc dist (chartHerm b τ₀ (𝒜.pt k) (L.symm x) a c)
              (chartHerm b τ₀ (𝒜.pt k) (L.symm y) a c)
          ≤ (M0 : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
            rwa [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        _ ≤ (M0 : ℝ) * ((D0 : ℝ) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by gcongr
        _ = ((M0 * D0 ^ (1 - (α : ℝ)) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
  choose K0_mat hK0_mat using hH0_hol_ex
  let K0 : ℝ≥0 := ∑ k : Fin 𝒜.N, ∑ a : Fin (m + 1), ∑ c : Fin (m + 1), K0_mat k a c
  have hK0_hol (k : Fin 𝒜.N) (a c : Fin (m + 1)) :
      HolderOnWith K0 α (fun ξ ↦ chartHerm b τ₀ (𝒜.pt k) (L.symm ξ) a c)
        (ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :=
    (hK0_mat k a c).mono_const
      (le_trans
        (Finset.single_le_sum (f := fun c' ↦ K0_mat k a c') (fun _ _ ↦ zero_le)
          (Finset.mem_univ c))
        (le_trans
          (Finset.single_le_sum (f := fun a' ↦ ∑ c', K0_mat k a' c') (fun _ _ ↦ zero_le)
            (Finset.mem_univ a))
          (Finset.single_le_sum (f := fun k' ↦ ∑ a', ∑ c', K0_mat k' a' c') (fun _ _ ↦ zero_le)
            (Finset.mem_univ k))))
  let nR : ℝ := (m : ℝ) + 1
  let Minv : ℝ := (lam₀ / 2)⁻¹
  have hMinv_pos : 0 < Minv := inv_pos.2 (half_pos hlam₀_pos)
  let K_H : ℝ := (K0 : ℝ) + 2 * (C_H : ℝ) * ε₀
  have hKH_nn : 0 ≤ K_H := by positivity
  let K_inv : ℝ := nR ^ 2 * Minv ^ 2 * K_H
  have hKinv_nn : 0 ≤ K_inv := by positivity
  let C_rem0 : ℝ := nR ^ 4 * Minv ^ 2 * (C_H : ℝ) ^ 2
  let C_remH : ℝ :=
    nR ^ 2 * (nR ^ 2 * (2 * K_inv * Minv + Minv ^ 2) * (C_H : ℝ) ^ 2 +
      nR ^ 2 * Minv ^ 2 * (C_H : ℝ) ^ 2)
  have hCrem0_nn : 0 ≤ C_rem0 := by positivity
  have hCremH_nn : 0 ≤ C_remH := by positivity
  have hu₀_H (k : Fin 𝒜.N) {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
      perturbedChartHerm 𝒜 σ u₀ k ξ = chartHerm b τ₀ (𝒜.pt k) (L.symm ξ) := by
    have hfun : (fun η ↦ u₀ (𝒜.chartInv k η)) = fun η ↦ φ₀ (𝒜.chartInv k η) :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply φ₀ hα1.le _
    rw [← perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ φ₀ k
      (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ),
      perturbedChartHerm_def, perturbedChartHerm_def, hfun]
  refine ⟨⟨C_rem0, hCrem0_nn⟩, ⟨C_remH, hCremH_nn⟩, fun v w hv hw k ↦ ?_⟩
  intro S Rk
  have hv_norm : ‖v - u₀‖ < ε₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hw_norm : ‖w - u₀‖ < ε₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  let Hs : ℝ → RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun s ξ ↦
    ((1 - s : ℝ) : ℂ) • perturbedChartHerm 𝒜 σ w k ξ +
      (s : ℂ) • perturbedChartHerm 𝒜 σ v k ξ
  let H0 : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun ξ ↦
    perturbedChartHerm 𝒜 σ u₀ k ξ
  let Dv : RealModel m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun ξ ↦
    complexHessianOfBilin (fderiv ℝ (fderiv ℝ (fun η ↦ (v - w) (𝒜.chartInv k η))) ξ)
  have hHs_herm (s : ℝ) (ξ : RealModel m) (hξ : ξ ∈ S) : (Hs s ξ).IsHermitian := by
    ext a c
    simp only [Hs, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
    have h1 : starRingEnd ℂ (perturbedChartHerm 𝒜 σ w k ξ c a) =
        perturbedChartHerm 𝒜 σ w k ξ a c :=
      congrFun (congrFun (isHermitian_perturbedChartHerm 𝒜 hσ hα1.le w k hξ) a) c
    have h2 : starRingEnd ℂ (perturbedChartHerm 𝒜 σ v k ξ c a) =
        perturbedChartHerm 𝒜 σ v k ξ a c :=
      congrFun (congrFun (isHermitian_perturbedChartHerm 𝒜 hσ hα1.le v k hξ) a) c
    rw [h1, h2]
  have hHs_quad (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ S)
      (z : Fin (m + 1) → ℂ) :
      (lam₀ / 2) * ∑ i, ‖z i‖ ^ 2 ≤ (star z ⬝ᵥ Hs s ξ *ᵥ z).re := by
    have hqw := (hball_pos w hw k ξ hξ).1 z
    have hqv := (hball_pos v hv k ξ hξ).1 z
    have hsplit : (star z ⬝ᵥ Hs s ξ *ᵥ z).re =
        (1 - s) * (star z ⬝ᵥ perturbedChartHerm 𝒜 σ w k ξ *ᵥ z).re +
          s * (star z ⬝ᵥ perturbedChartHerm 𝒜 σ v k ξ *ᵥ z).re := by
      dsimp only [Hs]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, Complex.add_re, smul_eq_mul, smul_eq_mul,
        Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [hsplit]
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    nlinarith [mul_le_mul_of_nonneg_left hqw h1s, mul_le_mul_of_nonneg_left hqv hs.1]
  have hHs_pos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ S) :
      (Hs s ξ).PosDef :=
    posDef_of_quad_lower (hHs_herm s ξ hξ) (half_pos hlam₀_pos) (hHs_quad s hs ξ hξ)
  have hH0_pos (ξ : RealModel m) (hξ : ξ ∈ S) : (H0 ξ).PosDef :=
    (hball_pos u₀ (mem_ball_self hε₀_pos) k ξ hξ).2
  have hHs_inv_bd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ S)
      (a c : Fin (m + 1)) : ‖(Hs s ξ)⁻¹ a c‖ ≤ Minv :=
    posDef_inv_entry_norm_le (hHs_herm s ξ hξ) (half_pos hlam₀_pos) (hHs_quad s hs ξ hξ) a c
  have hH0_inv_bd (ξ : RealModel m) (hξ : ξ ∈ S) (a c : Fin (m + 1)) :
      ‖(H0 ξ)⁻¹ a c‖ ≤ Minv :=
    posDef_inv_entry_norm_le (isHermitian_perturbedChartHerm 𝒜 hσ hα1.le u₀ k hξ)
      (half_pos hlam₀_pos) (hball_pos u₀ (mem_ball_self hε₀_pos) k ξ hξ).1 a c
  have hHs_cont_s (ξ : RealModel m) (hξ : ξ ∈ S) (a c : Fin (m + 1)) :
      ContinuousOn (fun s ↦ (Hs s ξ)⁻¹ a c) (Icc (0 : ℝ) 1) := by
    have hMc (p q : Fin (m + 1)) : Continuous (fun s : ℝ ↦ Hs s ξ p q) :=
      ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const)
        |>.add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    have hdet_c : Continuous (fun s : ℝ ↦ (Hs s ξ).det) := by
      have h : (fun s : ℝ ↦ (Hs s ξ).det) =
          fun s ↦ ∑ π : Equiv.Perm (Fin (m + 1)),
            (Equiv.Perm.sign π : ℂ) * ∏ r, Hs s ξ (π r) r := by
        funext s; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun π _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
      rw [h]
      exact hcont_sum _ _ fun π _ ↦
        continuous_const.mul (hcont_prod _ _ fun r _ ↦ hMc (π r) r)
    have hadj_c : Continuous (fun s : ℝ ↦ (Hs s ξ).adjugate a c) := by
      have h : (fun s : ℝ ↦ (Hs s ξ).adjugate a c) =
          fun s ↦ ∑ π : Equiv.Perm (Fin (m + 1)), (Equiv.Perm.sign π : ℂ) *
            ∏ r : Fin (m + 1), if π r = c then (Pi.single a (1 : ℂ) r)
              else Hs s ξ (π r) r := by
        funext s
        rw [Matrix.adjugate_apply, Matrix.det_apply]
        refine Finset.sum_congr rfl fun π _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]
        congr 1; refine Finset.prod_congr rfl fun r _ ↦ ?_
        by_cases hr : π r = c
        · simp only [hr, ↓reduceIte, Matrix.updateRow_self]
        · simp only [hr, ↓reduceIte, Matrix.updateRow_ne hr]
      rw [h]
      refine hcont_sum _ _ fun π _ ↦ continuous_const.mul (hcont_prod _ _ fun r _ ↦ ?_)
      by_cases hr : π r = c
      · simp only [hr, ↓reduceIte]; exact continuous_const
      · simp only [hr, ↓reduceIte]; exact hMc (π r) r
    refine ContinuousOn.congr (f := fun s ↦ (Hs s ξ).det⁻¹ * (Hs s ξ).adjugate a c)
      ((hdet_c.continuousOn.inv₀ fun s hs ↦ (posDef_isUnit_det (hHs_pos s hs ξ hξ)).ne_zero).mul
        hadj_c.continuousOn) fun s _ ↦ ?_
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hRk_int (ξ : RealModel m) (hξ : ξ ∈ S) :
      Rk ξ = ∫ s in (0 : ℝ)..1, ((((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) * Dv ξ).trace).re := by
    have hftc := real_log_det_re_sub_eq_integral_trace_inv_mul_sub
      (hball_pos w hw k ξ hξ).2 (hball_pos v hv k ξ hξ).2
    have hdiff_vw : perturbedChartHerm 𝒜 σ v k ξ - perturbedChartHerm 𝒜 σ w k ξ = Dv ξ :=
      perturbedChartHerm_sub 𝒜 σ hα1.le v w k hξ
    have hlin_eq : (Lin (v - w)) (𝒜.chartInv k ξ) + (v - w) (𝒜.chartInv k ξ) =
        (((H0 ξ)⁻¹ * Dv ξ).trace).re := by
      rw [halfLaplacianSubEquiv_apply, sub_add_cancel]
      rw [kahlerLaplacian_chartInv_eq 𝒜 hτ₀ k (v - w).contMDiff
        (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ)]
      have hcoeff (p q : Fin (2 * m + 1 + 1)) :
          chartInvRealCoeff 𝒜 (σ.perturbedForm φ₀) k ξ p q = realifyHerm (H0 ξ)⁻¹ p q := by
        rw [chartInvRealCoeff_eq]
        dsimp only [H0]
        rw [hu₀_H k hξ]
      simp_rw [hcoeff]
      dsimp only [Dv]
      rw [trace_mul_complexHessianOfBilin_re]
    have hint_s : IntervalIntegrable (fun s ↦ (((Hs s ξ)⁻¹ * Dv ξ).trace).re)
        MeasureTheory.volume 0 1 := by
      have hrew : (fun s ↦ (((Hs s ξ)⁻¹ * Dv ξ).trace).re) =
          fun s ↦ ∑ a, ∑ c, ((Hs s ξ)⁻¹ a c * Dv ξ c a).re := by
        funext s; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [hrew]
      refine hsum_int Finset.univ _ fun a _ ↦ hsum_int Finset.univ _ fun c _ ↦ ?_
      have hc : ContinuousOn (fun s ↦ ((Hs s ξ)⁻¹ a c * Dv ξ c a).re) (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact Complex.continuous_re.comp_continuousOn
          ((hHs_cont_s ξ hξ a c).mul continuousOn_const)
      exact hc.intervalIntegrable
    have hconst : (((H0 ξ)⁻¹ * Dv ξ).trace).re =
        ∫ _s in (0 : ℝ)..1, (((H0 ξ)⁻¹ * Dv ξ).trace).re := by
      simp [intervalIntegral.integral_const]
    dsimp only [Rk]
    rw [hftc, hdiff_vw, hlin_eq, hconst,
      ← intervalIntegral.integral_sub hint_s intervalIntegrable_const]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.sub_mul]
  have hD_c0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ S)
      (a c : Fin (m + 1)) :
      ‖(Hs s ξ - H0 ξ) a c‖ ≤ (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
    have hsplit : Hs s ξ - H0 ξ =
        ((1 - s : ℝ) : ℂ) • (perturbedChartHerm 𝒜 σ w k ξ - H0 ξ) +
          (s : ℂ) • (perturbedChartHerm 𝒜 σ v k ξ - H0 ξ) := by
      ext p q; simp only [Hs, H0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; push_cast; ring
    rw [hsplit, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hw_d : ‖(perturbedChartHerm 𝒜 σ w k ξ - H0 ξ) a c‖ ≤ (C_H : ℝ) * ‖w - u₀‖ := by
      dsimp only [H0]; rw [perturbedChartHerm_sub 𝒜 σ hα1.le w u₀ k hξ]
      exact (hCH (w - u₀) k).2.1 ξ hξ a c
    have hv_d : ‖(perturbedChartHerm 𝒜 σ v k ξ - H0 ξ) a c‖ ≤ (C_H : ℝ) * ‖v - u₀‖ := by
      dsimp only [H0]; rw [perturbedChartHerm_sub 𝒜 σ hα1.le v u₀ k hξ]
      exact (hCH (v - u₀) k).2.1 ξ hξ a c
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    calc ‖((1 - s : ℝ) : ℂ) * (perturbedChartHerm 𝒜 σ w k ξ - H0 ξ) a c +
            (s : ℂ) * (perturbedChartHerm 𝒜 σ v k ξ - H0 ξ) a c‖
        ≤ ‖((1 - s : ℝ) : ℂ)‖ * ‖(perturbedChartHerm 𝒜 σ w k ξ - H0 ξ) a c‖ +
          ‖(s : ℂ)‖ * ‖(perturbedChartHerm 𝒜 σ v k ξ - H0 ξ) a c‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_mul, norm_mul]
      _ = (1 - s) * ‖(perturbedChartHerm 𝒜 σ w k ξ - H0 ξ) a c‖ +
          s * ‖(perturbedChartHerm 𝒜 σ v k ξ - H0 ξ) a c‖ := by
          rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg h1s, abs_of_nonneg hs.1]
      _ ≤ (1 - s) * ((C_H : ℝ) * ‖w - u₀‖) + s * ((C_H : ℝ) * ‖v - u₀‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hw_d h1s) (mul_le_mul_of_nonneg_left hv_d hs.1)
      _ ≤ (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
          nlinarith [mul_nonneg C_H.coe_nonneg (norm_nonneg (v - u₀)),
            mul_nonneg C_H.coe_nonneg (norm_nonneg (w - u₀)), hs.1, hs.2]
  have hD_hol (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x y : RealModel m) (hx : x ∈ S) (hy : y ∈ S)
      (a c : Fin (m + 1)) :
      ‖(Hs s x - H0 x) a c - (Hs s y - H0 y) a c‖ ≤
        (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) * dist x y ^ (α : ℝ) := by
    have hsplit (ξ : RealModel m) : (Hs s ξ - H0 ξ) a c =
        ((1 - s : ℝ) : ℂ) * (perturbedChartHerm 𝒜 σ w k ξ - H0 ξ) a c +
          (s : ℂ) * (perturbedChartHerm 𝒜 σ v k ξ - H0 ξ) a c := by
      simp only [Hs, H0, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hsplit x, hsplit y]
    have hw_h : ‖(perturbedChartHerm 𝒜 σ w k x - H0 x) a c -
        (perturbedChartHerm 𝒜 σ w k y - H0 y) a c‖ ≤
        (C_H : ℝ) * ‖w - u₀‖ * dist x y ^ (α : ℝ) := by
      dsimp only [H0]
      rw [perturbedChartHerm_sub 𝒜 σ hα1.le w u₀ k hx,
        perturbedChartHerm_sub 𝒜 σ hα1.le w u₀ k hy]
      have h := (hCH (w - u₀) k).2.2 a c |>.dist_le hx hy
      simpa [dist_eq_norm] using h
    have hv_h : ‖(perturbedChartHerm 𝒜 σ v k x - H0 x) a c -
        (perturbedChartHerm 𝒜 σ v k y - H0 y) a c‖ ≤
        (C_H : ℝ) * ‖v - u₀‖ * dist x y ^ (α : ℝ) := by
      dsimp only [H0]
      rw [perturbedChartHerm_sub 𝒜 σ hα1.le v u₀ k hx,
        perturbedChartHerm_sub 𝒜 σ hα1.le v u₀ k hy]
      have h := (hCH (v - u₀) k).2.2 a c |>.dist_le hx hy
      simpa [dist_eq_norm] using h
    have hrearr :
        (((1 - s : ℝ) : ℂ) * (perturbedChartHerm 𝒜 σ w k x - H0 x) a c +
          (s : ℂ) * (perturbedChartHerm 𝒜 σ v k x - H0 x) a c) -
        (((1 - s : ℝ) : ℂ) * (perturbedChartHerm 𝒜 σ w k y - H0 y) a c +
          (s : ℂ) * (perturbedChartHerm 𝒜 σ v k y - H0 y) a c) =
        ((1 - s : ℝ) : ℂ) * ((perturbedChartHerm 𝒜 σ w k x - H0 x) a c -
          (perturbedChartHerm 𝒜 σ w k y - H0 y) a c) +
        (s : ℂ) * ((perturbedChartHerm 𝒜 σ v k x - H0 x) a c -
          (perturbedChartHerm 𝒜 σ v k y - H0 y) a c) := by ring
    rw [hrearr]
    have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hrp : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    calc ‖((1 - s : ℝ) : ℂ) * ((perturbedChartHerm 𝒜 σ w k x - H0 x) a c -
            (perturbedChartHerm 𝒜 σ w k y - H0 y) a c) +
          (s : ℂ) * ((perturbedChartHerm 𝒜 σ v k x - H0 x) a c -
            (perturbedChartHerm 𝒜 σ v k y - H0 y) a c)‖
        ≤ (1 - s) * ‖(perturbedChartHerm 𝒜 σ w k x - H0 x) a c -
            (perturbedChartHerm 𝒜 σ w k y - H0 y) a c‖ +
          s * ‖(perturbedChartHerm 𝒜 σ v k x - H0 x) a c -
            (perturbedChartHerm 𝒜 σ v k y - H0 y) a c‖ := by
          refine (norm_add_le _ _).trans (le_of_eq ?_)
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg h1s, abs_of_nonneg hs.1]
      _ ≤ (1 - s) * ((C_H : ℝ) * ‖w - u₀‖ * dist x y ^ (α : ℝ)) +
          s * ((C_H : ℝ) * ‖v - u₀‖ * dist x y ^ (α : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hw_h h1s) (mul_le_mul_of_nonneg_left hv_h hs.1)
      _ ≤ (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) * dist x y ^ (α : ℝ) := by
          nlinarith [mul_nonneg (mul_nonneg C_H.coe_nonneg (norm_nonneg (v - u₀))) hrp,
            mul_nonneg (mul_nonneg C_H.coe_nonneg (norm_nonneg (w - u₀))) hrp, hs.1, hs.2]
  have hH0_hol (x y : RealModel m) (hx : x ∈ S) (hy : y ∈ S) (a c : Fin (m + 1)) :
      ‖H0 x a c - H0 y a c‖ ≤ K_H * dist x y ^ (α : ℝ) := by
    dsimp only [H0]; rw [hu₀_H k hx, hu₀_H k hy]
    have h := (hK0_hol k a c).dist_le hx hy
    rw [dist_eq_norm] at h
    have hK_le : (K0 : ℝ) ≤ K_H := by
      dsimp only [K_H]; linarith [mul_nonneg C_H.coe_nonneg hε₀_pos.le]
    exact h.trans (mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg dist_nonneg _))
  have hHs_hol (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x y : RealModel m) (hx : x ∈ S) (hy : y ∈ S)
      (a c : Fin (m + 1)) : ‖Hs s x a c - Hs s y a c‖ ≤ K_H * dist x y ^ (α : ℝ) := by
    have hre : Hs s x a c - Hs s y a c =
        (H0 x a c - H0 y a c) + ((Hs s x - H0 x) a c - (Hs s y - H0 y) a c) := by
      simp only [Matrix.sub_apply]; ring
    rw [hre]
    have h0 : ‖H0 x a c - H0 y a c‖ ≤ (K0 : ℝ) * dist x y ^ (α : ℝ) := by
      dsimp only [H0]; rw [hu₀_H k hx, hu₀_H k hy]
      simpa [dist_eq_norm] using (hK0_hol k a c).dist_le hx hy
    have hd := hD_hol s hs x y hx hy a c
    have hle : (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) ≤ 2 * (C_H : ℝ) * ε₀ := by
      nlinarith [C_H.coe_nonneg]
    have hrp : 0 ≤ dist x y ^ (α : ℝ) := Real.rpow_nonneg dist_nonneg _
    refine (norm_add_le _ _).trans ?_
    dsimp only [K_H]
    nlinarith [mul_le_mul_of_nonneg_right hle hrp]
  have hH0_inv_hol (x y : RealModel m) (hx : x ∈ S) (hy : y ∈ S) (a c : Fin (m + 1)) :
      ‖(H0 x)⁻¹ a c - (H0 y)⁻¹ a c‖ ≤ K_inv * dist x y ^ (α : ℝ) := by
    have hid := matrix_inv_sub_inv_eq (posDef_isUnit_det (hH0_pos x hx))
      (posDef_isUnit_det (hH0_pos y hy))
    rw [← Matrix.sub_apply, hid, Matrix.mul_apply]
    calc ‖∑ p, ((H0 x)⁻¹ * (H0 y - H0 x)) a p * (H0 y)⁻¹ p c‖
        ≤ ∑ p, ∑ q, ‖(H0 x)⁻¹ a q‖ * ‖(H0 y - H0 x) q p‖ * ‖(H0 y)⁻¹ p c‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [norm_mul, norm_mul]
      _ ≤ ∑ _p : Fin (m + 1), ∑ _q : Fin (m + 1), Minv * (K_H * dist x y ^ (α : ℝ)) * Minv := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have h1 : ‖(H0 y - H0 x) q p‖ ≤ K_H * dist x y ^ (α : ℝ) := by
            rw [Matrix.sub_apply, dist_comm]; exact hH0_hol y x hy hx q p
          exact mul_le_mul (mul_le_mul (hH0_inv_bd x hx a q) h1 (norm_nonneg _) hMinv_pos.le)
            (hH0_inv_bd y hy p c) (norm_nonneg _) (by positivity)
      _ = K_inv * dist x y ^ (α : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            K_inv, nR]
          push_cast; ring
  have hHs_inv_hol (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x y : RealModel m)
      (hx : x ∈ S) (hy : y ∈ S) (a c : Fin (m + 1)) :
      ‖(Hs s x)⁻¹ a c - (Hs s y)⁻¹ a c‖ ≤ K_inv * dist x y ^ (α : ℝ) := by
    have hid := matrix_inv_sub_inv_eq (posDef_isUnit_det (hHs_pos s hs x hx))
      (posDef_isUnit_det (hHs_pos s hs y hy))
    rw [← Matrix.sub_apply, hid, Matrix.mul_apply]
    calc ‖∑ p, ((Hs s x)⁻¹ * (Hs s y - Hs s x)) a p * (Hs s y)⁻¹ p c‖
        ≤ ∑ p, ∑ q, ‖(Hs s x)⁻¹ a q‖ * ‖(Hs s y - Hs s x) q p‖ * ‖(Hs s y)⁻¹ p c‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [norm_mul, norm_mul]
      _ ≤ ∑ _p : Fin (m + 1), ∑ _q : Fin (m + 1), Minv * (K_H * dist x y ^ (α : ℝ)) * Minv := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have h1 : ‖(Hs s y - Hs s x) q p‖ ≤ K_H * dist x y ^ (α : ℝ) := by
            rw [Matrix.sub_apply, dist_comm]; exact hHs_hol s hs y x hy hx q p
          exact mul_le_mul (mul_le_mul (hHs_inv_bd s hs x hx a q) h1 (norm_nonneg _)
            hMinv_pos.le) (hHs_inv_bd s hs y hy p c) (norm_nonneg _) (by positivity)
      _ = K_inv * dist x y ^ (α : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            K_inv, nR]
          push_cast; ring
  have hinv_diff_c0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ξ : RealModel m) (hξ : ξ ∈ S)
      (a c : Fin (m + 1)) :
      ‖((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) a c‖ ≤
        nR ^ 2 * Minv ^ 2 * (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
    have hid := matrix_inv_sub_inv_eq (posDef_isUnit_det (hHs_pos s hs ξ hξ))
      (posDef_isUnit_det (hH0_pos ξ hξ))
    rw [hid, Matrix.mul_apply]
    calc ‖∑ p, ((Hs s ξ)⁻¹ * (H0 ξ - Hs s ξ)) a p * (H0 ξ)⁻¹ p c‖
        ≤ ∑ p, ∑ q, ‖(Hs s ξ)⁻¹ a q‖ * ‖(H0 ξ - Hs s ξ) q p‖ * ‖(H0 ξ)⁻¹ p c‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
          rw [norm_mul, norm_mul]
      _ ≤ ∑ _p : Fin (m + 1), ∑ _q : Fin (m + 1),
            Minv * ((C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖)) * Minv := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
          have h1 : ‖(H0 ξ - Hs s ξ) q p‖ ≤ (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
            rw [Matrix.sub_apply, norm_sub_rev, ← Matrix.sub_apply]
            exact hD_c0 s hs ξ hξ q p
          exact mul_le_mul (mul_le_mul (hHs_inv_bd s hs ξ hξ a q) h1 (norm_nonneg _)
            hMinv_pos.le) (hH0_inv_bd ξ hξ p c) (norm_nonneg _) (by positivity)
      _ = nR ^ 2 * Minv ^ 2 * (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nR]
          push_cast; ring
  have hinv_diff_hol (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x y : RealModel m)
      (hx : x ∈ S) (hy : y ∈ S) (a c : Fin (m + 1)) :
      ‖((Hs s x)⁻¹ - (H0 x)⁻¹) a c - ((Hs s y)⁻¹ - (H0 y)⁻¹) a c‖ ≤
        nR ^ 2 * (2 * K_inv * Minv + Minv ^ 2) * (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) *
          dist x y ^ (α : ℝ) := by
    have hid_x := matrix_inv_sub_inv_eq (posDef_isUnit_det (hHs_pos s hs x hx))
      (posDef_isUnit_det (hH0_pos x hx))
    have hid_y := matrix_inv_sub_inv_eq (posDef_isUnit_det (hHs_pos s hs y hy))
      (posDef_isUnit_det (hH0_pos y hy))
    rw [hid_x, hid_y]
    have htele : ((Hs s x)⁻¹ * (H0 x - Hs s x) * (H0 x)⁻¹) a c -
        ((Hs s y)⁻¹ * (H0 y - Hs s y) * (H0 y)⁻¹) a c =
        ∑ p, ∑ q,
          (((Hs s x)⁻¹ a q - (Hs s y)⁻¹ a q) * (H0 x - Hs s x) q p * (H0 x)⁻¹ p c +
           (Hs s y)⁻¹ a q * ((H0 x - Hs s x) q p - (H0 y - Hs s y) q p) * (H0 x)⁻¹ p c +
           (Hs s y)⁻¹ a q * (H0 y - Hs s y) q p * ((H0 x)⁻¹ p c - (H0 y)⁻¹ p c)) := by
      simp only [Matrix.mul_apply, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [htele]
    calc ‖∑ p, ∑ q, _‖
        ≤ ∑ p, ∑ q,
            (‖(Hs s x)⁻¹ a q - (Hs s y)⁻¹ a q‖ * ‖(H0 x - Hs s x) q p‖ * ‖(H0 x)⁻¹ p c‖ +
             ‖(Hs s y)⁻¹ a q‖ * ‖(H0 x - Hs s x) q p - (H0 y - Hs s y) q p‖ * ‖(H0 x)⁻¹ p c‖ +
             ‖(Hs s y)⁻¹ a q‖ * ‖(H0 y - Hs s y) q p‖ * ‖(H0 x)⁻¹ p c - (H0 y)⁻¹ p c‖) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_))
          refine (norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add (by rw [norm_mul, norm_mul])
              (by rw [norm_mul, norm_mul])))
            (by rw [norm_mul, norm_mul]))
      _ ≤ ∑ _p : Fin (m + 1), ∑ _q : Fin (m + 1),
            (K_inv * dist x y ^ (α : ℝ) * ((C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖)) * Minv +
             Minv * ((C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) * dist x y ^ (α : ℝ)) * Minv +
             Minv * ((C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖)) * (K_inv * dist x y ^ (α : ℝ))) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
            add_le_add (add_le_add ?_ ?_) ?_
          · have h1 : ‖(H0 x - Hs s x) q p‖ ≤ (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
              rw [Matrix.sub_apply, norm_sub_rev, ← Matrix.sub_apply]
              exact hD_c0 s hs x hx q p
            exact mul_le_mul (mul_le_mul (hHs_inv_hol s hs x y hx hy a q) h1
              (norm_nonneg _) (by positivity)) (hH0_inv_bd x hx p c) (norm_nonneg _)
              (by positivity)
          · have h1 : ‖(H0 x - Hs s x) q p - (H0 y - Hs s y) q p‖ ≤
                (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) * dist x y ^ (α : ℝ) := by
              have heq : (H0 x - Hs s x) q p - (H0 y - Hs s y) q p =
                  -((Hs s x - H0 x) q p - (Hs s y - H0 y) q p) := by
                simp only [Matrix.sub_apply]; ring
              rw [heq, norm_neg]
              exact hD_hol s hs x y hx hy q p
            exact mul_le_mul (mul_le_mul (hHs_inv_bd s hs y hy a q) h1
              (norm_nonneg _) hMinv_pos.le) (hH0_inv_bd x hx p c) (norm_nonneg _)
              (by positivity)
          · have h1 : ‖(H0 y - Hs s y) q p‖ ≤ (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) := by
              rw [Matrix.sub_apply, norm_sub_rev, ← Matrix.sub_apply]
              exact hD_c0 s hs y hy q p
            exact mul_le_mul (mul_le_mul (hHs_inv_bd s hs y hy a q) h1
              (norm_nonneg _) hMinv_pos.le) (hH0_inv_hol x y hx hy p c) (norm_nonneg _)
              (by positivity)
      _ = nR ^ 2 * (2 * K_inv * Minv + Minv ^ 2) * (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖) *
            dist x y ^ (α : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nR]
          push_cast; ring
  refine ⟨fun ξ hξ ↦ ?_, HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
  · rw [hRk_int ξ hξ]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ ((((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) * Dv ξ).trace).re)
      (C := C_rem0 * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖) (a := (0 : ℝ)) (b := 1) fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs]
        refine (Complex.abs_re_le_norm _).trans ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        calc ‖∑ a, ∑ c, ((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) a c * Dv ξ c a‖
            ≤ ∑ a, ∑ c, ‖((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) a c‖ * ‖Dv ξ c a‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [norm_mul]))
          _ ≤ ∑ _a : Fin (m + 1), ∑ _c : Fin (m + 1),
                (nR ^ 2 * Minv ^ 2 * (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖)) *
                  ((C_H : ℝ) * ‖v - w‖) :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
                mul_le_mul (hinv_diff_c0 s hs' ξ hξ a c) ((hCH (v - w) k).2.1 ξ hξ c a)
                  (norm_nonneg _) (by positivity)
          _ = C_rem0 * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                C_rem0, nR]
              push_cast; ring
    change |∫ s in (0 : ℝ)..1, ((((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) * Dv ξ).trace).re| ≤
      C_rem0 * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hbd
  · have hint_R (ξ : RealModel m) (hξ : ξ ∈ S) :
        IntervalIntegrable (fun s ↦ ((((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) * Dv ξ).trace).re)
          MeasureTheory.volume 0 1 := by
      have hrew : (fun s ↦ ((((Hs s ξ)⁻¹ - (H0 ξ)⁻¹) * Dv ξ).trace).re) =
          fun s ↦ ∑ a, ∑ c, (((Hs s ξ)⁻¹ a c - (H0 ξ)⁻¹ a c) * Dv ξ c a).re := by
        funext s
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
          Complex.re_sum]
      rw [hrew]
      refine hsum_int Finset.univ _ fun a _ ↦ hsum_int Finset.univ _ fun c _ ↦ ?_
      have hc : ContinuousOn (fun s ↦ (((Hs s ξ)⁻¹ a c - (H0 ξ)⁻¹ a c) * Dv ξ c a).re)
          (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        exact Complex.continuous_re.comp_continuousOn
          (((hHs_cont_s ξ hξ a c).sub continuousOn_const).mul continuousOn_const)
      exact hc.intervalIntegrable
    rw [Real.dist_eq, hRk_int x hx, hRk_int y hy,
      ← intervalIntegral.integral_sub (hint_R x hx) (hint_R y hy)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ ((((Hs s x)⁻¹ - (H0 x)⁻¹) * Dv x).trace).re -
        ((((Hs s y)⁻¹ - (H0 y)⁻¹) * Dv y).trace).re)
      (C := C_remH * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖ * dist x y ^ (α : ℝ))
      (a := (0 : ℝ)) (b := 1) fun s hs ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
        rw [Real.norm_eq_abs, ← Complex.sub_re]
        refine (Complex.abs_re_le_norm _).trans ?_
        have hsub : (((Hs s x)⁻¹ - (H0 x)⁻¹) * Dv x).trace -
            (((Hs s y)⁻¹ - (H0 y)⁻¹) * Dv y).trace =
            ∑ a, ∑ c,
              ((((Hs s x)⁻¹ - (H0 x)⁻¹) a c - ((Hs s y)⁻¹ - (H0 y)⁻¹) a c) * Dv x c a +
                ((Hs s y)⁻¹ - (H0 y)⁻¹) a c * (Dv x c a - Dv y c a)) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        rw [hsub]
        calc ‖∑ a, ∑ c, _‖
            ≤ ∑ a, ∑ c,
                (‖((Hs s x)⁻¹ - (H0 x)⁻¹) a c - ((Hs s y)⁻¹ - (H0 y)⁻¹) a c‖ * ‖Dv x c a‖ +
                 ‖((Hs s y)⁻¹ - (H0 y)⁻¹) a c‖ * ‖Dv x c a - Dv y c a‖) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_))
              refine (norm_add_le _ _).trans (le_of_eq ?_)
              rw [norm_mul, norm_mul]
          _ ≤ ∑ _a : Fin (m + 1), ∑ _c : Fin (m + 1),
                ((nR ^ 2 * (2 * K_inv * Minv + Minv ^ 2) * (C_H : ℝ) *
                    (‖v - u₀‖ + ‖w - u₀‖) * dist x y ^ (α : ℝ)) * ((C_H : ℝ) * ‖v - w‖) +
                 (nR ^ 2 * Minv ^ 2 * (C_H : ℝ) * (‖v - u₀‖ + ‖w - u₀‖)) *
                    ((C_H : ℝ) * ‖v - w‖ * dist x y ^ (α : ℝ))) := by
              refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦ add_le_add ?_ ?_
              · exact mul_le_mul (hinv_diff_hol s hs' x y hx hy a c)
                  ((hCH (v - w) k).2.1 x hx c a) (norm_nonneg _) (by positivity)
              · have hDv_h : ‖Dv x c a - Dv y c a‖ ≤
                    (C_H : ℝ) * ‖v - w‖ * dist x y ^ (α : ℝ) := by
                  have h := ((hCH (v - w) k).2.2 c a).dist_le hx hy
                  rw [dist_eq_norm] at h
                  simpa only [NNReal.coe_mul, coe_nnNorm] using h
                exact mul_le_mul (hinv_diff_c0 s hs' y hy a c) hDv_h
                  (norm_nonneg _) (by positivity)
          _ = C_remH * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖ * dist x y ^ (α : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                C_remH, nR]
              push_cast; ring
    have hbd' : |∫ s in (0 : ℝ)..1,
        ((((Hs s x)⁻¹ - (H0 x)⁻¹) * Dv x).trace).re -
          ((((Hs s y)⁻¹ - (H0 y)⁻¹) * Dv y).trace).re| ≤
        C_remH * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖ * dist x y ^ (α : ℝ) := by
      simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using hbd
    have hgoal_rhs :
        ((⟨C_remH, hCremH_nn⟩ * (‖v - u₀‖₊ + ‖w - u₀‖₊) * ‖v - w‖₊ : ℝ≥0) : ℝ) *
          dist x y ^ (α : ℝ) =
        C_remH * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖ * dist x y ^ (α : ℝ) := by
      simp only [NNReal.coe_mul, coe_nnNorm]; rfl
    rw [hgoal_rhs]; exact hbd'

/-- **Openness along the Aubin–Yau continuity path**: if `t₀ ∈ ℝ` admits a smooth solution `φ₀` of
`log (mongeAmpereRatio hσ hτ₀ x) = φ₀ x + t₀ * f x`, then every `t` in an open ball around `t₀`
also admits a smooth solution. -/
theorem exists_open_nhds_mongeAmpere_solution
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (𝒜 : FiniteHolomorphicAtlas b M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {t₀ : ℝ} {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hτ₀ : (σ.perturbedForm φ₀).IsKahlerForm E)
    (hMA₀ : ∀ x : M, Real.log (mongeAmpereRatio hσ hτ₀ x) = φ₀ x + t₀ * f x) :
    ∃ δ > 0, ∀ t ∈ ball t₀ δ,
      ∃ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        ∃ hτ : (σ.perturbedForm φ).IsKahlerForm E,
          ∀ x : M, Real.log (mongeAmpereRatio hσ hτ x) = φ x + t * f x := by
  let _ : Nonempty M := ConnectedSpace.toNonempty
  let L := realCoordEquiv b
  let u₀ := ManifoldC2Holder.ofSmooth (𝒜 := 𝒜) (α := α) φ₀ hα1.le
  let F : ManifoldHolder 𝒜 α := ManifoldHolder.ofSmooth (𝒜 := 𝒜) (α := α) f hα1.le
  let Lin := halfLaplacianSubEquiv 𝒜 hτ₀ hα0 hα1
  obtain ⟨lam₀, ε₀, hlam₀_pos, hε₀_pos, hball_pos⟩ :=
    exists_ball_perturbedChartHerm_quad_lower 𝒜 hσ hα1.le hτ₀
  obtain ⟨C_H, hCH⟩ := exists_chart_complexHessian_bounds 𝒜 hα1.le
  obtain ⟨C_mh, hC_mh⟩ := ManifoldHolder.exists_norm_ofChartHolder_le 𝒜 (α := α) hα1.le
  obtain ⟨C_rem0, C_remH, hpair_rem⟩ :=
    pair_remainder_bound 𝒜 hσ hα0 hα1 hτ₀ hlam₀_pos hε₀_pos hball_pos hCH
  have hu₀_H (k : Fin 𝒜.N) {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
      perturbedChartHerm 𝒜 σ u₀ k ξ = chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ) := by
    have hfun : (fun η ↦ u₀ (𝒜.chartInv k η)) = fun η ↦ φ₀ (𝒜.chartInv k η) :=
      funext fun η ↦ ManifoldC2Holder.ofSmooth_apply φ₀ hα1.le _
    rw [← perturbedChartHerm_eq_chartHerm_perturbedForm 𝒜 σ φ₀ k
      (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ),
      perturbedChartHerm_def, perturbedChartHerm_def, hfun]
  have hu₀_chart_eq (k : Fin 𝒜.N) {ξ : RealModel m}
      (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
      Real.log (perturbedChartHerm 𝒜 σ u₀ k ξ).det.re -
        Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re - u₀ (𝒜.chartInv k ξ) =
      t₀ * f (𝒜.chartInv k ξ) := by
    have hx_r : ξ ∈ ball (𝒜.center k) (𝒜.rad k) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ
    have hz : L.symm ξ ∈ (extChartAt 𝓘(ℝ, E) (𝒜.pt k)).target :=
      𝒜.symm_mem_target k (ball_subset_closedBall hx_r)
    have h1 := mongeAmpereRatio_inChart b hσ hτ₀ (𝒜.pt k) hz
    rw [← 𝒜.chartInv_def k ξ] at h1
    have hHσ_pos := posDef_det_re_pos_and_im_zero (chartHerm_posDef b hσ (𝒜.pt k) hz)
    have hHτ_pos := posDef_det_re_pos_and_im_zero (chartHerm_posDef b hτ₀ (𝒜.pt k) hz)
    have hσ_eq : (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det =
        ((chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hHσ_pos.2)
    have hτ_eq : (chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ)).det =
        ((chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ)).det.re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hHτ_pos.2)
    have hratio : mongeAmpereRatio hσ hτ₀ (𝒜.chartInv k ξ) =
        (chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ)).det.re /
          (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re := by
      rw [h1]
      have hdet : ((chartHerm b σ (𝒜.pt k) (L.symm ξ))⁻¹ *
          chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ)).det =
          (((chartHerm b (σ.perturbedForm φ₀) (𝒜.pt k) (L.symm ξ)).det.re /
            (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re : ℝ) : ℂ) := by
        conv_lhs => rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
          hσ_eq, hτ_eq]
        push_cast; ring
      rw [hdet, Complex.ofReal_re]
    have hMA := hMA₀ (𝒜.chartInv k ξ)
    rw [hratio, Real.log_div hHτ_pos.1.ne' hHσ_pos.1.ne'] at hMA
    rw [hu₀_H k hξ, ManifoldC2Holder.ofSmooth_apply]
    linarith
  let raw (u : ManifoldC2Holder 𝒜 α) (x : M) : ℝ :=
    let j := Classical.choose (𝒜.cover_quarter x)
    Real.log (perturbedChartHerm 𝒜 σ u j (𝒜.chartMap j x)).det.re -
      Real.log (chartHerm b σ (𝒜.pt j) (L.symm (𝒜.chartMap j x))).det.re - u x
  have hraw_chart (u : ManifoldC2Holder 𝒜 α) (hu : u ∈ ball u₀ ε₀) (k : Fin 𝒜.N)
      {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
      raw u (𝒜.chartInv k ξ) =
        Real.log (perturbedChartHerm 𝒜 σ u k ξ).det.re -
          Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re - u (𝒜.chartInv k ξ) := by
    let j := Classical.choose (𝒜.cover_quarter (𝒜.chartInv k ξ))
    have hj_q : 𝒜.chartInv k ξ ∈ chartPreimage b (𝒜.pt j) (𝒜.rad j / 4) :=
      Classical.choose_spec (𝒜.cover_quarter (𝒜.chartInv k ξ))
    have hj_r : 𝒜.chartInv k ξ ∈ chartPreimage b (𝒜.pt j) (𝒜.rad j) := by
      have h1 := 𝒜.chartInv_mem_chartPreimage j le_rfl
        (ball_subset_ball (by linarith [𝒜.rad_pos j])
          (𝒜.chartMap_mem_ball_of_mem_chartPreimage j hj_q))
      rwa [𝒜.chartInv_chartMap j (𝒜.mem_source_of_mem_chartPreimage j hj_q)] at h1
    have hη_S : 𝒜.chartMap j (𝒜.chartInv k ξ) ∈ ball (𝒜.center j) (3 * 𝒜.rad j / 4) :=
      ball_subset_ball (by linarith [𝒜.rad_pos j])
        (𝒜.chartMap_mem_ball_of_mem_chartPreimage j hj_q)
    have hcc := perturbedChartHerm_log_det_ratio_chartIndep 𝒜 hσ u.contMDiff
      (ball_subset_ball (by linarith [𝒜.rad_pos k]) hξ) hj_r (hball_pos u hu j _ hη_S).2
    dsimp only [raw]; linarith
  have hraw_rem_mem (v w : ManifoldC2Holder 𝒜 α) (hv : v ∈ ball u₀ ε₀) (hw : w ∈ ball u₀ ε₀) :
      (∀ k : Fin 𝒜.N, ∀ ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4),
        |(raw v (𝒜.chartInv k ξ) - raw w (𝒜.chartInv k ξ) - Lin (v - w) (𝒜.chartInv k ξ))| ≤
          ((C_rem0 * (‖v - u₀‖₊ + ‖w - u₀‖₊) * ‖v - w‖₊ : ℝ≥0) : ℝ)) ∧
      (∀ k : Fin 𝒜.N,
        HolderOnWith (C_remH * (‖v - u₀‖₊ + ‖w - u₀‖₊) * ‖v - w‖₊) α
          (fun ξ ↦ raw v (𝒜.chartInv k ξ) - raw w (𝒜.chartInv k ξ) -
            Lin (v - w) (𝒜.chartInv k ξ))
          (ball (𝒜.center k) (3 * 𝒜.rad k / 4))) := by
    have heq (k : Fin 𝒜.N) {ξ : RealModel m} (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
        raw v (𝒜.chartInv k ξ) - raw w (𝒜.chartInv k ξ) - Lin (v - w) (𝒜.chartInv k ξ) =
          (Real.log (perturbedChartHerm 𝒜 σ v k ξ).det.re -
            Real.log (perturbedChartHerm 𝒜 σ w k ξ).det.re) -
          (Lin (v - w) (𝒜.chartInv k ξ) + (v - w) (𝒜.chartInv k ξ)) := by
      rw [hraw_chart v hv k hξ, hraw_chart w hw k hξ, ManifoldC2Holder.sub_apply]; ring
    refine ⟨fun k ξ hξ ↦ ?_, fun k ↦ HolderOnWith.of_dist_le fun x hx y hy ↦ ?_⟩
    · rw [heq k hξ]
      simpa only [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm] using (hpair_rem v w hv hw k).1 ξ hξ
    · rw [heq k hx, heq k hy]; exact (hpair_rem v w hv hw k).2.dist_le hx hy
  let Φ : ManifoldC2Holder 𝒜 α → ManifoldHolder 𝒜 α := fun u ↦
    @dite _ (u ∈ ball u₀ ε₀) (Classical.propDecidable _)
      (fun hu ↦ t₀ • F + Lin (u - u₀) + ManifoldHolder.ofChartHolder
        (fun x ↦ raw u x - raw u₀ x - Lin (u - u₀) x) hα0 hα1.le
        (fun k ↦ ⟨_, (hraw_rem_mem u u₀ hu (mem_ball_self hε₀_pos)).1 k⟩)
        (fun k ↦ ⟨_, (hraw_rem_mem u u₀ hu (mem_ball_self hε₀_pos)).2 k⟩))
      (fun _ ↦ t₀ • F + Lin (u - u₀))
  have hΦ_apply (u : ManifoldC2Holder 𝒜 α) (hu : u ∈ ball u₀ ε₀) (x : M) :
      Φ u x = raw u x := by
    have hΦ_eq : Φ u = t₀ • F + Lin (u - u₀) + ManifoldHolder.ofChartHolder
        (fun x ↦ raw u x - raw u₀ x - Lin (u - u₀) x) hα0 hα1.le
        (fun k ↦ ⟨_, (hraw_rem_mem u u₀ hu (mem_ball_self hε₀_pos)).1 k⟩)
        (fun k ↦ ⟨_, (hraw_rem_mem u u₀ hu (mem_ball_self hε₀_pos)).2 k⟩) := by
      dsimp only [Φ]; exact dite_eq_left_of_eq_true (eq_true hu)
    rw [hΦ_eq, ManifoldHolder.add_apply, ManifoldHolder.add_apply, ManifoldHolder.smul_apply,
      ManifoldHolder.ofSmooth_apply, ManifoldHolder.ofChartHolder_apply]
    obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
    have hx_S : 𝒜.chartMap k x ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k])
        (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk)
    have hx_inv : 𝒜.chartInv k (𝒜.chartMap k x) = x :=
      𝒜.chartInv_chartMap k (𝒜.mem_source_of_mem_chartPreimage k hk)
    have hraw0 : raw u₀ x = t₀ * f x := by
      have h1 := hraw_chart u₀ (mem_ball_self hε₀_pos) k hx_S
      have h2 := hu₀_chart_eq k hx_S
      rw [hx_inv] at h1 h2; linarith
    linarith
  have hΦ_u₀ : Φ u₀ = t₀ • F := by
    refine ManifoldHolder.ext fun x ↦ ?_
    rw [hΦ_apply u₀ (mem_ball_self hε₀_pos) x, ManifoldHolder.smul_apply,
      ManifoldHolder.ofSmooth_apply]
    obtain ⟨k, hk⟩ := 𝒜.cover_quarter x
    have hx_S : 𝒜.chartMap k x ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4) :=
      ball_subset_ball (by linarith [𝒜.rad_pos k])
        (𝒜.chartMap_mem_ball_of_mem_chartPreimage k hk)
    have hx_inv : 𝒜.chartInv k (𝒜.chartMap k x) = x :=
      𝒜.chartInv_chartMap k (𝒜.mem_source_of_mem_chartPreimage k hk)
    have h1 := hraw_chart u₀ (mem_ball_self hε₀_pos) k hx_S
    have h2 := hu₀_chart_eq k hx_S
    rw [hx_inv] at h1 h2; linarith
  let C_glob : ℝ := (C_mh : ℝ) * (𝒜.N : ℝ) * ((C_rem0 : ℝ) + (C_remH : ℝ))
  have hCglob_nn : 0 ≤ C_glob := by positivity
  have hquad_lip (v w : ManifoldC2Holder 𝒜 α) (hv : v ∈ ball u₀ ε₀) (hw : w ∈ ball u₀ ε₀) :
      ‖Φ v - Φ w - Lin (v - w)‖ ≤ C_glob * (‖v - u₀‖ + ‖w - u₀‖) * ‖v - w‖ := by
    have heq : Φ v - Φ w - Lin (v - w) =
        ManifoldHolder.ofChartHolder
          (fun x ↦ raw v x - raw w x - Lin (v - w) x) hα0 hα1.le
          (fun k ↦ ⟨_, (hraw_rem_mem v w hv hw).1 k⟩)
          (fun k ↦ ⟨_, (hraw_rem_mem v w hv hw).2 k⟩) := by
      refine ManifoldHolder.ext fun x ↦ ?_
      rw [ManifoldHolder.sub_apply, ManifoldHolder.sub_apply, hΦ_apply v hv x, hΦ_apply w hw x,
        ManifoldHolder.ofChartHolder_apply]
    rw [heq]
    have hnb := hC_mh (fun x ↦ raw v x - raw w x - Lin (v - w) x) hα0
      (fun _ ↦ C_rem0 * (‖v - u₀‖₊ + ‖w - u₀‖₊) * ‖v - w‖₊)
      (fun _ ↦ C_remH * (‖v - u₀‖₊ + ‖w - u₀‖₊) * ‖v - w‖₊)
      (hraw_rem_mem v w hv hw).1 (hraw_rem_mem v w hv hw).2
    refine hnb.trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_add, coe_nnNorm, C_glob]
    ring
  have hstrict : HasStrictFDerivAt Φ (Lin : ManifoldC2Holder 𝒜 α →L[ℝ] ManifoldHolder 𝒜 α) u₀ := by
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let r : ℝ := min ε₀ (c / (2 * (C_glob + 1)))
    have hr_pos : 0 < r := lt_min hε₀_pos (by positivity)
    have hmem : ball u₀ r ×ˢ ball u₀ r ∈ 𝓝 (u₀, u₀) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.ball_mem_nhds u₀ hr_pos) (Metric.ball_mem_nhds u₀ hr_pos)
    filter_upwards [hmem] with p hp
    have hp1 : p.1 ∈ ball u₀ ε₀ := Metric.ball_subset_ball (min_le_left _ _) hp.1
    have hp2 : p.2 ∈ ball u₀ ε₀ := Metric.ball_subset_ball (min_le_left _ _) hp.2
    have h1 : ‖p.1 - u₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.1
    have h2 : ‖p.2 - u₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
    have hcoef : C_glob * (‖p.1 - u₀‖ + ‖p.2 - u₀‖) ≤ c := by
      have hle : C_glob * (‖p.1 - u₀‖ + ‖p.2 - u₀‖) ≤ (C_glob + 1) * (2 * r) := by nlinarith
      have hr2 : (C_glob + 1) * (2 * r) ≤ c := by
        have : r ≤ c / (2 * (C_glob + 1)) := min_le_right _ _
        have hpos : 0 < 2 * (C_glob + 1) := by positivity
        nlinarith [(le_div_iff₀ hpos).1 this]
      linarith
    exact (hquad_lip p.1 p.2 hp1 hp2).trans (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))
  have hmap := hstrict.map_nhds_eq_of_equiv
  have himg : Φ '' ball u₀ ε₀ ∈ 𝓝 (t₀ • F) := by
    rw [← hΦ_u₀, ← hmap]
    exact Filter.image_mem_map (Metric.ball_mem_nhds u₀ hε₀_pos)
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.mem_nhds_iff.1 himg
  let δ : ℝ := η / (‖F‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have ht_mem : t • F ∈ ball (t₀ • F) η := by
    rw [Metric.mem_ball, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
    have htd : |t - t₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have h1 : |t - t₀| * ‖F‖ ≤ |t - t₀| * (‖F‖ + 1) := by nlinarith [abs_nonneg (t - t₀)]
    have h2 : |t - t₀| * (‖F‖ + 1) < δ * (‖F‖ + 1) :=
      mul_lt_mul_of_pos_right htd (by positivity)
    have h3 : δ * (‖F‖ + 1) = η := by dsimp only [δ]; field_simp
    linarith
  obtain ⟨u, hu_ball, hu_eq⟩ := hη_sub ht_mem
  have hMA_u (k : Fin 𝒜.N) (ξ : RealModel m) (hξ : ξ ∈ ball (𝒜.center k) (3 * 𝒜.rad k / 4)) :
      Real.log (perturbedChartHerm 𝒜 σ u k ξ).det.re -
        Real.log (chartHerm b σ (𝒜.pt k) (L.symm ξ)).det.re =
        u (𝒜.chartInv k ξ) + t * f (𝒜.chartInv k ξ) := by
    have h1 : Φ u (𝒜.chartInv k ξ) = (t • F) (𝒜.chartInv k ξ) := by rw [hu_eq]
    rw [hΦ_apply u hu_ball _, hraw_chart u hu_ball k hξ, ManifoldHolder.smul_apply,
      ManifoldHolder.ofSmooth_apply] at h1
    linarith
  obtain ⟨φ, -, hτ, hMA⟩ := contMDiff_infty_of_mongeAmpere_chartC2Holder 𝒜 hσ hα0 hα1 t f u
    (fun k ξ hξ ↦ (hball_pos u hu_ball k ξ hξ).2) hMA_u
  exact ⟨φ, hτ, hMA⟩

end Openness

end TauCeti.SmoothTwoForm.IsKahler
