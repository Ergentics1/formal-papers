/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerTraceLaplacian

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.MaximumPrinciple

/-!
# Yau's `C²` A Priori Estimate for the Complex Monge–Ampère Equation

This module establishes Yau's second-order Laplacian / uniform ellipticity estimate for smooth
Kähler solutions `τ = σ + i∂∂̄ φ` of the complex Monge–Ampère equation
`(τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x` on a compact connected Hausdorff
complex `n`-manifold (`n ≥ 1`).

## Main declarations

* `TauCeti.eigenvalues_bounds_of_trace_le_and_det_ge`: elementary two-sided eigenvalue bounds from
  an upper trace bound and lower determinant bound.
* `TauCeti.hermMat_ellipticity_of_trace_le_and_det_ge`: two-sided quadratic-form ellipticity from
  relative trace and determinant bounds.
* `TauCeti.laplaceBeltrami_kahlerTrace_ge_coercive`: uniform coercivity of `Δ_{τ₂} Q₂(0)` in
  terms of the Calabi third-order quantity `S`.
* `TauCeti.yau_c2_bound`: Yau's uniform upper bound on `tr_σ τ` and uniform two-sided
  ellipticity of `hermMat (cov.pullbackForm τ i)` on every chart of a `HolomorphicCover`.

## References

* S.-T. Yau, *On the Ricci curvature of a compact Kähler manifold and the complex Monge–Ampère
  equation, I*, Comm. Pure Appl. Math. 31 (1978), 339–411.
-/

public section
noncomputable section

open Bundle Manifold Metric Filter Set Topology TopologicalSpace
open scoped ComplexOrder ContDiff RealInnerProductSpace Matrix BigOperators
open scoped TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Eigenvalue bounds, uniform ellipticity, and `S`-coercivity -/

section EigenvalueAndEllipticityBounds

/-- Elementary two-sided eigenvalue bounds from an upper trace bound and lower determinant bound
(avoiding fractional powers). -/
theorem eigenvalues_bounds_of_trace_le_and_det_ge {n : ℕ} {lam : Fin n → ℝ}
    (hlam_pos : ∀ j, 0 < lam j) {C_Q M_F : ℝ}
    (htr : ∑ j : Fin n, lam j ≤ C_Q) (hdet : Real.exp (-M_F) ≤ ∏ j : Fin n, lam j) :
    let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
    1 ≤ C_ell ∧ ∀ j : Fin n, C_ell⁻¹ ≤ lam j ∧ lam j ≤ C_ell := by
  let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
  have hCell_ge1 : 1 ≤ C_ell := le_max_left _ _
  have hCell_geCQ : C_Q ≤ C_ell := (le_max_left _ _).trans (le_max_right _ _)
  have hCell_geLow : Real.exp M_F * C_Q ^ (n - 1) ≤ C_ell :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one hCell_ge1
  refine ⟨hCell_ge1, fun j ↦ ?_⟩
  have hle_CQ (k : Fin n) : lam k ≤ C_Q :=
    (Finset.single_le_sum (fun i _ ↦ (hlam_pos i).le) (Finset.mem_univ k)).trans htr
  have hprod_erase : ∏ k ∈ Finset.univ.erase j, lam k ≤ C_Q ^ (n - 1) := by
    calc ∏ k ∈ Finset.univ.erase j, lam k
        ≤ ∏ _k ∈ Finset.univ.erase j, C_Q :=
          Finset.prod_le_prod₀ (fun k _ ↦ (hlam_pos k).le) (fun k _ ↦ hle_CQ k)
      _ = C_Q ^ (Finset.univ.erase j).card := Finset.prod_const C_Q
      _ = C_Q ^ (n - 1) := by simp [Finset.card_erase_of_mem]
  have hprod_split : lam j * ∏ k ∈ Finset.univ.erase j, lam k = ∏ k : Fin n, lam k :=
    Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ j)
  have hlow : C_ell⁻¹ ≤ lam j := by
    rw [inv_le_iff_one_le_mul₀ hCell_pos]
    have h1 : Real.exp (-M_F) ≤ lam j * C_Q ^ (n - 1) := by
      calc Real.exp (-M_F) ≤ ∏ k : Fin n, lam k := hdet
        _ = lam j * ∏ k ∈ Finset.univ.erase j, lam k := hprod_split.symm
        _ ≤ lam j * C_Q ^ (n - 1) := mul_le_mul_of_nonneg_left hprod_erase (hlam_pos j).le
    have h2 : 1 ≤ lam j * (Real.exp M_F * C_Q ^ (n - 1)) := by
      have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos M_F).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left hCell_geLow (hlam_pos j).le)
  exact ⟨hlow, (hle_CQ j).trans hCell_geCQ⟩

private lemma conjTranspose_unitary_diag_real {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (d : Fin n → ℝ) :
    (U * Matrix.diagonal (fun j ↦ (d j : ℂ)) * star U)ᴴ =
      U * Matrix.diagonal (fun j ↦ (d j : ℂ)) * star U := by
  have hd : (Matrix.diagonal (fun j ↦ (d j : ℂ)))ᴴ = Matrix.diagonal (fun j ↦ (d j : ℂ)) := by
    ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : b = a
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hd,
    ← Matrix.star_eq_conjTranspose (star U), star_star, Matrix.star_eq_conjTranspose U,
    Matrix.mul_assoc]

/-- Two-sided quadratic-form ellipticity for a positive-definite Hermitian matrix `H̃` relative to
`H`, given an upper trace bound `(H⁻¹ * H̃).trace.re ≤ C_Q` and lower determinant ratio
`exp(-M_F) * det H ≤ det H̃`. -/
theorem hermMat_ellipticity_of_trace_le_and_det_ge {n : ℕ}
    {H Ht : Matrix (Fin n) (Fin n) ℂ} (hH : H.PosDef) (hHt : Ht.PosDef)
    {c₀ C₀ C_Q M_F : ℝ}
    (hH_ell : ∀ v : Fin n → ℂ,
      c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re ∧
      (star v ⬝ᵥ (H *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re)
    (htr : (H⁻¹ * Ht).trace.re ≤ C_Q) (hdet : Real.exp (-M_F) * H.det.re ≤ Ht.det.re) :
    let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
    ∀ v : Fin n → ℂ,
      (c₀ * C_ell⁻¹) * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (Ht *ᵥ v)).re ∧
      (star v ⬝ᵥ (Ht *ᵥ v)).re ≤ (C₀ * C_ell) * (star v ⬝ᵥ v).re := by
  dsimp only
  let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
  have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let U : Matrix (Fin n) (Fin n) ℂ := hH.isHermitian.eigenvectorUnitary
  let evH : Fin n → ℝ := hH.isHermitian.eigenvalues
  have hevH_pos (j : Fin n) : 0 < evH j := hH.eigenvalues_pos j
  let S : Matrix (Fin n) (Fin n) ℂ :=
    U * Matrix.diagonal (fun j ↦ (Real.sqrt (evH j) : ℂ)) * star U
  let Si : Matrix (Fin n) (Fin n) ℂ :=
    U * Matrix.diagonal (fun j ↦ ((Real.sqrt (evH j))⁻¹ : ℂ)) * star U
  have hU_star : star U * U = 1 := Unitary.star_mul_self_of_mem hH.isHermitian.eigenvectorUnitary.2
  have hU_mul : U * star U = 1 := Unitary.mul_star_self_of_mem hH.isHermitian.eigenvectorUnitary.2
  have hS_herm : Sᴴ = S := conjTranspose_unitary_diag_real U (fun j ↦ Real.sqrt (evH j))
  have hSi_herm : Siᴴ = Si := by
    have h := conjTranspose_unitary_diag_real U (fun j ↦ (Real.sqrt (evH j))⁻¹)
    simpa only [Complex.ofReal_inv] using h
  have hSSi : S * Si = 1 := by
    simp only [S, Si, Matrix.mul_assoc, ← Matrix.mul_assoc (star U), hU_star, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun j ↦ (Real.sqrt (evH j) : ℂ) * ((Real.sqrt (evH j))⁻¹ : ℂ)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.diagonal_one]; congr 1; funext j
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hevH_pos j)).ne')
    rw [hd, Matrix.one_mul, hU_mul]
  have hSiS : Si * S = 1 := by
    simp only [S, Si, Matrix.mul_assoc, ← Matrix.mul_assoc (star U), hU_star, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun j ↦ ((Real.sqrt (evH j))⁻¹ : ℂ) * (Real.sqrt (evH j) : ℂ)) =
        (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.diagonal_one]; congr 1; funext j
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hevH_pos j)).ne')
    rw [hd, Matrix.one_mul, hU_mul]
  have hSS : S * S = H := by
    have hspec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simp only [S, Matrix.mul_assoc, ← Matrix.mul_assoc (star U), hU_star, Matrix.one_mul]
    rw [← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun j ↦ (Real.sqrt (evH j) : ℂ) * (Real.sqrt (evH j) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ evH) := by
      congr 1; funext j
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (hevH_pos j).le]
    rw [hd, ← Matrix.mul_assoc, ← hspec]
  have hSiSi : Si * Si = H⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← hSS, Matrix.mul_assoc, ← Matrix.mul_assoc S Si Si, hSSi, Matrix.one_mul, hSSi]
  let A : Matrix (Fin n) (Fin n) ℂ := Si * Ht * Si
  have hA_pos : A.PosDef := by
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun u hu ↦ ?_⟩
    · simp only [A, Matrix.IsHermitian, Matrix.conjTranspose_mul, hSi_herm, hHt.isHermitian.eq,
        Matrix.mul_assoc]
    · have hSiu_ne : Si *ᵥ u ≠ 0 := fun h0 ↦ hu (by
        have := congrArg (S *ᵥ ·) h0
        rwa [Matrix.mulVec_mulVec, hSSi, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
      have heq : star u ⬝ᵥ A *ᵥ u = star (Si *ᵥ u) ⬝ᵥ Ht *ᵥ (Si *ᵥ u) := by
        calc star u ⬝ᵥ (Si * Ht * Si) *ᵥ u
            = star u ⬝ᵥ Si *ᵥ (Ht *ᵥ (Si *ᵥ u)) := by
              rw [Matrix.mul_assoc Si Ht Si, ← Matrix.mulVec_mulVec u Si (Ht * Si),
                ← Matrix.mulVec_mulVec u Ht Si]
          _ = (star u ᵥ* Si) ⬝ᵥ (Ht *ᵥ (Si *ᵥ u)) := Matrix.dotProduct_mulVec _ _ _
          _ = star (Siᴴ *ᵥ u) ⬝ᵥ (Ht *ᵥ (Si *ᵥ u)) := by
              rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
          _ = star (Si *ᵥ u) ⬝ᵥ (Ht *ᵥ (Si *ᵥ u)) := by rw [hSi_herm]
      rw [heq]
      exact (Matrix.posDef_iff_dotProduct_mulVec.mp hHt).2 hSiu_ne
  let μ := hA_pos.isHermitian.eigenvalues
  have hμ_pos (j : Fin n) : 0 < μ j := hA_pos.eigenvalues_pos j
  have hA_tr : ∑ j : Fin n, μ j ≤ C_Q := by
    have htr1 : A.trace = (H⁻¹ * Ht).trace := by
      calc A.trace = (Si * Ht * Si).trace := rfl
        _ = (Si * Si * Ht).trace := by
            rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
        _ = (H⁻¹ * Ht).trace := by rw [hSiSi]
    have htr2 : A.trace = ∑ j : Fin n, (μ j : ℂ) := by
      simpa [μ] using hA_pos.isHermitian.trace_eq_sum_eigenvalues
    have hre := congrArg Complex.re (htr2.symm.trans htr1)
    rw [Complex.re_sum] at hre
    simpa using hre.symm ▸ htr
  have hA_det : Real.exp (-M_F) ≤ ∏ j : Fin n, μ j := by
    have hdetA : A.det = H.det⁻¹ * Ht.det := by
      have hSi_det : (Si * Si).det = H.det⁻¹ := by
        rw [hSiSi, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      rw [show A = Si * Ht * Si from rfl, Matrix.det_mul, Matrix.det_mul]
      rw [Matrix.det_mul] at hSi_det
      calc Si.det * Ht.det * Si.det = (Si.det * Si.det) * Ht.det := by ring
        _ = H.det⁻¹ * Ht.det := by rw [hSi_det]
    have hH_det_pos : 0 < H.det.re := (RCLike.pos_iff.mp hH.det_pos).1
    have hH_det_im : H.det.im = 0 := (RCLike.pos_iff.mp hH.det_pos).2
    have hHt_det_im : Ht.det.im = 0 := (RCLike.pos_iff.mp hHt.det_pos).2
    have hA_det_re : A.det.re = H.det.re⁻¹ * Ht.det.re := by
      have hH_eq : H.det = (H.det.re : ℂ) := Complex.ext rfl hH_det_im
      have hHt_eq : Ht.det = (Ht.det.re : ℂ) := Complex.ext rfl hHt_det_im
      have hdetC : A.det = ((H.det.re⁻¹ * Ht.det.re : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_inv, ← hH_eq, ← hHt_eq, hdetA]
      rw [hdetC, Complex.ofReal_re]
    have hspec_det : A.det.re = ∏ j : Fin n, μ j := by
      have h1 : A.det = ((∏ j : Fin n, μ j : ℝ) : ℂ) := by
        simpa [μ, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_prod] using
          hA_pos.isHermitian.det_eq_prod_eigenvalues
      rw [h1, Complex.ofReal_re]
    rw [← hspec_det, hA_det_re]
    have h1 := mul_le_mul_of_nonneg_left hdet (inv_nonneg.mpr hH_det_pos.le)
    rw [← mul_assoc, mul_comm H.det.re⁻¹, mul_assoc, inv_mul_cancel₀ hH_det_pos.ne', mul_one] at h1
    exact h1
  have ⟨_, hμ_bd⟩ := eigenvalues_bounds_of_trace_le_and_det_ge hμ_pos hA_tr hA_det
  intro v
  let u : Fin n → ℂ := S *ᵥ v
  have hu_norm : (star u ⬝ᵥ u).re = (star v ⬝ᵥ H *ᵥ v).re := by
    have heq : star u ⬝ᵥ u = star v ⬝ᵥ H *ᵥ v := by
      calc star (S *ᵥ v) ⬝ᵥ (S *ᵥ v)
          = (star v ᵥ* Sᴴ) ⬝ᵥ (S *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (S *ᵥ (S *ᵥ v)) := by rw [hS_herm, ← Matrix.dotProduct_mulVec]
        _ = star v ⬝ᵥ (H *ᵥ v) := by rw [Matrix.mulVec_mulVec, hSS]
    rw [heq]
  have hu_A : (star u ⬝ᵥ A *ᵥ u).re = (star v ⬝ᵥ Ht *ᵥ v).re := by
    have heq : star u ⬝ᵥ A *ᵥ u = star v ⬝ᵥ Ht *ᵥ v := by
      calc star (S *ᵥ v) ⬝ᵥ ((Si * Ht * Si) *ᵥ (S *ᵥ v))
          = (star v ᵥ* Sᴴ) ⬝ᵥ ((Si * Ht * (Si * S)) *ᵥ v) := by
            rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (Si * Ht) Si S]
        _ = star v ⬝ᵥ ((S * Si * Ht) *ᵥ v) := by
            rw [hSiS, Matrix.mul_one, hS_herm, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
              ← Matrix.mul_assoc S Si Ht]
        _ = star v ⬝ᵥ (Ht *ᵥ v) := by rw [hSSi, Matrix.one_mul]
    rw [heq]
  let V : Matrix (Fin n) (Fin n) ℂ := hA_pos.isHermitian.eigenvectorUnitary
  let w : Fin n → ℂ := star V *ᵥ u
  have hstar_w : star w = star u ᵥ* V := by
    rw [show w = star V *ᵥ u from rfl, Matrix.star_mulVec,
      ← Matrix.star_eq_conjTranspose (star V), star_star]
  have hw_norm : (star u ⬝ᵥ u).re = ∑ j : Fin n, ‖w j‖ ^ 2 := by
    have h1 : star u ⬝ᵥ u = star w ⬝ᵥ w := by
      have hV : V * star V = 1 :=
        Unitary.mul_star_self_of_mem hA_pos.isHermitian.eigenvectorUnitary.2
      calc star u ⬝ᵥ u = star u ⬝ᵥ ((V * star V) *ᵥ u) := by rw [hV, Matrix.one_mulVec]
        _ = (star u ᵥ* V) ⬝ᵥ (star V *ᵥ u) := by
            rw [← Matrix.mulVec_mulVec u V (star V), Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ w := by rw [hstar_w]
    rw [h1]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hw_A : (star u ⬝ᵥ A *ᵥ u).re = ∑ j : Fin n, μ j * ‖w j‖ ^ 2 := by
    have hspec := hA_pos.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    have h1 : star u ⬝ᵥ A *ᵥ u = star w ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ μ) *ᵥ w := by
      calc star u ⬝ᵥ A *ᵥ u
          = star u ⬝ᵥ (V * (Matrix.diagonal (RCLike.ofReal ∘ μ) * star V)) *ᵥ u := by
              rw [hspec, Matrix.mul_assoc V (Matrix.diagonal (RCLike.ofReal ∘ μ)) (star V)]
        _ = (star u ᵥ* V) ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ μ) *ᵥ (star V *ᵥ u)) := by
            rw [← Matrix.mulVec_mulVec u V (Matrix.diagonal (RCLike.ofReal ∘ μ) * star V),
              ← Matrix.mulVec_mulVec u (Matrix.diagonal (RCLike.ofReal ∘ μ)) (star V),
              Matrix.dotProduct_mulVec]
        _ = star w ⬝ᵥ Matrix.diagonal (RCLike.ofReal ∘ μ) *ᵥ w := by rw [hstar_w]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum, Pi.star_apply,
      Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul, Complex.ofReal_re]
  have hA_low : C_ell⁻¹ * (star v ⬝ᵥ H *ᵥ v).re ≤ (star v ⬝ᵥ Ht *ᵥ v).re := by
    rw [← hu_norm, ← hu_A, hw_norm, hw_A, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμ_bd j).1 (sq_nonneg _)
  have hA_high : (star v ⬝ᵥ Ht *ᵥ v).re ≤ C_ell * (star v ⬝ᵥ H *ᵥ v).re := by
    rw [← hu_norm, ← hu_A, hw_norm, hw_A, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμ_bd j).2 (sq_nonneg _)
  constructor
  · calc (c₀ * C_ell⁻¹) * (star v ⬝ᵥ v).re
        = C_ell⁻¹ * (c₀ * (star v ⬝ᵥ v).re) := by ring
      _ ≤ C_ell⁻¹ * (star v ⬝ᵥ H *ᵥ v).re :=
          mul_le_mul_of_nonneg_left (hH_ell v).1 (inv_nonneg.mpr hCell_pos.le)
      _ ≤ (star v ⬝ᵥ Ht *ᵥ v).re := hA_low
  · calc (star v ⬝ᵥ Ht *ᵥ v).re
        ≤ C_ell * (star v ⬝ᵥ H *ᵥ v).re := hA_high
      _ ≤ C_ell * (C₀ * (star v ⬝ᵥ v).re) :=
          mul_le_mul_of_nonneg_left (hH_ell v).2 hCell_pos.le
      _ = (C₀ * C_ell) * (star v ⬝ᵥ v).re := by ring

/-- **Coercivity of `Δ_{τ₂} Q₂(0)` in terms of the Calabi third-order quantity `S`**
(used in `YauThirdOrder` to obtain the `C³` bound via `S + B * Q`). -/
theorem laplaceBeltrami_kahlerTrace_ge_coercive {n : ℕ} {W : Opens (Fin n → ℂ)} {w₀ : W}
    (hw₀ : w₀.1 = 0) {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    {C_ell C_geom B_F : ℝ} (hCell_ge1 : 1 ≤ C_ell)
    (hlam_bd : ∀ j, C_ell⁻¹ ≤ lam j ∧ lam j ≤ C_ell)
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hH_d2 : ∀ a b, ‖iteratedFDeriv ℝ 2 (fun w ↦ extZero (hermMat σ₂) w a b) 0‖ ≤ C_geom)
    {F₂ : (Fin n → ℂ) → ℝ} (hF₂_cd : ContDiffAt ℝ 2 F₂ 0)
    (hF₂_d2 : ‖iteratedFDeriv ℝ 2 F₂ 0‖ ≤ B_F)
    (hMA_W : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re) :
    let _ := kahlerRiemannianBundle hτ₂
    let _ := kahlerSmoothRiemannianBundle hτ₂
    let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let Q₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨kahlerTrace hσ₂ τ₂, contMDiff_kahlerTrace hσ₂ τ₂⟩
    4 * C_ell⁻¹ * (∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
        (lam p)⁻¹ * (lam r)⁻¹ * (lam s)⁻¹ *
          ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) -
      (4 * (n : ℝ) * B_F + 4 * (n : ℝ) ^ 2 * (1 + C_ell ^ 2) * C_geom) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ) Q₂ w₀ := by
  let _ := kahlerRiemannianBundle hτ₂
  let _ := kahlerSmoothRiemannianBundle hτ₂
  let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let Q₂ : C^∞⟮𝓘(ℝ, Fin n → ℂ), W; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨kahlerTrace hσ₂ τ₂, contMDiff_kahlerTrace hσ₂ τ₂⟩
  dsimp only
  rw [laplaceBeltrami_kahlerTrace_at_normal hw₀ hσ₂ hτ₂ hlam_pos hH0 hHt0 hdelH hdelBarH hMA_W]
  have hCell_pos : 0 < C_ell := lt_of_lt_of_le zero_lt_one hCell_ge1
  have hF_bd (p : Fin n) :
      -B_F ≤ (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re := by
    have hcdC : ContDiffAt ℝ 2 (fun u ↦ (F₂ u : ℂ)) 0 :=
      (Complex.ofRealCLM.contDiff (n := (2 : ℕ∞ω))).contDiffAt.comp 0 hF₂_cd
    have h1 : ‖wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p‖ ≤ B_F := by
      calc ‖wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p‖
          ≤ ‖iteratedFDeriv ℝ 1 (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0‖ :=
            norm_wirtDelBar_le (contDiffAt_wirtDel (k := 1) hcdC p) p
        _ ≤ ‖iteratedFDeriv ℝ 2 (fun u ↦ (F₂ u : ℂ)) 0‖ :=
            norm_iteratedFDeriv_wirtDel_le (k := 1) hcdC p
        _ ≤ ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ 2 F₂ 0‖ :=
            Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hF₂_cd le_rfl
        _ ≤ 1 * B_F := mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
              simp) hF₂_d2 (norm_nonneg _) zero_le_one
        _ = B_F := one_mul _
    exact (neg_le_neg (Complex.abs_re_le_norm _ |>.trans h1)).trans (neg_abs_le _)
  have hH_bd (p r : Fin n) :
      -(1 + C_ell ^ 2) * C_geom ≤
        (1 - lam r * (lam p)⁻¹) *
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
    have hcdH : ContDiffAt ℝ 2 (fun u ↦ extZero (hermMat σ₂) u r r) 0 := by
      rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ r r).of_le (by simp)
    have h1 : ‖wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p‖ ≤
        C_geom :=
      (norm_wirtDelBar_le (contDiffAt_wirtDel (k := 1) hcdH p) p).trans
        ((norm_iteratedFDeriv_wirtDel_le (k := 1) hcdH p).trans (hH_d2 r r))
    have h2 : |(wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re| ≤
        C_geom := (Complex.abs_re_le_norm _).trans h1
    have hcoef : |1 - lam r * (lam p)⁻¹| ≤ 1 + C_ell ^ 2 := by
      have hp_inv : (lam p)⁻¹ ≤ C_ell := by
        rw [inv_le_comm₀ (hlam_pos p) hCell_pos]; exact (hlam_bd p).1
      have hrp : lam r * (lam p)⁻¹ ≤ C_ell ^ 2 := by
        rw [sq]; exact mul_le_mul (hlam_bd r).2 hp_inv (inv_nonneg.mpr (hlam_pos p).le) hCell_pos.le
      have hnn : 0 ≤ lam r * (lam p)⁻¹ := by have := hlam_pos r; have := hlam_pos p; positivity
      rw [abs_le]; constructor <;> linarith
    have habs : |(1 - lam r * (lam p)⁻¹) *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re| ≤
        (1 + C_ell ^ 2) * C_geom := by
      rw [abs_mul]; exact mul_le_mul hcoef h2 (abs_nonneg _) (by positivity)
    linarith [neg_abs_le ((1 - lam r * (lam p)⁻¹) *
      (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re)]
  have hS_ge :
      C_ell⁻¹ * (∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (lam p)⁻¹ * (lam r)⁻¹ * (lam s)⁻¹ *
            ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) ≤
        ∑ p : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (lam r)⁻¹ * (lam s)⁻¹ * ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    have hinv_p : C_ell⁻¹ * (lam p)⁻¹ ≤ 1 := by
      have hp_inv : (lam p)⁻¹ ≤ C_ell := by
        rw [inv_le_comm₀ (hlam_pos p) hCell_pos]; exact (hlam_bd p).1
      calc C_ell⁻¹ * (lam p)⁻¹ ≤ C_ell⁻¹ * C_ell :=
            mul_le_mul_of_nonneg_left hp_inv (inv_nonneg.mpr hCell_pos.le)
        _ = 1 := inv_mul_cancel₀ hCell_pos.ne'
    have hfac_nn : 0 ≤ (lam r)⁻¹ * (lam s)⁻¹ *
        ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2 := by
      have := hlam_pos r; have := hlam_pos s; positivity
    calc C_ell⁻¹ * ((lam p)⁻¹ * (lam r)⁻¹ * (lam s)⁻¹ *
            ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2)
        = (C_ell⁻¹ * (lam p)⁻¹) * ((lam r)⁻¹ * (lam s)⁻¹ *
            ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) := by ring
      _ ≤ 1 * ((lam r)⁻¹ * (lam s)⁻¹ *
            ‖wirtDel (fun u ↦ extZero (hermMat τ₂) u r s) 0 p‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hinv_p hfac_nn
      _ = _ := one_mul _
  have hsumF : -((n : ℝ) * B_F) ≤
      ∑ p : Fin n, (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re := by
    calc -((n : ℝ) * B_F) = ∑ _p : Fin n, (-B_F) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ ↦ hF_bd p
  have hsumH : -((n : ℝ) ^ 2 * (1 + C_ell ^ 2) * C_geom) ≤
      ∑ p : Fin n, ∑ r : Fin n, (1 - lam r * (lam p)⁻¹) *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
    calc -((n : ℝ) ^ 2 * (1 + C_ell ^ 2) * C_geom)
        = ∑ _p : Fin n, ∑ _r : Fin n, (-(1 + C_ell ^ 2) * C_geom) := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun r _ ↦ hH_bd p r
  linarith

end EigenvalueAndEllipticityBounds

/-! ### Part 2: Yau's global `C²` a priori estimate -/

section YauSecondOrderEstimate

/-- Normal-coordinate bound at a maximum point of `log Q - A φ`: extracts the uniform upper
bound on `kahlerTrace hσ₂ τ₂ w₀` from `Δ_{τ₂} (log Q₂) - A Δ_{τ₂} φ ≤ 0`. -/
private lemma yau_c2_at_max_point {n : ℕ} (hn_pos : 1 ≤ n)
    {W : Opens (Fin n → ℂ)} {w₀ : W} (hw₀ : w₀.1 = 0)
    {σ₂ τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W}
    (hσ₂ : σ₂.IsKahlerForm (Fin n → ℂ)) (hτ₂ : τ₂.IsKahlerForm (Fin n → ℂ))
    {lam : Fin n → ℝ} (hlam_pos : ∀ j, 0 < lam j)
    (hH0 : hermMat σ₂ w₀ = 1)
    (hHt0 : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)))
    (hdelH : ∀ a b c, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    (hdelBarH : ∀ a b c, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0)
    {F₂ : (Fin n → ℂ) → ℝ} (hF₂_cd : ContDiffAt ℝ 2 F₂ 0)
    (hMA_W : ∀ w : W, (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re)
    {C_geom B_F M_F : ℝ} (hCgeom_pos : 0 < C_geom) (hBF_nn : 0 ≤ B_F) (hMF_nn : 0 ≤ M_F)
    (hH_d2 : ∀ a b, ‖iteratedFDeriv ℝ 2 (fun w ↦ extZero (hermMat σ₂) w a b) 0‖ ≤ C_geom)
    (hF_d2 : ‖iteratedFDeriv ℝ 2 F₂ 0‖ ≤ B_F)
    (hF0_bd : |F₂ 0| ≤ M_F)
    (hlap_le :
      let _ := kahlerRiemannianBundle hτ₂
      let _ := kahlerSmoothRiemannianBundle hτ₂
      let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
      let A : ℝ := 2 * C_geom + 1
      let S_inv : ℝ := ∑ p : Fin n, (lam p)⁻¹
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ)
        (fun w : W ↦ Real.log (kahlerTrace hσ₂ τ₂ w)) w₀ -
        A * (2 * (n : ℝ) - 2 * S_inv) ≤ 0) :
    let A : ℝ := 2 * C_geom + 1
    let C_inv : ℝ := Real.exp M_F * (2 * (n : ℝ) * B_F + 2 * (n : ℝ) ^ 2 * C_geom) + A * (n : ℝ)
    kahlerTrace hσ₂ τ₂ w₀ ≤ (n : ℝ) * Real.exp M_F * C_inv ^ (n - 1) := by
  dsimp only
  let A : ℝ := 2 * C_geom + 1
  let S_inv : ℝ := ∑ p : Fin n, (lam p)⁻¹
  let C_inv : ℝ := Real.exp M_F * (2 * (n : ℝ) * B_F + 2 * (n : ℝ) ^ 2 * C_geom) + A * (n : ℝ)
  have hQ0_pos : 0 < kahlerTrace hσ₂ τ₂ w₀ :=
    kahlerTrace_pos_of_isKahler hn_pos (Module.finrank_fin_fun ℂ) hσ₂ hτ₂ w₀
  have hQ0_sum : kahlerTrace hσ₂ τ₂ w₀ = ∑ a : Fin n, lam a := by
    have hc := kahlerTrace_eq_trace_inv_hermMat_mul hσ₂ hτ₂.invariant w₀
    have h1inv : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [hH0, h1inv, Matrix.one_mul, hHt0, Matrix.trace_diagonal] at hc
    have hre := congrArg Complex.re hc
    simpa [Complex.re_sum] using hre
  have hlap_logQ_ge := laplaceBeltrami_log_kahlerTrace_ge_at_normal hn_pos hw₀ hσ₂ hτ₂ hlam_pos
    hH0 hHt0 hdelH hdelBarH hMA_W
  dsimp only at hlap_logQ_ge hlap_le
  have hF_sum_ge : -((n : ℝ) * B_F) ≤
      ∑ p : Fin n, (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re := by
    calc -((n : ℝ) * B_F) = ∑ _p : Fin n, (-B_F) := by simp
      _ ≤ _ := Finset.sum_le_sum fun p _ ↦ by
          have hcdC : ContDiffAt ℝ 2 (fun u ↦ (F₂ u : ℂ)) 0 :=
            (Complex.ofRealCLM.contDiff (n := (2 : ℕ∞ω))).contDiffAt.comp 0 hF₂_cd
          have h1 : ‖wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p‖ ≤ B_F :=
            (norm_wirtDelBar_le (contDiffAt_wirtDel (k := 1) hcdC p) p).trans
              ((norm_iteratedFDeriv_wirtDel_le (k := 1) hcdC p).trans
                ((Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hF₂_cd le_rfl).trans
                  (by
                    have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
                      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
                    calc ‖Complex.ofRealCLM‖ * ‖iteratedFDeriv ℝ 2 F₂ 0‖
                        ≤ 1 * B_F := mul_le_mul hnorm hF_d2 (norm_nonneg _) zero_le_one
                      _ = B_F := one_mul _)))
          exact (neg_le_neg ((Complex.abs_re_le_norm _).trans h1)).trans (neg_abs_le _)
  have hH_sum_ge :
      -(C_geom * ((n : ℝ) ^ 2 * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ + S_inv)) ≤
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
          ∑ p : Fin n, ∑ r : Fin n,
            (1 - lam r * (lam p)⁻¹) *
              (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re := by
    rw [Finset.mul_sum]
    have hpt (p r : Fin n) :
        -(C_geom * ((kahlerTrace hσ₂ τ₂ w₀)⁻¹ +
            lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹)) ≤
          (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * ((1 - lam r * (lam p)⁻¹) *
            (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re) := by
      have hcdH : ContDiffAt ℝ 2 (fun u ↦ extZero (hermMat σ₂) u r r) 0 := by
        rw [← hw₀]; exact (contDiffAt_extZero_hermMat_entry σ₂ w₀ r r).of_le (by simp)
      have h1 : |(wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re| ≤
          C_geom :=
        (Complex.abs_re_le_norm _).trans
          ((norm_wirtDelBar_le (contDiffAt_wirtDel (k := 1) hcdH p) p).trans
            ((norm_iteratedFDeriv_wirtDel_le (k := 1) hcdH p).trans (hH_d2 r r)))
      have hcoef : |(kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (1 - lam r * (lam p)⁻¹)| ≤
          (kahlerTrace hσ₂ τ₂ w₀)⁻¹ + lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹ := by
        have hqnn : 0 ≤ (kahlerTrace hσ₂ τ₂ w₀)⁻¹ := inv_nonneg.mpr hQ0_pos.le
        have hrpnn : 0 ≤ lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹ := by
          have := hlam_pos r; have := hlam_pos p; positivity
        rw [abs_le]; constructor <;> nlinarith
      have habs :
          |((kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (1 - lam r * (lam p)⁻¹)) *
            (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re| ≤
          ((kahlerTrace hσ₂ τ₂ w₀)⁻¹ + lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹) *
            C_geom := by
        rw [abs_mul]; exact mul_le_mul hcoef h1 (abs_nonneg _) (by
          have := hlam_pos r; have := hlam_pos p; positivity)
      have hneg := neg_abs_le (((kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (1 - lam r * (lam p)⁻¹)) *
        (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re)
      nlinarith
    calc -(C_geom * ((n : ℝ) ^ 2 * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ + S_inv))
        = ∑ p : Fin n, ∑ r : Fin n,
            -(C_geom * ((kahlerTrace hσ₂ τ₂ w₀)⁻¹ +
              lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹)) := by
            simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
            congr 1; congr 1
            have hsum_r (p : Fin n) :
                ∑ r : Fin n, lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹ = (lam p)⁻¹ := by
              have heq : ∑ r : Fin n, lam r * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹ =
                  (∑ r : Fin n, lam r) * ((kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (lam p)⁻¹) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
              rw [heq, ← hQ0_sum, ← mul_assoc, mul_inv_cancel₀ hQ0_pos.ne', one_mul]
            simp only [hsum_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, S_inv]
            ring
      _ ≤ ∑ p : Fin n, ∑ r : Fin n,
            (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * ((1 - lam r * (lam p)⁻¹) *
              (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re) :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun r _ ↦ hpt p r
      _ = ∑ p : Fin n, (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * ∑ r : Fin n,
            (1 - lam r * (lam p)⁻¹) *
              (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re :=
          Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
  have hdet_eq : ∏ j : Fin n, lam j = Real.exp (F₂ 0) := by
    have h1 := hMA_W w₀
    rw [hHt0, hH0, Matrix.det_diagonal, Matrix.det_one, Complex.one_re, mul_one,
      ← Complex.ofReal_prod, Complex.ofReal_re, hw₀] at h1
    exact h1
  have hQ0_inv_le : (kahlerTrace hσ₂ τ₂ w₀)⁻¹ ≤ Real.exp M_F := by
    have hQ0_ge : Real.exp (-M_F) ≤ kahlerTrace hσ₂ τ₂ w₀ := by
      by_cases hge1 : 1 ≤ kahlerTrace hσ₂ τ₂ w₀
      · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hMF_nn)).trans hge1
      · have hlt1 : kahlerTrace hσ₂ τ₂ w₀ ≤ 1 := le_of_not_ge hge1
        have hlam_le (j : Fin n) : lam j ≤ kahlerTrace hσ₂ τ₂ w₀ := by
          rw [hQ0_sum]
          exact Finset.single_le_sum (fun i _ ↦ (hlam_pos i).le) (Finset.mem_univ j)
        have hprod_le : ∏ j : Fin n, lam j ≤ kahlerTrace hσ₂ τ₂ w₀ := by
          calc ∏ j : Fin n, lam j
              ≤ ∏ _j : Fin n, kahlerTrace hσ₂ τ₂ w₀ :=
                Finset.prod_le_prod₀ (fun j _ ↦ (hlam_pos j).le) (fun j _ ↦ hlam_le j)
            _ = kahlerTrace hσ₂ τ₂ w₀ ^ n := by simp
            _ ≤ kahlerTrace hσ₂ τ₂ w₀ ^ 1 :=
                pow_le_pow_of_le_one hQ0_pos.le hlt1 hn_pos
            _ = kahlerTrace hσ₂ τ₂ w₀ := pow_one _
        have hexp_le : Real.exp (-M_F) ≤ Real.exp (F₂ 0) :=
          Real.exp_le_exp.mpr (by linarith [(abs_le.mp hF0_bd).1])
        linarith
    rw [inv_le_iff_one_le_mul₀ hQ0_pos]
    have hm := mul_le_mul_of_nonneg_left hQ0_ge (Real.exp_pos M_F).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    linarith
  have hSinv_le : S_inv ≤ C_inv := by
    have hF_term : -4 * Real.exp M_F * ((n : ℝ) * B_F) ≤
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (4 * ∑ p : Fin n,
          (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re) := by
      have h1 : (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (-4 * ((n : ℝ) * B_F)) ≤
          (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (4 * ∑ p : Fin n,
            (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hQ0_pos.le)
      have h2 : -4 * Real.exp M_F * ((n : ℝ) * B_F) ≤
          (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (-4 * ((n : ℝ) * B_F)) := by
        have hnn : 0 ≤ 4 * ((n : ℝ) * B_F) := by positivity
        have hm := mul_le_mul_of_nonneg_right hQ0_inv_le hnn
        linarith
      linarith
    have hH_term : -4 * C_geom * ((n : ℝ) ^ 2 * Real.exp M_F + S_inv) ≤
        (kahlerTrace hσ₂ τ₂ w₀)⁻¹ * (4 * ∑ p : Fin n, ∑ r : Fin n,
          (1 - lam r * (lam p)⁻¹) *
            (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re) := by
      have h1 : (n : ℝ) ^ 2 * (kahlerTrace hσ₂ τ₂ w₀)⁻¹ ≤ (n : ℝ) ^ 2 * Real.exp M_F :=
        mul_le_mul_of_nonneg_left hQ0_inv_le (sq_nonneg _)
      nlinarith [hH_sum_ge]
    have hcomb : -4 * Real.exp M_F * ((n : ℝ) * B_F) -
        4 * C_geom * ((n : ℝ) ^ 2 * Real.exp M_F + S_inv) + 2 * A * S_inv - 2 * A * (n : ℝ) ≤
        0 := by
      have hlap_logQ_ge' :
          (kahlerTrace hσ₂ τ₂ w₀)⁻¹ *
            (4 * ∑ p, (wirtDelBar (fun w ↦ wirtDel (fun u ↦ (F₂ u : ℂ)) w p) 0 p).re +
              4 * ∑ p, ∑ r, (1 - lam r * (lam p)⁻¹) *
                (wirtDelBar (fun w ↦ wirtDel (fun u ↦ extZero (hermMat σ₂) u r r) w p) 0 p).re) ≤
          let _ := kahlerRiemannianBundle hτ₂
          let _ := kahlerSmoothRiemannianBundle hτ₂
          let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
          TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ)
            (fun w : W ↦ Real.log (kahlerTrace hσ₂ τ₂ w)) w₀ := hlap_logQ_ge
      dsimp only at hlap_logQ_ge'
      change _ - A * (2 * (n : ℝ) - 2 * S_inv) ≤ 0 at hlap_le
      nlinarith [hlap_logQ_ge', hlap_le, hF_term, hH_term]
    dsimp only [C_inv, A] at hcomb ⊢
    nlinarith
  rw [hQ0_sum]
  have hlam_le (j : Fin n) : lam j ≤ Real.exp M_F * C_inv ^ (n - 1) := by
    have hprod_erase : ∏ k ∈ Finset.univ.erase j, (lam k)⁻¹ ≤ C_inv ^ (n - 1) := by
      calc ∏ k ∈ Finset.univ.erase j, (lam k)⁻¹
          ≤ ∏ _k ∈ Finset.univ.erase j, C_inv :=
            Finset.prod_le_prod₀ (fun k _ ↦ inv_nonneg.mpr (hlam_pos k).le) (fun k _ ↦
              (Finset.single_le_sum (f := fun i ↦ (lam i)⁻¹)
                (fun i _ ↦ inv_nonneg.mpr (hlam_pos i).le) (Finset.mem_univ k)).trans hSinv_le)
        _ = C_inv ^ (Finset.univ.erase j).card := Finset.prod_const C_inv
        _ = C_inv ^ (n - 1) := by simp [Finset.card_erase_of_mem]
    have hlam_id : lam j = (∏ k : Fin n, lam k) * ∏ k ∈ Finset.univ.erase j, (lam k)⁻¹ := by
      rw [← Finset.mul_prod_erase Finset.univ lam (Finset.mem_univ j), mul_assoc,
        ← Finset.prod_mul_distrib]
      have h1 : ∏ k ∈ Finset.univ.erase j, (lam k * (lam k)⁻¹) = 1 :=
        Finset.prod_eq_one fun k _ ↦ mul_inv_cancel₀ (hlam_pos k).ne'
      rw [h1, mul_one]
    rw [hlam_id, hdet_eq]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans hF0_bd)) hprod_erase
      (Finset.prod_nonneg fun k _ ↦ inv_nonneg.mpr (hlam_pos k).le) (Real.exp_pos _).le
  calc ∑ j : Fin n, lam j
      ≤ ∑ _j : Fin n, (Real.exp M_F * C_inv ^ (n - 1)) :=
        Finset.sum_le_sum fun j _ ↦ hlam_le j
    _ = (n : ℝ) * Real.exp M_F * C_inv ^ (n - 1) := by simp; ring

/-- **Yau's `C²` a priori estimate** (Yau 1978): on a compact connected Hausdorff complex
`n`-manifold (`n ≥ 1`), there exist constants `C_Q > 0` and `C_ell ≥ 1` depending only on
`(cov, σ, c₀, C₀, C_H, M_F, C_F)` such that every smooth Kähler solution `τ = σ + i∂∂̄ φ` of
`(τ.wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x` with `|F| ≤ M_F` and cover `C³` norm
`≤ C_F` satisfies:
1. `kahlerTrace hσ τ x ≤ C_Q` for all `x : M`;
2. two-sided uniform ellipticity `(c₀ * C_ell⁻¹) I ≤ hermMat (cov.pullbackForm τ i) z ≤
   (C₀ * C_ell) I` on `‖z‖ ≤ 3/2` in every chart `i` of `cov`. -/
theorem yau_c2_bound {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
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
    ∃ C_Q : ℝ, 0 < C_Q ∧
      let C_ell : ℝ := max 1 (max C_Q (Real.exp M_F * C_Q ^ (n - 1)))
      ∀ (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯), (σ.perturbedForm φ).IsKahlerForm E →
        ∀ (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        (∀ x, |F x| ≤ M_F) →
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ∀ k ≤ 3, ‖iteratedFDeriv ℝ k
            (extZero (F := ℝ) (fun y : cov.dom i ↦ F (cov.chart i y))) z.1‖ ≤ C_F) →
        (∀ x, ((σ.perturbedForm φ).wedgePow n).1 x = Real.exp (F x) • (σ.wedgePow n).1 x) →
        (∀ x : M, kahlerTrace hσ (σ.perturbedForm φ) x ≤ C_Q) ∧
        (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ (3 : ℝ) / 2 →
          ∀ v : Fin n → ℂ,
            (c₀ * C_ell⁻¹) * (star v ⬝ᵥ v).re ≤
              (star v ⬝ᵥ (hermMat (cov.pullbackForm (σ.perturbedForm φ) i) z *ᵥ v)).re ∧
            (star v ⬝ᵥ (hermMat (cov.pullbackForm (σ.perturbedForm φ) i) z *ᵥ v)).re ≤
              (C₀ * C_ell) * (star v ⬝ᵥ v).re) := by
  classical
  obtain ⟨C_osc, hCosc_pos, hosc⟩ :=
    yau_c0_osc_bound hn_pos hn cov hσ hc₀ hC₀ (fun i z hz ↦ (hcov_bounds i z hz).1) hMF_nn
  obtain ⟨C_geom, C_fun, hCgeom_pos, hCfun_pos, hnormal⟩ :=
    PaperLib.exists_simultaneous_kahler_normal_coords cov hσ
      (by norm_num : (1 : ℝ) ≤ (3 : ℝ) / 2) (by norm_num : (3 : ℝ) / 2 ≤ 2) hc₀ hCH hcov_bounds
  let A : ℝ := 2 * C_geom + 1
  have hA_pos : 0 < A := by positivity
  let B_F : ℝ := C_fun * C_F
  have hBF_nn : 0 ≤ B_F := by positivity
  let C_inv : ℝ := Real.exp M_F * (2 * (n : ℝ) * B_F + 2 * (n : ℝ) ^ 2 * C_geom) + A * (n : ℝ)
  have hCinv_pos : 0 < C_inv := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  let C_Qx0 : ℝ := (n : ℝ) * Real.exp M_F * C_inv ^ (n - 1)
  have hCQx0_pos : 0 < C_Qx0 := by
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    positivity
  let C_Q : ℝ := C_Qx0 * Real.exp (A * C_osc)
  have hCQ_pos : 0 < C_Q := by positivity
  refine ⟨C_Q, hCQ_pos, fun φ hτ F hF_bd hF_c3 hMA ↦ ?_⟩
  let τ := σ.perturbedForm φ
  have hQ_le : ∀ x : M, kahlerTrace hσ τ x ≤ C_Q := by
    have hQ_pos (x : M) : 0 < kahlerTrace hσ τ x := kahlerTrace_pos_of_isKahler hn_pos hn hσ hτ x
    let logQ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ Real.log (kahlerTrace hσ τ x), fun x ↦
        (Real.contDiffAt_log.mpr (hQ_pos x).ne').contMDiffAt.comp x (contMDiff_kahlerTrace hσ τ x)⟩
    let G : M → ℝ := fun x ↦ logQ x - A * φ x
    have hG_cont : Continuous G :=
      logQ.contMDiff.continuous.sub (continuous_const.mul φ.contMDiff.continuous)
    obtain ⟨x₀, -, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hG_cont.continuousOn
    obtain ⟨W, w₀, Ψ, hΨ, lam, hw₀, hΨ_w₀, hlam_pos, hH0, hHt0, hdelH, hdelBarH, _, hH_c3,
      hfun_c3⟩ := hnormal x₀ τ hτ
    let hΨR := (hΨ.restrictScalars ℝ).contMDiff
    let σ₂ := SmoothForm.mpullback Ψ hΨR σ
    let τ₂ := SmoothForm.mpullback Ψ hΨR τ
    let hσ₂ := hσ.mpullback_of_isLocalDiffeomorph hΨ
    let hτ₂ := hτ.mpullback_of_isLocalDiffeomorph hΨ
    let F₂ : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun w : W ↦ F (Ψ w))
    have hF₂_cd : ContDiffAt ℝ 2 F₂ 0 := by
      rw [← hw₀]
      exact (contDiffAt_extZero_of_contMDiffAt (k := ∞)
        (F.contMDiff.comp hΨR w₀)).of_le (by simp)
    have hMA_W (w : W) :
        (hermMat τ₂ w).det.re = Real.exp (F₂ w.1) * (hermMat σ₂ w).det.re := by
      have h1 := det_hermMat_eq_exp_mul_det_of_wedgePow hσ.invariant hτ.invariant hMA hΨ w
      simpa [F₂, extZero_of_mem _ w.2] using h1
    let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
    let _ := kahlerRiemannianBundle hτ
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      Bundle.instIsContMDiffRiemannianBundle hτ.toContMDiffRiemannianMetric
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hlogQ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (logQ : M → ℝ) := logQ.contMDiff.of_le (by simp)
    have hφ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (φ : M → ℝ) := φ.contMDiff.of_le (by simp)
    have hAφ_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (A • (φ : M → ℝ)) := hφ_c2.const_smul A
    have hG_eq : G = (logQ : M → ℝ) - A • (φ : M → ℝ) := rfl
    have hG_lap_nonpos : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) G x₀ ≤ 0 :=
      TauCeti.Manifold.laplaceBeltrami_nonpos_of_isLocalMax (hlogQ_c2.sub hAφ_c2).contMDiffAt
        (hx₀_max.isLocalMax Filter.univ_mem)
    rw [hG_eq, TauCeti.Manifold.laplaceBeltrami_sub 𝓘(ℝ, E) hlogQ_c2 hAφ_c2 x₀,
      TauCeti.Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) A hφ_c2 x₀] at hG_lap_nonpos
    let S_inv : ℝ := ∑ p : Fin n, (lam p)⁻¹
    have hlap_φ : TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) φ x₀ = 2 * (n : ℝ) - 2 * S_inv := by
      have h1 := kahlerTrace_realIDelDelBar hτ φ x₀
      have hdd : realIDelDelBar E φ = τ - σ := by
        have hp : τ = σ + realIDelDelBar E φ := SmoothTwoForm.perturbedForm_def σ φ
        rw [hp, add_sub_cancel_left]
      have htr_σ : kahlerTrace hτ σ x₀ = S_inv := by
        rw [← hΨ_w₀, ← kahlerTrace_mpullback_holo hτ hσ.invariant hΨ w₀]
        have hc := kahlerTrace_eq_trace_inv_hermMat_mul hτ₂ hσ₂.invariant w₀
        rw [hH0, Matrix.mul_one, inv_hermMat_eq_diagonal_of_eq_diagonal hlam_pos hHt0,
          Matrix.trace_diagonal] at hc
        have hre := congrArg Complex.re hc
        simpa [S_inv, Complex.re_sum] using hre
      have htr_τ : kahlerTrace hτ τ x₀ = (n : ℝ) := kahlerTrace_self_eq_finrank hn hτ x₀
      rw [hdd, kahlerTrace_sub, htr_τ, htr_σ] at h1
      linarith
    have hlap_logQ_pull :
        TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E) logQ x₀ =
          (let _ := kahlerRiemannianBundle hτ₂
           let _ := kahlerSmoothRiemannianBundle hτ₂
           let _ : IsManifold 𝓘(ℝ, Fin n → ℂ) 2 W := IsManifold.of_le (m := 2) (n := ∞) (by simp)
           TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, Fin n → ℂ)
             (fun w : W ↦ Real.log (kahlerTrace hσ₂ τ₂ w)) w₀) := by
      rw [← hΨ_w₀, ← laplaceBeltrami_comp_holomorphic hτ hΨ logQ w₀]
      have hcomp_eq : (logQ.comp ⟨Ψ, hΨR⟩ : W → ℝ) = fun w ↦ Real.log (kahlerTrace hσ₂ τ₂ w) := by
        funext w
        change Real.log (kahlerTrace hσ τ (Ψ w)) = Real.log (kahlerTrace hσ₂ τ₂ w)
        rw [kahlerTrace_mpullback_holo hσ hτ.invariant hΨ w]
      dsimp only
      rw [hcomp_eq]
    rw [hlap_logQ_pull, hlap_φ] at hG_lap_nonpos
    have hQ0_eq : kahlerTrace hσ₂ τ₂ w₀ = kahlerTrace hσ τ x₀ := by
      rw [← hΨ_w₀]; exact kahlerTrace_mpullback_holo hσ hτ.invariant hΨ w₀
    have hF0_bd : |F₂ 0| ≤ M_F := by
      have h1 : F₂ 0 = F x₀ := by
        rw [← hw₀]; simp only [F₂, extZero_of_mem _ w₀.2, hΨ_w₀]
      rw [h1]; exact hF_bd x₀
    have hQ0_le : kahlerTrace hσ τ x₀ ≤ C_Qx0 := by
      rw [← hQ0_eq]
      exact yau_c2_at_max_point hn_pos hw₀ hσ₂ hτ₂ hlam_pos hH0 hHt0 hdelH hdelBarH hF₂_cd hMA_W
        hCgeom_pos hBF_nn hMF_nn (hH_c3 2 (by omega)) (hfun_c3 F C_F hCF_nn hF_c3 2 (by omega))
        hF0_bd hG_lap_nonpos
    intro x
    have hGx : Real.log (kahlerTrace hσ τ x) - A * φ x ≤
        Real.log (kahlerTrace hσ τ x₀) - A * φ x₀ := hx₀_max (mem_univ x)
    have hφ_diff : φ x - φ x₀ ≤ C_osc :=
      (le_abs_self _).trans (hosc φ hτ F (fun y ↦ hF_bd y) hMA x x₀)
    have hlog_le : Real.log (kahlerTrace hσ τ x) ≤ Real.log C_Q := by
      rw [show C_Q = C_Qx0 * Real.exp (A * C_osc) from rfl,
        Real.log_mul hCQx0_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hlog0 : Real.log (kahlerTrace hσ τ x₀) ≤ Real.log C_Qx0 :=
        Real.log_le_log (hQ_pos x₀) hQ0_le
      nlinarith
    exact (Real.log_le_log_iff (hQ_pos x) hCQ_pos).mp hlog_le
  refine ⟨hQ_le, fun i z hz ↦ ?_⟩
  have hH_pos : (hermMat (cov.pullbackForm σ i) z).PosDef :=
    hermMat_posDef (cov.pullbackForm_isKahler hσ i) z
  have hHt_pos : (hermMat (cov.pullbackForm τ i) z).PosDef :=
    hermMat_posDef (cov.pullbackForm_isKahler hτ i) z
  have htr : ((hermMat (cov.pullbackForm σ i) z)⁻¹ *
      hermMat (cov.pullbackForm τ i) z).trace.re ≤ C_Q := by
    have h1 := congrArg Complex.re
      (kahlerTrace_eq_trace_inv_hermMat_mul (cov.pullbackForm_isKahler hσ i)
        (cov.pullbackForm_isKahler hτ i).invariant z)
    have h2 : kahlerTrace (cov.pullbackForm_isKahler hσ i) (cov.pullbackForm τ i) z =
        kahlerTrace hσ τ (cov.chart i z) :=
      kahlerTrace_mpullback_holo hσ hτ.invariant (cov.chart_isLocalDiffeomorph i) z
    rw [← h1, Complex.ofReal_re, h2]
    exact hQ_le (cov.chart i z)
  have hdet : Real.exp (-M_F) * (hermMat (cov.pullbackForm σ i) z).det.re ≤
      (hermMat (cov.pullbackForm τ i) z).det.re := by
    have h1 : (hermMat (cov.pullbackForm τ i) z).det.re =
        Real.exp (F (cov.chart i z)) * (hermMat (cov.pullbackForm σ i) z).det.re :=
      det_hermMat_eq_exp_mul_det_of_wedgePow hσ.invariant hτ.invariant hMA
        (cov.chart_isLocalDiffeomorph i) z
    have hσ_nn : 0 ≤ (hermMat (cov.pullbackForm σ i) z).det.re :=
      (RCLike.pos_iff.mp hH_pos.det_pos).1.le
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hF_bd (cov.chart i z))).1])) hσ_nn
  exact hermMat_ellipticity_of_trace_le_and_det_ge hH_pos hHt_pos
    (hcov_bounds i z hz).1 htr hdet

end YauSecondOrderEstimate

end TauCeti

end
