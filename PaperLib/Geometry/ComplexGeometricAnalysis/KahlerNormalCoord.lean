/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerCover
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Simultaneous Quadratic Kähler Normal Coordinates

Given a `HolomorphicCover` of a compact Kähler manifold `(M, σ)` and any second Kähler form `τ`,
this file constructs simultaneous quadratic Kähler normal coordinates `Ψ : W → M` centered at any
point `x₀ ∈ M` such that at `0`: `H_{Ψ^* σ}(0) = I`, `H_{Ψ^* τ}(0) = diag(λ)`,
`∂ H_{Ψ^* σ}(0) = ∂̄ H_{Ψ^* σ}(0) = 0`, `Γ_{Ψ^* σ}(0) = 0`, and all derivatives up to order `3`
of `H_{Ψ^* σ}` and `f ∘ Ψ` at `0` satisfy uniform bounds independent of `x₀` and `τ`.
-/

public section

noncomputable section

open scoped ComplexOrder Manifold Topology ContDiff Matrix BigOperators TauCeti.ComplexManifold
open Manifold Set TopologicalSpace Filter Metric TauCeti

namespace PaperLib

/-! ## Simultaneous quadratic Kähler normal coordinates -/

section SimultaneousNormalCoords

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

private lemma norm_iteratedFDeriv_sum_le {n : ℕ} {ι F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Finset ι} {g : ι → (Fin n → ℂ) → F} {z : Fin n → ℂ} {k : ℕ}
    (hg : ∀ j ∈ s, ContDiffAt ℝ (k : ℕ) (g j) z) :
    ‖iteratedFDeriv ℝ k (fun w ↦ ∑ j ∈ s, g j w) z‖ ≤
      ∑ j ∈ s, ‖iteratedFDeriv ℝ k (g j) z‖ := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [iteratedFDeriv_const_of_ne hk]; simp
  | insert a s ha ih =>
    have hfun : (fun w ↦ ∑ j ∈ insert a s, g j w) =
        (g a) + (fun w ↦ ∑ j ∈ s, g j w) := by
      funext w; simp [Finset.sum_insert ha]
    have hsum_cd : ContDiffAt ℝ (k : ℕ) (fun w ↦ ∑ j ∈ s, g j w) z :=
      ContDiffAt.sum fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [hfun, iteratedFDeriv_add_apply (hg a (Finset.mem_insert_self a s)) hsum_cd,
      Finset.sum_insert ha]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)))

private lemma norm_iteratedFDeriv_clm_ge_two {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : (Fin n → ℂ) →L[ℝ] F) (z : Fin n → ℂ) {k : ℕ} (hk : 2 ≤ k) :
    ‖iteratedFDeriv ℝ k L z‖ = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 2 = (m + 1) + 1 from rfl, ← norm_iteratedFDeriv_fderiv]
  have hfd : fderiv ℝ (L : (Fin n → ℂ) → F) = fun _ ↦ L := funext fun x ↦ L.fderiv
  rw [hfd, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]; simp

private lemma norm_iteratedFDeriv_quad_monomial {n : ℕ} (p q : Fin n) :
    ‖iteratedFDeriv ℝ 1 (fun w : Fin n → ℂ ↦ w p * w q) 0‖ = 0 ∧
    ‖iteratedFDeriv ℝ 2 (fun w : Fin n → ℂ ↦ w p * w q) 0‖ ≤ 2 ∧
    ‖iteratedFDeriv ℝ 3 (fun w : Fin n → ℂ ↦ w p * w q) 0‖ = 0 := by
  let Lp : (Fin n → ℂ) →L[ℝ] ℂ :=
    (LinearMap.proj (R := ℂ) p).toContinuousLinearMap.restrictScalars ℝ
  let Lq : (Fin n → ℂ) →L[ℝ] ℂ :=
    (LinearMap.proj (R := ℂ) q).toContinuousLinearMap.restrictScalars ℝ
  have hLp_norm : ‖Lp‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    simpa [Lp] using norm_le_pi_norm w p
  have hLq_norm : ‖Lq‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    simpa [Lq] using norm_le_pi_norm w q
  have h0p : ‖iteratedFDeriv ℝ 0 Lp 0‖ = 0 := by simp [norm_iteratedFDeriv_zero, Lp]
  have h0q : ‖iteratedFDeriv ℝ 0 Lq 0‖ = 0 := by simp [norm_iteratedFDeriv_zero, Lq]
  have h1p : ‖iteratedFDeriv ℝ 1 Lp 0‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one, Lp.fderiv]; exact hLp_norm
  have h1q : ‖iteratedFDeriv ℝ 1 Lq 0‖ ≤ 1 := by
    rw [norm_iteratedFDeriv_one, Lq.fderiv]; exact hLq_norm
  have h2p : ‖iteratedFDeriv ℝ 2 Lp 0‖ = 0 := norm_iteratedFDeriv_clm_ge_two Lp 0 le_rfl
  have h2q : ‖iteratedFDeriv ℝ 2 Lq 0‖ = 0 := norm_iteratedFDeriv_clm_ge_two Lq 0 le_rfl
  have h3p : ‖iteratedFDeriv ℝ 3 Lp 0‖ = 0 := norm_iteratedFDeriv_clm_ge_two Lp 0 (by omega)
  have h3q : ‖iteratedFDeriv ℝ 3 Lq 0‖ = 0 := norm_iteratedFDeriv_clm_ge_two Lq 0 (by omega)
  have hb (k : ℕ) := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (∞ : ℕ∞ω))
    Lp.contDiff Lq.contDiff 0 (n := k) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hb 1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_zero,
      h0p, h0q, zero_mul, mul_zero, add_zero] at h1
    exact le_antisymm h1 (norm_nonneg _)
  · have h2 := hb 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0p, h0q, h2p, h2q, mul_zero, add_zero] at h2
    calc ‖iteratedFDeriv ℝ 2 (fun w : Fin n → ℂ ↦ w p * w q) 0‖
        ≤ (Nat.choose 2 1 : ℝ) * ‖iteratedFDeriv ℝ 1 Lp 0‖ * ‖iteratedFDeriv ℝ 1 Lq 0‖ := h2
      _ ≤ 2 * 1 * 1 := by
          have : (Nat.choose 2 1 : ℝ) = 2 := by norm_num
          rw [this]; gcongr
      _ = 2 := by norm_num
  · have h3 := hb 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      h0p, h0q, h2p, h2q, h3p, h3q, zero_mul, mul_zero, add_zero] at h3
    exact le_antisymm h3 (norm_nonneg _)

/-- Simultaneous Hermitian congruence: given positive-definite Hermitian matrices `H, H̃` with
`c₀ I ≤ H`, there exists an invertible matrix `L` with `Lᴴ H L = 1`, `Lᴴ H̃ L = diag(lam)`
(`lam j > 0`), and `‖L *ᵥ v‖ ≤ √(n / c₀) * ‖v‖` (hence `‖L i j‖ ≤ √(1 / c₀)`). -/
private lemma exists_simultaneous_diagonalizer {n : ℕ} {H Htilde : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.PosDef) (hHt : Htilde.PosDef) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlower : ∀ v : Fin n → ℂ, c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (H *ᵥ v)).re) :
    ∃ (L : Matrix (Fin n) (Fin n) ℂ) (lam : Fin n → ℝ),
      (∀ j, 0 < lam j) ∧
      Lᴴ * H * L = 1 ∧
      Lᴴ * Htilde * L = Matrix.diagonal (fun j ↦ (lam j : ℂ)) ∧
      (∀ v : Fin n → ℂ, ‖L *ᵥ v‖ ≤ Real.sqrt ((n : ℝ) / c₀) * ‖v‖) ∧
      (∀ i j : Fin n, ‖L i j‖ ≤ Real.sqrt (c₀⁻¹)) := by
  have hHh : H.IsHermitian := hH.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := hHh.eigenvectorUnitary
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin n) ℂ := hHh.eigenvectorUnitary.2
  have hU_star_mul : star U * U = 1 := Unitary.star_mul_self_of_mem hU_mem
  have hU_mul_star : U * star U = 1 := Unitary.mul_star_self_of_mem hU_mem
  let μ : Fin n → ℝ := hHh.eigenvalues
  have hμ_pos (j : Fin n) : 0 < μ j := hH.eigenvalues_pos j
  have hμ_ge (j : Fin n) : c₀ ≤ μ j := by
    let u : Fin n → ℂ := (hHh.eigenvectorBasis j : Fin n → ℂ)
    have hu1 : (star u ⬝ᵥ u).re = 1 := by
      have h1 : star u ⬝ᵥ u = 1 := by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          orthonormal_iff_ite.mp hHh.eigenvectorBasis.orthonormal j j]
        simp
      rw [h1, Complex.one_re]
    have hlow := hlower u
    rw [hu1, mul_one, hHh.mulVec_eigenvectorBasis j, dotProduct_smul,
      show star u ⬝ᵥ u = 1 from by
        rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
          orthonormal_iff_ite.mp hHh.eigenvectorBasis.orthonormal j j]; simp] at hlow
    simpa [Complex.real_smul] using hlow
  let Dinv : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun j ↦ ((Real.sqrt (μ j))⁻¹ : ℂ))
  let S : Matrix (Fin n) (Fin n) ℂ := U * Dinv * star U
  have hDinv_star : star Dinv = Dinv := by
    ext i j
    simp only [Dinv, Matrix.star_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have hS_star : star S = S := by
    simp only [S, star_mul, star_star, hDinv_star, Matrix.mul_assoc]
  have hS_H_S : Sᴴ * H * S = 1 := by
    have hspec := hHh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change H = U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U at hspec
    change star S * H * S = 1
    rw [hS_star]
    conv_lhs => enter [1, 2]; rw [hspec]
    have h1 : S * (U * Matrix.diagonal (RCLike.ofReal ∘ μ) * star U) * S =
        U * (Dinv * Matrix.diagonal (RCLike.ofReal ∘ μ) * Dinv) * star U := by
      simp only [S, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hU_star_mul, Matrix.one_mul,
        ← Matrix.mul_assoc (star U) U, hU_star_mul, Matrix.one_mul]
    rw [h1, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hdiag1 : Matrix.diagonal
        (fun j : Fin n ↦ (((Real.sqrt (μ j))⁻¹ : ℂ) * (RCLike.ofReal ∘ μ) j) *
          ((Real.sqrt (μ j))⁻¹ : ℂ)) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← Matrix.diagonal_one]; congr 1; funext j
      simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      have hsq : (Real.sqrt (μ j) : ℂ) * (Real.sqrt (μ j) : ℂ) = (μ j : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_pos j).le]
      have hne : (Real.sqrt (μ j) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hμ_pos j)).ne'
      rw [← hsq]; field_simp [hne]
    rw [hdiag1, Matrix.mul_one, hU_mul_star]
  have hS_inj : Function.Injective S.mulVec := fun u v huv ↦ by
    have hmul : (Sᴴ * H * S) *ᵥ u = (Sᴴ * H * S) *ᵥ v := by
      simp only [← Matrix.mulVec_mulVec, huv]
    simpa [hS_H_S] using hmul
  let M_tilde : Matrix (Fin n) (Fin n) ℂ := Sᴴ * Htilde * S
  have hM_pd : M_tilde.PosDef := hHt.conjTranspose_mul_mul_same hS_inj
  let V : Matrix (Fin n) (Fin n) ℂ := hM_pd.isHermitian.eigenvectorUnitary
  have hV_mem : V ∈ Matrix.unitaryGroup (Fin n) ℂ := hM_pd.isHermitian.eigenvectorUnitary.2
  have hV_star_mul : star V * V = 1 := Unitary.star_mul_self_of_mem hV_mem
  have hV_mul_star : V * star V = 1 := Unitary.mul_star_self_of_mem hV_mem
  let L : Matrix (Fin n) (Fin n) ℂ := S * V
  let lam : Fin n → ℝ := hM_pd.isHermitian.eigenvalues
  have hL_H : Lᴴ * H * L = 1 := by
    change star (S * V) * H * (S * V) = 1
    rw [star_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (star S) H,
      ← Matrix.mul_assoc (star S * H) S]
    change star V * ((Sᴴ * H * S) * V) = 1
    rw [hS_H_S, Matrix.one_mul, hV_star_mul]
  have hL_Ht : Lᴴ * Htilde * L = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    have hspec := hM_pd.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hspec
    change M_tilde = V * Matrix.diagonal (RCLike.ofReal ∘ lam) * star V at hspec
    change star (S * V) * Htilde * (S * V) = _
    have hlhs : star (S * V) * Htilde * (S * V) = star V * M_tilde * V := by
      change star (S * V) * Htilde * (S * V) = star V * (star S * Htilde * S) * V
      simp only [star_mul, Matrix.mul_assoc]
    rw [hlhs, hspec]
    have h2 : star V * (V * Matrix.diagonal (RCLike.ofReal ∘ lam) * star V) * V =
        Matrix.diagonal (RCLike.ofReal ∘ lam) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star V) V, hV_star_mul, Matrix.one_mul, Matrix.mul_one]
    rw [h2]
    congr 1
  -- Bound `ℓ²` norm of `L *ᵥ v`: `‖L *ᵥ v‖₂² ≤ c₀⁻¹ * ‖v‖₂²`.
  have hdot_mulVec (A : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
      star (A *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (star A *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.star_apply, star_sum,
      star_mul', Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hL_l2 (v : Fin n → ℂ) : (star (L *ᵥ v) ⬝ᵥ (L *ᵥ v)).re ≤ c₀⁻¹ * (star v ⬝ᵥ v).re := by
    let w : Fin n → ℂ := star U *ᵥ (V *ᵥ v)
    have h1 : star (L *ᵥ v) ⬝ᵥ (L *ᵥ v) = star w ⬝ᵥ ((Dinv * Dinv) *ᵥ w) := by
      have hLv : L *ᵥ v = U *ᵥ (Dinv *ᵥ w) := by
        simp only [L, S, w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hLv, hdot_mulVec U, Matrix.mulVec_mulVec (Dinv *ᵥ w) (star U) U, hU_star_mul,
        Matrix.one_mulVec, hdot_mulVec Dinv, hDinv_star, Matrix.mulVec_mulVec w Dinv Dinv]
    have hw_l2 : (star w ⬝ᵥ w).re = (star v ⬝ᵥ v).re := by
      have heq : star w ⬝ᵥ w = star v ⬝ᵥ v := by
        simp only [w]
        rw [hdot_mulVec (star U), star_star, Matrix.mulVec_mulVec (V *ᵥ v) U (star U),
          hU_mul_star, Matrix.one_mulVec, hdot_mulVec V, Matrix.mulVec_mulVec v (star V) V,
          hV_star_mul, Matrix.one_mulVec]
      exact congrArg Complex.re heq
    rw [h1, ← hw_l2]
    change (star w ⬝ᵥ ((Dinv * Dinv) *ᵥ w)).re ≤ c₀⁻¹ * (star w ⬝ᵥ w).re
    have hDD : Dinv * Dinv = Matrix.diagonal (fun j ↦ ((μ j)⁻¹ : ℂ)) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext j
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hμ_pos j).le]
    rw [hDD]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hterm : (star (w j) * (((μ j)⁻¹ : ℂ) * w j)).re = (μ j)⁻¹ * ‖w j‖ ^ 2 := by
      have hcomm : star (w j) * (((μ j)⁻¹ : ℂ) * w j) = ((μ j)⁻¹ : ℝ) * (star (w j) * w j) := by
        simp [Complex.ofReal_inv]; ring
      rw [hcomm, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    have hwterm : (star (w j) * w j).re = ‖w j‖ ^ 2 := by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hterm, hwterm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc₀ (hμ_ge j)) (sq_nonneg _)
  have hre_sq (u : Fin n → ℂ) : (star u ⬝ᵥ u).re = ∑ k : Fin n, ‖u k‖ ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  refine ⟨L, lam, fun j ↦ hM_pd.eigenvalues_pos j, hL_H, hL_Ht, fun v ↦ ?_, fun i j ↦ ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have h1 : ‖(L *ᵥ v) k‖ ^ 2 ≤ (star (L *ᵥ v) ⬝ᵥ (L *ᵥ v)).re := by
      rw [hre_sq]
      exact Finset.single_le_sum (f := fun r ↦ ‖(L *ᵥ v) r‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
    have h2 : (star v ⬝ᵥ v).re ≤ (n : ℝ) * ‖v‖ ^ 2 := by
      rw [hre_sq]
      calc ∑ r : Fin n, ‖v r‖ ^ 2 ≤ ∑ _r : Fin n, ‖v‖ ^ 2 :=
            Finset.sum_le_sum fun r _ ↦ sq_le_sq' (by linarith [norm_nonneg (v r), norm_nonneg v])
              (norm_le_pi_norm v r)
        _ = (n : ℝ) * ‖v‖ ^ 2 := by simp
    have h3 : ‖(L *ᵥ v) k‖ ^ 2 ≤ ((n : ℝ) / c₀) * ‖v‖ ^ 2 := by
      calc ‖(L *ᵥ v) k‖ ^ 2 ≤ c₀⁻¹ * (star v ⬝ᵥ v).re := h1.trans (hL_l2 v)
        _ ≤ c₀⁻¹ * ((n : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((n : ℝ) / c₀) * ‖v‖ ^ 2 := by ring
    have h4 : ‖(L *ᵥ v) k‖ ^ 2 ≤ (Real.sqrt ((n : ℝ) / c₀) * ‖v‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt (by positivity)]
    exact le_of_sq_le_sq h4 (by positivity)
  · have hcol : (L *ᵥ stdReVec j) i = L i j := by
      simp [Matrix.mulVec, dotProduct, stdReVec_apply]
    have h1 : ‖L i j‖ ^ 2 ≤ (star (L *ᵥ stdReVec j) ⬝ᵥ (L *ᵥ stdReVec j)).re := by
      rw [← hcol, hre_sq]
      exact Finset.single_le_sum (f := fun r ↦ ‖(L *ᵥ stdReVec j) r‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have h2 : (star (stdReVec j) ⬝ᵥ stdReVec j).re = 1 := by
      simp [dotProduct_star_stdReVec]
    have h3 : ‖L i j‖ ^ 2 ≤ (Real.sqrt c₀⁻¹) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      simpa [h2] using h1.trans (hL_l2 (stdReVec j))
    nlinarith [norm_nonneg (L i j), Real.sqrt_nonneg c₀⁻¹]

/-- Uniform `C³` composition bound at `0` for the quadratic normal-coordinate map
`Φ(w) = z₀ + L w - (1/2) ∑_{p,q} (w_p w_q) L a_{·,p,q}`. -/
private lemma quad_map_comp_c3_bound {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (z₀ : Fin n → ℂ) (L : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → ℂ)
    {r M_L M_a D_Φ C_g : ℝ} (_hr_pos : 0 < r)
    (hML_pos : 0 < M_L) (hMa_nn : 0 ≤ M_a) (hDΦ_ge1 : 1 ≤ D_Φ)
    (hCg_nn : 0 ≤ C_g) (hML_le : M_L ≤ D_Φ) (hquad_le : (n : ℝ) ^ 2 * M_L * M_a ≤ D_Φ)
    (hL_op : ∀ v : Fin n → ℂ, ‖L *ᵥ v‖ ≤ M_L * ‖v‖)
    (ha_bd : ∀ k p q : Fin n, ‖a k p q‖ ≤ M_a)
    {Wset : Set (Fin n → ℂ)} (hW_open : IsOpen Wset) (h0_W : (0 : Fin n → ℂ) ∈ Wset)
    (hmaps : MapsTo
      (fun w : Fin n → ℂ ↦ z₀ + L *ᵥ w +
        ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • (-((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q)))
      Wset (Metric.ball (0 : Fin n → ℂ) r))
    (g : (Fin n → ℂ) → G)
    (hg_cd : ContDiffOn ℝ 3 g (Metric.ball (0 : Fin n → ℂ) r))
    (hg_bd : ∀ j ≤ 3, ‖iteratedFDeriv ℝ j g z₀‖ ≤ C_g) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (g ∘ fun w : Fin n → ℂ ↦ z₀ + L *ᵥ w +
      ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • (-((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q))) 0‖ ≤
      (6 * D_Φ ^ 3) * C_g := by
  let cVec : Fin n → Fin n → (Fin n → ℂ) := fun p q ↦ -((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q)
  let L_clmR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (Matrix.mulVecLin L).toContinuousLinearMap.restrictScalars ℝ
  have hLclmR_norm : ‖L_clmR‖ ≤ M_L :=
    ContinuousLinearMap.opNorm_le_bound _ hML_pos.le fun v ↦ hL_op v
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun w ↦ z₀ + L *ᵥ w + ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • cVec p q
  have hΦ_zero : Φ 0 = z₀ := by simp [Φ]
  have hΦ_cdR : ContDiff ℝ ∞ Φ := by
    refine (contDiff_const.add L_clmR.contDiff).add ?_
    exact ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦
      ((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) p).mul
        (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) q)).smul contDiff_const
  have hΦ_deriv_le (m : ℕ) (hm1 : 1 ≤ m) (hm3 : m ≤ 3) :
      ‖iteratedFDeriv ℝ m Φ 0‖ ≤ D_Φ ^ m := by
    let f₀ : (Fin n → ℂ) → (Fin n → ℂ) := fun _ ↦ z₀
    let f₁ : (Fin n → ℂ) → (Fin n → ℂ) := fun w ↦ L_clmR w
    let f₂ : (Fin n → ℂ) → (Fin n → ℂ) :=
      fun w ↦ ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • cVec p q
    have hsum_cd (j : ℕ) : ContDiffAt ℝ (j : ℕ) f₂ 0 :=
      ContDiffAt.sum fun p _ ↦ ContDiffAt.sum fun q _ ↦
        (((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) p).mul
          (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) q)).smul contDiff_const).contDiffAt
    have hΦ_split :
        ‖iteratedFDeriv ℝ m Φ 0‖ ≤
          ‖iteratedFDeriv ℝ m f₀ 0‖ + ‖iteratedFDeriv ℝ m f₁ 0‖ +
            ‖iteratedFDeriv ℝ m f₂ 0‖ := by
      have hfun : Φ = (f₀ + f₁) + f₂ := rfl
      have hf01 : ContDiffAt ℝ (m : ℕ) (f₀ + f₁) 0 :=
        ContDiffAt.add (f := f₀) (g := f₁) contDiffAt_const L_clmR.contDiff.contDiffAt
      rw [hfun, iteratedFDeriv_add_apply hf01 (hsum_cd m),
        iteratedFDeriv_add_apply (f := f₀) (g := f₁) contDiffAt_const L_clmR.contDiff.contDiffAt]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hconst0 : ‖iteratedFDeriv ℝ m f₀ 0‖ = 0 := by
      simp only [f₀, iteratedFDeriv_const_of_ne (by omega : m ≠ 0), Pi.zero_apply, norm_zero]
    have hcVec_norm (p q : Fin n) : ‖cVec p q‖ ≤ (2 : ℝ)⁻¹ * M_L * M_a := by
      change ‖-((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q)‖ ≤ _
      rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
      have ha_pi : ‖fun k : Fin n ↦ a k p q‖ ≤ M_a :=
        (pi_norm_le_iff_of_nonneg hMa_nn).mpr fun k ↦ ha_bd k p q
      calc (2 : ℝ)⁻¹ * ‖L *ᵥ fun k ↦ a k p q‖
          ≤ (2 : ℝ)⁻¹ * (M_L * ‖fun k ↦ a k p q‖) :=
            mul_le_mul_of_nonneg_left (hL_op _) (by positivity)
        _ ≤ (2 : ℝ)⁻¹ * (M_L * M_a) := by gcongr
        _ = (2 : ℝ)⁻¹ * M_L * M_a := by ring
    have hq_le (p q : Fin n) :
        ‖iteratedFDeriv ℝ m (fun w : Fin n → ℂ ↦ (w p * w q) • cVec p q) 0‖ ≤
          ‖cVec p q‖ * ‖iteratedFDeriv ℝ m (fun w : Fin n → ℂ ↦ w p * w q) 0‖ := by
      let S_clm : ℂ →L[ℝ] (Fin n → ℂ) :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (cVec p q)).restrictScalars ℝ
      have hS_norm : ‖S_clm‖ ≤ ‖cVec p q‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z ↦ by
          change ‖z • cVec p q‖ ≤ ‖cVec p q‖ * ‖z‖
          rw [norm_smul, mul_comm]
      have hcomp : (fun w : Fin n → ℂ ↦ (w p * w q) • cVec p q) =
          S_clm ∘ fun w : Fin n → ℂ ↦ w p * w q := rfl
      rw [hcomp]
      exact (S_clm.norm_iteratedFDeriv_comp_left
        (((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) p).mul
          (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) q)).contDiffAt.of_le le_top) le_rfl).trans
        (mul_le_mul_of_nonneg_right hS_norm (norm_nonneg _))
    have hsum_le :
        ‖iteratedFDeriv ℝ m f₂ 0‖ ≤
          ∑ p : Fin n, ∑ q : Fin n,
            ‖cVec p q‖ * ‖iteratedFDeriv ℝ m (fun w : Fin n → ℂ ↦ w p * w q) 0‖ := by
      refine (norm_iteratedFDeriv_sum_le fun p _ ↦
        ContDiffAt.sum fun q _ ↦
          (((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) p).mul
            (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) q)).smul contDiff_const).contDiffAt).trans ?_
      refine Finset.sum_le_sum fun p _ ↦ ?_
      refine (norm_iteratedFDeriv_sum_le fun q _ ↦
        (((contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) p).mul
          (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) q)).smul contDiff_const).contDiffAt).trans ?_
      exact Finset.sum_le_sum fun q _ ↦ hq_le p q
    interval_cases m
    · have hL1 : ‖iteratedFDeriv ℝ 1 f₁ 0‖ ≤ M_L := by
        change ‖iteratedFDeriv ℝ 1 (L_clmR : (Fin n → ℂ) → (Fin n → ℂ)) 0‖ ≤ M_L
        rw [norm_iteratedFDeriv_one, L_clmR.fderiv]; exact hLclmR_norm
      have hs0 : ∑ p : Fin n, ∑ q : Fin n,
          ‖cVec p q‖ * ‖iteratedFDeriv ℝ 1 (fun w : Fin n → ℂ ↦ w p * w q) 0‖ = 0 := by
        simp [fun p q ↦ (norm_iteratedFDeriv_quad_monomial p q).1]
      have hD1 : M_L ≤ D_Φ ^ 1 := by simpa using hML_le
      linarith
    · have hL2 : ‖iteratedFDeriv ℝ 2 f₁ 0‖ = 0 := norm_iteratedFDeriv_clm_ge_two L_clmR 0 le_rfl
      have hs2 : ∑ p : Fin n, ∑ q : Fin n,
          ‖cVec p q‖ * ‖iteratedFDeriv ℝ 2 (fun w : Fin n → ℂ ↦ w p * w q) 0‖ ≤
          (n : ℝ) ^ 2 * M_L * M_a := by
        calc ∑ p : Fin n, ∑ q : Fin n,
                ‖cVec p q‖ * ‖iteratedFDeriv ℝ 2 (fun w : Fin n → ℂ ↦ w p * w q) 0‖
            ≤ ∑ _p : Fin n, ∑ _q : Fin n, ((2 : ℝ)⁻¹ * M_L * M_a) * 2 :=
              Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
                mul_le_mul (hcVec_norm p q) (norm_iteratedFDeriv_quad_monomial p q).2.1
                  (norm_nonneg _) (by positivity)
          _ = (n : ℝ) ^ 2 * M_L * M_a := by simp; ring
      have hD2 : (n : ℝ) ^ 2 * M_L * M_a ≤ D_Φ ^ 2 := by nlinarith
      linarith
    · have hL3 : ‖iteratedFDeriv ℝ 3 f₁ 0‖ = 0 :=
        norm_iteratedFDeriv_clm_ge_two L_clmR 0 (by omega)
      have hs3 : ∑ p : Fin n, ∑ q : Fin n,
          ‖cVec p q‖ * ‖iteratedFDeriv ℝ 3 (fun w : Fin n → ℂ ↦ w p * w q) 0‖ = 0 := by
        simp [fun p q ↦ (norm_iteratedFDeriv_quad_monomial p q).2.2]
      have hD3 : (0 : ℝ) ≤ D_Φ ^ 3 := by positivity
      linarith
  intro k hk
  have hball_open : IsOpen (Metric.ball (0 : Fin n → ℂ) r) := Metric.isOpen_ball
  have h0_ball : Φ 0 ∈ Metric.ball (0 : Fin n → ℂ) r := hmaps h0_W
  have hbound_w := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := (3 : ℕ∞ω))
    hg_cd (hΦ_cdR.of_le (by simp)).contDiffOn (by exact_mod_cast hk)
    hball_open.uniqueDiffOn hW_open.uniqueDiffOn hmaps h0_W
    (C := C_g) (D := D_Φ)
    (fun j hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hball_open h0_ball, hΦ_zero]
      exact hg_bd j (hj.trans hk))
    (fun j hj1 hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hW_open h0_W]
      exact hΦ_deriv_le j hj1 (hj.trans hk))
  rw [iteratedFDerivWithin_of_isOpen k hW_open h0_W] at hbound_w
  have hfac : (k.factorial : ℝ) * D_Φ ^ k ≤ 6 * D_Φ ^ 3 := by
    have hkf : (k.factorial : ℝ) ≤ 6 := by interval_cases k <;> norm_num
    have hDk : D_Φ ^ k ≤ D_Φ ^ 3 := pow_le_pow_right₀ hDΦ_ge1 hk
    exact mul_le_mul hkf hDk (by positivity) (by norm_num)
  calc ‖iteratedFDeriv ℝ k (g ∘ Φ) 0‖
      ≤ (k.factorial : ℝ) * C_g * D_Φ ^ k := hbound_w
    _ = ((k.factorial : ℝ) * D_Φ ^ k) * C_g := by ring
    _ ≤ (6 * D_Φ ^ 3) * C_g := mul_le_mul_of_nonneg_right hfac hCg_nn

/-- Uniform `C³` bound at `0` for `H₂ = JΦᴴ * HΦ * JΦ` where `JΦ(u) = L * (1 - ∑_p a · p · u_p)`. -/
private lemma hermMat_pullback_quad_c3_bound {n : ℕ}
    (L : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → ℂ)
    {M_L M_a C_HΦ : ℝ} (hML_pos : 0 < M_L) (hMa_nn : 0 ≤ M_a) (hCH_nn : 0 ≤ C_HΦ)
    (hL_ent : ∀ r s : Fin n, ‖L r s‖ ≤ M_L)
    (ha_bd : ∀ k p q : Fin n, ‖a k p q‖ ≤ M_a)
    {Wset : Set (Fin n → ℂ)} (hW_open : IsOpen Wset) (h0_W : (0 : Fin n → ℂ) ∈ Wset)
    (HΦ H₂ : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ)
    (hHΦ_cd : ∀ j l : Fin n, ContDiffOn ℝ 3 (fun w ↦ HΦ w j l) Wset)
    (hHΦ_bd : ∀ j l : Fin n, ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (fun w ↦ HΦ w j l) 0‖ ≤ C_HΦ)
    (hH₂_ev : ∀ r s : Fin n, (fun w ↦ H₂ w r s) =ᶠ[nhds (0 : Fin n → ℂ)]
      fun w ↦ ∑ j : Fin n, ∑ l : Fin n,
        star ((L * (1 - Matrix.of fun m t ↦ ∑ p : Fin n, a m p t * w p)) j r) *
          (HΦ w j l * (L * (1 - Matrix.of fun m t ↦ ∑ p : Fin n, a m p t * w p)) l s)) :
    ∀ k ≤ 3, ∀ r s : Fin n,
      ‖iteratedFDeriv ℝ k (fun w ↦ H₂ w r s) 0‖ ≤
        27 * (n : ℝ) ^ 2 * (M_L + (n : ℝ) ^ 2 * M_L * M_a) ^ 2 * C_HΦ := by
  let B_J : ℝ := M_L + (n : ℝ) ^ 2 * M_L * M_a
  have hBJ_nn : 0 ≤ B_J := by positivity
  let JΦ (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    L * (1 - Matrix.of fun m t ↦ ∑ p : Fin n, a m p t * u p)
  have hJΦ_eq (u v : Fin n) : (fun w ↦ JΦ w u v) = fun w ↦
      L u v + ∑ p : Fin n, (-(∑ m : Fin n, L u m * a m p v)) * w p := by
    funext w
    simp only [JΦ, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.of_apply, Finset.mul_sum, Finset.sum_mul, neg_mul]
    rw [sub_eq_add_neg, Finset.sum_comm, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hJΦ_cd (u v : Fin n) : ContDiff ℝ ∞ (fun w ↦ JΦ w u v) := by
    rw [hJΦ_eq u v]
    exact contDiff_const.add (ContDiff.sum fun p _ ↦
      contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℂ) p))
  have hJΦ_bd (u v : Fin n) (m : ℕ) (hm : m ≤ 3) :
      ‖iteratedFDeriv ℝ m (fun w ↦ JΦ w u v) 0‖ ≤ B_J := by
    let linPart : (Fin n → ℂ) →L[ℝ] ℂ :=
      ∑ p : Fin n, (-(∑ t : Fin n, L u t * a t p v)) •
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).restrictScalars ℝ)
    have heq : (fun w ↦ JΦ w u v) = (fun _ ↦ L u v) + (linPart : (Fin n → ℂ) → ℂ) := by
      rw [hJΦ_eq u v]; funext w
      simp only [Pi.add_apply, linPart, sum_apply, smul_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [heq]
    interval_cases m
    · rw [norm_iteratedFDeriv_zero]
      simp only [Pi.add_apply, map_zero, add_zero]
      exact (hL_ent u v).trans (le_add_of_nonneg_right (by positivity))
    · rw [iteratedFDeriv_add_apply contDiffAt_const linPart.contDiff.contDiffAt]
      simp only [iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, zero_add]
      rw [norm_iteratedFDeriv_one, linPart.fderiv]
      have hlin_bd : ‖linPart‖ ≤ (n : ℝ) ^ 2 * M_L * M_a := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
        simp only [linPart, sum_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        calc ‖∑ p : Fin n, -(∑ t : Fin n, L u t * a t p v) * w p‖
            ≤ ∑ p : Fin n, ‖-(∑ t : Fin n, L u t * a t p v) * w p‖ := norm_sum_le _ _
          _ ≤ ∑ _p : Fin n, ((n : ℝ) * M_L * M_a * ‖w‖) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              rw [norm_mul, norm_neg]
              have hs : ‖∑ t : Fin n, L u t * a t p v‖ ≤ (n : ℝ) * M_L * M_a := by
                calc ‖∑ t : Fin n, L u t * a t p v‖
                    ≤ ∑ t : Fin n, ‖L u t * a t p v‖ := norm_sum_le _ _
                  _ ≤ ∑ _t : Fin n, M_L * M_a := Finset.sum_le_sum fun t _ ↦ by
                      rw [norm_mul]
                      exact mul_le_mul (hL_ent u t) (ha_bd t p v) (norm_nonneg _) hML_pos.le
                  _ = (n : ℝ) * M_L * M_a := by simp; ring
              exact mul_le_mul hs (norm_le_pi_norm w p) (norm_nonneg _) (by positivity)
          _ = (n : ℝ) ^ 2 * M_L * M_a * ‖w‖ := by simp; ring
      exact hlin_bd.trans (le_add_of_nonneg_left hML_pos.le)
    · rw [iteratedFDeriv_add_apply contDiffAt_const linPart.contDiff.contDiffAt]
      simp only [iteratedFDeriv_const_of_ne (by omega : (2 : ℕ) ≠ 0), Pi.zero_apply, zero_add]
      rw [norm_iteratedFDeriv_clm_ge_two linPart 0 le_rfl]
      exact hBJ_nn
    · rw [iteratedFDeriv_add_apply contDiffAt_const linPart.contDiff.contDiffAt]
      simp only [iteratedFDeriv_const_of_ne (by omega : (3 : ℕ) ≠ 0), Pi.zero_apply, zero_add]
      rw [norm_iteratedFDeriv_clm_ge_two linPart 0 (by omega)]
      exact hBJ_nn
  have hstar_JΦ_bd (u v : Fin n) (m : ℕ) (hm : m ≤ 3) :
      ‖iteratedFDeriv ℝ m (fun w ↦ star (JΦ w u v)) 0‖ ≤ B_J := by
    have heq : (fun w ↦ star (JΦ w u v)) =
        (Complex.conjCLE.toContinuousLinearMap) ∘ (fun w ↦ JΦ w u v) := rfl
    rw [heq]
    have hconj_norm : ‖Complex.conjCLE.toContinuousLinearMap‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
    calc ‖iteratedFDeriv ℝ m (Complex.conjCLE.toContinuousLinearMap ∘ fun w ↦ JΦ w u v) 0‖
        ≤ ‖Complex.conjCLE.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ m (fun w ↦ JΦ w u v) 0‖ :=
          Complex.conjCLE.toContinuousLinearMap.norm_iteratedFDeriv_comp_left
            ((hJΦ_cd u v).contDiffAt.of_le (by simp)) le_rfl
      _ ≤ 1 * B_J := mul_le_mul hconj_norm (hJΦ_bd u v m hm) (norm_nonneg _) zero_le_one
      _ = B_J := one_mul _
  intro k hk r s
  have hterm3_bd (j l : Fin n) :
      ‖iteratedFDeriv ℝ k (fun w ↦ star (JΦ w j r) * (HΦ w j l * JΦ w l s)) 0‖ ≤
        27 * B_J ^ 2 * C_HΦ := by
    have hcdA : ContDiffOn ℝ 3 (fun w ↦ star (JΦ w j r)) Wset :=
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hJΦ_cd j r)).contDiffOn.of_le (by simp)
    have hcdB : ContDiffOn ℝ 3 (fun w ↦ HΦ w j l) Wset := hHΦ_cd j l
    have hcdC : ContDiffOn ℝ 3 (fun w ↦ JΦ w l s) Wset :=
      ((hJΦ_cd l s).of_le (by simp)).contDiffOn
    have hBC_bd (m : ℕ) (hm : m ≤ 3) :
        ‖iteratedFDeriv ℝ m (fun w ↦ HΦ w j l * JΦ w l s) 0‖ ≤ (2 : ℝ) ^ m * C_HΦ * B_J := by
      have hmul := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (3 : ℕ∞ω))
        hcdB hcdC hW_open.uniqueDiffOn h0_W (n := m) (by exact_mod_cast hm)
      rw [iteratedFDerivWithin_of_isOpen m hW_open h0_W] at hmul
      calc ‖iteratedFDeriv ℝ m (fun w ↦ HΦ w j l * JΦ w l s) 0‖
          ≤ ∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ) *
              ‖iteratedFDeriv ℝ t (fun w ↦ HΦ w j l) 0‖ *
              ‖iteratedFDeriv ℝ (m - t) (fun w ↦ JΦ w l s) 0‖ := by
            convert hmul using 2 with t
            rw [iteratedFDerivWithin_of_isOpen t hW_open h0_W,
              iteratedFDerivWithin_of_isOpen (m - t) hW_open h0_W]
        _ ≤ ∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ) * C_HΦ * B_J := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have ht_le : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
            gcongr
            · exact hHΦ_bd j l t (ht_le.trans hm)
            · exact hJΦ_bd l s (m - t) (by omega)
        _ = (∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ)) * C_HΦ * B_J := by
            rw [Finset.sum_mul, Finset.sum_mul]
        _ = (2 : ℝ) ^ m * C_HΦ * B_J := by
            have hbin : (∑ t ∈ Finset.range (m + 1), (m.choose t : ℝ)) = (2 : ℝ) ^ m := by
              exact_mod_cast Nat.sum_range_choose m
            rw [hbin]
    have hmul2 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (N := (3 : ℕ∞ω))
      hcdA (hcdB.mul hcdC) hW_open.uniqueDiffOn h0_W (n := k) (by exact_mod_cast hk)
    rw [iteratedFDerivWithin_of_isOpen k hW_open h0_W] at hmul2
    have hsum_choose :
        ∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) * (2 : ℝ) ^ (k - t) ≤ 27 := by
      interval_cases k <;> norm_num [Finset.sum_range_succ, Nat.choose]
    calc ‖iteratedFDeriv ℝ k (fun w ↦ star (JΦ w j r) * (HΦ w j l * JΦ w l s)) 0‖
        ≤ ∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) *
            ‖iteratedFDeriv ℝ t (fun w ↦ star (JΦ w j r)) 0‖ *
            ‖iteratedFDeriv ℝ (k - t) (fun w ↦ HΦ w j l * JΦ w l s) 0‖ := by
          convert hmul2 using 2 with t
          rw [iteratedFDerivWithin_of_isOpen t hW_open h0_W,
            iteratedFDerivWithin_of_isOpen (k - t) hW_open h0_W]
      _ ≤ ∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) * B_J *
            ((2 : ℝ) ^ (k - t) * C_HΦ * B_J) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          have ht_le : t ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          gcongr
          · exact hstar_JΦ_bd j r t (ht_le.trans hk)
          · exact hBC_bd (k - t) (by omega)
      _ = (∑ t ∈ Finset.range (k + 1), (k.choose t : ℝ) * (2 : ℝ) ^ (k - t)) *
            (B_J ^ 2 * C_HΦ) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ 27 * (B_J ^ 2 * C_HΦ) := mul_le_mul_of_nonneg_right hsum_choose (by positivity)
      _ = 27 * B_J ^ 2 * C_HΦ := by ring
  have hcd_sum (j l : Fin n) :
      ContDiffAt ℝ (k : ℕ) (fun w ↦ star (JΦ w j r) * (HΦ w j l * JΦ w l s)) 0 := by
    have h1 : ContDiffAt ℝ (k : ℕ) (fun w ↦ star (JΦ w j r)) 0 :=
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hJΦ_cd j r)).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ (k : ℕ) (fun w ↦ HΦ w j l) 0 :=
      ((hHΦ_cd j l).contDiffAt (hW_open.mem_nhds h0_W)).of_le (by exact_mod_cast hk)
    have h3 : ContDiffAt ℝ (k : ℕ) (fun w ↦ JΦ w l s) 0 :=
      (hJΦ_cd l s).contDiffAt.of_le (by simp)
    exact h1.mul (h2.mul h3)
  rw [((hH₂_ev r s).iteratedFDeriv ℝ k).eq_of_nhds]
  calc ‖iteratedFDeriv ℝ k (fun w ↦ ∑ j : Fin n, ∑ l : Fin n,
          star (JΦ w j r) * (HΦ w j l * JΦ w l s)) 0‖
      ≤ ∑ j : Fin n, ∑ l : Fin n, ‖iteratedFDeriv ℝ k (fun w ↦
          star (JΦ w j r) * (HΦ w j l * JΦ w l s)) 0‖ :=
        (norm_iteratedFDeriv_sum_le fun j _ ↦ ContDiffAt.sum fun l _ ↦ hcd_sum j l).trans
          (Finset.sum_le_sum fun j _ ↦ norm_iteratedFDeriv_sum_le fun l _ ↦ hcd_sum j l)
    _ ≤ ∑ _j : Fin n, ∑ _l : Fin n, (27 * B_J ^ 2 * C_HΦ) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ hterm3_bd j l
    _ = 27 * (n : ℝ) ^ 2 * B_J ^ 2 * C_HΦ := by simp; ring

/-- Exact holomorphic Jacobian of the quadratic normal-coordinate map
`Φ(w) = z₀ + L w - (1/2) ∑_{p,q} (w_p w_q) L a_{·,p,q}` when `a k p q = a k q p`. -/
private lemma holoJac_quad_map {n : ℕ} {W U : Opens (Fin n → ℂ)}
    (z₀ : Fin n → ℂ) (L : Matrix (Fin n) (Fin n) ℂ) (a : Fin n → Fin n → Fin n → ℂ)
    (ha_symm : ∀ k p q : Fin n, a k p q = a k q p)
    (ΦW : W → U)
    (hΦW : ∀ w : W, (ΦW w : Fin n → ℂ) = z₀ + L *ᵥ w.1 +
      ∑ p : Fin n, ∑ q : Fin n, (w.1 p * w.1 q) • (-((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q)))
    (w : W) :
    holoJac ΦW w = L * (1 - Matrix.of fun k s ↦ ∑ p : Fin n, a k p s * w.1 p) := by
  let cVec : Fin n → Fin n → (Fin n → ℂ) := fun p q ↦ -((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q)
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun u ↦ z₀ + L *ᵥ u + ∑ p : Fin n, ∑ q : Fin n, (u p * u q) • cVec p q
  have hΦ_ev : extZero (F := Fin n → ℂ) (fun y : W ↦ (ΦW y : Fin n → ℂ)) =ᶠ[nhds w.1] Φ := by
    filter_upwards [W.isOpen.mem_nhds w.2] with u hu
    rw [extZero_of_mem _ hu]; exact hΦW ⟨u, hu⟩
  let JQ (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
    1 - Matrix.of fun k s ↦ ∑ p : Fin n, a k p s * u p
  let L_clmR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) :=
    (Matrix.mulVecLin L).toContinuousLinearMap.restrictScalars ℝ
  have hfd_Φ : HasFDerivAt Φ
      ((Matrix.mulVecLin (L * JQ w.1)).toContinuousLinearMap.restrictScalars ℝ) w.1 := by
    have hterm (p q : Fin n) :
        HasFDerivAt (fun u : Fin n → ℂ ↦ (u p * u q) • cVec p q)
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).smulRight
              (w.1 q • cVec p q) +
            (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) q).smulRight
              (w.1 p • cVec p q)).restrictScalars ℝ)
          w.1 := by
      let Lp : (Fin n → ℂ) →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).restrictScalars ℝ
      let Lq : (Fin n → ℂ) →L[ℝ] ℂ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) q).restrictScalars ℝ
      have hmul : HasFDerivAt (fun u : Fin n → ℂ ↦ u p * u q)
          (w.1 p • Lq + w.1 q • Lp) w.1 := by
        have h := (Lp.hasFDerivAt (x := w.1)).mul (Lq.hasFDerivAt (x := w.1))
        convert h using 1
        · funext u; rfl
        · ext v; simp [Lp, Lq, mul_comm]
      have hsm := hmul.smul_const (cVec p q)
      convert hsm using 1
      ext v r
      simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply, Lp, Lq,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have htot := ((hasFDerivAt_const z₀ w.1).fun_add L_clmR.hasFDerivAt).fun_add
      (HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
        HasFDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦ hterm p q)
    have hderiv_eq :
        ((0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) + L_clmR) +
          ∑ p : Fin n, ∑ q : Fin n,
            (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) p).smulRight
                (w.1 q • cVec p q) +
              (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) q).smulRight
                (w.1 p • cVec p q)).restrictScalars ℝ) =
        (Matrix.mulVecLin (L * JQ w.1)).toContinuousLinearMap.restrictScalars ℝ := by
      ext v r
      simp only [add_apply, zero_add, sum_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply,
        Matrix.mulVecLin_apply, L_clmR, ← Matrix.mulVec_mulVec, JQ, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_sub, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, cVec]
      have hL_lin : ∀ u : Fin n → ℂ, (L *ᵥ u) r = ∑ k : Fin n, L r k * u k := fun _ ↦ rfl
      rw [hL_lin (Matrix.of (fun k s ↦ ∑ p, a k p s * w.1 p) *ᵥ v)]
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
      have hsym_sum :
          ∑ p : Fin n, ∑ q : Fin n,
            (v p * (w.1 q * (-(2 : ℂ)⁻¹ * ∑ k : Fin n, L r k * a k p q)) +
             v q * (w.1 p * (-(2 : ℂ)⁻¹ * ∑ k : Fin n, L r k * a k p q))) =
          -∑ k : Fin n, ∑ s : Fin n, ∑ p : Fin n, L r k * (a k p s * w.1 p * v s) := by
        simp_rw [Finset.sum_add_distrib]
        have hswap :
            ∑ p : Fin n, ∑ q : Fin n,
              v q * (w.1 p * (-(2 : ℂ)⁻¹ * ∑ k : Fin n, L r k * a k p q)) =
            ∑ p : Fin n, ∑ q : Fin n,
              v p * (w.1 q * (-(2 : ℂ)⁻¹ * ∑ k : Fin n, L r k * a k p q)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          congr 3; refine Finset.sum_congr rfl fun k _ ↦ by rw [ha_symm k q p]
        rw [hswap, ← two_mul, Finset.mul_sum]
        calc ∑ p : Fin n, 2 * ∑ q : Fin n,
                v p * (w.1 q * (-(2 : ℂ)⁻¹ * ∑ k : Fin n, L r k * a k p q))
            = ∑ p : Fin n, ∑ q : Fin n, ∑ k : Fin n, -(L r k * (a k q p * w.1 q * v p)) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [ha_symm k p q]; ring
          _ = -∑ k : Fin n, ∑ s : Fin n, ∑ p : Fin n, L r k * (a k p s * w.1 p * v s) := by
              simp_rw [Finset.sum_neg_distrib]
              congr 1
              conv_lhs =>
                arg 2; ext p
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
      simp only [Finset.mul_sum] at hsym_sum
      linear_combination hsym_sum
    rw [← hderiv_eq]; exact htot
  ext r s
  rw [holoJac_apply, hΦ_ev.fderiv_eq, hfd_Φ.fderiv]
  simp [Matrix.mulVec, dotProduct, stdReVec_apply, JQ, Matrix.mul_sub]

/-- **Simultaneous quadratic Kähler normal coordinates with uniform background bounds.**
Given a `HolomorphicCover` of `M`, a Kähler form `σ` with cover ellipticity/derivative bounds
`(c₀, C₀, C_H)`, there exist universal constants `C_geom, C_fun > 0` depending only on
`(n, c₀, C_H)` such that at EVERY point `x₀ : M` and for EVERY Kähler form `τ`, there is a
local biholomorphism `Ψ : W → M` (`w₀ ∈ W`, `w₀.1 = 0`, `Ψ w₀ = x₀`) such that:
1. `H_{Ψ^* σ}(0) = 1` and `H_{Ψ^* τ}(0) = diag(lam)` with `∀ j, 0 < lam j`;
2. `∂ H_{Ψ^* σ}(0) = 0`, `∂̄ H_{Ψ^* σ}(0) = 0`, and `Γ_{Ψ^* σ}(0) = 0`;
3. `‖D^k (H_{Ψ^* σ})_{a b}(0)‖ ≤ C_geom` for all `k ≤ 3` and `a, b : Fin n`;
4. for any `f ∈ C^∞(M, ℝ)` with `C³` cover bound `C_f ≥ 0`, `‖D^k (f ∘ Ψ)(0)‖ ≤ C_fun * C_f`
   for all `k ≤ 3`. -/
theorem exists_simultaneous_kahler_normal_coords [FiniteDimensional ℂ E]
    {n : ℕ} (cov : HolomorphicCover E M n)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {r c₀ C₀ C_H : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) (hc₀ : 0 < c₀) (hCH : 1 ≤ C_H)
    (hcov_bounds : ∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ r →
      (∀ v : Fin n → ℂ,
        c₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ∧
        (star v ⬝ᵥ (hermMat (cov.pullbackForm σ i) z *ᵥ v)).re ≤ C₀ * (star v ⬝ᵥ v).re) ∧
      (∀ k ≤ 3, ∀ a b : Fin n,
        ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat (cov.pullbackForm σ i)) w a b) z.1‖ ≤
          C_H)) :
    ∃ C_geom C_fun : ℝ, 0 < C_geom ∧ 0 < C_fun ∧
      ∀ (x₀ : M) (τ : SmoothTwoForm 𝓘(ℝ, E) M) (_hτ : τ.IsKahlerForm E),
        ∃ (W : Opens (Fin n → ℂ)) (w₀ : W) (Ψ : W → M)
          (hΨ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ Ψ) (lam : Fin n → ℝ),
          w₀.1 = 0 ∧ Ψ w₀ = x₀ ∧ (∀ j, 0 < lam j) ∧
          let σ₂ := SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff σ
          let τ₂ := SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff τ
          let hσ₂ := hσ.mpullback_of_isLocalDiffeomorph hΨ
          hermMat σ₂ w₀ = 1 ∧
          hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)) ∧
          (∀ a b c : Fin n, wirtDel (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0) ∧
          (∀ a b c : Fin n, wirtDelBar (fun w ↦ extZero (hermMat σ₂) w a b) 0 c = 0) ∧
          (∀ c b : Fin n, kahlerChristoffel hσ₂ c b w₀ = 0) ∧
          (∀ k ≤ 3, ∀ a b : Fin n,
            ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat σ₂) w a b) 0‖ ≤ C_geom) ∧
          (∀ (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (C_f : ℝ), 0 ≤ C_f →
            (∀ (i : Fin cov.count) (z : cov.dom i), ‖z.1‖ ≤ r →
              ∀ k ≤ 3, ‖iteratedFDeriv ℝ k
                (extZero (F := ℝ) (fun y : cov.dom i ↦ f (cov.chart i y))) z.1‖ ≤ C_f) →
            ∀ k ≤ 3, ‖iteratedFDeriv ℝ k
              (extZero (F := ℝ) (fun w : W ↦ f (Ψ w))) 0‖ ≤ C_fun * C_f) := by
  classical
  -- Explicit universal constants depending ONLY on `(n, c₀, C_H)`.
  let M_L : ℝ := max 1 (Real.sqrt ((n : ℝ) / c₀))
  have hML_ge1 : 1 ≤ M_L := le_max_left _ _
  have hML_pos : 0 < M_L := lt_of_lt_of_le zero_lt_one hML_ge1
  let M_a : ℝ := (n : ℝ) ^ 2 * M_L ^ 3 * C_H
  have hMa_nn : 0 ≤ M_a := by positivity
  let D_Φ : ℝ := max M_L (max 1 ((n : ℝ) ^ 2 * M_L * M_a))
  have hDΦ_ge1 : 1 ≤ D_Φ := (le_max_left 1 _).trans (le_max_right _ _)
  have hDΦ_pos : 0 < D_Φ := lt_of_lt_of_le zero_lt_one hDΦ_ge1
  let C_fun : ℝ := 6 * D_Φ ^ 3
  have hCfun_pos : 0 < C_fun := by positivity
  let B_J : ℝ := M_L + (n : ℝ) ^ 2 * M_L * M_a
  have hBJ_nn : 0 ≤ B_J := by positivity
  let C_geom : ℝ := max 1 (27 * (n : ℝ) ^ 2 * B_J ^ 2 * (C_fun * C_H))
  refine ⟨C_geom, C_fun, lt_of_lt_of_le zero_lt_one (le_max_left _ _), hCfun_pos,
    fun x₀ τ hτ ↦ ?_⟩
  obtain ⟨i, z₀, hz₀_lt, hchart_z₀⟩ := cov.cover x₀
  have hz₀_le : ‖z₀.1‖ ≤ r := hz₀_lt.le.trans hr1
  let σi := cov.pullbackForm σ i
  let τi := cov.pullbackForm τ i
  have hσi : σi.IsKahlerForm (Fin n → ℂ) := cov.pullbackForm_isKahler hσ i
  have hτi : τi.IsKahlerForm (Fin n → ℂ) := cov.pullbackForm_isKahler hτ i
  obtain ⟨hell_z₀, hder_z₀⟩ := hcov_bounds i z₀ hz₀_le
  -- Step 1: Simultaneous diagonalization at `z₀`.
  obtain ⟨L, lam, hlam_pos, hL_H, hL_Ht, hL_op, hL_ent⟩ :=
    exists_simultaneous_diagonalizer (hermMat_posDef hσi z₀) (hermMat_posDef hτi z₀) hc₀
      (fun v ↦ (hell_z₀ v).1)
  have hL_op_ML (v : Fin n → ℂ) : ‖L *ᵥ v‖ ≤ M_L * ‖v‖ :=
    (hL_op v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v))
  have hL_ent_ML (r s : Fin n) : ‖L r s‖ ≤ M_L := by
    have h1 : Real.sqrt c₀⁻¹ ≤ Real.sqrt ((n : ℝ) / c₀) := by
      by_cases hn0 : n = 0
      · exact Fin.elim0 (hn0 ▸ r)
      · apply Real.sqrt_le_sqrt
        rw [div_eq_mul_inv]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
        nlinarith [inv_pos.mpr hc₀]
    exact (hL_ent r s).trans (h1.trans (le_max_right _ _))
  -- Build the `ℂ`-linear equivalence `L_cle : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)`.
  let Linv : Matrix (Fin n) (Fin n) ℂ := Lᴴ * hermMat σi z₀
  have hLinv_mul : Linv * L = 1 := by simpa [Linv, Matrix.mul_assoc] using hL_H
  have hL_mul_Linv : L * Linv = 1 := mul_eq_one_comm.mp hLinv_mul
  let L_cle : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    (LinearEquiv.ofLinearMap (Matrix.mulVecLin L) (Matrix.mulVecLin Linv)
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hL_mul_Linv])
      (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hLinv_mul])).toContinuousLinearEquiv
  have hLcle_apply (v : Fin n → ℂ) : L_cle v = L *ᵥ v := rfl
  let L_clmR : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) := L_cle.toContinuousLinearMap.restrictScalars ℝ
  have hLclmR_norm : ‖L_clmR‖ ≤ M_L :=
    ContinuousLinearMap.opNorm_le_bound _ hML_pos.le fun v ↦ hL_op_ML v
  -- Step 2: Pull back along `u ↦ z₀.1 + L *ᵥ u` on a neighborhood of `0` to get `a k p q`.
  let U1 : Opens (Fin n → ℂ) :=
    ⟨(fun u : Fin n → ℂ ↦ z₀.1 + L *ᵥ u) ⁻¹' (cov.dom i : Set (Fin n → ℂ)),
      (cov.dom i).isOpen.preimage (continuous_const.add L_cle.continuous)⟩
  have h0_U1 : (0 : Fin n → ℂ) ∈ U1 := by change z₀.1 + L *ᵥ 0 ∈ cov.dom i; simp [z₀.2]
  let A_aff : U1 → cov.dom i := fun u ↦ ⟨z₀.1 + L *ᵥ u.1, u.2⟩
  have hA_aff_ld : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ A_aff := by
    let T : (Fin n → ℂ) ≃ₜ (Fin n → ℂ) :=
      { toFun := fun u ↦ z₀.1 + L_cle u
        invFun := fun y ↦ L_cle.symm (y - z₀.1)
        left_inv := fun u ↦ by simp
        right_inv := fun y ↦ by simp
        continuous_toFun := continuous_const.add L_cle.continuous
        continuous_invFun := L_cle.symm.continuous.comp (continuous_id.sub continuous_const) }
    have hT_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ T :=
      (contDiff_const.add L_cle.contDiff).contMDiff
    have hTinv_cd : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ T.symm :=
      (L_cle.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
    let P : PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) U1 (cov.dom i) ∞ :=
      { toFun := A_aff
        invFun := fun y ↦ ⟨T.symm y.1, by
          change z₀.1 + L *ᵥ (T.symm y.1) ∈ cov.dom i
          have : z₀.1 + L *ᵥ (T.symm y.1) = T (T.symm y.1) := rfl
          rw [this, T.apply_symm_apply]; exact y.2⟩
        source := Set.univ
        target := Set.univ
        map_source' := fun _ _ ↦ mem_univ _
        map_target' := fun _ _ ↦ mem_univ _
        left_inv' := fun u _ ↦ Subtype.ext (T.symm_apply_apply u.1)
        right_inv' := fun y _ ↦ Subtype.ext (T.apply_symm_apply y.1)
        open_source := isOpen_univ
        open_target := isOpen_univ
        contMDiffOn_toFun := fun u _ ↦
          ((TauCeti.ContMDiffAt.subtypeVal_comp_iff (cov.dom i) A_aff u).mp
            ((hT_cd u.1).comp u (contMDiff_subtype_val (U := U1) u))).contMDiffWithinAt
        contMDiffOn_invFun := fun y _ ↦
          ((TauCeti.ContMDiffAt.subtypeVal_comp_iff U1 _ y).mp
            ((hTinv_cd y.1).comp y (contMDiff_subtype_val (U := cov.dom i) y))).contMDiffWithinAt }
    exact fun u ↦ P.isLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (mem_univ u)
  let σ₁ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U1 :=
    SmoothForm.mpullback A_aff (hA_aff_ld.restrictScalars ℝ).contMDiff σi
  have hσ₁ : σ₁.IsKahlerForm (Fin n → ℂ) := hσi.mpullback_of_isLocalDiffeomorph hA_aff_ld
  have hJ_aff (u : U1) : holoJac A_aff u = L := by
    ext r s
    rw [holoJac_apply]
    have hev : extZero (F := Fin n → ℂ) (fun y : U1 ↦ (A_aff y : Fin n → ℂ)) =ᶠ[nhds u.1]
        fun w ↦ z₀.1 + L_clmR w := by
      filter_upwards [U1.isOpen.mem_nhds u.2] with w hw
      rw [extZero_of_mem _ hw]; rfl
    rw [hev.fderiv_eq, ((hasFDerivAt_const z₀.1 u.1).fun_add L_clmR.hasFDerivAt).fderiv, zero_add]
    change (L *ᵥ stdReVec s) r = L r s
    simp [Matrix.mulVec, dotProduct, stdReVec_apply]
  have hH₁_eq (u : U1) : hermMat σ₁ u = Lᴴ * hermMat σi (A_aff u) * L := by
    rw [hermMat_mpullback_holo hA_aff_ld.contMDiff hσi.invariant u, hJ_aff u]
  have hH₁_zero : hermMat σ₁ ⟨0, h0_U1⟩ = 1 := by
    rw [hH₁_eq ⟨0, h0_U1⟩]
    have hA0 : A_aff ⟨0, h0_U1⟩ = z₀ := Subtype.ext (by simp [A_aff])
    rw [hA0]; exact hL_H
  -- Define `a k p q := ∂_p (H₁)_{k q}(0)`.
  let a : Fin n → Fin n → Fin n → ℂ :=
    fun k p q ↦ wirtDel (fun u ↦ extZero (hermMat σ₁) u k q) 0 p
  have ha_symm (k p q : Fin n) : a k p q = a k q p :=
    wirtDel_hermMat_comm hσ₁ ⟨0, h0_U1⟩ k q p
  -- Bound `‖a k p q‖ ≤ M_a`.
  have ha_bound (k p q : Fin n) : ‖a k p q‖ ≤ M_a := by
    have hH₁_ev : (fun u ↦ extZero (hermMat σ₁) u k q) =ᶠ[nhds (0 : Fin n → ℂ)]
        fun u ↦ ∑ r : Fin n, ∑ s : Fin n,
          star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s * L s q := by
      filter_upwards [U1.isOpen.mem_nhds h0_U1] with u hu
      have hu' : z₀.1 + L_clmR u ∈ cov.dom i := hu
      have hAeq : A_aff ⟨u, hu⟩ = ⟨z₀.1 + L_clmR u, hu'⟩ := rfl
      rw [extZero_of_mem _ hu, hH₁_eq ⟨u, hu⟩, hAeq, extZero_of_mem _ hu']
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hterm_cd (r s : Fin n) :
        ContDiffAt ℝ 1 (fun u ↦ extZero (hermMat σi) (z₀.1 + L_clmR u) r s) 0 := by
      have hcdi : ContDiffAt ℝ 1 (fun w ↦ extZero (hermMat σi) w r s) (z₀.1 + L_clmR 0) := by
        simpa using (contDiffAt_extZero_hermMat_entry σi z₀ r s).of_le (by simp)
      exact hcdi.comp 0 (contDiffAt_const.add L_clmR.contDiff.contDiffAt)
    have hterm_diff (r s : Fin n) :
        DifferentiableAt ℝ (fun u ↦ star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s *
          L s q) 0 :=
      (((hterm_cd r s).differentiableAt one_ne_zero).const_mul _).mul_const _
    rw [show a k p q = _ from wirtDel_congr_of_eventuallyEq hH₁_ev p,
      wirtDel_sum Finset.univ fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ hterm_diff r s]
    calc ‖∑ r : Fin n, wirtDel (fun u ↦ ∑ s : Fin n,
            star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s * L s q) 0 p‖
        ≤ ∑ r : Fin n, ‖wirtDel (fun u ↦ ∑ s : Fin n,
            star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s * L s q) 0 p‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _r : Fin n, ((n : ℝ) * M_L ^ 3 * C_H) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [wirtDel_sum Finset.univ fun s _ ↦ hterm_diff r s]
          calc ‖∑ s : Fin n, wirtDel (fun u ↦
                  star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s * L s q) 0 p‖
              ≤ ∑ s : Fin n, ‖wirtDel (fun u ↦
                  star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s * L s q) 0 p‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _s : Fin n, (M_L ^ 3 * C_H) := by
                refine Finset.sum_le_sum fun s _ ↦ ?_
                have hrew : (fun u ↦ star (L r k) * extZero (hermMat σi) (z₀.1 + L_clmR u) r s *
                    L s q) = fun u ↦ (star (L r k) * L s q) •
                      extZero (hermMat σi) (z₀.1 + L_clmR u) r s := by
                  funext u; simp [smul_eq_mul]; ring
                rw [hrew, wirtDel_const_smul _ ((hterm_cd r s).differentiableAt one_ne_zero),
                  norm_smul, norm_mul, norm_star]
                have hw_le : ‖wirtDel (fun u ↦ extZero (hermMat σi) (z₀.1 + L_clmR u) r s) 0 p‖ ≤
                    M_L * C_H := by
                  have h1 := norm_wirtDel_le (hterm_cd r s) p
                  rw [norm_iteratedFDeriv_one] at h1
                  have hcomp_fd :
                      fderiv ℝ (fun u ↦ extZero (hermMat σi) (z₀.1 + L_clmR u) r s) 0 =
                        (fderiv ℝ (fun w ↦ extZero (hermMat σi) w r s) z₀.1).comp L_clmR := by
                    have hfd1 := ((contDiffAt_extZero_hermMat_entry σi z₀ r s).differentiableAt
                      (by simp)).hasFDerivAt
                    have hfd1' : HasFDerivAt (fun w ↦ extZero (hermMat σi) w r s)
                        (fderiv ℝ (fun w ↦ extZero (hermMat σi) w r s) z₀.1) (z₀.1 + L_clmR 0) := by
                      simpa using hfd1
                    have hfd2 : HasFDerivAt (fun u ↦ z₀.1 + L_clmR u) L_clmR 0 := by
                      simpa using
                        (hasFDerivAt_const z₀.1 (0 : Fin n → ℂ)).fun_add L_clmR.hasFDerivAt
                    exact (hfd1'.comp (0 : Fin n → ℂ) hfd2).fderiv
                  rw [hcomp_fd] at h1
                  have hC := hder_z₀ 1 (by omega) r s
                  rw [norm_iteratedFDeriv_one] at hC
                  calc ‖wirtDel (fun u ↦ extZero (hermMat σi) (z₀.1 + L_clmR u) r s) 0 p‖
                      ≤ ‖(fderiv ℝ (fun w ↦ extZero (hermMat σi) w r s) z₀.1).comp L_clmR‖ := h1
                    _ ≤ ‖fderiv ℝ (fun w ↦ extZero (hermMat σi) w r s) z₀.1‖ * ‖L_clmR‖ :=
                        ContinuousLinearMap.opNorm_comp_le _ _
                    _ ≤ C_H * M_L := mul_le_mul hC hLclmR_norm (norm_nonneg _) (by linarith)
                    _ = M_L * C_H := mul_comm _ _
                calc ‖L r k‖ * ‖L s q‖ *
                      ‖wirtDel (fun u ↦ extZero (hermMat σi) (z₀.1 + L_clmR u) r s) 0 p‖
                    ≤ M_L * M_L * (M_L * C_H) :=
                      mul_le_mul (mul_le_mul (hL_ent_ML r k) (hL_ent_ML s q)
                        (norm_nonneg _) hML_pos.le) hw_le (norm_nonneg _) (by positivity)
                  _ = M_L ^ 3 * C_H := by ring
            _ = (n : ℝ) * M_L ^ 3 * C_H := by simp; ring
      _ = M_a := by simp [M_a]; ring
  -- Step 3: Define the quadratic map `Q(w) = w - (1/2) ∑_{p,q} (w p * w q) • a · p q` and
  -- `Φ(w) = z₀.1 + L *ᵥ Q(w)`.
  let cVec : Fin n → Fin n → (Fin n → ℂ) := fun p q ↦ -((2 : ℂ)⁻¹) • (L *ᵥ (fun k ↦ a k p q))
  let Q : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun w ↦ w + ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • (-(2 : ℂ)⁻¹ • fun k ↦ a k p q)
  let Φ : (Fin n → ℂ) → (Fin n → ℂ) :=
    fun w ↦ z₀.1 + L_cle w + ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • cVec p q
  have hΦ_eq_Q (w : Fin n → ℂ) : Φ w = z₀.1 + L *ᵥ Q w := by
    simp only [Φ, Q, cVec, hLcle_apply, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
      add_assoc, smul_comm (w _ * w _)]
  have hΦ_zero : Φ 0 = z₀.1 := by simp [Φ]
  have hQ_zero : Q 0 = 0 := by simp [Q]
  have hΦ_cdC : ContDiff ℂ ∞ Φ := by
    refine (contDiff_const.add L_cle.contDiff).add ?_
    refine ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_
    exact ((contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) p).mul
      (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) q)).smul contDiff_const
  have hQ_cdC : ContDiff ℂ ∞ Q := by
    refine contDiff_id.add (ContDiff.sum fun p _ ↦ ContDiff.sum fun q _ ↦ ?_)
    exact ((contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) p).mul
      (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) q)).smul contDiff_const
  have hΦ_cdR : ContDiff ℝ ∞ Φ := hΦ_cdC.restrict_scalars ℝ
  -- Compute `HasFDerivAt Φ L_cle 0` over `ℂ`.
  have hquad_fdC (p q : Fin n) (v : Fin n → ℂ) :
      HasFDerivAt (fun w : Fin n → ℂ ↦ (w p * w q) • v)
        (0 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 0 := by
    let Lp : (Fin n → ℂ) →L[ℂ] ℂ := (LinearMap.proj (R := ℂ) p).toContinuousLinearMap
    let Lq : (Fin n → ℂ) →L[ℂ] ℂ := (LinearMap.proj (R := ℂ) q).toContinuousLinearMap
    have hmul : HasFDerivAt (fun w : Fin n → ℂ ↦ w p * w q) (0 : (Fin n → ℂ) →L[ℂ] ℂ) 0 := by
      have h := (Lp.hasFDerivAt (x := (0 : Fin n → ℂ))).mul
        (Lq.hasFDerivAt (x := (0 : Fin n → ℂ)))
      convert h using 1
      · funext w; rfl
      · ext u; simp [Lp, Lq]
    simpa only [ContinuousLinearMap.zero_smulRight] using hmul.smul_const v
  have hΦ_fdC0 : HasFDerivAt Φ (L_cle : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 0 := by
    have hsum : HasFDerivAt (fun w ↦ ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • cVec p q)
        (0 : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) 0 := by
      have h := HasFDerivAt.fun_sum fun p (_ : p ∈ Finset.univ) ↦
        HasFDerivAt.fun_sum fun q (_ : q ∈ Finset.univ) ↦ hquad_fdC p q (cVec p q)
      simpa only [Finset.sum_const_zero] using h
    simpa only [Φ, zero_add, add_zero] using
      ((hasFDerivAt_const z₀.1 (0 : Fin n → ℂ)).fun_add L_cle.hasFDerivAt).fun_add hsum
  -- Step 4: Build open neighborhood `W` of `0` where `Φ` is a biholomorphism into `ball 0 r`.
  let eΦ := (hΦ_cdC.contDiffAt (x := 0)).toOpenPartialHomeomorph Φ hΦ_fdC0 (by simp)
  have h0_eΦ : (0 : Fin n → ℂ) ∈ eΦ.source :=
    (hΦ_cdC.contDiffAt (x := 0)).mem_toOpenPartialHomeomorph_source hΦ_fdC0 (by simp)
  have hinv_nhds : {w : Fin n → ℂ | ∃ e : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ),
      (e : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = fderiv ℂ Φ w} ∈ nhds (0 : Fin n → ℂ) := by
    have hcont_fd : ContinuousAt (fderiv ℂ Φ) 0 :=
      (hΦ_cdC.contDiffAt.fderiv_right (m := 0) (by simp)).continuousAt
    have hLnhds := L_cle.nhds
    rw [← hΦ_fdC0.fderiv] at hLnhds
    exact hcont_fd.preimage_mem_nhds hLnhds
  obtain ⟨Vinv, hVinv_sub, hVinv_open, h0_Vinv⟩ := _root_.mem_nhds_iff.mp hinv_nhds
  let Wset : Set (Fin n → ℂ) :=
    eΦ.source ∩ Vinv ∩ Φ ⁻¹' Metric.ball (0 : Fin n → ℂ) r
  have hW_open : IsOpen Wset :=
    (eΦ.open_source.inter hVinv_open).inter (Metric.isOpen_ball.preimage hΦ_cdC.continuous)
  have h0_W : (0 : Fin n → ℂ) ∈ Wset := by
    refine ⟨⟨h0_eΦ, h0_Vinv⟩, ?_⟩
    change Φ 0 ∈ Metric.ball 0 r
    rw [hΦ_zero, Metric.mem_ball, dist_zero_right]
    exact hz₀_lt.trans_le hr1
  let W : Opens (Fin n → ℂ) := ⟨Wset, hW_open⟩
  let w₀ : W := ⟨0, h0_W⟩
  have hΦ_maps_dom (w : W) : Φ w.1 ∈ cov.dom i :=
    cov.mem_dom_of_norm_le_two i (by
      have hr_lt : ‖Φ w.1‖ < r := by
        simpa [Metric.mem_ball, dist_zero_right] using w.2.2
      exact hr_lt.le.trans hr2)
  let ΦW : W → cov.dom i := fun w ↦ ⟨Φ w.1, hΦ_maps_dom w⟩
  -- Show `ΦW` is `IsLocalDiffeomorph 𝓘(ℂ, _) 𝓘(ℂ, _) ∞`.
  have hΦW_ld : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ ΦW := by
    let Tset : Set (Fin n → ℂ) := eΦ '' Wset
    have hT_open : IsOpen Tset :=
      eΦ.isOpen_image_of_subset_source hW_open (fun w hw ↦ hw.1.1)
    let Tsub : Set (cov.dom i) := Subtype.val ⁻¹' Tset
    have hTsub_open : IsOpen Tsub := hT_open.preimage continuous_subtype_val
    let invW : cov.dom i → W := fun y ↦
      if hy : y ∈ Tsub then ⟨eΦ.symm y.1, by
        obtain ⟨w, hw, hwy⟩ := hy
        have h1 : eΦ.symm y.1 = w := by rw [← hwy]; exact eΦ.left_inv hw.1.1
        rwa [h1]⟩
      else w₀
    let P : PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) W (cov.dom i) ∞ :=
      { toFun := ΦW
        invFun := invW
        source := Set.univ
        target := Tsub
        map_source' := fun w _ ↦ ⟨w.1, w.2, rfl⟩
        map_target' := fun _ _ ↦ mem_univ _
        left_inv' := fun w _ ↦ by
          have hmem : ΦW w ∈ Tsub := ⟨w.1, w.2, rfl⟩
          simp only [invW, hmem, ↓reduceDIte]
          exact Subtype.ext (eΦ.left_inv w.2.1.1)
        right_inv' := fun y hy ↦ by
          simp only [invW, hy, ↓reduceDIte]
          obtain ⟨w, hw, hwy⟩ := hy
          apply Subtype.ext
          change eΦ (eΦ.symm y.1) = y.1
          exact eΦ.right_inv (hwy ▸ eΦ.map_source hw.1.1)
        open_source := isOpen_univ
        open_target := hTsub_open
        contMDiffOn_toFun := fun w _ ↦
          ((TauCeti.ContMDiffAt.subtypeVal_comp_iff (cov.dom i) ΦW w).mp
            (hΦ_cdC.contMDiff.contMDiffAt.comp w
              (contMDiff_subtype_val (U := W) w))).contMDiffWithinAt
        contMDiffOn_invFun := fun y hy ↦ by
          obtain ⟨w, hw, hwy⟩ := hy
          have hyt : y.1 ∈ eΦ.target := hwy ▸ eΦ.map_source hw.1.1
          have hsym_eq : eΦ.symm y.1 = w := by rw [← hwy]; exact eΦ.left_inv hw.1.1
          obtain ⟨e_w, he_w⟩ := hVinv_sub hw.1.2
          have hfd_w : HasFDerivAt eΦ (e_w : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) (eΦ.symm y.1) := by
            rw [hsym_eq, he_w]
            exact (hΦ_cdC.differentiable (by simp) w).hasFDerivAt
          have hsym_cd : ContDiffAt ℂ ∞ eΦ.symm y.1 :=
            eΦ.contDiffAt_symm hyt hfd_w (hΦ_cdC.contDiffAt (x := eΦ.symm y.1))
          refine ((TauCeti.ContMDiffAt.subtypeVal_comp_iff W invW y).mp ?_).contMDiffWithinAt
          have hcomp : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞
              (fun u : cov.dom i ↦ eΦ.symm u.1) y :=
            hsym_cd.contMDiffAt.comp y (contMDiff_subtype_val (U := cov.dom i) y)
          refine hcomp.congr_of_eventuallyEq ?_
          filter_upwards [hTsub_open.mem_nhds ⟨w, hw, hwy⟩] with u hu
          simp only [Function.comp_apply, invW, hu, ↓reduceDIte] }
    exact fun w ↦ P.isLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ∞ (mem_univ w)
  let Ψ : W → M := cov.chart i ∘ ΦW
  have hΨ : IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ Ψ :=
    fun w ↦ (hΦW_ld w).comp 𝓘(ℂ, E) M (cov.chart_isLocalDiffeomorph i (ΦW w))
  have hΨ_w₀ : Ψ w₀ = x₀ := by
    change cov.chart i (ΦW w₀) = x₀
    have hΦ0 : ΦW w₀ = z₀ := Subtype.ext hΦ_zero
    rw [hΦ0]; exact hchart_z₀
  -- Step 5: Compute `holoJac ΦW w` explicitly via `holoJac_quad_map`.
  have hJ_ΦW (w : W) : holoJac ΦW w =
      L * (1 - Matrix.of fun k s ↦ ∑ p : Fin n, a k p s * w.1 p) :=
    holoJac_quad_map z₀.1 L a ha_symm ΦW (fun y ↦ by simp [ΦW, Φ, hLcle_apply, cVec]) w
  have hJ_ΦW0 : holoJac ΦW w₀ = L := by
    rw [hJ_ΦW w₀]; ext r s
    simp [w₀, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply]
  -- Step 6: Verify `H₂(0) = 1`, `H̃₂(0) = diag(lam)`, `∂H₂(0) = 0`, `∂̄H₂(0) = 0`, `Γ₂(0) = 0`.
  let σ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W :=
    SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff σ
  let τ₂ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) W :=
    SmoothForm.mpullback Ψ (hΨ.restrictScalars ℝ).contMDiff τ
  let hσ₂ := hσ.mpullback_of_isLocalDiffeomorph hΨ
  have hσ₂_eq : σ₂ = SmoothForm.mpullback ΦW (hΦW_ld.restrictScalars ℝ).contMDiff σi :=
    LinearMap.congr_fun (SmoothForm.mpullback_comp _ _ _ _) σ
  have hτ₂_eq : τ₂ = SmoothForm.mpullback ΦW (hΦW_ld.restrictScalars ℝ).contMDiff τi :=
    LinearMap.congr_fun (SmoothForm.mpullback_comp _ _ _ _) τ
  have hH₂_eq (w : W) : hermMat σ₂ w = (holoJac ΦW w)ᴴ * hermMat σi (ΦW w) * holoJac ΦW w := by
    rw [hσ₂_eq, hermMat_mpullback_holo hΦW_ld.contMDiff hσi.invariant w]
  have hH₂_zero : hermMat σ₂ w₀ = 1 := by
    rw [hH₂_eq w₀, hJ_ΦW0, show ΦW w₀ = z₀ from Subtype.ext hΦ_zero]; exact hL_H
  have hHt₂_zero : hermMat τ₂ w₀ = Matrix.diagonal (fun j ↦ (lam j : ℂ)) := by
    rw [hτ₂_eq, hermMat_mpullback_holo hΦW_ld.contMDiff hτi.invariant w₀, hJ_ΦW0,
      show ΦW w₀ = z₀ from Subtype.ext hΦ_zero]; exact hL_Ht
  -- Show `∂_p (H₂)_{r s}(0) = 0`!
  have hdel_H₂ (r s p : Fin n) :
      wirtDel (fun w ↦ extZero (hermMat σ₂) w r s) 0 p = 0 := by
    let JQ (u : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
      1 - Matrix.of fun k t ↦ ∑ m : Fin n, a k m t * u m
    have hQ_in_U1 : ∀ᶠ w in nhds (0 : Fin n → ℂ), Q w ∈ U1 := by
      have hcont : ContinuousAt Q 0 := hQ_cdC.continuous.continuousAt
      exact hcont.preimage_mem_nhds (by rw [hQ_zero]; exact U1.isOpen.mem_nhds h0_U1)
    have hH₂_ev : (fun w ↦ extZero (hermMat σ₂) w r s) =ᶠ[nhds (0 : Fin n → ℂ)]
        fun w ↦ ∑ j : Fin n, ∑ k : Fin n,
          star (JQ w j r) * extZero (hermMat σ₁) (Q w) j k * JQ w k s := by
      filter_upwards [W.isOpen.mem_nhds h0_W, hQ_in_U1] with w hw hQw
      rw [extZero_of_mem _ hw, hH₂_eq ⟨w, hw⟩, hJ_ΦW ⟨w, hw⟩, extZero_of_mem _ hQw,
        hH₁_eq ⟨Q w, hQw⟩]
      have hAQ : A_aff ⟨Q w, hQw⟩ = ΦW ⟨w, hw⟩ := Subtype.ext (hΦ_eq_Q w).symm
      rw [hAQ]
      have hmat : (L * JQ w)ᴴ * hermMat σi (ΦW ⟨w, hw⟩) * (L * JQ w) =
          (JQ w)ᴴ * (Lᴴ * hermMat σi (ΦW ⟨w, hw⟩) * L) * JQ w := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hmat]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    -- Compute Wirtinger derivatives of each factor at `0`.
    have hJQ_cd (j k : Fin n) : ContDiff ℂ ∞ (fun w ↦ JQ w j k) := by
      change ContDiff ℂ ∞ (fun w : Fin n → ℂ ↦ (1 : Matrix (Fin n) (Fin n) ℂ) j k -
        ∑ m : Fin n, a j m k * w m)
      exact contDiff_const.sub (ContDiff.sum fun m _ ↦
        contDiff_const.mul (contDiff_apply ℂ (fun _ : Fin n ↦ ℂ) m))
    have hJQ_diff (j k : Fin n) : DifferentiableAt ℝ (fun w ↦ JQ w j k) 0 :=
      ((hJQ_cd j k).restrict_scalars ℝ).differentiable (by simp) 0
    have hJQ_bar0 (j k : Fin n) : wirtDelBar (fun w ↦ JQ w j k) 0 p = 0 := by
      have hfd := ((hJQ_cd j k).differentiable (by simp) 0).hasFDerivAt
      have hfdR := hfd.restrictScalars ℝ
      rw [wirtDelBar_def, hfdR.fderiv]
      simp only [ContinuousLinearMap.coe_restrictScalars', ← I_smul_stdReVec, map_smul,
        smul_eq_mul]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hstar_JQ_del0 (j k : Fin n) : wirtDel (fun w ↦ star (JQ w j k)) 0 p = 0 := by
      rw [wirtDel_conj (hJQ_diff j k) p, hJQ_bar0 j k, star_zero]
    have hJQ_del (j k : Fin n) : wirtDel (fun w ↦ JQ w j k) 0 p = -a j p k := by
      have hfd : HasFDerivAt (fun w : Fin n → ℂ ↦ JQ w j k)
          (-∑ m : Fin n, a j m k •
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) m).restrictScalars ℝ))
          0 := by
        have hsum := HasFDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
          (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) m).restrictScalars
            ℝ).hasFDerivAt (x := (0 : Fin n → ℂ))).const_mul (a j m k)
        have hsub :=
          (hasFDerivAt_const ((1 : Matrix (Fin n) (Fin n) ℂ) j k) (0 : Fin n → ℂ)).fun_sub hsum
        convert hsub using 1
        · funext w; rfl
        · ext v; simp
      rw [wirtDel_def, hfd.fderiv]
      simp only [neg_apply, sum_apply, smul_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.proj_apply, stdReVec_apply, stdImVec_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring_nf
      simp only [Complex.I_sq]
      ring
    have hQ_fd0 : HasFDerivAt Q (ContinuousLinearMap.id ℝ (Fin n → ℂ)) 0 := by
      have hsum : HasFDerivAt
          (fun w : Fin n → ℂ ↦ ∑ p' : Fin n, ∑ q' : Fin n,
            (w p' * w q') • (-(2 : ℂ)⁻¹ • fun k ↦ a k p' q'))
          (0 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) 0 := by
        have h := HasFDerivAt.fun_sum fun p' (_ : p' ∈ Finset.univ) ↦
          HasFDerivAt.fun_sum fun q' (_ : q' ∈ Finset.univ) ↦
            (hquad_fdC p' q' (-(2 : ℂ)⁻¹ • fun k ↦ a k p' q')).restrictScalars ℝ
        simpa only [ContinuousLinearMap.restrictScalars_zero, Finset.sum_const_zero] using h
      have hadd := (hasFDerivAt_id (0 : Fin n → ℂ)).fun_add hsum
      convert hadd using 1
      · funext w; rfl
      · simp
    have hH1Q_diff (j k : Fin n) :
        DifferentiableAt ℝ (fun w ↦ extZero (hermMat σ₁) (Q w) j k) 0 := by
      have hd1 : DifferentiableAt ℝ (fun u ↦ extZero (hermMat σ₁) u j k) (Q 0) := by
        rw [hQ_zero]
        exact (contDiffAt_extZero_hermMat_entry σ₁ ⟨0, h0_U1⟩ j k).differentiableAt (by simp)
      exact hd1.comp 0 hQ_fd0.differentiableAt
    have hH1Q_del (j k : Fin n) :
        wirtDel (fun w ↦ extZero (hermMat σ₁) (Q w) j k) 0 p = a j p k := by
      have hd1 : DifferentiableAt ℝ (fun u ↦ extZero (hermMat σ₁) u j k) (Q 0) := by
        rw [hQ_zero]
        exact (contDiffAt_extZero_hermMat_entry σ₁ ⟨0, h0_U1⟩ j k).differentiableAt (by simp)
      have hfd := (hd1.hasFDerivAt.comp 0 hQ_fd0).fderiv
      rw [ContinuousLinearMap.comp_id, hQ_zero] at hfd
      have hcomp_eq : (fun w ↦ extZero (hermMat σ₁) (Q w) j k) =
          (fun u ↦ extZero (hermMat σ₁) u j k) ∘ Q := rfl
      rw [wirtDel_def, hcomp_eq, hfd, ← wirtDel_def]
    have hJQ0 (j k : Fin n) : JQ 0 j k = if j = k then 1 else 0 := by
      simp [JQ, Matrix.one_apply]
    have hH10 (j k : Fin n) : extZero (hermMat σ₁) (Q 0) j k = if j = k then 1 else 0 := by
      rw [hQ_zero, extZero_of_mem _ h0_U1, hH₁_zero, Matrix.one_apply]
    have hstar_diff (j : Fin n) : DifferentiableAt ℝ (fun w ↦ star (JQ w j r)) 0 :=
      Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp 0 (hJQ_diff j r)
    have hprod_diff (j k : Fin n) :
        DifferentiableAt ℝ
          (fun w ↦ star (JQ w j r) * extZero (hermMat σ₁) (Q w) j k * JQ w k s) 0 :=
      ((hstar_diff j).fun_mul (hH1Q_diff j k)).fun_mul (hJQ_diff k s)
    rw [wirtDel_congr_of_eventuallyEq hH₂_ev p,
      wirtDel_sum Finset.univ fun j _ ↦ DifferentiableAt.fun_sum fun k _ ↦ hprod_diff j k]
    have hinner (j : Fin n) :
        wirtDel (fun w ↦ ∑ k : Fin n,
            star (JQ w j r) * extZero (hermMat σ₁) (Q w) j k * JQ w k s) 0 p = 0 := by
      rw [wirtDel_sum Finset.univ fun k _ ↦ hprod_diff j k]
      have hterm_eq (k : Fin n) :
          wirtDel (fun w ↦ star (JQ w j r) * extZero (hermMat σ₁) (Q w) j k * JQ w k s) 0 p =
            (if j = r then (1 : ℂ) else 0) *
              (a j p k * (if k = s then 1 else 0) + (if j = k then 1 else 0) * (-a k p s)) := by
        rw [wirtDel_mul ((hstar_diff j).fun_mul (hH1Q_diff j k)) (hJQ_diff k s) p,
          wirtDel_mul (hstar_diff j) (hH1Q_diff j k) p,
          hstar_JQ_del0 j r, hH1Q_del j k, hJQ_del k s, hJQ0 j r, hJQ0 k s, hH10 j k]
        by_cases hjr : j = r <;> simp [hjr]
      simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_add_distrib]
      simp
    exact Finset.sum_eq_zero fun j _ ↦ hinner j
  have hdelBar_H₂ (r s p : Fin n) :
      wirtDelBar (fun w ↦ extZero (hermMat σ₂) w r s) 0 p = 0 := by
    have hsym : (fun w ↦ extZero (hermMat σ₂) w r s) =ᶠ[nhds (0 : Fin n → ℂ)]
        fun w ↦ star (extZero (hermMat σ₂) w s r) := by
      filter_upwards [W.isOpen.mem_nhds h0_W] with w hw
      rw [extZero_of_mem _ hw]
      exact (Matrix.IsHermitian.apply (hermMat_isHermitian hσ₂.invariant ⟨w, hw⟩) r s).symm
    rw [wirtDelBar_congr_of_eventuallyEq hsym p,
      wirtDelBar_conj ((contDiffAt_extZero_hermMat_entry σ₂ w₀ s r).differentiableAt (by simp)) p,
      hdel_H₂ s r p, star_zero]
  have hGamma₂ (c b : Fin n) : kahlerChristoffel hσ₂ c b w₀ = 0 := by
    rw [kahlerChristoffel_eq_inv_hermMat_mul_wirtDel hσ₂ c b w₀, hH₂_zero]
    have h1inv : (1 : Matrix (Fin n) (Fin n) ℂ)⁻¹ = 1 :=
      Matrix.inv_eq_right_inv (Matrix.mul_one 1)
    rw [h1inv, Matrix.one_mulVec]
    ext k; simp only [Pi.zero_apply, show w₀.1 = 0 from rfl]; exact hdel_H₂ k b c
  -- Step 7: Uniform `k ≤ 3` composition bound via `quad_map_comp_c3_bound`.
  have hΦ_eq_mulVec : Φ = fun w : Fin n → ℂ ↦ z₀.1 + L *ᵥ w +
      ∑ p : Fin n, ∑ q : Fin n, (w p * w q) • (-((2 : ℂ)⁻¹) • (L *ᵥ fun k ↦ a k p q)) := by
    funext w; simp only [Φ, hLcle_apply, cVec]
  -- Step 8: Uniform `C³` bound for `H₂` at `0` via `hermMat_pullback_quad_c3_bound`.
  have hH₂_c3 (k : ℕ) (hk : k ≤ 3) (r' s' : Fin n) :
      ‖iteratedFDeriv ℝ k (fun w ↦ extZero (hermMat σ₂) w r' s') 0‖ ≤ C_geom := by
    have hHΦ_cd (j l : Fin n) :
        ContDiffOn ℝ 3 (fun w ↦ extZero (hermMat σi) (Φ w) j l) Wset := by
      have hg_cd : ContDiffOn ℝ 3 (fun u ↦ extZero (hermMat σi) u j l)
          (Metric.ball (0 : Fin n → ℂ) r) := fun u hu ↦
        ((contDiffAt_extZero_hermMat_entry σi ⟨u, cov.mem_dom_of_norm_le_two i (by
          have : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
          exact this.le.trans hr2)⟩ j l).of_le (by simp)).contDiffWithinAt
      exact hg_cd.comp (hΦ_cdR.of_le (by simp)).contDiffOn (fun w hw ↦ hw.2)
    have hHΦ_bd (j l : Fin n) (m : ℕ) (hm : m ≤ 3) :
        ‖iteratedFDeriv ℝ m (fun w ↦ extZero (hermMat σi) (Φ w) j l) 0‖ ≤ C_fun * C_H := by
      have hg_cd : ContDiffOn ℝ 3 (fun u ↦ extZero (hermMat σi) u j l)
          (Metric.ball (0 : Fin n → ℂ) r) := fun u hu ↦
        ((contDiffAt_extZero_hermMat_entry σi ⟨u, cov.mem_dom_of_norm_le_two i (by
          have : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
          exact this.le.trans hr2)⟩ j l).of_le (by simp)).contDiffWithinAt
      change ‖iteratedFDeriv ℝ m ((fun u ↦ extZero (hermMat σi) u j l) ∘ Φ) 0‖ ≤ C_fun * C_H
      rw [hΦ_eq_mulVec]
      exact quad_map_comp_c3_bound z₀.1 L a (lt_of_lt_of_le zero_lt_one hr1) hML_pos hMa_nn
        hDΦ_ge1 (by linarith) (le_max_left _ _) ((le_max_right 1 _).trans (le_max_right _ _))
        hL_op_ML ha_bound hW_open h0_W (fun w hw ↦ by rw [← hΦ_eq_mulVec]; exact hw.2)
        (fun u ↦ extZero (hermMat σi) u j l) hg_cd (fun j' hj' ↦ hder_z₀ j' hj' j l) m hm
    have hH₂_ev (r'' s'' : Fin n) :
        (fun w ↦ extZero (hermMat σ₂) w r'' s'') =ᶠ[nhds (0 : Fin n → ℂ)]
        fun w ↦ ∑ j : Fin n, ∑ l : Fin n,
          star ((L * (1 - Matrix.of fun m t ↦ ∑ p : Fin n, a m p t * w p)) j r'') *
            (extZero (hermMat σi) (Φ w) j l *
              (L * (1 - Matrix.of fun m t ↦ ∑ p : Fin n, a m p t * w p)) l s'') := by
      filter_upwards [W.isOpen.mem_nhds h0_W] with w hw
      rw [extZero_of_mem _ hw, hH₂_eq ⟨w, hw⟩, hJ_ΦW ⟨w, hw⟩,
        extZero_of_mem _ (hΦ_maps_dom ⟨w, hw⟩)]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, ΦW]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    exact (hermMat_pullback_quad_c3_bound L a hML_pos hMa_nn (by positivity) hL_ent_ML ha_bound
      hW_open h0_W (fun w ↦ extZero (hermMat σi) (Φ w)) (extZero (hermMat σ₂)) hHΦ_cd hHΦ_bd
      hH₂_ev k hk r' s').trans (le_max_right _ _)
  -- Step 9: Assemble the result!
  refine ⟨W, w₀, Ψ, hΨ, lam, rfl, hΨ_w₀, hlam_pos, hH₂_zero, hHt₂_zero,
    hdel_H₂, hdelBar_H₂, hGamma₂, hH₂_c3, fun f C_f hCf_nn hf_bd k hk ↦ ?_⟩
  let g : (Fin n → ℂ) → ℝ := extZero (F := ℝ) (fun y : cov.dom i ↦ f (cov.chart i y))
  have hf_ev : extZero (F := ℝ) (fun w : W ↦ f (Ψ w)) =ᶠ[nhds (0 : Fin n → ℂ)] g ∘ Φ := by
    filter_upwards [W.isOpen.mem_nhds h0_W] with w hw
    simp only [Function.comp_apply, g]
    rw [extZero_of_mem _ hw, extZero_of_mem _ (hΦ_maps_dom ⟨w, hw⟩)]
    rfl
  have hg_cd : ContDiffOn ℝ 3 g (Metric.ball (0 : Fin n → ℂ) r) := fun u hu ↦ by
    have hu_dom : u ∈ cov.dom i := cov.mem_dom_of_norm_le_two i (by
      have : ‖u‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hu
      exact this.le.trans hr2)
    have hmd : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ (fun y : cov.dom i ↦ f (cov.chart i y)) :=
      f.contMDiff.comp ((cov.chart_isLocalDiffeomorph i).restrictScalars ℝ).contMDiff
    exact ((contDiffAt_extZero_of_contMDiffAt (k := ∞) (hmd ⟨u, hu_dom⟩)).of_le
      (by simp)).contDiffWithinAt
  rw [(hf_ev.iteratedFDeriv ℝ k).eq_of_nhds, hΦ_eq_mulVec]
  exact quad_map_comp_c3_bound z₀.1 L a (lt_of_lt_of_le zero_lt_one hr1) hML_pos hMa_nn hDΦ_ge1
    hCf_nn (le_max_left _ _) ((le_max_right 1 _).trans (le_max_right _ _)) hL_op_ML ha_bound
    hW_open h0_W (fun w hw ↦ by rw [← hΦ_eq_mulVec]; exact hw.2) g hg_cd
    (fun j hj ↦ hf_bd i z₀ hz₀_le j hj) k hk

end SimultaneousNormalCoords

end PaperLib

end
