/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejKrylov
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPotential
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.Complex.LeviForm

import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejChart
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejRankOne
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.Volume
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Pow

/-!
# Complex Evans–Krylov `C^{2,α}` A Priori Estimates for Complex Monge–Ampère on Manifolds

This module combines the local `i∂∂̄`-lemma (`KolodziejPotential`), the Euclidean Complex
Evans–Krylov interior `C^{2,α}` theorem (`KolodziejKrylov`), and the pointwise wedge-power
determinant identity to obtain quantitative chart `C^{2,α}` a priori estimates for smooth Kähler
potentials solving the complex Monge–Ampère equation `(σ + i∂∂̄ φ)^n = e^F σ^n`.

## Main declarations

* `TauCeti.wedgePow_eq_factorial_mul_two_pow_mul_det_re`
* `TauCeti.SmoothTwoForm.IsKahler.exists_chart_c2alpha_estimate_of_mongeAmpere`
* `TauCeti.SmoothTwoForm.IsKahler.exists_chart_c2alpha_estimate_of_mongeAmpere_c0`
-/

public section
noncomputable section

open Metric Set Filter Bundle Manifold
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology TauCeti.ComplexManifold
  Matrix ComplexOrder

namespace TauCeti

/-! ### Part 1: Pointwise wedge-power determinant identity -/

section WedgePowDet

/-- **Pointwise wedge-power determinant identity**: if a real alternating `2`-form `η` on
`EuclideanSpace ℂ (Fin n)` is represented by a positive-definite Hermitian matrix `H` via
`η ![v, I • w] = 2 * Re (v* H w)`, then `(η.wedgePow n)` evaluated on the standard real basis
`(e₀, i e₀, …, e_{n-1}, i e_{n-1})` equals `n! * 2^n * (det H).re`. -/
theorem wedgePow_eq_factorial_mul_two_pow_mul_det_re {n : ℕ}
    (η : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ)
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian) (hpd : H.PosDef)
    (hη : ∀ v w : EuclideanSpace ℂ (Fin n),
      η ![v, Complex.I • w] = 2 * (star (WithLp.ofLp v) ⬝ᵥ (H *ᵥ WithLp.ofLp w)).re) :
    (η.wedgePow n) (fun r : Fin (2 * n) ↦
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
      if p.2 = 0 then EuclideanSpace.single p.1 (1 : ℂ)
      else Complex.I • EuclideanSpace.single p.1 (1 : ℂ)) =
      (n.factorial : ℝ) * (2 : ℝ) ^ n * H.det.re := by
  classical
  let d : Fin n → ℝ := hH.eigenvalues
  have hd_pos : ∀ j, 0 < d j := hpd.eigenvalues_pos
  let u : Fin n → EuclideanSpace ℂ (Fin n) := fun j ↦ hH.eigenvectorBasis j
  let c : Fin n → ℝ := fun j ↦ (Real.sqrt (2 * d j))⁻¹
  have hc_pos : ∀ j, 0 < c j := fun j ↦
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos zero_lt_two (hd_pos j)))
  let bC : Module.Basis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    bC.constr ℂ fun j ↦ (c j : ℂ) • u j
  have hT_single (j : Fin n) : T (EuclideanSpace.single j (1 : ℂ)) = (c j : ℂ) • u j := by
    have h1 : bC j = EuclideanSpace.single j (1 : ℂ) := by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [← h1, Module.Basis.constr_basis]
  have hT_Isingle (j : Fin n) :
      T (Complex.I • EuclideanSpace.single j (1 : ℂ)) = Complex.I • ((c j : ℂ) • u j) := by
    rw [LinearMap.map_smul, hT_single]
  have hu_inner (i j : Fin n) :
      star (WithLp.ofLp (u i)) ⬝ᵥ WithLp.ofLp (u j) = if i = j then (1 : ℂ) else 0 := by
    have h1 : inner ℂ (u i) (u j) = if i = j then (1 : ℂ) else 0 :=
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h1
    exact h1
  have hu_mulVec (j : Fin n) : H *ᵥ WithLp.ofLp (u j) = (d j : ℂ) • WithLp.ofLp (u j) :=
    hH.mulVec_eigenvectorBasis j
  let b_std_pair : Fin n × Fin 2 → EuclideanSpace ℂ (Fin n) := fun p ↦
    if p.2 = 0 then EuclideanSpace.single p.1 (1 : ℂ)
    else Complex.I • EuclideanSpace.single p.1 (1 : ℂ)
  let b_T : Fin n × Fin 2 → EuclideanSpace ℂ (Fin n) := fun p ↦ T (b_std_pair p)
  have hη_neg_right (v w : EuclideanSpace ℂ (Fin n)) : η ![v, -w] = -η ![v, w] := by
    have hupd : ![v, -w] = Function.update ![v, w] 1 ((-1 : ℝ) • w) := by
      ext k; fin_cases k <;> simp
    rw [hupd, η.map_update_smul, neg_one_smul]
    congr 2; ext k; fin_cases k <;> simp
  have hη_smul_left (a : ℝ) (v w : EuclideanSpace ℂ (Fin n)) : η ![a • v, w] = a * η ![v, w] := by
    have hupd : ![a • v, w] = Function.update ![v, w] 0 (a • v) := by
      ext k; fin_cases k <;> simp
    rw [hupd, η.map_update_smul, smul_eq_mul]
    congr 2; ext k; fin_cases k <;> simp
  have hη_smul_right (a : ℝ) (v w : EuclideanSpace ℂ (Fin n)) :
      η ![v, a • w] = a * η ![v, w] := by
    have hupd : ![v, a • w] = Function.update ![v, w] 1 (a • w) := by
      ext k; fin_cases k <;> simp
    rw [hupd, η.map_update_smul, smul_eq_mul]
    congr 2; ext k; fin_cases k <;> simp
  have h₀₀ : ∀ i j : Fin n, η ![b_T (i, 0), b_T (j, 0)] = 0 := fun i j ↦ by
    have hbi : b_T (i, 0) = c i • u i := by
      dsimp only [b_T, b_std_pair]; simp only [ite_true, hT_single, Complex.coe_smul]
    have hbj : b_T (j, 0) = c j • u j := by
      dsimp only [b_T, b_std_pair]; simp only [ite_true, hT_single, Complex.coe_smul]
    rw [hbi, hbj, hη_smul_left, hη_smul_right]
    have hneg : u j = -(Complex.I • (Complex.I • u j)) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]
    conv_lhs => rw [hneg]
    rw [hη_neg_right, hη]
    have hmv : H *ᵥ WithLp.ofLp (Complex.I • u j) =
        (Complex.I * (d j : ℂ)) • WithLp.ofLp (u j) := by
      change H *ᵥ (Complex.I • WithLp.ofLp (u j)) = _
      rw [Matrix.mulVec_smul, hu_mulVec, smul_smul]
    rw [hmv, dotProduct_smul, hu_inner, smul_eq_mul]
    split_ifs <;> simp
  have h₀₁ : ∀ i j : Fin n, η ![b_T (i, 0), b_T (j, 1)] = if i = j then 1 else 0 := fun i j ↦ by
    have hbi : b_T (i, 0) = c i • u i := by
      dsimp only [b_T, b_std_pair]; simp only [ite_true, hT_single, Complex.coe_smul]
    have hbj : b_T (j, 1) = Complex.I • (c j • u j) := by
      dsimp only [b_T, b_std_pair]
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ite_false, hT_Isingle, Complex.coe_smul]
    rw [hbi, hbj, hη]
    have hdot : star (WithLp.ofLp (c i • u i)) ⬝ᵥ (H *ᵥ WithLp.ofLp (c j • u j)) =
        ((c i * c j * d j : ℝ) : ℂ) * (if i = j then (1 : ℂ) else 0) := by
      change star (c i • WithLp.ofLp (u i)) ⬝ᵥ (H *ᵥ (c j • WithLp.ofLp (u j))) = _
      rw [← Complex.coe_smul, ← Complex.coe_smul, star_smul, RCLike.star_def, Complex.conj_ofReal,
        Matrix.mulVec_smul, hu_mulVec, smul_smul, smul_dotProduct, dotProduct_smul, hu_inner,
        smul_eq_mul, smul_eq_mul]
      push_cast; ring
    rw [hdot]
    split_ifs with h
    · subst h
      simp only [mul_one, Complex.ofReal_re]
      dsimp only [c]
      have hsq : Real.sqrt (2 * d i) * Real.sqrt (2 * d i) = 2 * d i :=
        Real.mul_self_sqrt (mul_nonneg zero_le_two (hd_pos i).le)
      have hne : Real.sqrt (2 * d i) ≠ 0 :=
        (Real.sqrt_pos.mpr (mul_pos zero_lt_two (hd_pos i))).ne'
      field_simp [hne]; linarith
    · simp
  have hwp_T : (η.wedgePow n) (fun r ↦ b_T (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))) =
      (n.factorial : ℝ) :=
    ContinuousAlternatingMap.wedgePow_apply_finProdFinEquiv η b_T h₀₀ h₀₁
  -- Build the standard real basis `e_std` of `EuclideanSpace ℂ (Fin n)` indexed by `Fin (2 * n)`.
  let idxEquiv : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let e_std : Module.Basis (Fin (2 * n)) ℝ (EuclideanSpace ℂ (Fin n)) :=
    (((EuclideanSpace.basisFun (Fin n × Fin 2) ℝ).map (realCoordEquiv n)).toBasis).reindex idxEquiv
  have he_std (r : Fin (2 * n)) :
      e_std r = b_std_pair (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)) := by
    have hidx : idxEquiv.symm r = finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r) := rfl
    rw [Module.Basis.reindex_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.map_apply,
      hidx, EuclideanSpace.basisFun_apply]
    set p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
    rcases p with ⟨j, k⟩
    fin_cases k
    · simpa [b_std_pair] using realCoordEquiv_single_zero n j
    · simpa [b_std_pair] using realCoordEquiv_single_one n j
  have hcomp_eq : (fun r ↦ b_T (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r))) =
      T.restrictScalars ℝ ∘ e_std := by
    ext r; simp only [Function.comp_apply, LinearMap.coe_restrictScalars, he_std, b_T]
  -- Evaluate `(η.wedgePow n) (T ∘ e_std) = (η.wedgePow n) e_std * (T.restrictScalars ℝ).det`.
  have halt_det : (η.wedgePow n) (T.restrictScalars ℝ ∘ e_std) =
      (η.wedgePow n) e_std * (T.restrictScalars ℝ).det := by
    have heq := congrArg (fun A : AlternatingMap ℝ (EuclideanSpace ℂ (Fin n)) ℝ (Fin (2 * n)) ↦
        A (T.restrictScalars ℝ ∘ e_std))
      (AlternatingMap.eq_smul_basis_det e_std (η.wedgePow n).toAlternatingMap)
    change (η.wedgePow n) (T.restrictScalars ℝ ∘ e_std) =
      (η.wedgePow n) e_std * e_std.det (T.restrictScalars ℝ ∘ e_std) at heq
    rw [heq]; congr 1
    rw [Module.Basis.det_apply, ← LinearMap.det_toMatrix e_std]
    congr 1; ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  -- Compute `(T.restrictScalars ℝ).det = Complex.normSq T.det = ((2 : ℝ) ^ n * H.det.re)⁻¹`.
  have hmat_T : LinearMap.toMatrix bC bC T =
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
        Matrix.diagonal (fun j ↦ (c j : ℂ)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.mul_diagonal]
    have hbC_j : bC j = EuclideanSpace.single j (1 : ℂ) := by
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rw [hbC_j, hT_single]
    have hrepr : bC.repr ((c j : ℂ) • u j) i = ((c j : ℂ) • u j).ofLp i := by
      rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [hrepr, PiLp.smul_apply, smul_eq_mul, hH.eigenvectorUnitary_apply i j]
    exact mul_comm _ _
  have hU_normSq : Complex.normSq (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ).det = 1 := by
    let U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary
    have hmul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    have hdet : star U.det * U.det = 1 := by
      have h1 := congrArg Matrix.det hmul
      rwa [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at h1
    have hre := congrArg Complex.re hdet
    rw [Complex.normSq_apply]
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul,
      sub_neg_eq_add, Complex.one_re] at hre
    exact hre
  have hH_det_re : H.det.re = ∏ j : Fin n, d j := by
    rw [hH.det_eq_prod_eigenvalues]
    simp [d, ← Complex.ofReal_prod]
  have hdet_pos : 0 < (2 : ℝ) ^ n * H.det.re := by
    rw [hH_det_re]; exact mul_pos (by positivity) (Finset.prod_pos fun j _ ↦ hd_pos j)
  have hdet_T : (T.restrictScalars ℝ).det = ((2 : ℝ) ^ n * H.det.re)⁻¹ := by
    rw [LinearMap.det_restrictScalars_eq_normSq, ← LinearMap.det_toMatrix bC, hmat_T,
      Matrix.det_mul, Matrix.det_diagonal, map_mul, hU_normSq, one_mul, map_prod]
    have hprod_c : ∏ j : Fin n, Complex.normSq (c j : ℂ) = ∏ j : Fin n, (2 * d j)⁻¹ := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.normSq_ofReal]
      dsimp only [c]
      rw [← mul_inv, Real.mul_self_sqrt (mul_nonneg zero_le_two (hd_pos j).le)]
    rw [hprod_c, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, hH_det_re]
  rw [hcomp_eq, halt_det, hdet_T] at hwp_T
  have heval_eq : (η.wedgePow n) e_std = (η.wedgePow n) (fun r : Fin (2 * n) ↦
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
      if p.2 = 0 then EuclideanSpace.single p.1 (1 : ℂ)
      else Complex.I • EuclideanSpace.single p.1 (1 : ℂ)) := by
    congr 1; funext r; exact he_std r
  rw [← heval_eq]
  have hmul := congrArg (· * ((2 : ℝ) ^ n * H.det.re)) hwp_T
  rw [mul_assoc, inv_mul_cancel₀ hdet_pos.ne', mul_one] at hmul
  linarith

end WedgePowDet

/-! ### Part 3: Manifold chart Complex Evans–Krylov `C^{2,α}` a priori estimate -/

section ManifoldC2Alpha

/-- Convenience constructor for `HolderOnWith` from a pointwise `dist` inequality. -/
private lemma holderOnWith_of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C α : ℝ≥0} {f : X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ)) :
    HolderOnWith C α f s := fun x hx y hy ↦ by
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg α.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (h x hx y hy)

/-- Compactness ellipticity and `C^{2,α}` bounds for a smooth strictly plurisubharmonic potential
`u₀` on a closed ball `closedBall y₀ R` in `EuclideanSpace ℂ (Fin n)`. -/
private lemma smooth_background_levi_bounds {n : ℕ} (hn : 0 < n) {y₀ : EuclideanSpace ℂ (Fin n)}
    {R : ℝ} (hR : 0 < R) {u₀ : EuclideanSpace ℂ (Fin n) → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hpos : ∀ y ∈ closedBall y₀ R, ∀ v : EuclideanSpace ℂ (Fin n), v ≠ 0 →
      0 < (leviForm u₀ y v v).re) :
    ∃ (lam₀ Lam₀ C₂₀ : ℝ), 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧ 0 ≤ C₂₀ ∧
      (∀ y ∈ closedBall y₀ R, ∀ v : EuclideanSpace ℂ (Fin n),
        lam₀ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp v)).re ∧
        (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp v)).re ≤ Lam₀ * ‖v‖ ^ 2) ∧
      (∀ y ∈ closedBall y₀ R, ‖iteratedFDeriv ℝ 2 u₀ y‖ ≤ C₂₀) ∧
      (∀ α : ℝ≥0, (α : ℝ) ≤ 1 →
        ∃ C₀ : ℝ≥0, HolderOnWith C₀ α (iteratedFDeriv ℝ 2 u₀) (closedBall y₀ R)) := by
  have hcomp_B : IsCompact (closedBall y₀ R) := isCompact_closedBall y₀ R
  have hne_B : (closedBall y₀ R).Nonempty := ⟨y₀, mem_closedBall_self hR.le⟩
  have hcomp_S : IsCompact (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    isCompact_sphere 0 1
  have hne_S : (Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℂ), by simp⟩
  have hfd2_sm : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u₀)) :=
    (hu₀.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  let q : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) → ℝ :=
    fun p ↦ (leviForm u₀ p.1 p.2 p.2).re
  have hq_cont : Continuous q := by
    have heq : q = fun p ↦ (fderiv ℝ (fderiv ℝ u₀) p.1 p.2 p.2 +
        fderiv ℝ (fderiv ℝ u₀) p.1 (Complex.I • p.2) (Complex.I • p.2)) / 4 := by
      ext p; exact re_leviForm_apply u₀ p.1 p.2 p.2
    rw [heq]
    have h1 : Continuous (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        fderiv ℝ (fderiv ℝ u₀) p.1 p.2 p.2) :=
      ((hfd2_sm.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
    have h2 : Continuous (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) ↦
        fderiv ℝ (fderiv ℝ u₀) p.1 (Complex.I • p.2) (Complex.I • p.2)) :=
      ((hfd2_sm.continuous.comp continuous_fst).clm_apply
        (continuous_snd.const_smul Complex.I)).clm_apply (continuous_snd.const_smul Complex.I)
    exact (h1.add h2).div_const 4
  obtain ⟨⟨y_min, v_min⟩, ⟨hy_min, hv_min⟩, hmin⟩ :=
    (hcomp_B.prod hcomp_S).exists_isMinOn (hne_B.prod hne_S) hq_cont.continuousOn
  obtain ⟨⟨y_max, v_max⟩, ⟨hy_max, hv_max⟩, hmax⟩ :=
    (hcomp_B.prod hcomp_S).exists_isMaxOn (hne_B.prod hne_S) hq_cont.continuousOn
  set lam₀ : ℝ := q (y_min, v_min)
  set Lam₀ : ℝ := q (y_max, v_max)
  have hv_min_ne : v_min ≠ 0 := by
    intro h; rw [mem_sphere_zero_iff_norm, h, norm_zero] at hv_min; norm_num at hv_min
  have hlam₀ : 0 < lam₀ := hpos y_min hy_min v_min hv_min_ne
  have hlamLam₀ : lam₀ ≤ Lam₀ := hmin ⟨hy_max, hv_max⟩
  have hell₀ : ∀ y ∈ closedBall y₀ R, ∀ v : EuclideanSpace ℂ (Fin n),
      lam₀ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp v)).re ≤ Lam₀ * ‖v‖ ^ 2 := by
    intro y hy v
    rw [← leviForm_eq_dotProduct_leviMatrix u₀ y v v]
    by_cases hv : v = 0
    · subst hv; simp [leviForm_def]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      set w : EuclideanSpace ℂ (Fin n) := (‖v‖⁻¹ : ℝ) • v
      have hwS : w ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn),
          inv_mul_cancel₀ hvn.ne']
      have hscale : (leviForm u₀ y v v).re = q (y, w) * ‖v‖ ^ 2 := by
        have hv_eq : v = ‖v‖ • w := by
          dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
        conv_lhs => rw [hv_eq]
        dsimp only [q]
        rw [re_leviForm_apply, re_leviForm_apply]
        simp only [smul_comm Complex.I ‖v‖, map_smul, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hscale]
      exact ⟨mul_le_mul_of_nonneg_right (hmin ⟨hy, hwS⟩) (sq_nonneg ‖v‖),
        mul_le_mul_of_nonneg_right (hmax ⟨hy, hwS⟩) (sq_nonneg ‖v‖)⟩
  have hD2_cont : Continuous (fun y ↦ ‖iteratedFDeriv ℝ 2 u₀ y‖) :=
    (hu₀.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨y_c2, _, hy_c2⟩ := hcomp_B.exists_isMaxOn hne_B hD2_cont.continuousOn
  set C₂₀ : ℝ := ‖iteratedFDeriv ℝ 2 u₀ y_c2‖
  have hD2_lip : ∃ L : ℝ≥0, LipschitzOnWith L (iteratedFDeriv ℝ 2 u₀) (closedBall y₀ R) := by
    have hD2_sm : ContDiff ℝ ∞ (iteratedFDeriv ℝ 2 u₀) :=
      hu₀.iteratedFDeriv_right (m := ∞) (by simp)
    have hfd_cont : Continuous (fun y ↦ ‖fderiv ℝ (iteratedFDeriv ℝ 2 u₀) y‖) :=
      (hD2_sm.fderiv_right (m := ∞) (by simp)).continuous.norm
    obtain ⟨y_l, _, hy_l⟩ := hcomp_B.exists_isMaxOn hne_B hfd_cont.continuousOn
    set L_val : ℝ := ‖fderiv ℝ (iteratedFDeriv ℝ 2 u₀) y_l‖
    have hL_nn : 0 ≤ L_val := norm_nonneg (fderiv ℝ (iteratedFDeriv ℝ 2 u₀) y_l)
    refine ⟨L_val.toNNReal,
      (convex_closedBall y₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y _ ↦ hD2_sm.differentiable (by simp) y) fun y hy ↦ ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hy_l hy).trans_eq (Real.coe_toNNReal L_val hL_nn).symm
  have hD2_hol : ∀ α : ℝ≥0, (α : ℝ) ≤ 1 →
      ∃ C₀ : ℝ≥0, HolderOnWith C₀ α (iteratedFDeriv ℝ 2 u₀) (closedBall y₀ R) := by
    intro α hα1
    obtain ⟨L, hL⟩ := hD2_lip
    refine ⟨((L : ℝ) * (2 * R) ^ (1 - (α : ℝ))).toNNReal,
      holderOnWith_of_dist_le fun x hx y hy ↦ ?_⟩
    have hd_le : dist x y ≤ 2 * R := by
      calc dist x y ≤ dist x y₀ + dist y₀ y := dist_triangle x y₀ y
        _ = dist x y₀ + dist y y₀ := by rw [dist_comm y₀ y]
        _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
        _ = 2 * R := by ring
    have hpow : dist x y ≤ (2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by
      by_cases hxy : dist x y = 0
      · rw [hxy]; positivity
      · have hpos_d : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
        calc dist x y = dist x y ^ ((1 - (α : ℝ)) + (α : ℝ)) := by
              rw [sub_add_cancel, Real.rpow_one]
          _ = dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := Real.rpow_add hpos_d _ _
          _ ≤ (2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow dist_nonneg hd_le (sub_nonneg.mpr hα1)) (by positivity)
    rw [Real.coe_toNNReal _ (by positivity)]
    calc dist (iteratedFDeriv ℝ 2 u₀ x) (iteratedFDeriv ℝ 2 u₀ y)
        ≤ (L : ℝ) * dist x y := hL.dist_le_mul x hx y hy
      _ ≤ (L : ℝ) * ((2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow L.coe_nonneg
      _ = (L : ℝ) * (2 * R) ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ) := by ring
  exact ⟨lam₀, Lam₀, C₂₀, hlam₀, hlamLam₀, norm_nonneg _, hell₀, fun y hy ↦ hy_c2 hy, hD2_hol⟩

/-- Smoothness of `y ↦ (leviMatrix u₀ y).det.re` for a smooth potential `u₀`. -/
private lemma contDiff_leviMatrix_det_re {n : ℕ} {u₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu₀ : ContDiff ℝ ∞ u₀) :
    ContDiff ℝ ∞ (fun y ↦ (leviMatrix u₀ y).det.re) := by
  have hfd2_sm : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ u₀)) :=
    (hu₀.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
  have hentry_sm (i j : Fin n) : ContDiff ℝ ∞ (fun y ↦ (leviMatrix u₀ y) i j) := by
    have hre : ContDiff ℝ ∞ (fun y ↦ (leviForm u₀ y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)).re) := by
      have heq : (fun y ↦ (leviForm u₀ y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)).re) = fun y ↦
          (fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (fderiv ℝ u₀) y (Complex.I • EuclideanSpace.single i 1)
              (Complex.I • EuclideanSpace.single j 1)) / 4 := by
        ext y; exact re_leviForm_apply u₀ y _ _
      rw [heq]
      exact (((hfd2_sm.clm_apply contDiff_const).clm_apply contDiff_const).add
        ((hfd2_sm.clm_apply contDiff_const).clm_apply contDiff_const)).div_const 4
    have him : ContDiff ℝ ∞ (fun y ↦ (leviForm u₀ y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1)).im) := by
      have heq : (fun y ↦ (leviForm u₀ y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1)).im) = fun y ↦
          (fderiv ℝ (fderiv ℝ u₀) y (Complex.I • EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) -
            fderiv ℝ (fderiv ℝ u₀) y (EuclideanSpace.single i 1)
              (Complex.I • EuclideanSpace.single j 1)) / 4 := by
        ext y; exact im_leviForm_apply u₀ y _ _
      rw [heq]
      exact (((hfd2_sm.clm_apply contDiff_const).clm_apply contDiff_const).sub
        ((hfd2_sm.clm_apply contDiff_const).clm_apply contDiff_const)).div_const 4
    have hsplit : (fun y ↦ (leviMatrix u₀ y) i j) = fun y ↦
        ((leviForm u₀ y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).re : ℂ) +
        ((leviForm u₀ y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)).im : ℂ) *
          Complex.I := by
      ext y; exact (Complex.re_add_im _).symm
    rw [hsplit]
    exact (Complex.ofRealCLM.contDiff.comp hre).add
      ((Complex.ofRealCLM.contDiff.comp him).mul contDiff_const)
  have hdetC : ContDiff ℝ ∞ (fun y ↦ (leviMatrix u₀ y).det) := by
    have heq : (fun y ↦ (leviMatrix u₀ y).det) = fun y ↦
        ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, (leviMatrix u₀ y) (σ i) i := by
      ext y; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiff.sum fun σ _ ↦
      contDiff_const.mul (contDiff_prod fun i _ ↦ hentry_sm (σ i) i)
  exact Complex.reCLM.contDiff.comp hdetC

/-- Smoothness of `G₀ = log det (leviMatrix u₀)` at every point of `closedBall y₀ R`. -/
private lemma smooth_background_G_at {n : ℕ} {y₀ : EuclideanSpace ℂ (Fin n)}
    {R lam₀ Lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {u₀ : EuclideanSpace ℂ (Fin n) → ℝ} (hu₀ : ContDiff ℝ ∞ u₀)
    (hell₀ : ∀ y ∈ closedBall y₀ R, ∀ v : EuclideanSpace ℂ (Fin n),
      lam₀ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp v)).re ≤ Lam₀ * ‖v‖ ^ 2) :
    ∀ y ∈ closedBall y₀ R, ContDiffAt ℝ ∞ (fun y' ↦ Real.log (leviMatrix u₀ y').det.re) y := by
  have hdet_sm : ContDiff ℝ ∞ (fun y ↦ (leviMatrix u₀ y).det.re) := contDiff_leviMatrix_det_re hu₀
  intro y hy
  have hH := isHermitian_leviMatrix ((hu₀.of_le (by simp)).contDiffAt (x := y))
  obtain ⟨hpd, -, -, -, -⟩ := posDef_and_inv_bounds_of_loewner hlam₀ hH
    (fun v ↦ (hell₀ y hy v).1) (fun v ↦ (hell₀ y hy v).2)
  have hdet_pos : 0 < (leviMatrix u₀ y).det.re := by
    have hre : (leviMatrix u₀ y).det.re = ∏ i : Fin n, hH.eigenvalues i := by
      rw [hH.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod]
    rw [hre]
    exact Finset.prod_pos fun i _ ↦ hpd.eigenvalues_pos i
  exact hdet_sm.contDiffAt.log hdet_pos.ne'

/-- Lipschitz bound for any smooth function `G₀` on `closedBall y₀ R`. -/
private lemma smooth_G_lip_bound {n : ℕ} {y₀ : EuclideanSpace ℂ (Fin n)}
    {R : ℝ} (hR : 0 < R) {G₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hG₀_at : ∀ y ∈ closedBall y₀ R, ContDiffAt ℝ ∞ G₀ y) :
    ∃ B₁₀ : ℝ, 0 ≤ B₁₀ ∧ ContDiffOn ℝ 2 G₀ (ball y₀ R) ∧
      (∀ y₁ ∈ closedBall y₀ R, ∀ y₂ ∈ closedBall y₀ R, G₀ y₁ - G₀ y₂ ≤ B₁₀ * dist y₁ y₂) := by
  have hcomp_B : IsCompact (closedBall y₀ R) := isCompact_closedBall y₀ R
  have hne_B : (closedBall y₀ R).Nonempty := ⟨y₀, mem_closedBall_self hR.le⟩
  have hG₀_cd : ContDiffOn ℝ 2 G₀ (ball y₀ R) := fun y hy ↦
    ((hG₀_at y (ball_subset_closedBall hy)).of_le (by simp)).contDiffWithinAt
  have hfG₀_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ G₀ y‖) (closedBall y₀ R) := fun y hy ↦
    (((hG₀_at y hy).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 0)
      (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨y_b1, _, hy_b1⟩ := hcomp_B.exists_isMaxOn hne_B hfG₀_cont
  set B₁₀ : ℝ := ‖fderiv ℝ G₀ y_b1‖
  have hB₁₀_nn : 0 ≤ B₁₀ := norm_nonneg (fderiv ℝ G₀ y_b1)
  have hG₀_lip : ∀ y₁ ∈ closedBall y₀ R, ∀ y₂ ∈ closedBall y₀ R,
      G₀ y₁ - G₀ y₂ ≤ B₁₀ * dist y₁ y₂ := fun y₁ hy₁ y₂ hy₂ ↦ by
    have hnorm := (convex_closedBall y₀ R).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hG₀_at y hy).differentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0))
      (fun y hy ↦ hy_b1 hy) hy₂ hy₁
    rw [Real.norm_eq_abs, ← dist_eq_norm] at hnorm
    exact (le_abs_self _).trans hnorm
  exact ⟨B₁₀, hB₁₀_nn, hG₀_cd, hG₀_lip⟩

/-- Pure-Levi lower bound for any smooth function `G₀` on `closedBall y₀ R`. -/
private lemma smooth_G_levi_bound {n : ℕ} {y₀ : EuclideanSpace ℂ (Fin n)}
    {R : ℝ} (hR : 0 < R) {G₀ : EuclideanSpace ℂ (Fin n) → ℝ}
    (hG₀_at : ∀ y ∈ closedBall y₀ R, ContDiffAt ℝ ∞ G₀ y) :
    ∃ B₂₀ : ℝ, 0 ≤ B₂₀ ∧
      (∀ y ∈ closedBall y₀ R, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
        -(leviForm G₀ y v v).re ≤ B₂₀) := by
  have hG₀_d2_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ (fderiv ℝ G₀) y‖) (closedBall y₀ R) :=
    fun y hy ↦ ((((hG₀_at y hy).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.norm.continuousWithinAt
  obtain ⟨y_b2, _, hy_b2⟩ := (isCompact_closedBall y₀ R).exists_isMaxOn
    ⟨y₀, mem_closedBall_self hR.le⟩ hG₀_d2_cont
  set B₂₀ : ℝ := ‖fderiv ℝ (fderiv ℝ G₀) y_b2‖ / 2
  refine ⟨B₂₀, by positivity, fun y hy v hv ↦ ?_⟩
  rw [re_leviForm_apply]
  have h1 : |fderiv ℝ (fderiv ℝ G₀) y v v| ≤ ‖fderiv ℝ (fderiv ℝ G₀) y‖ := by
    calc |fderiv ℝ (fderiv ℝ G₀) y v v|
        = ‖fderiv ℝ (fderiv ℝ G₀) y v v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ G₀) y v‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ G₀) y‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ G₀) y‖ := by rw [hv, mul_one, mul_one]
  have h2 : |fderiv ℝ (fderiv ℝ G₀) y (Complex.I • v) (Complex.I • v)| ≤
      ‖fderiv ℝ (fderiv ℝ G₀) y‖ := by
    have hIv : ‖Complex.I • v‖ = 1 := by rw [norm_smul, Complex.norm_I, one_mul, hv]
    calc |fderiv ℝ (fderiv ℝ G₀) y (Complex.I • v) (Complex.I • v)|
        = ‖fderiv ℝ (fderiv ℝ G₀) y (Complex.I • v) (Complex.I • v)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ G₀) y (Complex.I • v)‖ * ‖Complex.I • v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ G₀) y‖ * ‖Complex.I • v‖) * ‖Complex.I • v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖fderiv ℝ (fderiv ℝ G₀) y‖ := by rw [hIv, mul_one, mul_one]
  have h3 : ‖fderiv ℝ (fderiv ℝ G₀) y‖ ≤ ‖fderiv ℝ (fderiv ℝ G₀) y_b2‖ := hy_b2 hy
  dsimp only [B₂₀]
  linarith [neg_le_abs (fderiv ℝ (fderiv ℝ G₀) y v v),
    neg_le_abs (fderiv ℝ (fderiv ℝ G₀) y (Complex.I • v) (Complex.I • v))]

/-- Local `C^{2,α}` Hölder bound on a small chart ball `closedBall z₁ δ` centered at any
`z₁ ∈ closedBall z₀ R_use`, obtained by pulling the manifold Monge–Ampère equation back to
`ball (e.symm z₁) r_e ⊆ EuclideanSpace ℂ (Fin n)` and invoking the Euclidean Evans–Krylov bound. -/
private lemma chart_c2alpha_on_small_ball
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (x₀ : M)
    {n : ℕ} (_hn_eq : Module.finrank ℂ E = n)
    (e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] E)
    (eR : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E)
    (heR : ∀ y, eR y = e y)
    {R_loc R_use R_euc r_e δ M₁ M₂ lam₀ Lam₀ lam Lam B₁₀ B₂₀ B₁ B₂ c_lo c_hi : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hM₁_norm : ‖(eR : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖ ≤ M₁)
    (hM₂_norm : ‖(eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖ ≤ M₂)
    (hR_use_lt : 4 * R_use < 4 * R_loc) (hR_euc : R_euc = M₂ * (4 * R_use))
    (hr_e_def : r_e = R_use / M₁) (hδ_def : δ = r_e / (4 * M₂))
    (hr_e : 0 < r_e) (hlam₀ : 0 < lam₀) (hlam : 0 < lam)
    (hlam_def : lam = c_lo * lam₀) (hLam_def : Lam = c_hi * Lam₀)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (_hc_lo : 0 < c_lo) (hc_hi : 0 < c_hi)
    {ρ : E → ℝ} (hρ_sm : ContDiff ℝ ∞ ρ)
    (hclosed_tgt_use : closedBall (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use) ⊆
      (extChartAt 𝓘(ℂ, E) x₀).target)
    (hρ_eq : ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_loc), ∀ v w : E,
      RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • w] = 2 * (leviForm ρ z v w).re)
    (hell₀ : ∀ y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
      ∀ v : EuclideanSpace ℂ (Fin n),
      lam₀ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix (ρ ∘ e) y *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix (ρ ∘ e) y *ᵥ WithLp.ofLp v)).re ≤ Lam₀ * ‖v‖ ^ 2)
    (hG₀_cd : ContDiffOn ℝ 2 (fun y ↦ Real.log (leviMatrix (ρ ∘ e) y).det.re)
      (ball (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc))
    (hG₀_lip : ∀ y₁ ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
      ∀ y₂ ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
      Real.log (leviMatrix (ρ ∘ e) y₁).det.re - Real.log (leviMatrix (ρ ∘ e) y₂).det.re ≤
        B₁₀ * dist y₁ y₂)
    (hG₀_levi : ∀ y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
      ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
      -(leviForm (fun y' ↦ Real.log (leviMatrix (ρ ∘ e) y').det.re) y v v).re ≤ B₂₀)
    {α C₀ C_euc : ℝ≥0}
    (hC₀_hol : HolderOnWith C₀ α (iteratedFDeriv ℝ 2 (ρ ∘ e))
      (closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc))
    (φ F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hC_euc : ∀ {y₁ : EuclideanSpace ℂ (Fin n)} {G : EuclideanSpace ℂ (Fin n) → ℝ},
      let u : EuclideanSpace ℂ (Fin n) → ℝ :=
        fun y ↦ ρ (e y) + φ ((extChartAt 𝓘(ℂ, E) x₀).symm (e y))
      (∀ y ∈ ball y₁ r_e, e y ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use) ∧
        y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc) →
      ContDiffOn ℝ 4 u (ball y₁ r_e) → ContDiffOn ℝ 2 G (ball y₁ r_e) →
      (∀ y ∈ ball y₁ r_e, ∀ v : EuclideanSpace ℂ (Fin n),
        lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
        (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2) →
      (∀ y ∈ ball y₁ r_e, Real.log (leviMatrix u y).det.re = G y) →
      (∀ a ∈ ball y₁ r_e, ∀ b ∈ ball y₁ r_e, G a - G b ≤ (B₁₀ + M₁ * B₁) * dist a b) →
      (∀ y ∈ ball y₁ r_e, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
        -(leviForm G y v v).re ≤ B₂₀ + M₁ ^ 2 * B₂) →
      HolderOnWith C_euc α (iteratedFDeriv ℝ 2 u) (closedBall y₁ (r_e / 4)))
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n))
    (hmet : ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use), ∀ v : E,
      c_lo * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v] ≤
        RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] ∧
      RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] ≤
        c_hi * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v])
    (hF_lip : ∀ z₁ ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use),
      ∀ z₂ ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use),
      F ((extChartAt 𝓘(ℂ, E) x₀).symm z₁) - F ((extChartAt 𝓘(ℂ, E) x₀).symm z₂) ≤
        B₁ * dist z₁ z₂)
    (hF_levi : ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use), ∀ v : E, ‖v‖ = 1 →
      -(leviForm (F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re ≤ B₂)
    {z₁ : E} (hz₁ : z₁ ∈ closedBall (extChartAt 𝓘(ℂ, E) x₀ x₀) R_use) :
    HolderOnWith
      ((C_euc + C₀) *
        ‖(eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖₊ ^ 2 *
        ‖(eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖₊ ^ (α : ℝ))
      α (iteratedFDeriv ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) (closedBall z₁ δ) := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set z₀ : E := extChartAt 𝓘(ℂ, E) x₀ x₀
  set y₀ : EuclideanSpace ℂ (Fin n) := e.symm z₀
  set y₁ : EuclideanSpace ℂ (Fin n) := e.symm z₁
  let u₀ : EuclideanSpace ℂ (Fin n) → ℝ := ρ ∘ e
  have he_eq : (e : EuclideanSpace ℂ (Fin n) → E) = eR := funext fun y ↦ (heR y).symm
  have he_cd : ContDiff ℝ ∞ (e : EuclideanSpace ℂ (Fin n) → E) := he_eq ▸ eR.contDiff
  have hu₀_sm : ContDiff ℝ ∞ u₀ := hρ_sm.comp he_cd
  let φ_ch : E → ℝ := φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let F_ch : E → ℝ := F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ u₀ y + φ_ch (e y)
  let G : EuclideanSpace ℂ (Fin n) → ℝ := fun y ↦ Real.log (leviMatrix u₀ y).det.re + F_ch (e y)
  have he_symm_eq (z : E) : eR.symm z = e.symm z := by
    apply e.injective
    rw [← heR, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hφ_cd : ContDiffOn ℝ ∞ φ_ch (extChartAt 𝓘(ℂ, E) x₀).target :=
    contMDiffOn_iff_contDiffOn.mp (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hF_cd : ContDiffOn ℝ ∞ F_ch (extChartAt 𝓘(ℂ, E) x₀).target :=
    contMDiffOn_iff_contDiffOn.mp (F.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
  have hR_use : 0 < R_use := by
    have : 0 < r_e * M₁ := mul_pos hr_e hM₁
    rw [hr_e_def, div_mul_cancel₀ _ hM₁.ne'] at this; exact this
  have hy_in_4R {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball y₁ r_e) :
      e y ∈ ball z₀ (4 * R_use) := by
    have hdist_z₁ : dist (e y) z₁ < R_use := by
      rw [dist_eq_norm]
      have h1 : ‖e y - z₁‖ = ‖eR (y - y₁)‖ := by
        rw [heR, map_sub, ContinuousLinearEquiv.apply_symm_apply]
      rw [h1]
      have h2 : ‖eR (y - y₁)‖ ≤ M₁ * dist y y₁ := by
        rw [dist_eq_norm]
        exact (eR.toContinuousLinearMap.le_opNorm (y - y₁)).trans
          (mul_le_mul_of_nonneg_right hM₁_norm (norm_nonneg _))
      calc ‖eR (y - y₁)‖ ≤ M₁ * dist y y₁ := h2
        _ < M₁ * r_e := mul_lt_mul_of_pos_left (mem_ball.mp hy) hM₁
        _ = R_use := by rw [hr_e_def]; field_simp [hM₁.ne']
    rw [mem_ball]
    calc dist (e y) z₀ ≤ dist (e y) z₁ + dist z₁ z₀ := dist_triangle _ _ _
      _ < R_use + R_use := add_lt_add_of_lt_of_le hdist_z₁ (mem_closedBall.mp hz₁)
      _ < 4 * R_use := by linarith
  have hball_e_sub : ball y₁ r_e ⊆ ball y₀ R_euc := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm, hR_euc]
    have h1 : ‖y - y₀‖ = ‖eR.symm (e y - z₀)‖ := by
      rw [he_symm_eq, map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1]
    have h2 : ‖eR.symm (e y - z₀)‖ ≤ M₂ * dist (e y) z₀ := by
      rw [dist_eq_norm]
      exact (eR.symm.toContinuousLinearMap.le_opNorm (e y - z₀)).trans
        (mul_le_mul_of_nonneg_right hM₂_norm (norm_nonneg _))
    exact h2.trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp (hy_in_4R hy)) hM₂)
  have hy_in_bg {y : EuclideanSpace ℂ (Fin n)} (hy : y ∈ ball y₁ r_e) :
      y ∈ closedBall y₀ R_euc := ball_subset_closedBall (hball_e_sub hy)
  have hu_cd : ContDiffOn ℝ 4 u (ball y₁ r_e) :=
    (hu₀_sm.of_le (by simp)).contDiffOn.add
      ((hφ_cd.of_le (by simp)).comp (he_cd.of_le (by simp)).contDiffOn
        fun y hy ↦ hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy)))
  have hG_cd : ContDiffOn ℝ 2 G (ball y₁ r_e) :=
    (hG₀_cd.mono hball_e_sub).add
      ((hF_cd.of_le (by simp)).comp (he_cd.of_le (by simp)).contDiffOn
        fun y hy ↦ hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy)))
  have hpert_levi (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ ball y₁ r_e)
      (v w : EuclideanSpace ℂ (Fin n)) :
      RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ (e y) ![e v, Complex.I • e w] =
        2 * (leviForm u y v w).re := by
    have hey4 : e y ∈ ball z₀ (4 * R_use) := hy_in_4R hy
    have hey_loc : e y ∈ ball z₀ (4 * R_loc) := ball_subset_ball hR_use_lt.le hey4
    have hey_tgt : e y ∈ (extChartAt 𝓘(ℂ, E) x₀).target :=
      hclosed_tgt_use (ball_subset_closedBall hey4)
    have hadd : RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ (e y) ![e v, Complex.I • e w] =
        RoughForm.inChartAt σ.1 x₀ (e y) ![e v, Complex.I • e w] +
        RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ (e y) ![e v, Complex.I • e w] := by
      simp [SmoothTwoForm.perturbedForm_def, RoughForm.inChartAt_apply]
    rw [hadd, hρ_eq (e y) hey_loc (e v) (e w),
      realIDelDelBar_inChartAt_eval_I φ x₀ hey_tgt (e v) (e w)]
    have h1 : leviForm u₀ y v w = leviForm ρ (e y) (e v) (e w) := by
      have h := leviForm_comp_apply (f := ρ) (g := e)
        ((hρ_sm.of_le (by simp)).contDiffAt (x := e y)) e.contDiff.contDiffAt v w
      rw [e.hasFDerivAt.fderiv] at h; exact h
    have h2 : leviForm (φ_ch ∘ e) y v w = leviForm φ_ch (e y) (e v) (e w) := by
      have h := leviForm_comp_apply (f := φ_ch) (g := e)
        (((hφ_cd.of_le (by simp)).contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hey_tgt))) e.contDiff.contDiffAt v w
      rw [e.hasFDerivAt.fderiv] at h; exact h
    have hsum_re : (leviForm u y v w).re =
        (leviForm u₀ y v w).re + (leviForm (φ_ch ∘ e) y v w).re := by
      have hu₀_2 : ContDiffAt ℝ 2 u₀ y := (hu₀_sm.of_le (by simp)).contDiffAt
      have hφe_2 : ContDiffAt ℝ 2 (φ_ch ∘ e) y :=
        ((hφ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hey_tgt)).comp y
          (he_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      have hfd_add : fderiv ℝ (fderiv ℝ u) y =
          fderiv ℝ (fderiv ℝ u₀) y + fderiv ℝ (fderiv ℝ (φ_ch ∘ e)) y := by
        have hev : fderiv ℝ u =ᶠ[𝓝 y]
            fun y' ↦ fderiv ℝ u₀ y' + fderiv ℝ (φ_ch ∘ e) y' := by
          filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
          have hd1 : DifferentiableAt ℝ u₀ y' := (hu₀_sm.differentiable (by simp)) y'
          have hd2 : DifferentiableAt ℝ (φ_ch ∘ e) y' :=
            (((hφ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
              ((isOpen_extChartAt_target x₀).mem_nhds
                (hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy'))))).comp y'
              (he_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt).differentiableAt
              (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
          exact fderiv_fun_add hd1 hd2
        rw [hev.fderiv_eq]
        exact fderiv_fun_add
          ((hu₀_2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
          ((hφe_2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      rw [re_leviForm_apply, re_leviForm_apply, re_leviForm_apply, hfd_add]
      simp only [add_apply]; ring
    rw [hsum_re, h1, h2]; ring
  have hu_bounds : ∀ y ∈ ball y₁ r_e, ∀ v : EuclideanSpace ℂ (Fin n),
      lam * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ∧
      (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp v)).re ≤ Lam * ‖v‖ ^ 2 := by
    intro y hy v
    have hey4 : e y ∈ ball z₀ (4 * R_use) := hy_in_4R hy
    have hey_loc : e y ∈ ball z₀ (4 * R_loc) := ball_subset_ball hR_use_lt.le hey4
    have hmet_y := hmet (e y) hey4 (e v)
    rw [hpert_levi y hy v v, hρ_eq (e y) hey_loc (e v) (e v)] at hmet_y
    have h1 : leviForm u₀ y v v = leviForm ρ (e y) (e v) (e v) := by
      have h := leviForm_comp_apply (f := ρ) (g := e)
        ((hρ_sm.of_le (by simp)).contDiffAt (x := e y)) e.contDiff.contDiffAt v v
      rw [e.hasFDerivAt.fderiv] at h; exact h
    rw [← h1] at hmet_y
    rw [← leviForm_eq_dotProduct_leviMatrix u y v v]
    have hbg := hell₀ y (hy_in_bg hy) v
    rw [← leviForm_eq_dotProduct_leviMatrix u₀ y v v] at hbg
    constructor
    · rw [hlam_def]; nlinarith
    · rw [hLam_def]; nlinarith
  have hu_eq : ∀ y ∈ ball y₁ r_e, Real.log (leviMatrix u y).det.re = G y := by
    intro y hy
    have hey4 : e y ∈ ball z₀ (4 * R_use) := hy_in_4R hy
    have hey_loc : e y ∈ ball z₀ (4 * R_loc) := ball_subset_ball hR_use_lt.le hey4
    let ω₀ : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
      (RoughForm.inChartAt σ.1 x₀ (e y)).compContinuousLinearMap eR.toContinuousLinearMap
    let ω₁ : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ :=
      (RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ (e y)).compContinuousLinearMap
        eR.toContinuousLinearMap
    have hω₀_rep : ∀ v w : EuclideanSpace ℂ (Fin n),
        ω₀ ![v, Complex.I • w] =
          2 * (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u₀ y *ᵥ WithLp.ofLp w)).re := by
      intro v w
      have h1 : ω₀ ![v, Complex.I • w] =
          RoughForm.inChartAt σ.1 x₀ (e y) ![e v, Complex.I • e w] := by
        simp only [ω₀, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; ext k; fin_cases k
        · exact heR v
        · exact (heR (Complex.I • w)).trans (map_smul e Complex.I w)
      rw [h1, hρ_eq (e y) hey_loc (e v) (e w), ← leviForm_eq_dotProduct_leviMatrix u₀ y v w]
      congr 2
      have h := leviForm_comp_apply (f := ρ) (g := e)
        ((hρ_sm.of_le (by simp)).contDiffAt (x := e y)) e.contDiff.contDiffAt v w
      rw [e.hasFDerivAt.fderiv] at h; exact h.symm
    have hω₁_rep : ∀ v w : EuclideanSpace ℂ (Fin n),
        ω₁ ![v, Complex.I • w] =
          2 * (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix u y *ᵥ WithLp.ofLp w)).re := by
      intro v w
      have h1 : ω₁ ![v, Complex.I • w] =
          RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ (e y) ![e v, Complex.I • e w] := by
        simp only [ω₁, ContinuousAlternatingMap.compContinuousLinearMap_apply]
        congr 1; ext k; fin_cases k
        · exact heR v
        · exact (heR (Complex.I • w)).trans (map_smul e Complex.I w)
      rw [h1, hpert_levi y hy v w, leviForm_eq_dotProduct_leviMatrix u y v w]
    have hH₀ := isHermitian_leviMatrix ((hu₀_sm.of_le (by simp)).contDiffAt (x := y))
    obtain ⟨hpd₀, -, -, -, -⟩ := posDef_and_inv_bounds_of_loewner hlam₀ hH₀
      (fun v ↦ (hell₀ y (hy_in_bg hy) v).1) (fun v ↦ (hell₀ y (hy_in_bg hy) v).2)
    have hH₁ := isHermitian_leviMatrix
      ((hu_cd.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num))
    obtain ⟨hpd₁, -, -, -, -⟩ := posDef_and_inv_bounds_of_loewner hlam hH₁
      (fun v ↦ (hu_bounds y hy v).1) (fun v ↦ (hu_bounds y hy v).2)
    have hwp₀ := wedgePow_eq_factorial_mul_two_pow_mul_det_re ω₀ hH₀ hpd₀ hω₀_rep
    have hwp₁ := wedgePow_eq_factorial_mul_two_pow_mul_det_re ω₁ hH₁ hpd₁ hω₁_rep
    have hwp_eq : ω₁.wedgePow n = Real.exp (F_ch (e y)) • ω₀.wedgePow n := by
      have hpt := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) ↦
          (RoughForm.inChartAt α.1 x₀ (e y)).compContinuousLinearMap eR.toContinuousLinearMap) hMA
      have hin_wp (τ : SmoothTwoForm 𝓘(ℝ, E) M) :
          (RoughForm.inChartAt (τ.wedgePow n).1 x₀ (e y)).compContinuousLinearMap
              eR.toContinuousLinearMap =
            ((RoughForm.inChartAt τ.1 x₀ (e y)).compContinuousLinearMap
              eR.toContinuousLinearMap).wedgePow n := by
        ext v
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          RoughForm.inChartAt_apply, SmoothForm.wedgePow_apply]
        have h1 := ContinuousAlternatingMap.wedgePow_compContinuousLinearMap
          (τ.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)))
          ((mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
            (range 𝓘(ℝ, E)) (e y)).comp (eR : EuclideanSpace ℂ (Fin n) →L[ℝ] E)) n
        have h2 := congrArg (fun A : EuclideanSpace ℂ (Fin n) [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ A v) h1
        refine h2.trans (congrArg
          (fun A : EuclideanSpace ℂ (Fin n) [⋀^Fin 2]→L[ℝ] ℝ ↦ (A.wedgePow n) v) ?_)
        ext w; simp [RoughForm.inChartAt_apply]; rfl
      have hin_smul :
          (RoughForm.inChartAt (SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow n)).1
            x₀ (e y)).compContinuousLinearMap eR.toContinuousLinearMap =
            Real.exp (F_ch (e y)) •
              (RoughForm.inChartAt (σ.wedgePow n).1 x₀ (e y)).compContinuousLinearMap
                eR.toContinuousLinearMap := by
        ext v
        simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
          RoughForm.inChartAt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
          SmoothForm.coe_funSMulₗ, expContMDiffMap_apply, F_ch, Function.comp_apply]
        rfl
      rw [hin_wp, hin_smul, hin_wp] at hpt
      exact hpt
    have hval_eq := congrArg (fun A : EuclideanSpace ℂ (Fin n) [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦
        A (fun r : Fin (2 * n) ↦
          let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
          if p.2 = 0 then EuclideanSpace.single p.1 (1 : ℂ)
          else Complex.I • EuclideanSpace.single p.1 (1 : ℂ))) hwp_eq
    rw [hwp₁, ContinuousAlternatingMap.smul_apply, hwp₀, smul_eq_mul] at hval_eq
    have hfac_ne : ((n.factorial : ℝ) * (2 : ℝ) ^ n) ≠ 0 := by positivity
    have hdet_eq : (leviMatrix u y).det.re =
        Real.exp (F_ch (e y)) * (leviMatrix u₀ y).det.re := by
      apply mul_left_cancel₀ hfac_ne; linarith
    have hdet₀_pos : 0 < (leviMatrix u₀ y).det.re := by
      have hre : (leviMatrix u₀ y).det.re = ∏ i : Fin n, hH₀.eigenvalues i := by
        rw [hH₀.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod]
      rw [hre]
      exact Finset.prod_pos fun i _ ↦ hpd₀.eigenvalues_pos i
    rw [hdet_eq, Real.log_mul (Real.exp_pos _).ne' hdet₀_pos.ne', Real.log_exp]
    dsimp only [G]; ring
  have hG_lip : ∀ a ∈ ball y₁ r_e, ∀ b ∈ ball y₁ r_e, G a - G b ≤ (B₁₀ + M₁ * B₁) * dist a b := by
    intro a ha b hb
    have h1 := hG₀_lip a (hy_in_bg ha) b (hy_in_bg hb)
    have h2 := hF_lip (e a) (hy_in_4R ha) (e b) (hy_in_4R hb)
    have hdist : dist (e a) (e b) ≤ M₁ * dist a b := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsub : e a - e b = eR (a - b) := by rw [heR, map_sub]
      rw [hsub]
      exact (eR.toContinuousLinearMap.le_opNorm (a - b)).trans
        (mul_le_mul_of_nonneg_right hM₁_norm (norm_nonneg _))
    dsimp only [G, F_ch, Function.comp_apply]
    nlinarith
  have hG_levi : ∀ y ∈ ball y₁ r_e, ∀ v : EuclideanSpace ℂ (Fin n), ‖v‖ = 1 →
      -(leviForm G y v v).re ≤ B₂₀ + M₁ ^ 2 * B₂ := by
    intro y hy v hv
    have hG₀_at : ContDiffAt ℝ 2 (fun y' ↦ Real.log (leviMatrix u₀ y').det.re) y :=
      hG₀_cd.contDiffAt (isOpen_ball.mem_nhds (hball_e_sub hy))
    have hFe_at : ContDiffAt ℝ 2 (F_ch ∘ e) y :=
      ((hF_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds
          (hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy))))).comp y
        (he_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
    have hsum : (leviForm G y v v).re =
        (leviForm (fun y' ↦ Real.log (leviMatrix u₀ y').det.re) y v v).re +
        (leviForm (F_ch ∘ e) y v v).re := by
      have hfd : fderiv ℝ (fderiv ℝ G) y =
          fderiv ℝ (fderiv ℝ (fun y' ↦ Real.log (leviMatrix u₀ y').det.re)) y +
          fderiv ℝ (fderiv ℝ (F_ch ∘ e)) y := by
        have hev : fderiv ℝ G =ᶠ[𝓝 y]
            fun y' ↦ fderiv ℝ (fun y'' ↦ Real.log (leviMatrix u₀ y'').det.re) y' +
              fderiv ℝ (F_ch ∘ e) y' := by
          filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
          exact fderiv_fun_add
            ((hG₀_cd.contDiffAt (isOpen_ball.mem_nhds (hball_e_sub hy'))).differentiableAt
              (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
            ((((hF_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
              ((isOpen_extChartAt_target x₀).mem_nhds
                (hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy'))))).comp y'
              (he_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt).differentiableAt
              (by norm_num : (2 : WithTop ℕ∞) ≠ 0))
        rw [hev.fderiv_eq]
        exact fderiv_fun_add
          ((hG₀_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
          ((hFe_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      simp only [re_leviForm_apply, hfd, add_apply]; ring
    have hcomp : leviForm (F_ch ∘ e) y v v = leviForm F_ch (e y) (e v) (e v) := by
      have h := leviForm_comp_apply (f := F_ch) (g := e)
        ((hF_cd.of_le (by simp)).contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds
            (hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy)))))
        e.contDiff.contDiffAt v v
      rw [e.hasFDerivAt.fderiv] at h; exact h
    have h1 : -(leviForm (fun y' ↦ Real.log (leviMatrix u₀ y').det.re) y v v).re ≤ B₂₀ :=
      hG₀_levi y (hy_in_bg hy) v hv
    have h2 : -(leviForm F_ch (e y) (e v) (e v)).re ≤ M₁ ^ 2 * B₂ := by
      by_cases hev0 : e v = 0
      · rw [hev0]; simp only [leviForm_def, map_zero, Complex.zero_re, neg_zero]; positivity
      · have hn_pos : 0 < ‖e v‖ := norm_pos_iff.mpr hev0
        set w : E := ‖e v‖⁻¹ • e v
        have hw1 : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
            inv_mul_cancel₀ hn_pos.ne']
        have hscale : (leviForm F_ch (e y) (e v) (e v)).re =
            ‖e v‖ ^ 2 * (leviForm F_ch (e y) w w).re := by
          have hev_eq : e v = ‖e v‖ • w := by
            dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul]
          conv_lhs => rw [hev_eq]
          rw [re_leviForm_apply, re_leviForm_apply]
          simp only [smul_comm Complex.I ‖e v‖, map_smul, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul]; ring
        have hev_le : ‖e v‖ ≤ M₁ := by
          have h0 : ‖e v‖ = ‖eR v‖ := congrArg norm (heR v).symm
          rw [h0]
          have := (eR.toContinuousLinearMap.le_opNorm v).trans
            (mul_le_mul_of_nonneg_right hM₁_norm (norm_nonneg _))
          rwa [hv, mul_one] at this
        have hsq : ‖e v‖ ^ 2 ≤ M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hev_le 2
        rw [hscale]
        have hFl := hF_levi (e y) (hy_in_4R hy) w hw1
        nlinarith [sq_nonneg ‖e v‖]
    rw [hsum, hcomp]; linarith
  have hu_hol : HolderOnWith C_euc α (iteratedFDeriv ℝ 2 u) (closedBall y₁ (r_e / 4)) :=
    hC_euc (fun y hy ↦ ⟨hy_in_4R hy, hy_in_bg hy⟩) hu_cd hG_cd hu_bounds hu_eq hG_lip hG_levi
  have hφe_hol : HolderOnWith (C_euc + C₀) α (iteratedFDeriv ℝ 2 (φ_ch ∘ eR))
      (closedBall y₁ (r_e / 4)) := by
    refine holderOnWith_of_dist_le fun a ha b hb ↦ ?_
    have ha_in : a ∈ ball y₁ r_e := closedBall_subset_ball (by linarith) ha
    have hb_in : b ∈ ball y₁ r_e := closedBall_subset_ball (by linarith) hb
    have hφe_eq : φ_ch ∘ eR = φ_ch ∘ e := funext fun y' ↦ congrArg φ_ch (heR y')
    have hsub (y : EuclideanSpace ℂ (Fin n)) (hy : y ∈ ball y₁ r_e) :
        iteratedFDeriv ℝ 2 (φ_ch ∘ eR) y = iteratedFDeriv ℝ 2 u y - iteratedFDeriv ℝ 2 u₀ y := by
      have hφe_at : ContDiffAt ℝ 2 (φ_ch ∘ e) y :=
        ((hφ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds
            (hclosed_tgt_use (ball_subset_closedBall (hy_in_4R hy))))).comp y
          (he_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      have hadd := iteratedFDeriv_add_apply (f := u₀) (g := φ_ch ∘ e)
        ((hu₀_sm.of_le (by simp)).contDiffAt (x := y)) hφe_at
      rw [hφe_eq]; exact eq_sub_of_add_eq' hadd.symm
    rw [hsub a ha_in, hsub b hb_in, dist_eq_norm]
    have htri : ‖(iteratedFDeriv ℝ 2 u a - iteratedFDeriv ℝ 2 u₀ a) -
        (iteratedFDeriv ℝ 2 u b - iteratedFDeriv ℝ 2 u₀ b)‖ ≤
        dist (iteratedFDeriv ℝ 2 u a) (iteratedFDeriv ℝ 2 u b) +
        dist (iteratedFDeriv ℝ 2 u₀ a) (iteratedFDeriv ℝ 2 u₀ b) := by
      rw [dist_eq_norm, dist_eq_norm,
        show (iteratedFDeriv ℝ 2 u a - iteratedFDeriv ℝ 2 u₀ a) -
          (iteratedFDeriv ℝ 2 u b - iteratedFDeriv ℝ 2 u₀ b) =
          (iteratedFDeriv ℝ 2 u a - iteratedFDeriv ℝ 2 u b) -
          (iteratedFDeriv ℝ 2 u₀ a - iteratedFDeriv ℝ 2 u₀ b) by abel]
      exact norm_sub_le _ _
    have h1 := hu_hol.dist_le ha hb
    have h2 := hC₀_hol.dist_le (hy_in_bg ha_in) (hy_in_bg hb_in)
    push_cast; linarith
  have hpre_sub : (eR : EuclideanSpace ℂ (Fin n) → E) ⁻¹' closedBall z₁ δ ⊆
      closedBall y₁ (r_e / 4) := fun y hy ↦ by
    rw [mem_preimage, mem_closedBall] at hy
    rw [mem_closedBall, dist_eq_norm]
    have h1 : ‖y - y₁‖ = ‖eR.symm (eR y - z₁)‖ := by
      rw [he_symm_eq, heR, map_sub, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1]
    have h2 : ‖eR.symm (eR y - z₁)‖ ≤ M₂ * dist (eR y) z₁ := by
      rw [dist_eq_norm]
      exact (eR.symm.toContinuousLinearMap.le_opNorm (eR y - z₁)).trans
        (mul_le_mul_of_nonneg_right hM₂_norm (norm_nonneg _))
    calc ‖eR.symm (eR y - z₁)‖ ≤ M₂ * dist (eR y) z₁ := h2
      _ ≤ M₂ * δ := mul_le_mul_of_nonneg_left hy hM₂.le
      _ = r_e / 4 := by rw [hδ_def]; field_simp [hM₂.ne']
  exact eR.holderOnWith_iteratedFDeriv_of_comp_right (s := closedBall z₁ δ) (f := φ_ch) (i := 2)
    (hφe_hol.mono hpre_sub)

/-- Background local Kähler potential and Euclidean coordinate frame around a point `x₀ : M`,
shared by both the `C²`-bounded and `C⁰`-only manifold chart Evans–Krylov estimates. -/
private structure ChartBackground
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (x₀ : M) where
  e : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃L[ℂ] E
  eR : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) ≃L[ℝ] E
  heR : ∀ y, eR y = e y
  R_loc : ℝ
  R_use : ℝ
  R_euc : ℝ
  r_e : ℝ
  δ : ℝ
  M₁ : ℝ
  M₂ : ℝ
  lam₀ : ℝ
  Lam₀ : ℝ
  C₂₀ : ℝ
  B₁₀ : ℝ
  B₂₀ : ℝ
  M₀_bg : ℝ
  ρ : E → ℝ
  hR_use : 0 < R_use
  hM₁ : 0 < M₁
  hM₂ : 0 < M₂
  hM₁_norm : ‖(eR : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℝ] E)‖ ≤ M₁
  hM₂_norm : ‖(eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖ ≤ M₂
  hR_use_lt : 4 * R_use < 4 * R_loc
  hR_euc : R_euc = M₂ * (4 * R_use)
  hr_e_def : r_e = R_use / M₁
  hδ_def : δ = r_e / (4 * M₂)
  hr_e : 0 < r_e
  hδ : 0 < δ
  hlam₀ : 0 < lam₀
  hlamLam₀ : lam₀ ≤ Lam₀
  hC₂₀ : 0 ≤ C₂₀
  hB₁₀ : 0 ≤ B₁₀
  hB₂₀ : 0 ≤ B₂₀
  hM₀_bg_nn : 0 ≤ M₀_bg
  hρ_sm : ContDiff ℝ ∞ ρ
  hclosed_tgt_use : closedBall (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_use) ⊆
    (extChartAt 𝓘(ℂ, E) x₀).target
  hρ_eq : ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R_loc), ∀ v w : E,
    RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • w] = 2 * (leviForm ρ z v w).re
  hell₀ : ∀ y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
    ∀ v : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)),
    lam₀ * ‖v‖ ^ 2 ≤ (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix (ρ ∘ e) y *ᵥ WithLp.ofLp v)).re ∧
    (star (WithLp.ofLp v) ⬝ᵥ (leviMatrix (ρ ∘ e) y *ᵥ WithLp.ofLp v)).re ≤ Lam₀ * ‖v‖ ^ 2
  hD2₀ : ∀ y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
    ‖iteratedFDeriv ℝ 2 (ρ ∘ e) y‖ ≤ C₂₀
  hD2₀_hol : ∀ α : ℝ≥0, (α : ℝ) ≤ 1 →
    ∃ C₀ : ℝ≥0, HolderOnWith C₀ α (iteratedFDeriv ℝ 2 (ρ ∘ e))
      (closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc)
  hG₀_cd : ContDiffOn ℝ 2 (fun y ↦ Real.log (leviMatrix (ρ ∘ e) y).det.re)
    (ball (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc)
  hG₀_lip : ∀ y₁ ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
    ∀ y₂ ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
    Real.log (leviMatrix (ρ ∘ e) y₁).det.re - Real.log (leviMatrix (ρ ∘ e) y₂).det.re ≤
      B₁₀ * dist y₁ y₂
  hG₀_levi : ∀ y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc,
    ∀ v : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)), ‖v‖ = 1 →
    -(leviForm (fun y' ↦ Real.log (leviMatrix (ρ ∘ e) y').det.re) y v v).re ≤ B₂₀
  hM₀_bg : ∀ y ∈ closedBall (e.symm (extChartAt 𝓘(ℂ, E) x₀ x₀)) R_euc, |(ρ ∘ e) y| ≤ M₀_bg

/-- Construct a `ChartBackground` around any point `x₀` of a Kähler manifold `(M, σ)`. -/
private lemma exists_chart_background
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x₀ : M) (hn : 0 < Module.finrank ℂ E) :
    Nonempty (ChartBackground σ x₀) := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  set z₀ := extChartAt 𝓘(ℂ, E) x₀ x₀
  obtain ⟨R_loc, ρ, hR_loc, hclosed_tgt_loc, hρ_sm, hρ_eq⟩ := hσ.exists_local_kahlerPotential x₀
  set n := Module.finrank ℂ E
  let bC : Module.Basis (Fin n) ℂ E := Module.finBasis ℂ E
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] E :=
    ((WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).trans bC.equivFun.symm).toContinuousLinearEquiv
  let eR : EuclideanSpace ℂ (Fin n) ≃L[ℝ] E :=
    { (e.toLinearEquiv.restrictScalars ℝ) with
      continuous_toFun := e.continuous_toFun
      continuous_invFun := e.continuous_invFun }
  set M₁ : ℝ := max 1 ‖(eR : EuclideanSpace ℂ (Fin n) →L[ℝ] E)‖
  set M₂ : ℝ := max 1 ‖(eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin n))‖
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hM₂_ge1 : 1 ≤ M₂ := le_max_left _ _
  set y₀ : EuclideanSpace ℂ (Fin n) := e.symm z₀
  set R_use : ℝ := R_loc / (4 * M₁ * M₂ + 2)
  have hR_use : 0 < R_use := by positivity
  have hR_use_lt : 4 * R_use < 4 * R_loc := by
    have h1 : (1 : ℝ) < 4 * M₁ * M₂ + 2 := by nlinarith
    have h2 : R_use < R_loc := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    linarith
  have hclosed_tgt_use : closedBall z₀ (4 * R_use) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target :=
    (closedBall_subset_closedBall hR_use_lt.le).trans hclosed_tgt_loc
  set R_euc : ℝ := M₂ * (4 * R_use)
  have hR_euc : 0 < R_euc := by positivity
  have he_bg_sub : ∀ y ∈ closedBall y₀ R_euc, e y ∈ ball z₀ (4 * R_loc) := fun y hy ↦ by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖e y - z₀‖ = ‖eR (y - y₀)‖ := by
      change ‖e y - z₀‖ = ‖e (y - y₀)‖
      rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    rw [h1]
    have h2 : ‖eR (y - y₀)‖ ≤ M₁ * dist y y₀ := by
      rw [dist_eq_norm]
      exact (eR.toContinuousLinearMap.le_opNorm (y - y₀)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have h3 : M₁ * R_euc < 4 * R_loc := by
      dsimp only [R_euc, R_use]
      have hden : (0 : ℝ) < 4 * M₁ * M₂ + 2 := by positivity
      calc M₁ * (M₂ * (4 * (R_loc / (4 * M₁ * M₂ + 2))))
          = 4 * M₁ * M₂ / (4 * M₁ * M₂ + 2) * R_loc := by ring
        _ < 1 * R_loc := mul_lt_mul_of_pos_right ((div_lt_one hden).mpr (by linarith)) hR_loc
        _ < 4 * R_loc := by linarith
    exact (h2.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) hM₁.le)).trans_lt h3
  let u₀ : EuclideanSpace ℂ (Fin n) → ℝ := ρ ∘ e
  have hu₀_sm : ContDiff ℝ ∞ u₀ := hρ_sm.comp eR.contDiff
  have hu₀_pos : ∀ y ∈ closedBall y₀ R_euc, ∀ v : EuclideanSpace ℂ (Fin n), v ≠ 0 →
      0 < (leviForm u₀ y v v).re := by
    intro y hy v hv
    have hey_ball : e y ∈ ball z₀ (4 * R_loc) := he_bg_sub y hy
    have hey_tgt : e y ∈ (extChartAt 𝓘(ℝ, E) x₀).target :=
      hclosed_tgt_loc (ball_subset_closedBall hey_ball)
    have hlevi : leviForm u₀ y v v = leviForm ρ (e y) (e v) (e v) := by
      have h1 := leviForm_comp_apply (f := ρ) (g := e)
        ((hρ_sm.of_le (by simp)).contDiffAt (x := e y)) e.contDiff.contDiffAt v v
      rw [e.hasFDerivAt.fderiv] at h1; exact h1
    rw [hlevi]
    have h2 := hρ_eq (e y) hey_ball (e v) (e v)
    have hev_ne : e v ≠ 0 := fun h ↦ hv (e.injective (h.trans (map_zero e).symm))
    set L := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (e y)
    have hL_inj : L (e v) ≠ 0 := by
      intro h0
      have hmd1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (e y) :=
        ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds hey_tgt)).mdifferentiableAt
          (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      have hmd2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
          ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) :=
        mdifferentiableAt_extChartAt
          (extChartAt_source 𝓘(ℝ, E) x₀ ▸ (extChartAt 𝓘(ℝ, E) x₀).map_target hey_tgt)
      have hL_eq : L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (e y) := by
        dsimp only [L]
        rw [show range 𝓘(ℝ, E) = Set.univ by rw [modelWithCornersSelf_coe, range_id],
          mfderivWithin_univ]
      have hcomp := mfderiv_comp (e y) hmd2 hmd1
      have hev_eq : (extChartAt 𝓘(ℝ, E) x₀ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 (e y)] id := by
        filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hey_tgt] with w hw
        exact (extChartAt 𝓘(ℝ, E) x₀).right_inv hw
      have hpt : (chartAt E x₀) ((chartAt E x₀).symm (e y)) = e y :=
        (chartAt E x₀).right_inv (by simpa [extChartAt_target] using hey_tgt)
      let vT : TangentSpace 𝓘(ℝ, E) (e y) := e v
      have hval : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀ ∘
          (extChartAt 𝓘(ℝ, E) x₀).symm) (e y)) vT = 0 := by
        rw [hcomp, ContinuousLinearMap.comp_apply, ← hL_eq]
        change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
          ((extChartAt 𝓘(ℝ, E) x₀).symm (e y))) (L (e v)) = 0
        rw [h0, map_zero]
      rw [mfderiv_eq_fderiv, hev_eq.fderiv_eq, fderiv_id] at hval
      have hv_eq : (NormedSpace.fromTangentSpace (𝕜 := ℝ)
          ((chartAt E x₀) ((chartAt E x₀).symm (e y)))).symm
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) (e y) vT) = e v := by
        rw [hpt, ContinuousLinearEquiv.symm_apply_apply]
      exact hev_ne (hv_eq.symm.trans hval)
    have hLI : L (Complex.I • e v) =
        SmoothAlmostComplexStructure.ofComplexManifold E M
          ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) (L (e v)) := by
      have hsm := mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hey_tgt Complex.I (e v)
      have hJ := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) (L (e v))
      exact hsm.trans hJ.symm
    have htame := (SmoothTwoForm.tames_iff.mp hσ.tames)
      ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) (L (e v)) hL_inj
    have heval : RoughForm.inChartAt σ.1 x₀ (e y) ![e v, Complex.I • e v] =
        σ.eval₂ ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) (L (e v))
          (SmoothAlmostComplexStructure.ofComplexManifold E M
            ((extChartAt 𝓘(ℝ, E) x₀).symm (e y)) (L (e v))) := by
      rw [RoughForm.inChartAt_apply, SmoothBundleForm.eval₂_apply]
      congr 1; ext k; fin_cases k
      · rfl
      · exact hLI
    linarith [heval, h2, htame]
  obtain ⟨lam₀, Lam₀, C₂₀, hlam₀, hlamLam₀, hC₂₀, hell₀, hD2₀, hD2₀_hol⟩ :=
    smooth_background_levi_bounds hn hR_euc hu₀_sm hu₀_pos
  have hG₀_at := smooth_background_G_at hlam₀ hu₀_sm hell₀
  obtain ⟨B₁₀, hB₁₀, hG₀_cd, hG₀_lip⟩ := smooth_G_lip_bound hR_euc hG₀_at
  obtain ⟨B₂₀, hB₂₀, hG₀_levi⟩ := smooth_G_levi_bound hR_euc hG₀_at
  obtain ⟨y_m0, _, hy_m0⟩ := (isCompact_closedBall y₀ R_euc).exists_isMaxOn
    ⟨y₀, mem_closedBall_self hR_euc.le⟩ hu₀_sm.continuous.abs.continuousOn
  set r_e : ℝ := R_use / M₁
  have hr_e : 0 < r_e := by positivity
  set δ : ℝ := r_e / (4 * M₂)
  have hδ : 0 < δ := by positivity
  exact ⟨⟨e, eR, fun _ ↦ rfl, R_loc, R_use, R_euc, r_e, δ, M₁, M₂, lam₀, Lam₀, C₂₀, B₁₀, B₂₀,
    |u₀ y_m0|, ρ, hR_use, hM₁, hM₂, le_max_right _ _, le_max_right _ _, hR_use_lt, rfl, rfl, rfl,
    hr_e, hδ, hlam₀, hlamLam₀, hC₂₀, hB₁₀, hB₂₀, abs_nonneg (u₀ y_m0), hρ_sm, hclosed_tgt_use,
    hρ_eq, hell₀, hD2₀, hD2₀_hol, hG₀_cd, hG₀_lip, hG₀_levi, fun y hy ↦ hy_m0 hy⟩⟩

/-- **Manifold Chart Complex Evans–Krylov `C^{2,α}` A Priori Estimate**:
On a finite-dimensional complex manifold `M` equipped with a Kähler form `σ`, around every point
`x₀ : M` and for every pair of two-sided metric-equivalence constants `0 < c_lo ≤ c_hi`, there
exist a chart radius `R > 0` (with `closedBall z₀ (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target`)
and a Hölder exponent `α ∈ (0, 1)` (depending only on `σ, x₀, c_lo, c_hi`) such that for any
`C²`-bounds `C₂, B₁, B₂ ≥ 0` there is `C : ℝ≥0` such that every smooth Kähler potential `φ` and
right-hand side `F` solving `(σ + i∂∂̄ φ)^n = e^F σ^n` on `M` with
`c_lo • σ ≤ σ + i∂∂̄ φ ≤ c_hi • σ`, `‖D²(φ ∘ chart⁻¹)‖ ≤ C₂`, `F ∘ chart⁻¹` `B₁`-Lipschitz, and
`-(leviForm (F ∘ chart⁻¹) z v v).re ≤ B₂` on `ball z₀ (4 * R)` satisfies
`HolderOnWith C α (iteratedFDeriv ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm)) (closedBall z₀ R)`. -/
theorem SmoothTwoForm.IsKahler.exists_chart_c2alpha_estimate_of_mongeAmpere
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x₀ : M) (hn : 0 < Module.finrank ℂ E)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) :
    let z₀ := extChartAt 𝓘(ℂ, E) x₀ x₀
    ∃ R : ℝ, 0 < R ∧ closedBall z₀ (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
        ∀ {C₂ B₁ B₂ : ℝ}, 0 ≤ C₂ → 0 ≤ B₁ → 0 ≤ B₂ →
          ∃ C : ℝ≥0, ∀ (φ F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
            (σ.perturbedForm φ).wedgePow (Module.finrank ℂ E) =
              SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow (Module.finrank ℂ E)) →
            (∀ z ∈ ball z₀ (4 * R), ∀ v : E,
              c_lo * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v] ≤
                RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] ∧
              RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] ≤
                c_hi * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v]) →
            (∀ z ∈ ball z₀ (4 * R),
              ‖iteratedFDeriv ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z‖ ≤ C₂) →
            (∀ z₁ ∈ ball z₀ (4 * R), ∀ z₂ ∈ ball z₀ (4 * R),
              F ((extChartAt 𝓘(ℂ, E) x₀).symm z₁) - F ((extChartAt 𝓘(ℂ, E) x₀).symm z₂) ≤
                B₁ * dist z₁ z₂) →
            (∀ z ∈ ball z₀ (4 * R), ∀ v : E, ‖v‖ = 1 →
              -(leviForm (F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re ≤ B₂) →
            HolderOnWith C α (iteratedFDeriv ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
              (closedBall z₀ R) := by
  intro z₀
  obtain ⟨bg⟩ := exists_chart_background hσ x₀ hn
  have hlam : 0 < c_lo * bg.lam₀ := mul_pos hc_lo bg.hlam₀
  have hlamLam : c_lo * bg.lam₀ ≤ c_hi * bg.Lam₀ :=
    mul_le_mul hc_le bg.hlamLam₀ bg.hlam₀.le (hc_lo.le.trans hc_le)
  obtain ⟨α, hα_pos, hα_lt1, hEK⟩ :=
    complexEvansKrylov_holderOnWith_iteratedFDeriv_two hn hlam hlamLam
  refine ⟨bg.R_use, bg.hR_use, bg.hclosed_tgt_use, α, hα_pos, hα_lt1,
    fun {C₂ B₁ B₂} hC₂ hB₁ hB₂ ↦ ?_⟩
  obtain ⟨C₀, hC₀_hol⟩ := bg.hD2₀_hol α hα_lt1.le
  obtain ⟨C_euc, hC_euc⟩ := hEK bg.hr_e
    (add_nonneg bg.hB₁₀ (mul_nonneg bg.hM₁.le hB₁))
    (add_nonneg bg.hB₂₀ (mul_nonneg (sq_nonneg bg.M₁) hB₂))
    (add_nonneg bg.hC₂₀ (mul_nonneg (sq_nonneg bg.M₁) hC₂))
  set C_loc : ℝ≥0 := (C_euc + C₀) *
    ‖(bg.eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖₊ ^ 2 *
    ‖(bg.eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖₊ ^ (α : ℝ)
  refine ⟨C_loc * (2 * bg.R_use / bg.δ + 1).toNNReal,
    fun φ F hMA hmet hD2_φ hF_lip hF_levi ↦ ?_⟩
  refine holderOnWith_closedBall_of_local_delta bg.hR_use bg.hδ fun z₁ hz₁ ↦ ?_
  have hloc := chart_c2alpha_on_small_ball x₀ rfl bg.e bg.eR bg.heR
    bg.hM₁ bg.hM₂ bg.hM₁_norm bg.hM₂_norm bg.hR_use_lt bg.hR_euc bg.hr_e_def bg.hδ_def
    bg.hr_e bg.hlam₀ hlam rfl rfl hB₁ hB₂ hc_lo (hc_lo.trans_le hc_le) bg.hρ_sm
    bg.hclosed_tgt_use bg.hρ_eq bg.hell₀ bg.hG₀_cd bg.hG₀_lip bg.hG₀_levi hC₀_hol φ F
    (fun {y₁ G} hmem hu_cd hG_cd hu_b hu_eq hGl hGv ↦ by
      refine hC_euc hu_cd hG_cd hu_b hu_eq (fun y hy ↦ ?_) hGl hGv
      let φ_ch : E → ℝ := φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm
      have he_eq : (bg.e : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) → E) = bg.eR :=
        funext fun y' ↦ (bg.heR y').symm
      have he_cd : ContDiff ℝ ∞ (bg.e : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) → E) :=
        he_eq ▸ bg.eR.contDiff
      have hu₀_sm : ContDiff ℝ ∞ (bg.ρ ∘ bg.e) := bg.hρ_sm.comp he_cd
      have hφ_cd : ContDiffOn ℝ ∞ φ_ch (extChartAt 𝓘(ℂ, E) x₀).target :=
        contMDiffOn_iff_contDiffOn.mp
          (φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))
      have hφe_at : ContDiffAt ℝ 2 (φ_ch ∘ bg.e) y :=
        ((hφ_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
          ((isOpen_extChartAt_target x₀).mem_nhds
            (bg.hclosed_tgt_use (ball_subset_closedBall (hmem y hy).1)))).comp y
          (he_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
      have hadd_D2 : iteratedFDeriv ℝ 2 (fun y' ↦ (bg.ρ ∘ bg.e) y' + φ_ch (bg.e y')) y =
          iteratedFDeriv ℝ 2 (bg.ρ ∘ bg.e) y + iteratedFDeriv ℝ 2 (φ_ch ∘ bg.e) y :=
        iteratedFDeriv_add_apply (f := bg.ρ ∘ bg.e) (g := φ_ch ∘ bg.e)
          ((hu₀_sm.of_le (by simp)).contDiffAt) hφe_at
      change ‖iteratedFDeriv ℝ 2 (fun y' ↦ (bg.ρ ∘ bg.e) y' + φ_ch (bg.e y')) y‖ ≤ _
      rw [hadd_D2]
      have hφe_eq : φ_ch ∘ bg.e = φ_ch ∘ bg.eR := funext fun y' ↦ congrArg φ_ch (bg.heR y').symm
      have hcomp := bg.eR.norm_iteratedFDeriv_comp_right_le φ_ch y 2
      rw [← hφe_eq, bg.heR] at hcomp
      have h1 : ‖iteratedFDeriv ℝ 2 (bg.ρ ∘ bg.e) y‖ ≤ bg.C₂₀ := bg.hD2₀ y (hmem y hy).2
      have h2 : ‖iteratedFDeriv ℝ 2 φ_ch (bg.e y)‖ ≤ C₂ := hD2_φ (bg.e y) (hmem y hy).1
      have h3 : ‖(bg.eR : EuclideanSpace ℂ (Fin (Module.finrank ℂ E)) →L[ℝ] E)‖ ^ 2 ≤
          bg.M₁ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) bg.hM₁_norm 2
      calc ‖iteratedFDeriv ℝ 2 (bg.ρ ∘ bg.e) y + iteratedFDeriv ℝ 2 (φ_ch ∘ bg.e) y‖
          ≤ ‖iteratedFDeriv ℝ 2 (bg.ρ ∘ bg.e) y‖ + ‖iteratedFDeriv ℝ 2 (φ_ch ∘ bg.e) y‖ :=
            norm_add_le _ _
        _ ≤ bg.C₂₀ + bg.M₁ ^ 2 * C₂ :=
            add_le_add h1 (hcomp.trans (mul_le_mul h3 h2 (norm_nonneg _) (by positivity))))
    hMA hmet hF_lip hF_levi hz₁
  exact hloc.mono Set.inter_subset_left

/-- **`C⁰`-only Manifold Chart Complex Evans–Krylov `C^{2,α}` A Priori Estimate**:
same as `SmoothTwoForm.IsKahler.exists_chart_c2alpha_estimate_of_mongeAmpere`, except requiring
only a `C⁰` bound `|φ ((extChartAt 𝓘(ℂ, E) x₀).symm z)| ≤ M₀` on `ball z₀ (4 * R)` instead of a
`C²` bound `‖iteratedFDeriv ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z‖ ≤ C₂`. -/
theorem SmoothTwoForm.IsKahler.exists_chart_c2alpha_estimate_of_mongeAmpere_c0
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (x₀ : M) (hn : 0 < Module.finrank ℂ E)
    {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo) (hc_le : c_lo ≤ c_hi) :
    let z₀ := extChartAt 𝓘(ℂ, E) x₀ x₀
    ∃ R : ℝ, 0 < R ∧ closedBall z₀ (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target ∧
      ∃ α : ℝ≥0, 0 < α ∧ α < 1 ∧
        ∀ {M₀ B₁ B₂ : ℝ}, 0 ≤ M₀ → 0 ≤ B₁ → 0 ≤ B₂ →
          ∃ C : ℝ≥0, ∀ (φ F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
            (σ.perturbedForm φ).wedgePow (Module.finrank ℂ E) =
              SmoothForm.funSMulₗ (expContMDiffMap F) (σ.wedgePow (Module.finrank ℂ E)) →
            (∀ z ∈ ball z₀ (4 * R), ∀ v : E,
              c_lo * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v] ≤
                RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] ∧
              RoughForm.inChartAt (σ.perturbedForm φ).1 x₀ z ![v, Complex.I • v] ≤
                c_hi * RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • v]) →
            (∀ z ∈ ball z₀ (4 * R), |φ ((extChartAt 𝓘(ℂ, E) x₀).symm z)| ≤ M₀) →
            (∀ z₁ ∈ ball z₀ (4 * R), ∀ z₂ ∈ ball z₀ (4 * R),
              F ((extChartAt 𝓘(ℂ, E) x₀).symm z₁) - F ((extChartAt 𝓘(ℂ, E) x₀).symm z₂) ≤
                B₁ * dist z₁ z₂) →
            (∀ z ∈ ball z₀ (4 * R), ∀ v : E, ‖v‖ = 1 →
              -(leviForm (F ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v v).re ≤ B₂) →
            HolderOnWith C α (iteratedFDeriv ℝ 2 (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm))
              (closedBall z₀ R) := by
  intro z₀
  obtain ⟨bg⟩ := exists_chart_background hσ x₀ hn
  have hlam : 0 < c_lo * bg.lam₀ := mul_pos hc_lo bg.hlam₀
  have hlamLam : c_lo * bg.lam₀ ≤ c_hi * bg.Lam₀ :=
    mul_le_mul hc_le bg.hlamLam₀ bg.hlam₀.le (hc_lo.le.trans hc_le)
  obtain ⟨α, hα_pos, hα_lt1, hEK⟩ :=
    complexEvansKrylov_holderOnWith_iteratedFDeriv_two_of_c0 hn hlam hlamLam
  refine ⟨bg.R_use, bg.hR_use, bg.hclosed_tgt_use, α, hα_pos, hα_lt1,
    fun {M₀ B₁ B₂} hM₀ hB₁ hB₂ ↦ ?_⟩
  obtain ⟨C₀, hC₀_hol⟩ := bg.hD2₀_hol α hα_lt1.le
  obtain ⟨C_euc, hC_euc⟩ := hEK bg.hr_e
    (add_nonneg bg.hB₁₀ (mul_nonneg bg.hM₁.le hB₁))
    (add_nonneg bg.hB₂₀ (mul_nonneg (sq_nonneg bg.M₁) hB₂))
    (add_nonneg bg.hM₀_bg_nn hM₀)
  set C_loc : ℝ≥0 := (C_euc + C₀) *
    ‖(bg.eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖₊ ^ 2 *
    ‖(bg.eR.symm : E →L[ℝ] EuclideanSpace ℂ (Fin (Module.finrank ℂ E)))‖₊ ^ (α : ℝ)
  refine ⟨C_loc * (2 * bg.R_use / bg.δ + 1).toNNReal,
    fun φ F hMA hmet hM₀_φ hF_lip hF_levi ↦ ?_⟩
  refine holderOnWith_closedBall_of_local_delta bg.hR_use bg.hδ fun z₁ hz₁ ↦ ?_
  have hloc := chart_c2alpha_on_small_ball x₀ rfl bg.e bg.eR bg.heR
    bg.hM₁ bg.hM₂ bg.hM₁_norm bg.hM₂_norm bg.hR_use_lt bg.hR_euc bg.hr_e_def bg.hδ_def
    bg.hr_e bg.hlam₀ hlam rfl rfl hB₁ hB₂ hc_lo (hc_lo.trans_le hc_le) bg.hρ_sm
    bg.hclosed_tgt_use bg.hρ_eq bg.hell₀ bg.hG₀_cd bg.hG₀_lip bg.hG₀_levi hC₀_hol φ F
    (fun {y₁ G} hmem hu_cd hG_cd hu_b hu_eq hGl hGv ↦
      hC_euc hu_cd hG_cd hu_b hu_eq (fun y hy ↦
        (abs_add_le _ _).trans
          (add_le_add (bg.hM₀_bg y (hmem y hy).2) (hM₀_φ (bg.e y) (hmem y hy).1))) hGl hGv)
    hMA hmet hF_lip hF_levi hz₁
  exact hloc.mono Set.inter_subset_left

end ManifoldC2Alpha

end TauCeti
