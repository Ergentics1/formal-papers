/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeDirection
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeHarnack
public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeCone

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.Analysis.Matrix.HermitianQuadForm
import PaperLib.Geometry.ComplexGeometricAnalysis.MongeYau
import TauCeti.Analysis.Holder.Interpolation

/-!
# Evans–Krylov `C^{2, α}` A Priori Estimate for Complex Monge–Ampère

Pure-proof under standard Lean axioms of the Evans–Krylov `C^{2, α}` a priori estimate for smooth
solutions `φ` of the complex Monge–Ampère equation `(σ + i∂∂̄ φ)^n = G σ^n` on a Kähler manifold
`(M, σ)` with an arbitrary smooth positive density `G > 0` satisfying chartwise `C¹` and `C²`
bounds on `log G`, together with its continuity-path corollary for `G = exp(lam • φ + t • F)`
(`lam > 0`, `t ∈ [0, 1]`) on a compact Kähler manifold.

## Main declarations

- `PaperLib.Geometry.ComplexGeometricAnalysis.evansKrylov_oscillation_decay_step`: zero-integration
  geometric oscillation-decay step combining ball-form Krylov–Safonov distribution decay
  (`MongeHarnack`), concavity of `log det` (`MongeAlgebra`), and the finite Hermitian cone
  decomposition (`MongeCone`).
- `PaperLib.Geometry.ComplexGeometricAnalysis.exists_chart_supersolution_bound_of_vecLap_ge` and
  `PaperLib.Geometry.ComplexGeometricAnalysis.exists_chart_supersolution_bound`: uniform chartwise
  supersolution inequalities for `(σ + i∂∂̄ φ)^n = G σ^n` via `vecLap` 4th-derivative Clairaut
  commutation (`MongeDirection`).
- `PaperLib.Geometry.ComplexGeometricAnalysis.evansKrylov_single_chart_estimate` and
  `PaperLib.Geometry.ComplexGeometricAnalysis.evansKrylov_c2alpha_estimate_of_density`: single-chart
  and finite-atlas Evans–Krylov `C^{2, α}` a priori estimates for arbitrary smooth positive
  densities `G > 0` with uniform `C¹` and `C²` bounds on `log G`.
- `PaperLib.Geometry.ComplexGeometricAnalysis.evansKrylov_c2alpha_estimate`: global Evans–Krylov
  `C^{2, α}` a priori estimate for the continuity path `(σ + i∂∂̄ φ)^n = exp(lam • φ + t • F) σ^n`
  (`lam > 0`, `t ∈ [0, 1]`) on compact Kähler `(M, σ)`.
-/

noncomputable section

open Complex ContinuousLinearMap Filter Matrix MeasureTheory Metric Set TauCeti TauCeti.MongeAmpere
open PaperLib.Matrix (posDef_inv_quadForm_bounds)
open scoped ComplexConjugate ComplexOrder ContDiff ENNReal Manifold MatrixOrder NNReal
  RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.ComplexGeometricAnalysis

/-! ### Part 1: Zero-Integration Evans–Krylov Oscillation Decay -/

section OscillationDecay

/-- **Abstract Evans–Krylov oscillation-decay step (zero integration).**
For a smooth family of Hermitian positive definite matrix fields `M` on `closedBall 0 (3 * r)`
satisfying uniform ellipticity `(lam₀, Lam₀)`, a `β`-Hölder `log det M` bound `C_g`, and a
uniform supersolution bound `C_sup` for every cone direction `γ m` (`m : Fin K`), the total
oscillation `∑ m, osc(w_m)` decays geometrically from `B(x₀, S ρ)` to `B(x₀, ρ)` up to
`A_ek * ρ ^ β`. -/
public theorem evansKrylov_oscillation_decay_step
    {n K : ℕ} (hn1 : 1 ≤ n) (hK : 1 ≤ K)
    {lam₀ Lam₀ τ Λ_c r β C_g C_sup : ℝ}
    (hlam0 : 0 < lam₀) (hlamLam : lam₀ ≤ Lam₀)
    (hτ : 0 < τ) (hτΛ : τ ≤ Λ_c) (hr : 0 < r)
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hCg : 0 ≤ C_g) (hCsup : 0 ≤ C_sup)
    {γ : Fin K → (Fin n → ℂ)}
    (hcone : ∀ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian →
      (∀ v : Fin n → ℂ,
        Lam₀⁻¹ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (A *ᵥ v)).re ∧
        (star v ⬝ᵥ (A *ᵥ v)).re ≤ lam₀⁻¹ * (star v ⬝ᵥ v).re) →
      ∃ c : Fin K → ℝ, (∀ m, τ ≤ c m ∧ c m ≤ Λ_c) ∧
        A = ∑ m : Fin K, (c m : ℂ) • rankOneMat (γ m)) :
    ∃ (θ A_ek : ℝ), 0 < θ ∧ θ < 1 ∧ 0 ≤ A_ek ∧
      ∀ (M : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ),
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r),
          (M x).PosDef ∧
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        (∀ m : Fin K,
          ContinuousOn (fun x ↦ (star (γ m) ⬝ᵥ (M x *ᵥ γ m)).re)
            (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r)) ∧
          ContDiffOn ℝ 2 (fun x ↦ (star (γ m) ⬝ᵥ (M x *ᵥ γ m)).re)
            (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r))) →
        (∀ m : Fin K, ∀ c : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r),
          ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
            realifyHermitian (M x)⁻¹ p q *
              fderiv ℝ (fderiv ℝ (fun y ↦ c - (star (γ m) ⬝ᵥ (M y *ᵥ γ m)).re)) x
                (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) ≤ C_sup) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r),
          ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r),
            Real.log (M x).det.re - Real.log (M y).det.re ≤ C_g * dist x y ^ β) →
        ∀ x₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 2) * r),
          ∀ ρ : ℝ, 0 < ρ → ρ ≤ (r / 2) / ksRadiusRatio (2 * n) →
            let w : Fin K → EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
              fun m x ↦ (star (γ m) ⬝ᵥ (M x *ᵥ γ m)).re
            (∑ m : Fin K,
                (sSup (w m '' closedBall x₀ ρ) - sInf (w m '' closedBall x₀ ρ))) ≤
              (1 - θ) * (∑ m : Fin K,
                (sSup (w m '' closedBall x₀ (ksRadiusRatio (2 * n) * ρ)) -
                  sInf (w m '' closedBall x₀ (ksRadiusRatio (2 * n) * ρ)))) +
              A_ek * ρ ^ β := by
  have hd_pos : 0 < 2 * n := by omega
  let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, hd_pos⟩⟩
  let _ : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
  have hLam0 : 0 < Lam₀ := lt_of_lt_of_le hlam0 hlamLam
  have hΛ_pos : 0 < Λ_c := lt_of_lt_of_le hτ hτΛ
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  set S : ℝ := ksRadiusRatio (2 * n)
  have hS_gt2 : 2 < S := ksRadiusRatio_gt_two hd_pos
  have hS_gt1 : 1 < S := by linarith
  have hS_pos : 0 < S := by linarith
  obtain ⟨C₁, ε, C_f, hC₁, hε, hCf, hKS⟩ :=
    exists_ball_krylovSafonov_decay (ι := Fin (2 * n))
      (κ := Lam₀ / lam₀) (div_pos hLam0 hlam0)
  set t_KS : ℝ := max ((2 * (K : ℝ) * C₁) ^ (ε⁻¹)) 2
  have htKS_pos : 0 < t_KS := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have htKS_pow : C₁ * t_KS ^ (-ε) ≤ 1 / (2 * (K : ℝ)) := by
    have hbase_pos : 0 < 2 * (K : ℝ) * C₁ := by positivity
    have hpow_le : t_KS ^ (-ε) ≤ ((2 * (K : ℝ) * C₁) ^ (ε⁻¹)) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hbase_pos _)
        (le_max_left _ _) (by linarith)
    have hsimp : ((2 * (K : ℝ) * C₁) ^ (ε⁻¹)) ^ (-ε) = (2 * (K : ℝ) * C₁)⁻¹ := by
      rw [← Real.rpow_mul hbase_pos.le, mul_neg, inv_mul_cancel₀ hε.ne', Real.rpow_neg_one]
    rw [hsimp] at hpow_le
    calc C₁ * t_KS ^ (-ε) ≤ C₁ * (2 * (K : ℝ) * C₁)⁻¹ :=
          mul_le_mul_of_nonneg_left hpow_le hC₁.le
      _ = 1 / (2 * (K : ℝ)) := by field_simp [hC₁.ne', hK_pos.ne']
  set θ : ℝ := min (τ / (2 * Λ_c * (K : ℝ) ^ 2 * t_KS)) (1 / 2)
  have hθ0 : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ1 : θ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hθ_le : θ ≤ τ / (2 * Λ_c * (K : ℝ) ^ 2 * t_KS) := min_le_left _ _
  set A_ek : ℝ := C_f * C_sup * Lam₀ * (r / 2) ^ (2 - β) +
    2 * (K : ℝ) * C_g * (2 * S) ^ β / τ
  refine ⟨θ, A_ek, hθ0, hθ1, by positivity, ?_⟩
  intro M hM_ell hw_reg hw_sup hlog_hol x₀ hx₀ ρ hρ hρ_le
  dsimp only
  have hUE_inv : TauCeti.PDE.UniformlyEllipticOn
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r))
      (fun x ↦ realifyHermitian (M x)⁻¹) Lam₀⁻¹ lam₀⁻¹ :=
    uniformlyEllipticOn_realifyHermitian (inv_pos.mpr hLam0) (inv_anti₀ hlam0 hlamLam)
      (fun x hx ↦
        (posDef_inv_quadForm_bounds hlam0 (hM_ell x hx).1 (hM_ell x hx).2).1.isHermitian)
      (fun x hx ↦ (posDef_inv_quadForm_bounds hlam0 (hM_ell x hx).1 (hM_ell x hx).2).2)
  set w : Fin K → EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    fun m x ↦ (star (γ m) ⬝ᵥ (M x *ᵥ γ m)).re
  have hSρ_le : S * ρ ≤ r / 2 := by have := (le_div_iff₀ hS_pos).mp hρ_le; linarith
  have hsub_big : closedBall x₀ (S * ρ) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r) := fun z hz ↦ by
    rw [mem_closedBall] at hx₀ hz ⊢
    linarith [dist_triangle z x₀ 0]
  have hball_big : ball x₀ (S * ρ) ⊆ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r) :=
    fun z hz ↦ by
      rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hx₀
      linarith [dist_triangle z x₀ 0]
  have hsub_sm : closedBall x₀ ρ ⊆ closedBall x₀ (S * ρ) :=
    closedBall_subset_closedBall (by nlinarith)
  set Mm : Fin K → ℝ := fun m ↦ sSup (w m '' closedBall x₀ (S * ρ))
  set mm : Fin K → ℝ := fun m ↦ sInf (w m '' closedBall x₀ (S * ρ))
  set Mm' : Fin K → ℝ := fun m ↦ sSup (w m '' closedBall x₀ ρ)
  set mm' : Fin K → ℝ := fun m ↦ sInf (w m '' closedBall x₀ ρ)
  set Ω : ℝ := ∑ m : Fin K, (Mm m - mm m)
  set Ω' : ℝ := ∑ m : Fin K, (Mm' m - mm' m)
  have hne_big (m : Fin K) : (w m '' closedBall x₀ (S * ρ)).Nonempty :=
    ⟨w m x₀, x₀, mem_closedBall_self (by positivity), rfl⟩
  have hne_sm (m : Fin K) : (w m '' closedBall x₀ ρ).Nonempty :=
    ⟨w m x₀, x₀, mem_closedBall_self hρ.le, rfl⟩
  have hbddA_big (m : Fin K) : BddAbove (w m '' closedBall x₀ (S * ρ)) :=
    ⟨Lam₀ * (star (γ m) ⬝ᵥ γ m).re, fun _ ⟨z, hz, hwz⟩ ↦ hwz ▸ ((hM_ell z (hsub_big hz)).2 _).2⟩
  have hbddB_big (m : Fin K) : BddBelow (w m '' closedBall x₀ (S * ρ)) :=
    ⟨0, fun _ ⟨z, hz, hwz⟩ ↦ by
      rw [← hwz]
      have hq := ((hM_ell z (hsub_big hz)).2 (γ m)).1
      have hnn : 0 ≤ (star (γ m) ⬝ᵥ γ m).re := by
        rw [dotProduct_star_self_re_eq_norm_sq]; exact sq_nonneg _
      nlinarith⟩
  have hM'_le (m : Fin K) : Mm' m ≤ Mm m :=
    csSup_le_csSup (hbddA_big m) (hne_sm m) (image_mono hsub_sm)
  have hm_le' (m : Fin K) : mm m ≤ mm' m :=
    csInf_le_csInf (hbddB_big m) (hne_sm m) (image_mono hsub_sm)
  have hosc_le (m : Fin K) : Mm' m - mm' m ≤ Mm m - mm m := by linarith [hM'_le m, hm_le' m]
  have hΩ'_le_Ω : Ω' ≤ Ω := Finset.sum_le_sum fun m _ ↦ hosc_le m
  have hΩ_nn : 0 ≤ Ω := Finset.sum_nonneg fun m _ ↦ sub_nonneg.mpr <|
    le_trans (csInf_le (hbddB_big m) ⟨x₀, mem_closedBall_self (by positivity), rfl⟩)
      (le_csSup (hbddA_big m) ⟨x₀, mem_closedBall_self (by positivity), rfl⟩)
  set s : ℝ := θ * Ω
  -- Case 1: `s ≤ C_f * ρ^2 * C_sup * Lam₀`.
  by_cases hs_small : s ≤ C_f * ρ ^ 2 * C_sup * Lam₀
  · have hρ_le_half : ρ ≤ r / 2 := hρ_le.trans (div_le_self (by positivity) hS_gt1.le)
    have hρ2_le : ρ ^ 2 ≤ (r / 2) ^ (2 - β) * ρ ^ β := by
      have hsplit : ρ ^ (2 : ℝ) = ρ ^ (2 - β) * ρ ^ β := by rw [← Real.rpow_add hρ]; ring_nf
      rw [← Real.rpow_natCast ρ 2, show ((2 : ℕ) : ℝ) = 2 by norm_num, hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hρ.le hρ_le_half (by linarith)) (Real.rpow_pos_of_pos hρ β).le
    have hterm1 : C_f * ρ ^ 2 * C_sup * Lam₀ ≤
        (C_f * C_sup * Lam₀ * (r / 2) ^ (2 - β)) * ρ ^ β := by
      have h1 := mul_le_mul_of_nonneg_left hρ2_le (by positivity : 0 ≤ C_f * C_sup * Lam₀)
      linarith
    have hterm2_nn : 0 ≤ (2 * (K : ℝ) * C_g * (2 * S) ^ β / τ) * ρ ^ β := by positivity
    have hA_ge : C_f * ρ ^ 2 * C_sup * Lam₀ ≤ A_ek * ρ ^ β := by
      dsimp only [A_ek]; rw [add_mul]; linarith
    have hθΩ : θ * Ω ≤ A_ek * ρ ^ β := hs_small.trans hA_ge
    linarith [hΩ'_le_Ω]
  -- Now `C_f * ρ^2 * C_sup * Lam₀ < s`, so `0 < s`.
  push Not at hs_small
  have hs_pos : 0 < s := lt_of_le_of_lt (by positivity) hs_small
  -- Case 2: some direction `m₀` satisfies `s < Mm m₀ - w m₀ y` on all of `ball x₀ ρ`.
  by_cases hcase2 : ∃ m₀ : Fin K, ∀ y ∈ ball x₀ ρ, s < Mm m₀ - w m₀ y
  · obtain ⟨m₀, hm₀⟩ := hcase2
    have hle_cb : ∀ y ∈ closedBall x₀ ρ, w m₀ y ≤ Mm m₀ - s := fun y hy ↦ by
      have _ : (𝓝[ball x₀ ρ] y).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp ((closure_ball x₀ hρ.ne').symm ▸ hy)
      exact le_of_tendsto ((((hw_reg m₀).1.mono (hsub_sm.trans hsub_big)).continuousWithinAt
        hy).tendsto.mono_left (nhdsWithin_mono y ball_subset_closedBall))
        (eventually_nhdsWithin_of_forall fun z hz ↦ by linarith [hm₀ z hz])
    have hMm'_le : Mm' m₀ ≤ Mm m₀ - s :=
      csSup_le (hne_sm m₀) fun _ ⟨y, hy, hwy⟩ ↦ hwy ▸ hle_cb y hy
    have hdiff_m0 : s ≤ (Mm m₀ - mm m₀) - (Mm' m₀ - mm' m₀) := by linarith only [hMm'_le, hm_le' m₀]
    have hdiff_sum : (Mm m₀ - mm m₀) - (Mm' m₀ - mm' m₀) ≤ Ω - Ω' := by
      rw [show Ω - Ω' = ∑ m : Fin K, ((Mm m - mm m) - (Mm' m - mm' m)) by
        dsimp only [Ω, Ω']; rw [← Finset.sum_sub_distrib]]
      exact Finset.single_le_sum (fun m _ ↦ sub_nonneg.mpr (hosc_le m)) (Finset.mem_univ m₀)
    have hAρ_nn : 0 ≤ A_ek * ρ ^ β := by positivity
    linarith only [hdiff_m0, hdiff_sum, hAρ_nn, (rfl : s = θ * Ω)]
  -- Case 3: every `v_m = Mm m - w m` dips below `s` somewhere in `ball x₀ ρ`.
  push Not at hcase2
  have hks_each (m : Fin K) :
      volume ({z | t_KS * s ≤ Mm m - w m z} ∩ ball x₀ ρ) ≤
        ENNReal.ofReal (1 / (2 * (K : ℝ))) * volume (ball x₀ ρ) := by
    obtain ⟨xm, hxm_ball, hxm_le⟩ := hcase2 m
    have hUE_ball : TauCeti.PDE.UniformlyEllipticOn
        (ball x₀ (ksRadiusRatio (Fintype.card (Fin (2 * n))) * ρ))
        (fun x ↦ realifyHermitian (M x)⁻¹) Lam₀⁻¹ lam₀⁻¹ := by
      rw [Fintype.card_fin]
      exact hUE_inv.mono_set (ball_subset_closedBall.trans hsub_big)
    have hLam_ratio : lam₀⁻¹ ≤ (Lam₀ / lam₀) * Lam₀⁻¹ := by
      have : (Lam₀ / lam₀) * Lam₀⁻¹ = lam₀⁻¹ := by field_simp [hLam0.ne', hlam0.ne']
      linarith only [this]
    have hCf_cond : C_f * ρ ^ 2 * C_sup / Lam₀⁻¹ ≤ s := by rw [div_inv_eq_mul]; exact hs_small.le
    have hdec := hKS (lam := Lam₀⁻¹) (Lam := lam₀⁻¹) (r := ρ) (K_rhs := C_sup)
      (x₀ := x₀) (a := fun x ↦ realifyHermitian (M x)⁻¹) (u := fun y ↦ Mm m - w m y)
      hρ hCsup hUE_ball hLam_ratio
      (by rw [Fintype.card_fin]; exact continuousOn_const.sub ((hw_reg m).1.mono hsub_big))
      (by rw [Fintype.card_fin]; exact contDiffOn_const.sub ((hw_reg m).2.mono hball_big))
      (by
        rw [Fintype.card_fin]
        intro z hz; exact sub_nonneg.mpr (le_csSup (hbddA_big m) ⟨z, hz, rfl⟩))
      (by rw [Fintype.card_fin]; intro z hz; exact hw_sup m (Mm m) z (hball_big hz))
      hs_pos ⟨xm, hxm_ball, hxm_le⟩ hCf_cond htKS_pos
    exact hdec.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal htKS_pow) _)
  -- Union bound gives `z ∈ ball x₀ ρ` where `Mm m - w m z < t_KS * s` for all `m`.
  obtain ⟨z, hz_ball, hz_all⟩ :
      ∃ z ∈ ball x₀ ρ, ∀ m : Fin K, Mm m - w m z < t_KS * s := by
    by_contra hnone
    push Not at hnone
    have hcov_ball : ball x₀ ρ ⊆
        ⋃ m : Fin K, ({y | t_KS * s ≤ Mm m - w m y} ∩ ball x₀ ρ) := by
      intro y hy; obtain ⟨m, hm⟩ := hnone y hy; exact mem_iUnion.mpr ⟨m, hm, hy⟩
    have hvol_le : volume (ball x₀ ρ) ≤ ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) := by
      calc volume (ball x₀ ρ)
          ≤ volume (⋃ m : Fin K, ({y | t_KS * s ≤ Mm m - w m y} ∩ ball x₀ ρ)) :=
              measure_mono hcov_ball
        _ ≤ ∑ m : Fin K, volume ({y | t_KS * s ≤ Mm m - w m y} ∩ ball x₀ ρ) :=
              measure_iUnion_fintype_le _ _
        _ ≤ ∑ _m : Fin K, ENNReal.ofReal (1 / (2 * (K : ℝ))) * volume (ball x₀ ρ) :=
              Finset.sum_le_sum fun m _ ↦ hks_each m
        _ = (K : ℝ≥0∞) * (ENNReal.ofReal (1 / (2 * (K : ℝ))) * volume (ball x₀ ρ)) := by
              simp [Finset.sum_const]
        _ = ENNReal.ofReal (1 / 2) * volume (ball x₀ ρ) := by
              rw [← mul_assoc, ← ENNReal.ofReal_natCast K,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
              congr 2; field_simp [hK_pos.ne']
    have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / 2) := by
      refine (ENNReal.mul_le_mul_iff_right (measure_ball_pos volume x₀ hρ).ne'
        measure_ball_lt_top.ne).mp ?_
      simpa only [mul_one, mul_comm (ENNReal.ofReal (1 / 2))] using hvol_le
    have h12 : (1 : ℝ) ≤ 1 / 2 := by
      rw [← ENNReal.ofReal_one] at h1le
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp h1le
    linarith only [h12]
  -- Pick `m₁` maximizing `Mm m - mm m`, and `y ∈ closedBall x₀ (S * ρ)` achieving `mm m₁`.
  obtain ⟨m₁, -, hm₁_max⟩ :=
    Finset.exists_max_image Finset.univ (fun m : Fin K ↦ Mm m - mm m) Finset.univ_nonempty
  have hΩ_div : Ω / (K : ℝ) ≤ Mm m₁ - mm m₁ := by
    rw [div_le_iff₀ hK_pos]
    calc Ω = ∑ m : Fin K, (Mm m - mm m) := rfl
      _ ≤ ∑ _m : Fin K, (Mm m₁ - mm m₁) :=
            Finset.sum_le_sum fun m _ ↦ hm₁_max m (Finset.mem_univ m)
      _ = (Mm m₁ - mm m₁) * (K : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  obtain ⟨y, hy_big, hy_min⟩ := (isCompact_closedBall x₀ (S * ρ)).exists_isMinOn
    ⟨x₀, mem_closedBall_self (by positivity)⟩ ((hw_reg m₁).1.mono hsub_big)
  have hwy_eq : w m₁ y = mm m₁ :=
    le_antisymm (le_csInf (hne_big m₁) fun _ ⟨q, hq, hwq⟩ ↦ hwq ▸ hy_min hq)
      (csInf_le (hbddB_big m₁) ⟨y, hy_big, rfl⟩)
  have hz_big : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r) :=
    hsub_big (hsub_sm (ball_subset_closedBall hz_ball))
  have hy_3r : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r) := hsub_big hy_big
  have hMz_pos : (M z).PosDef := (hM_ell z hz_big).1
  have hMy_pos : (M y).PosDef := (hM_ell y hy_3r).1
  have hMz_inv := posDef_inv_quadForm_bounds hlam0 hMz_pos (hM_ell z hz_big).2
  obtain ⟨c, hc_bounds, hc_rep⟩ := hcone (M z)⁻¹ hMz_inv.1.isHermitian hMz_inv.2
  have hconc : (((M z)⁻¹ * (M z - M y)).trace).re ≤
      Real.log (M z).det.re - Real.log (M y).det.re := by
    have hlog := log_det_sub_le_trace_inv_mul_sub hMz_pos hMy_pos
    have hneg : (((M z)⁻¹ * (M z - M y)).trace).re = -(((M z)⁻¹ * (M y - M z)).trace).re := by
      rw [show (M z)⁻¹ * (M z - M y) = -((M z)⁻¹ * (M y - M z)) by rw [← Matrix.mul_neg, neg_sub],
        Matrix.trace_neg, Complex.neg_re]
    linarith only [hlog, hneg]
  have htr_exp : (((M z)⁻¹ * (M z - M y)).trace).re = ∑ m : Fin K, c m * (w m z - w m y) := by
    rw [trace_mul_of_cone_decomp hc_rep]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [w, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  have hdist_zy : dist z y ≤ 2 * S * ρ := by
    have hρS : ρ ≤ S * ρ := le_mul_of_one_le_left hρ.le hS_gt1.le
    calc dist z y ≤ dist z x₀ + dist y x₀ := by rw [dist_comm y x₀]; exact dist_triangle z x₀ y
      _ ≤ ρ + S * ρ := add_le_add (mem_ball.mp hz_ball).le (mem_closedBall.mp hy_big)
      _ ≤ 2 * S * ρ := by linarith only [hρS]
  have hrhs_le : Real.log (M z).det.re - Real.log (M y).det.re ≤ C_g * (2 * S) ^ β * ρ ^ β := by
    calc Real.log (M z).det.re - Real.log (M y).det.re
        ≤ C_g * dist z y ^ β := hlog_hol z hz_big y hy_3r
      _ ≤ C_g * (2 * S * ρ) ^ β :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_zy hβ0.le) hCg
      _ = C_g * (2 * S) ^ β * ρ ^ β := by rw [Real.mul_rpow (by positivity) hρ.le]; ring
  have hts_pos : 0 < t_KS * s := mul_pos htKS_pos hs_pos
  have hterm_any (m : Fin K) : -(Λ_c * (t_KS * s)) ≤ c m * (w m z - w m y) := by
    have hdiff : -(t_KS * s) ≤ w m z - w m y := by
      linarith only [hz_all m, le_csSup (hbddA_big m) ⟨y, hy_big, rfl⟩]
    calc -(Λ_c * (t_KS * s)) ≤ -(c m * (t_KS * s)) :=
          neg_le_neg (mul_le_mul_of_nonneg_right (hc_bounds m).2 hts_pos.le)
      _ = c m * (-(t_KS * s)) := by ring
      _ ≤ c m * (w m z - w m y) :=
          mul_le_mul_of_nonneg_left hdiff (lt_of_lt_of_le hτ (hc_bounds m).1).le
  have hterm_m1 : τ * (Ω / (K : ℝ)) - Λ_c * (t_KS * s) ≤ c m₁ * (w m₁ z - w m₁ y) := by
    have hdiff : Ω / (K : ℝ) - t_KS * s ≤ w m₁ z - w m₁ y := by
      rw [hwy_eq]; linarith only [hz_all m₁, hΩ_div]
    calc τ * (Ω / (K : ℝ)) - Λ_c * (t_KS * s)
        ≤ c m₁ * (Ω / (K : ℝ)) - c m₁ * (t_KS * s) := by
          linarith only [mul_le_mul_of_nonneg_right (hc_bounds m₁).1 (div_nonneg hΩ_nn hK_pos.le),
            mul_le_mul_of_nonneg_right (hc_bounds m₁).2 hts_pos.le]
      _ = c m₁ * (Ω / (K : ℝ) - t_KS * s) := by ring
      _ ≤ c m₁ * (w m₁ z - w m₁ y) :=
          mul_le_mul_of_nonneg_left hdiff (lt_of_lt_of_le hτ (hc_bounds m₁).1).le
  have hlhs_ge : τ * (Ω / (K : ℝ)) - (K : ℝ) * (Λ_c * (t_KS * s)) ≤
      ∑ m : Fin K, c m * (w m z - w m y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m₁)]
    have hrest : ∑ _m ∈ Finset.univ.erase m₁, (-(Λ_c * (t_KS * s))) ≤
        ∑ m ∈ Finset.univ.erase m₁, c m * (w m z - w m y) :=
      Finset.sum_le_sum fun m _ ↦ hterm_any m
    have hcard : ((Finset.univ.erase m₁).card : ℝ) = (K : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ m₁), Finset.card_fin,
        Nat.cast_sub (by omega), Nat.cast_one]
    simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hrest
    linarith only [hterm_m1, hrest]
  have hsub_ctrl : (K : ℝ) * (Λ_c * (t_KS * s)) ≤ (τ / (2 * (K : ℝ))) * Ω := by
    have hfac : (K : ℝ) * Λ_c * t_KS * θ ≤ τ / (2 * (K : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hθ_le (by positivity : 0 ≤ (K : ℝ) * Λ_c * t_KS)
      have hsimp : (K : ℝ) * Λ_c * t_KS * (τ / (2 * Λ_c * (K : ℝ) ^ 2 * t_KS)) =
          τ / (2 * (K : ℝ)) := by field_simp [hΛ_pos.ne', hK_pos.ne', htKS_pos.ne']
      linarith only [h1, hsimp]
    have hs_eq : (K : ℝ) * (Λ_c * (t_KS * s)) = (K : ℝ) * Λ_c * t_KS * θ * Ω := by
      change (K : ℝ) * (Λ_c * (t_KS * (θ * Ω))) = _; ring
    linarith only [mul_le_mul_of_nonneg_right hfac hΩ_nn, hs_eq]
  have hΩ_bound : (τ / (2 * (K : ℝ))) * Ω ≤ C_g * (2 * S) ^ β * ρ ^ β := by
    have hhalf : τ * (Ω / (K : ℝ)) - (τ / (2 * (K : ℝ))) * Ω = (τ / (2 * (K : ℝ))) * Ω := by ring
    linarith only [hconc, htr_exp, hrhs_le, hlhs_ge, hsub_ctrl, hhalf]
  have hΩ_le : Ω ≤ (2 * (K : ℝ) * C_g * (2 * S) ^ β / τ) * ρ ^ β := by
    have hdiv := (le_div_iff₀' (by positivity : 0 < τ / (2 * (K : ℝ)))).mpr hΩ_bound
    have hEq : C_g * (2 * S) ^ β * ρ ^ β / (τ / (2 * (K : ℝ))) =
        (2 * (K : ℝ) * C_g * (2 * S) ^ β / τ) * ρ ^ β := by field_simp [hτ.ne', hK_pos.ne']
    linarith only [hdiv, hEq]
  have hterm1_nn : 0 ≤ (C_f * C_sup * Lam₀ * (r / 2) ^ (2 - β)) * ρ ^ β := by positivity
  have hθΩ_le : θ * Ω ≤ A_ek * ρ ^ β := by
    have h1 : θ * Ω ≤ 1 * Ω := mul_le_mul_of_nonneg_right hθ1.le hΩ_nn
    have hA_eq : A_ek * ρ ^ β = (C_f * C_sup * Lam₀ * (r / 2) ^ (2 - β)) * ρ ^ β +
        (2 * (K : ℝ) * C_g * (2 * S) ^ β / τ) * ρ ^ β := by change (_ + _) * _ = _; rw [add_mul]
    linarith only [h1, hΩ_le, hterm1_nn, hA_eq]
  linarith only [hΩ'_le_Ω, hθΩ_le]

end OscillationDecay

/-! ### Part 2: General Chart Supersolution Bound and Evans–Krylov Estimates -/

section GlobalEvansKrylov

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Smoothness of `log det (chartHermitian b σ p)` on the chart domain of a Kähler form `σ`. -/
private theorem contDiffOn_log_det_chartHermitian [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M) :
    ContDiffOn ℝ ∞ (fun w ↦ Real.log (chartHermitian b σ p w).det.re)
      (chartCenter b p ⁻¹' (chartAt E p).target) := by
  have hdet_c : ContDiffOn ℝ ∞ (fun w ↦ (chartHermitian b σ p w).det)
      (chartCenter b p ⁻¹' (chartAt E p).target) := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    refine ContDiffOn.sum fun s _ ↦ contDiffOn_const.mul ?_
    have hfn : (fun w ↦ ∏ i : Fin n, chartHermitian b σ p w (s i) i) =
        ∏ i : Fin n, fun w ↦ chartHermitian b σ p w (s i) i := by
      funext w; simp [Finset.prod_apply]
    rw [hfn]
    exact Finset.prod_induction _
      (fun g ↦ ContDiffOn ℝ ∞ g (chartCenter b p ⁻¹' (chartAt E p).target))
      (fun _ _ ha hb ↦ ha.mul hb) contDiffOn_const
      (fun i _ ↦ contDiffOn_chartHermitian b σ p (s i) i)
  exact (Complex.reCLM.contDiff.comp_contDiffOn hdet_c).log fun w hw ↦
    (det_re_pos_of_posDef (posDef_chartHermitian b hσ p hw)).ne'

/-- Finite-sum filter limit for real-valued functions. -/
private theorem tendsto_finset_sum_real {X ι : Type*} {l : Filter X} (s : Finset ι)
    {f : ι → X → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Smoothness of the directional Hermitian quadratic form `w ↦ Re(v* chartHermitian b η p w v)`. -/
private theorem contDiffOn_quadForm_chartHermitian {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    (η : SmoothTwoForm 𝓘(ℝ, E) M) (p : M) (v : Fin n → ℂ) :
    ContDiffOn ℝ ∞ (fun w ↦ (star v ⬝ᵥ (chartHermitian b η p w *ᵥ v)).re)
      (chartCenter b p ⁻¹' (chartAt E p).target) := by
  have hfun : (fun w ↦ (star v ⬝ᵥ (chartHermitian b η p w *ᵥ v)).re) =
      fun w ↦ ∑ i : Fin n, ∑ j : Fin n, (star (v i) * (chartHermitian b η p w i j * v j)).re := by
    funext w; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  rw [hfun]
  exact ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦
    Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.mul ((contDiffOn_chartHermitian b η p i j).mul contDiffOn_const))

/-- Local coordinate complex Monge–Ampère identity
`log det M_φ(w) = log det G_σ(w) + log G(chartPoint b p w)`. -/
private theorem log_det_chartHermitian_perturbedForm [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (p : M)
    {φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hG_pos : ∀ x : M, 0 < G x)
    (hMA : (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n))
    {w : Fin n → ℂ} (hw : chartCenter b p w ∈ (chartAt E p).target) :
    Real.log (chartHermitian b (σ.perturbedForm φ) p w).det.re =
      Real.log (chartHermitian b σ p w).det.re + Real.log (G (chartPoint b p w)) := by
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hdet := (mongeAmpere_eq_iff_det b hσ φ G).mp hMA (chartPoint b p w)
  have hrat := chartHermitian_det_ratio_eq b hσ hσφ.invariant p hw
  have hGd_pos := det_re_pos_of_posDef (posDef_chartHermitian b hσ p hw)
  have h1 : (chartHermitian b (σ.perturbedForm φ) p w).det.re /
      (chartHermitian b σ p w).det.re = G (chartPoint b p w) := by
    rw [hrat, hdet, mul_div_cancel_right₀ _
      (det_re_pos_of_posDef (posDef_twoFormMatrix_of_isKahler b hσ _)).ne']
  rw [(div_eq_iff hGd_pos.ne').mp h1, Real.log_mul (hG_pos _).ne' hGd_pos.ne', add_comm]

/-- Bound the 2D complex directional Laplacian `vecLap γ h w` by the real Euclidean second
derivative norm of `h ∘ (realifyComplex n).symm`. -/
private theorem abs_vecLap_le_two_mul_norm_iteratedFDeriv_two {n : ℕ}
    {h : (Fin n → ℂ) → ℝ} {w : Fin n → ℂ} (hh : ContDiffAt ℝ 2 h w) (γ : Fin n → ℂ) :
    |vecLap γ h w| ≤
      2 * ‖iteratedFDeriv ℝ 2 (h ∘ (realifyComplex n).symm) (realifyComplex n w)‖ *
        (star γ ⬝ᵥ γ).re := by
  let L : (Fin n → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * n)) := realifyComplex n
  let g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := h ∘ L.symm
  have hg_cd : ContDiffAt ℝ 2 g (L w) := by
    have hww : L.symm (L w) = w := L.symm_apply_apply w
    exact (hww.symm ▸ hh).comp (L w) L.symm.contDiff.contDiffAt
  have hfd2_eq (v : Fin n → ℂ) :
      fderiv ℝ (fderiv ℝ h) w v v = iteratedFDeriv ℝ 2 g (L w) ![L v, L v] := by
    have heq : h = g ∘ L := by funext z; simp [g]
    let Φ : (EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ) →L[ℝ] ((Fin n → ℂ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Fin n → ℂ) (EuclideanSpace ℝ (Fin (2 * n))) ℝ).flip
        (L : _ →L[ℝ] _)
    have hfd1_ev : fderiv ℝ h =ᶠ[𝓝 w] fun z ↦ Φ (fderiv ℝ g (L z)) := by
      have hg_diff_ev : ∀ᶠ y in 𝓝 (L w), DifferentiableAt ℝ g y :=
        (hg_cd.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
      filter_upwards [L.continuous.continuousAt.eventually hg_diff_ev] with z hz
      rw [heq, fderiv_comp z hz L.differentiableAt, L.fderiv]; rfl
    have hfd1_g_diff : DifferentiableAt ℝ (fderiv ℝ g) (L w) :=
      (hg_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hfd2 : fderiv ℝ (fderiv ℝ h) w =
        Φ.comp ((fderiv ℝ (fderiv ℝ g) (L w)).comp (L : _ →L[ℝ] _)) := by
      rw [hfd1_ev.fderiv_eq]
      exact (Φ.hasFDerivAt.comp w (hfd1_g_diff.hasFDerivAt.comp w L.hasFDerivAt)).fderiv
    have hval : fderiv ℝ (fderiv ℝ h) w v v = fderiv ℝ (fderiv ℝ g) (L w) (L v) (L v) := by
      rw [hfd2]; rfl
    rw [hval, iteratedFDeriv_two_apply]; rfl
  have hbound (v : Fin n → ℂ) :
      |fderiv ℝ (fderiv ℝ h) w v v| ≤ ‖iteratedFDeriv ℝ 2 g (L w)‖ * (star v ⬝ᵥ v).re := by
    rw [hfd2_eq v, ← Real.norm_eq_abs]
    have h1 := ContinuousMultilinearMap.le_opNorm (iteratedFDeriv ℝ 2 g (L w)) ![L v, L v]
    have hprod : (∏ i : Fin 2, ‖(![L v, L v] : Fin 2 → EuclideanSpace ℝ (Fin (2 * n))) i‖) =
        (star v ⬝ᵥ v).re := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← sq]
      exact (dotProduct_star_self_re_eq_norm_sq v).symm
    rwa [hprod] at h1
  have hI_norm : (star (Complex.I • γ) ⬝ᵥ (Complex.I • γ)).re = (star γ ⬝ᵥ γ).re := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Complex.star_def, Complex.conj_I]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf; simp
  rw [vecLap_def]
  calc |fderiv ℝ (fderiv ℝ h) w γ γ +
          fderiv ℝ (fderiv ℝ h) w (Complex.I • γ) (Complex.I • γ)|
      ≤ |fderiv ℝ (fderiv ℝ h) w γ γ| +
          |fderiv ℝ (fderiv ℝ h) w (Complex.I • γ) (Complex.I • γ)| := abs_add_le _ _
    _ ≤ ‖iteratedFDeriv ℝ 2 g (L w)‖ * (star γ ⬝ᵥ γ).re +
          ‖iteratedFDeriv ℝ 2 g (L w)‖ * (star (Complex.I • γ) ⬝ᵥ (Complex.I • γ)).re :=
        add_le_add (hbound γ) (hbound (Complex.I • γ))
    _ = 2 * ‖iteratedFDeriv ℝ 2 g (L w)‖ * (star γ ⬝ᵥ γ).re := by rw [hI_norm]; ring

/-- Uniform supersolution constant `C_sup` in a single holomorphic chart `(p, r)` for smooth
solutions of `(σ + i∂∂̄ φ)^n = G σ^n` with an arbitrary smooth positive density `G > 0` whose
log-density satisfies a directional complex-Laplacian lower bound `-C_f2 ≤ vecLap (γ m) (log G)`
along a fixed finite family of cone directions `γ : Fin K → (Fin n → ℂ)`. -/
public theorem exists_chart_supersolution_bound_of_vecLap_ge [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n K : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {lam₀ Lam₀ C_f2 : ℝ} (hlam0 : 0 < lam₀) (hlamLam : lam₀ ≤ Lam₀) (hCf2 : 0 ≤ C_f2)
    (p : M) (r : ℝ) (hr : 0 < r)
    (hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
      chartCenter b p ((realifyComplex n).symm x) ∈ (chartAt E p).target)
    (γ : Fin K → (Fin n → ℂ)) :
    ∃ C_sup : ℝ, 0 ≤ C_sup ∧
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, 0 < G x) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          let M_x := chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        (∀ m : Fin K, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          -C_f2 ≤ vecLap (γ m) (fun z ↦ Real.log (G (chartPoint b p z)))
            ((realifyComplex n).symm x)) →
        ∀ (m : Fin K) (c : ℝ),
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
            let M_fn : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
              fun y ↦ chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm y)
            ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
              realifyHermitian (M_fn x)⁻¹ i j *
                fderiv ℝ (fderiv ℝ (fun y ↦ c - (star (γ m) ⬝ᵥ (M_fn y *ᵥ γ m)).re)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ C_sup := by
  let b₀ := Pi.basisFun ℂ (Fin n)
  let U : Set (Fin n → ℂ) := chartCenter b p ⁻¹' (chartAt E p).target
  have hU_open : IsOpen U :=
    (chartAt E p).open_target.preimage (contDiff_chartCenter_real b p).continuous
  let Ga : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := chartHermitian b σ p
  have hGa_cd (i j : Fin n) : ContDiffOn ℝ ∞ (fun w ↦ Ga w i j) U :=
    contDiffOn_chartHermitian b σ p i j
  have hlogG_cd : ContDiffOn ℝ ∞ (fun w ↦ Real.log (Ga w).det.re) U :=
    contDiffOn_log_det_chartHermitian hσ b p
  let wG : Fin K → (Fin n → ℂ) → ℝ := fun m w ↦ (star (γ m) ⬝ᵥ (Ga w *ᵥ γ m)).re
  have hwG_cd (m : Fin K) : ContDiffOn ℝ ∞ (wG m) U :=
    contDiffOn_quadForm_chartHermitian b σ p (γ m)
  let RG : Fin K → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := fun m w ↦
    Matrix.of fun i j ↦
      vecLap (γ m) (fun z ↦ Ga z i j) w - (4 : ℂ) * leviMatrix b₀ (wG m) w i j
  have hbound_m (m : Fin K) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
        let w := (realifyComplex n).symm x
        |vecLap (γ m) (fun z ↦ Real.log (Ga z).det.re) w| + C_f2 +
          (2 * lam₀⁻¹) * (∑ i : Fin n, ∑ j : Fin n, ‖RG m w j i‖) ≤ B := by
    let expr : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun x ↦
      let w := (realifyComplex n).symm x
      |vecLap (γ m) (fun z ↦ Real.log (Ga z).det.re) w| + C_f2 +
        (2 * lam₀⁻¹) * (∑ i : Fin n, ∑ j : Fin n, ‖RG m w j i‖)
    have hcont_at (x : EuclideanSpace ℝ (Fin (2 * n)))
        (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r)) :
        ContinuousAt expr x := by
      have hw : (realifyComplex n).symm x ∈ U := hmem x hx
      have h1 : ContinuousAt (fun w ↦ vecLap (γ m) (fun z ↦ Real.log (Ga z).det.re) w)
          ((realifyComplex n).symm x) :=
        (contDiffAt_vecLap (m := 0) ((hlogG_cd.contDiffAt (hU_open.mem_nhds hw)).of_le (by simp))
          (γ m)).continuousAt
      have hRG_cont (j i : Fin n) : ContinuousAt (fun w ↦ RG m w j i)
          ((realifyComplex n).symm x) := by
        have ha : ContinuousAt (fun w ↦ vecLap (γ m) (fun z ↦ Ga z j i) w)
            ((realifyComplex n).symm x) :=
          (contDiffAt_vecLap (m := 0)
            (((hGa_cd j i).contDiffAt (hU_open.mem_nhds hw)).of_le (by simp)) (γ m)).continuousAt
        have hwg2 : ContDiffAt ℝ 2 (wG m) ((realifyComplex n).symm x) :=
          ((hwG_cd m).contDiffAt (hU_open.mem_nhds hw)).of_le (by simp)
        have hdd (a c : Fin n → ℂ) : ContinuousAt (dirDeriv a (dirDeriv c (wG m)))
            ((realifyComplex n).symm x) :=
          (contDiffAt_dirDeriv (m := 0) (contDiffAt_dirDeriv (m := 1) hwg2 c) a).continuousAt
        have hre_ev :
            (fun z ↦ (leviMatrix b₀ (wG m) z j i).re) =ᶠ[𝓝 ((realifyComplex n).symm x)]
            fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eReal j) (dirDeriv (eReal i) (wG m)) z +
              dirDeriv (eImag j) (dirDeriv (eImag i) (wG m)) z) := by
          filter_upwards [hwg2.eventually (by norm_num)] with z hz
          simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply, ← eReal_def]
          rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
            dirDeriv_dirDeriv_eq_fderiv_fderiv hz]; ring
        have him_ev :
            (fun z ↦ (leviMatrix b₀ (wG m) z j i).im) =ᶠ[𝓝 ((realifyComplex n).symm x)]
            fun z ↦ (4 : ℝ)⁻¹ * (dirDeriv (eImag j) (dirDeriv (eReal i) (wG m)) z -
              dirDeriv (eReal j) (dirDeriv (eImag i) (wG m)) z) := by
          filter_upwards [hwg2.eventually (by norm_num)] with z hz
          simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply, ← eReal_def]
          rw [smul_eReal_I, smul_eReal_I, dirDeriv_dirDeriv_eq_fderiv_fderiv hz,
            dirDeriv_dirDeriv_eq_fderiv_fderiv hz]; ring
        have hre_c := (continuousAt_const.mul ((hdd _ _).add (hdd _ _))).congr hre_ev.symm
        have him_c := (continuousAt_const.mul ((hdd _ _).sub (hdd _ _))).congr him_ev.symm
        have hb : ContinuousAt (fun w ↦ leviMatrix b₀ (wG m) w j i)
            ((realifyComplex n).symm x) := by
          have hcomb : (fun w ↦ leviMatrix b₀ (wG m) w j i) =
              fun w ↦ Complex.ofRealCLM ((leviMatrix b₀ (wG m) w j i).re) +
                Complex.I • Complex.ofRealCLM ((leviMatrix b₀ (wG m) w j i).im) := by
            funext w; apply Complex.ext <;> simp
          rw [hcomb]
          exact (Complex.ofRealCLM.continuous.continuousAt.comp hre_c).add
            ((Complex.ofRealCLM.continuous.continuousAt.comp him_c).const_smul Complex.I)
        exact ha.sub (continuousAt_const.mul hb)
      have hL := (realifyComplex n).symm.continuous.continuousAt (x := x)
      have hsum : ContinuousAt (fun z ↦ ∑ i : Fin n, ∑ j : Fin n, ‖RG m z j i‖)
          ((realifyComplex n).symm x) :=
        tendsto_finset_sum_real _ fun i _ ↦ tendsto_finset_sum_real _ fun j _ ↦ (hRG_cont j i).norm
      exact (((h1.comp hL).abs.add continuousAt_const).add
        (continuousAt_const.mul (hsum.comp hL)))
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n)))
      (4 * r)).exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩
      (fun x hx ↦ (hcont_at x hx).continuousWithinAt)
    have hnn : 0 ≤ expr x₀ := by
      dsimp only [expr]
      have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖RG m ((realifyComplex n).symm x₀) j i‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      positivity
    exact ⟨expr x₀, hnn, fun x hx ↦ hx₀ hx⟩
  choose Bm hBm_nn hBm using hbound_m
  set C_sup : ℝ := ∑ m : Fin K, Bm m
  refine ⟨C_sup, Finset.sum_nonneg fun m _ ↦ hBm_nn m,
    fun φ G hφ hG_pos hMA hM_quad hG_vl m c x hx_ball ↦ ?_⟩
  have hx_cb : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r) :=
    ball_subset_closedBall hx_ball
  let w : Fin n → ℂ := (realifyComplex n).symm x
  have hwU : w ∈ U := hmem x hx_cb
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let ua : (Fin n → ℂ) → ℝ := φ ∘ chartPoint b p
  let Ma : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ := chartHermitian b (σ.perturbedForm φ) p
  let wm : (Fin n → ℂ) → ℝ := fun z ↦ (star (γ m) ⬝ᵥ (Ma z *ᵥ γ m)).re
  let wu : (Fin n → ℂ) → ℝ := fun z ↦ (star (γ m) ⬝ᵥ (((2 : ℂ) • leviMatrix b₀ ua z) *ᵥ γ m)).re
  have hua_cd : ContDiffAt ℝ 4 ua w :=
    ((contDiffOn_comp_chartPoint b φ p).contDiffAt (hU_open.mem_nhds hwU)).of_le (by simp)
  have hGa_cd2 (i j : Fin n) : ContDiffAt ℝ 2 (fun z ↦ Ga z i j) w :=
    ((hGa_cd i j).contDiffAt (hU_open.mem_nhds hwU)).of_le (by simp)
  have hMa_cd (i j : Fin n) : ContDiffAt ℝ 2 (fun z ↦ Ma z i j) w :=
    ((contDiffOn_chartHermitian b (σ.perturbedForm φ) p i j).contDiffAt
      (hU_open.mem_nhds hwU)).of_le (by simp)
  have hwm_cd : ContDiffAt ℝ 2 wm w :=
    ((contDiffOn_quadForm_chartHermitian b (σ.perturbedForm φ) p (γ m)).contDiffAt
      (hU_open.mem_nhds hwU)).of_le (by simp)
  have hwG_cd2 : ContDiffAt ℝ 2 (wG m) w :=
    ((hwG_cd m).contDiffAt (hU_open.mem_nhds hwU)).of_le (by simp)
  have hpde_ev : (fun z ↦ Real.log (Ma z).det.re) =ᶠ[𝓝 w]
      fun z ↦ Real.log (Ga z).det.re + Real.log (G (chartPoint b p z)) := by
    filter_upwards [hU_open.mem_nhds hwU] with z hz
    exact log_det_chartHermitian_perturbedForm hσ b p hφ hG_pos hMA hz
  have hMa_ev : ∀ᶠ z in 𝓝 w, Ma z = Ga z + (2 : ℂ) • leviMatrix b₀ ua z := by
    filter_upwards [hU_open.mem_nhds hwU] with z hz
    exact chartHermitian_perturbedForm b σ φ p hz
  have hwu_ev : wu =ᶠ[𝓝 w] fun z ↦ wm z - wG m z := by
    filter_upwards [hMa_ev] with z hz
    have : wm z = wG m z + wu z := by
      simp only [wm, wG, wu, hz, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
    linarith
  have hvec_Ma : (Matrix.of fun i j ↦ vecLap (γ m) (fun z ↦ Ma z i j) w) =
      (4 : ℂ) • leviMatrix b₀ wm w + RG m w := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, RG]
    have h1 : (fun z ↦ Ma z i j) =ᶠ[𝓝 w]
        fun z ↦ Ga z i j + (2 : ℂ) * leviMatrix b₀ ua z i j := by
      filter_upwards [hMa_ev] with z hz; simp [hz]
    have hL2_cd : ContDiffAt ℝ 2 (fun z ↦ (2 : ℂ) * leviMatrix b₀ ua z i j) w := by
      have hev2 : (fun z ↦ (2 : ℂ) * leviMatrix b₀ ua z i j) =ᶠ[𝓝 w]
          fun z ↦ Ma z i j - Ga z i j := by
        filter_upwards [h1] with z hz
        have hz' : Ma z i j = Ga z i j + (2 : ℂ) * leviMatrix b₀ ua z i j := hz
        change (2 : ℂ) * leviMatrix b₀ ua z i j = Ma z i j - Ga z i j; rw [hz']; ring
      exact ((hMa_cd i j).sub (hGa_cd2 i j)).congr_of_eventuallyEq hev2
    rw [vecLap_congr_of_eventuallyEq h1, vecLap_add (hGa_cd2 i j) hL2_cd,
      vecLap_two_mul_leviMatrix_entry hua_cd (γ m) i j]
    have hlev_sub : leviMatrix b₀ wu w i j =
        leviMatrix b₀ wm w i j - leviMatrix b₀ (wG m) w i j := by
      have hfd2 : fderiv ℝ (fderiv ℝ wu) w =
          fderiv ℝ (fderiv ℝ wm) w - fderiv ℝ (fderiv ℝ (wG m)) w := by
        rw [hwu_ev.fderiv.fderiv_eq]
        have hf1 : fderiv ℝ (fun z ↦ wm z - wG m z) =ᶠ[𝓝 w]
            fun z ↦ fderiv ℝ wm z - fderiv ℝ (wG m) z := by
          filter_upwards [hwm_cd.eventually (by norm_num),
            hwG_cd2.eventually (by norm_num)] with z hz1 hz2
          exact fderiv_sub (hz1.differentiableAt (by norm_num)) (hz2.differentiableAt (by norm_num))
        rw [hf1.fderiv_eq]
        exact fderiv_sub
          ((hwm_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
          ((hwG_cd2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
      apply Complex.ext
      · simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, re_leviForm_apply, hfd2,
          FunLike.coe_sub, Pi.sub_apply, Complex.sub_re]; ring
      · simp only [b₀, leviMatrix_apply, Pi.basisFun_apply, im_leviForm_apply, hfd2,
          FunLike.coe_sub, Pi.sub_apply, Complex.sub_im]; ring
    rw [hlev_sub]; ring
  have hMa_pos_ev : ∀ᶠ z in 𝓝 w, (Ma z).PosDef := by
    filter_upwards [hU_open.mem_nhds hwU] with z hz
    exact posDef_chartHermitian b hσφ p hz
  have hconc := vecLap_log_det_re_le (γ m) hMa_pos_ev hMa_cd
  rw [hvec_Ma, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul, sub_zero] at hconc
  have hlogG_rhs_cd2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (G (chartPoint b p z))) w :=
    (((contDiffOn_comp_chartPoint b G p).contDiffAt
      (hU_open.mem_nhds hwU)).of_le (by simp)).log (hG_pos _).ne'
  have hvl_rhs : vecLap (γ m) (fun z ↦ Real.log (Ma z).det.re) w =
      vecLap (γ m) (fun z ↦ Real.log (Ga z).det.re) w +
        vecLap (γ m) (fun z ↦ Real.log (G (chartPoint b p z))) w := by
    rw [vecLap_congr_of_eventuallyEq hpde_ev,
      vecLap_add ((hlogG_cd.contDiffAt (hU_open.mem_nhds hwU)).of_le (by simp)) hlogG_rhs_cd2]
  have hreal_op :
      ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
          realifyHermitian (Ma w)⁻¹ i j *
            fderiv ℝ (fderiv ℝ (fun y ↦ c - wm ((realifyComplex n).symm y))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        -(4 * (((Ma w)⁻¹ * leviMatrix b₀ wm w).trace).re) := by
    have hneg_fd : fderiv ℝ (fderiv ℝ (fun y ↦ c - wm ((realifyComplex n).symm y))) x =
        -fderiv ℝ (fderiv ℝ (wm ∘ (realifyComplex n).symm)) x := by
      have h1 : fderiv ℝ (fun y ↦ c - wm ((realifyComplex n).symm y)) =
          -fderiv ℝ (wm ∘ (realifyComplex n).symm) := by funext y; exact fderiv_const_sub c
      rw [h1, fderiv_neg]
    simp only [hneg_fd, FunLike.coe_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    congr 1
    have htr := sum_realifyHermitian_fderiv_fderiv_eq_four_trace_leviMatrix (Ma w)⁻¹ hwm_cd
    dsimp only at htr; rwa [(realifyComplex n).apply_symm_apply x] at htr
  have hMw_inv := posDef_inv_quadForm_bounds hlam0 (posDef_chartHermitian b hσφ p hwU)
    (hM_quad x hx_cb)
  have htr_RG : (((Ma w)⁻¹ * RG m w).trace).re ≤
      (2 * lam₀⁻¹) * ∑ i : Fin n, ∑ j : Fin n, ‖RG m w j i‖ := by
    calc (((Ma w)⁻¹ * RG m w).trace).re
        = ∑ i : Fin n, ∑ j : Fin n, ((Ma w)⁻¹ i j * RG m w j i).re := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(Ma w)⁻¹ i j‖ * ‖RG m w j i‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            (Complex.re_le_norm _).trans (norm_mul _ _).le
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, (2 * lam₀⁻¹) * ‖RG m w j i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (norm_entry_le_of_quadForm_le hMw_inv.1.isHermitian (inv_nonneg.mpr hlam0.le)
                (fun v ↦ ⟨by
                  have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
                    rw [dotProduct_star_self_re_eq_norm_sq]; exact sq_nonneg _
                  exact le_trans (mul_nonneg (inv_nonneg.mpr (lt_of_lt_of_le hlam0 hlamLam).le) hnn)
                    (hMw_inv.2 v).1, (hMw_inv.2 v).2⟩) i j) (norm_nonneg _)
      _ = (2 * lam₀⁻¹) * ∑ i : Fin n, ∑ j : Fin n, ‖RG m w j i‖ := by simp only [← Finset.mul_sum]
  have hBm_le : Bm m ≤ C_sup := Finset.single_le_sum (fun j _ ↦ hBm_nn j) (Finset.mem_univ m)
  have h_all := hBm m x hx_cb; dsimp only at h_all
  have hstep2 := neg_le_abs (vecLap (γ m) (fun z ↦ Real.log (Ga z).det.re) w)
  have hstep3 : -vecLap (γ m) (fun z ↦ Real.log (G (chartPoint b p z))) w ≤ C_f2 := by
    linarith [hG_vl m x hx_ball]
  change ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
    realifyHermitian (Ma w)⁻¹ i j *
      fderiv ℝ (fderiv ℝ (fun y ↦ c - wm ((realifyComplex n).symm y))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ C_sup
  rw [hreal_op]; linarith

/-- Uniform supersolution constant `C_sup` in a single holomorphic chart `(p, r)` along unit cone
directions `γ : Fin K → (Fin n → ℂ)` for smooth solutions of `(σ + i∂∂̄ φ)^n = G σ^n` with an
arbitrary smooth positive density `G > 0` satisfying a chartwise `C²` bound on `log G`. -/
public theorem exists_chart_supersolution_bound [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n K : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {lam₀ Lam₀ C_G2 : ℝ} (hlam0 : 0 < lam₀) (hlamLam : lam₀ ≤ Lam₀) (hCG2 : 0 ≤ C_G2)
    (p : M) (r : ℝ) (hr : 0 < r)
    (hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
      chartCenter b p ((realifyComplex n).symm x) ∈ (chartAt E p).target)
    (γ : Fin K → (Fin n → ℂ)) (hγ : ∀ m, (star (γ m) ⬝ᵥ γ m).re = 1) :
    ∃ C_sup : ℝ, 0 ≤ C_sup ∧
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, 0 < G x) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          let M_x := chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          ‖iteratedFDeriv ℝ 2
            (fun y ↦ Real.log (G (chartPoint b p ((realifyComplex n).symm y)))) x‖ ≤ C_G2) →
        ∀ (m : Fin K) (c : ℝ),
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
            let M_fn : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
              fun y ↦ chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm y)
            ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
              realifyHermitian (M_fn x)⁻¹ i j *
                fderiv ℝ (fderiv ℝ (fun y ↦ c - (star (γ m) ⬝ᵥ (M_fn y *ᵥ γ m)).re)) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) ≤ C_sup := by
  obtain ⟨C_sup, hCsup_nn, hsup⟩ := exists_chart_supersolution_bound_of_vecLap_ge
    hσ b hlam0 hlamLam (by positivity : 0 ≤ 2 * C_G2) p r hr hmem γ
  refine ⟨C_sup, hCsup_nn, fun φ G hφ hG_pos hMA hM_quad hG_c2 ↦
    hsup φ G hφ hG_pos hMA hM_quad fun m x hx ↦ ?_⟩
  have hU_open : IsOpen (chartCenter b p ⁻¹' (chartAt E p).target) :=
    (chartAt E p).open_target.preimage (contDiff_chartCenter_real b p).continuous
  have hlogG_cd2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (G (chartPoint b p z)))
      ((realifyComplex n).symm x) :=
    (((contDiffOn_comp_chartPoint b G p).contDiffAt
      (hU_open.mem_nhds (hmem x (ball_subset_closedBall hx)))).of_le (by simp)).log (hG_pos _).ne'
  have hbd := abs_vecLap_le_two_mul_norm_iteratedFDeriv_two hlogG_cd2 (γ m)
  rw [hγ m, mul_one, (realifyComplex n).apply_symm_apply x] at hbd
  linarith [(abs_le.mp (hbd.trans (mul_le_mul_of_nonneg_left (hG_c2 x hx) (by norm_num)))).1]

/-- Core single-chart Evans–Krylov `C^{2, α}` estimate for smooth solutions of
`(σ + i∂∂̄ φ)^n = G σ^n` given a uniform `C⁰` bound `M₀`, uniform ellipticity `(lam₀, Lam₀)`,
a `β`-Hölder bound `C_logG_hol` for `log G` on `closedBall 0 (3 * r)`, and a uniform directional
`vecLap` lower bound `-C_f2` for `log G` on `ball 0 (4 * r)`. -/
private theorem evansKrylov_single_chart_core [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (hn1 : 1 ≤ n)
    {M₀ lam₀ Lam₀ C_f2 : ℝ} (hM₀ : 0 ≤ M₀)
    (hlam0 : 0 < lam₀) (hlamLam : lam₀ ≤ Lam₀) (hCf2 : 0 ≤ C_f2)
    {β C_logG_hol : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (p : M) (r : ℝ) (hr : 0 < r)
    (hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
      chartCenter b p ((realifyComplex n).symm x) ∈ (chartAt E p).target) :
    ∃ (α : ℝ≥0) (C_EK : ℝ≥0), 0 < α ∧ α < 1 ∧
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, 0 < G x) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          |φ (chartPoint b p ((realifyComplex n).symm x))| ≤ M₀) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          let M_x := chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        HolderOnWith C_logG_hol β
          (fun x ↦ Real.log (G (chartPoint b p ((realifyComplex n).symm x))))
          (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r)) →
        (∀ v : Fin n → ℂ, (star v ⬝ᵥ v).re = 1 →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
            -C_f2 ≤ vecLap v (fun z ↦ Real.log (G (chartPoint b p z)))
              ((realifyComplex n).symm x)) →
        let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
          fun x ↦ φ (chartPoint b p ((realifyComplex n).symm x))
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r),
          |v x| ≤ C_EK ∧ ‖fderiv ℝ v x‖ ≤ C_EK ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ C_EK) ∧
        HolderOnWith C_EK α (iteratedFDeriv ℝ 2 v)
          (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r)) := by
  have hd_pos : 0 < 2 * n := by omega
  let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, hd_pos⟩⟩
  have hLam0 : 0 < Lam₀ := lt_of_lt_of_le hlam0 hlamLam
  obtain ⟨K, γ, τ, Λ_c, hK, hτ, hτΛ, hγ, hcone⟩ :=
    exists_finite_hermitian_cone_decomp hn1 (inv_pos.mpr hLam0) (inv_anti₀ hlam0 hlamLam)
  let cIdMat : Matrix (Fin n) (Fin n) ℂ :=
    ((Lam₀⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  obtain ⟨c_id, -, hc_id⟩ := hcone cIdMat
    (by
      ext i j
      simp only [cIdMat, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, RCLike.star_def, eq_comm]
      split_ifs <;> simp)
    (fun v ↦ by
      have hq : (star v ⬝ᵥ (cIdMat *ᵥ v)).re = Lam₀⁻¹ * (star v ⬝ᵥ v).re := by
        dsimp only [cIdMat]
        rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
        simp
      rw [hq]
      have hnn : 0 ≤ (star v ⬝ᵥ v).re := by
        rw [dotProduct_star_self_re_eq_norm_sq]; exact sq_nonneg _
      exact ⟨le_rfl, mul_le_mul_of_nonneg_right (inv_anti₀ hlam0 hlamLam) hnn⟩)
  have hU_open : IsOpen (chartCenter b p ⁻¹' (chartAt E p).target) :=
    (chartAt E p).open_target.preimage (contDiff_chartCenter_real b p).continuous
  have hlogG_smooth : ContDiffOn ℝ 1
      (fun x ↦ Real.log (chartHermitian b σ p ((realifyComplex n).symm x)).det.re)
      (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r)) :=
    ((contDiffOn_log_det_chartHermitian hσ b p).of_le (by simp)).comp
      (realifyComplex n).symm.contDiff.contDiffOn
      (fun x hx ↦ hmem x (ball_subset_closedBall hx))
  have hGtr_smooth : ContDiffOn ℝ 1
      (fun x ↦ ((chartHermitian b σ p ((realifyComplex n).symm x)).trace).re)
      (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r)) := by
    have htr : ContDiffOn ℝ ∞ (fun w ↦ ((chartHermitian b σ p w).trace).re)
        (chartCenter b p ⁻¹' (chartAt E p).target) := by
      have hfun : (fun w ↦ ((chartHermitian b σ p w).trace).re) =
          fun w ↦ ∑ i : Fin n, (chartHermitian b σ p w i i).re := by
        funext w; simp [Matrix.trace, Complex.re_sum]
      rw [hfun]
      exact ContDiffOn.sum fun i _ ↦
        Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_chartHermitian b σ p i i)
    exact (htr.of_le (by simp)).comp (realifyComplex n).symm.contDiff.contDiffOn
      (fun x hx ↦ hmem x (ball_subset_closedBall hx))
  obtain ⟨C_logG, hlogG_hol⟩ :=
    exists_holderOnWith_of_contDiffOn_closedBall (by linarith : 3 * r < 4 * r) hlogG_smooth hβ1
  set C_g : ℝ := (C_logG : ℝ) + (C_logG_hol : ℝ)
  obtain ⟨C_sup, hCsup_nn, hsup_gen⟩ :=
    exists_chart_supersolution_bound_of_vecLap_ge hσ b hlam0 hlamLam hCf2 p r hr hmem γ
  obtain ⟨θ, A_ek, hθ0, hθ1, hA_nn, hosc_step⟩ :=
    evansKrylov_oscillation_decay_step hn1 hK hlam0 hlamLam hτ hτΛ hr
      (C_g := C_g) (NNReal.coe_pos.mpr hβ0) (NNReal.coe_le_coe.mpr hβ1)
      (by positivity) hCsup_nn hcone
  have hS_gt1 : 1 < ksRadiusRatio (2 * n) := by linarith [ksRadiusRatio_gt_two hd_pos]
  obtain ⟨α, C_w, hα0, hα_lt_β, hiter⟩ := exists_holderOnWith_of_oscillation_decay
    (X := EuclideanSpace ℝ (Fin (2 * n))) hK hS_gt1 hθ0 hθ1
    (NNReal.coe_pos.mpr hβ0) (NNReal.coe_le_coe.mpr hβ1) (by linarith : 0 < r / 2)
    (by linarith : (5 / 2) * r + r / 2 ≤ 3 * r) hLam0.le hA_nn
  have hα1 : α < 1 := lt_of_lt_of_le (NNReal.coe_lt_coe.mp hα_lt_β) hβ1
  obtain ⟨C_Gtr, hGtr_hol⟩ :=
    exists_holderOnWith_of_contDiffOn_closedBall (by linarith : (5 / 2) * r < 4 * r)
      hGtr_smooth hα1.le
  obtain ⟨C_Sch, _, hSch⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_dim (d := 2 * n) (by omega) hα0 hα1 1 1 0
  set K_Mtr : ℝ≥0 := ∑ m : Fin K, |Lam₀ * c_id m|.toNNReal * C_w
  set K_lap : ℝ≥0 := (2 : ℝ≥0) * (K_Mtr + C_Gtr)
  set C_H2 : ℝ≥0 :=
    (C_Sch * (((5 / 4) * r) ^ (-(2 + (α : ℝ))) * M₀.toNNReal + K_lap)).toNNReal
  set ε_int : ℝ := (1 / 16) * r
  have hε_pos : 0 < ε_int := by positivity
  set C_grad_r : ℝ := M₀ / ε_int + (C_H2 : ℝ) * ε_int ^ (1 + (α : ℝ))
  set C_hess_r : ℝ := 2 * M₀ / ε_int ^ 2 + 3 * (C_H2 : ℝ) * ε_int ^ (α : ℝ)
  set C_EK : ℝ≥0 := max (max M₀.toNNReal C_H2) (max C_grad_r.toNNReal C_hess_r.toNNReal)
  refine ⟨α, C_EK, hα0, hα1, fun φ G hφ hG_pos hMA hφ_c0 hM_quad hG_hol hG_vl ↦ ?_⟩
  dsimp only
  let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    fun x ↦ φ (chartPoint b p ((realifyComplex n).symm x))
  let M_fn : EuclideanSpace ℝ (Fin (2 * n)) → Matrix (Fin n) (Fin n) ℂ :=
    fun x ↦ chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)
  have hσφ : (σ.perturbedForm φ).IsKahlerForm E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hv_smooth : ContDiffOn ℝ ∞ v (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r)) :=
    (contDiffOn_comp_chartPoint b φ p).comp (realifyComplex n).symm.contDiff.contDiffOn
      (fun x hx ↦ hmem x (ball_subset_closedBall hx))
  have hlogM_hol : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r),
      ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r),
        Real.log (M_fn x).det.re - Real.log (M_fn y).det.re ≤ C_g * dist x y ^ (β : ℝ) := by
    intro x hx y hy
    rw [log_det_chartHermitian_perturbedForm hσ b p hφ hG_pos hMA
        (hmem x (closedBall_subset_closedBall (by linarith) hx)),
      log_det_chartHermitian_perturbedForm hσ b p hφ hG_pos hMA
        (hmem y (closedBall_subset_closedBall (by linarith) hy))]
    have h1 := (holderOnWith_iff_dist_le.mp hlogG_hol) x hx y hy
    have h2 := (holderOnWith_iff_dist_le.mp hG_hol) x hx y hy
    simp only [Real.dist_eq] at h1 h2
    dsimp only [C_g]; linarith [(abs_le.mp h1).2, (abs_le.mp h2).2]
  have hwm_smooth (m : Fin K) :
      ContDiffOn ℝ ∞ (fun x ↦ (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re)
        (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r)) :=
    (contDiffOn_quadForm_chartHermitian b (σ.perturbedForm φ) p (γ m)).comp
      (realifyComplex n).symm.contDiff.contDiffOn
      (fun x hx ↦ hmem x (ball_subset_closedBall hx))
  have hwm_cont (m : Fin K) :
      ContinuousOn (fun x ↦ (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re)
        (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r)) :=
    (hwm_smooth m).continuousOn.mono (closedBall_subset_ball (by linarith))
  have hwm_hol : ∀ m : Fin K,
      HolderOnWith C_w α (fun x ↦ (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re)
        (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 2) * r)) := by
    refine hiter (fun m x ↦ (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re) hwm_cont ?_ ?_
    · intro m x hx
      have hq := hM_quad x (closedBall_subset_closedBall (by linarith) hx) (γ m)
      rw [hγ m, mul_one, mul_one] at hq
      rw [abs_le]; constructor <;> linarith
    · exact hosc_step M_fn
        (fun x hx ↦ ⟨posDef_chartHermitian b hσφ p
          (hmem x (closedBall_subset_closedBall (by linarith) hx)),
          hM_quad x (closedBall_subset_closedBall (by linarith) hx)⟩)
        (fun m ↦ ⟨hwm_cont m, ((hwm_smooth m).of_le (by simp)).mono
          (ball_subset_ball (by linarith))⟩)
        (fun m c x hx ↦ hsup_gen φ G hφ hG_pos hMA hM_quad
          (fun k y hy ↦ hG_vl (γ k) (hγ k) y hy) m c x (ball_subset_ball (by linarith) hx))
        hlogM_hol
  have hMtr_hol : HolderOnWith K_Mtr α (fun x ↦ ((M_fn x).trace).re)
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 2) * r)) := by
    have hfun : (fun x ↦ ((M_fn x).trace).re) =
        fun x ↦ ∑ m : Fin K, (Lam₀ * c_id m) * (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re := by
      funext x
      have htr := trace_mul_of_cone_decomp (B := M_fn x) hc_id
      have hlhs : ((cIdMat * M_fn x).trace).re = Lam₀⁻¹ * ((M_fn x).trace).re := by
        dsimp only [cIdMat]
        rw [Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re]; simp
      rw [hlhs] at htr
      calc ((M_fn x).trace).re = Lam₀ * (Lam₀⁻¹ * ((M_fn x).trace).re) := by
            field_simp [hLam0.ne']
        _ = Lam₀ * ∑ m : Fin K, c_id m * (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re := by rw [htr]
        _ = ∑ m : Fin K, (Lam₀ * c_id m) * (star (γ m) ⬝ᵥ (M_fn x *ᵥ γ m)).re := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun]
    exact holderOnWith_finset_sum_real Finset.univ _ _ fun m _ ↦
      holderOnWith_const_mul_real (Lam₀ * c_id m) (hwm_hol m)
  have hlap_hol : HolderOnWith K_lap α
      (fun x ↦ ∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
        (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) i j •
          fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (2 * ((5 / 4) * r))) := by
    have h25 : 2 * ((5 / 4) * r) = (5 / 2) * r := by ring
    rw [h25]
    have hbase : HolderOnWith K_lap α
        (fun x ↦ 2 * (((M_fn x).trace).re -
          ((chartHermitian b σ p ((realifyComplex n).symm x)).trace).re))
        (ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 2) * r)) := by
      have h := holderOnWith_const_mul_real (2 : ℝ) (holderOnWith_sub_real hMtr_hol hGtr_hol)
      have h2eq : (|(2 : ℝ)|.toNNReal : ℝ≥0) = 2 := by ext; simp
      rw [h2eq] at h; exact h.mono ball_subset_closedBall
    have hpt (x : EuclideanSpace ℝ (Fin (2 * n)))
        (hx : x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 2) * r)) :
        (∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
          (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) i j •
            fderiv ℝ (fderiv ℝ v) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          2 * (((M_fn x).trace).re -
            ((chartHermitian b σ p ((realifyComplex n).symm x)).trace).re) := by
      have hw := hmem x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx))
      have hdiag : (∑ i : Fin (2 * n), ∑ j : Fin (2 * n),
          (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) i j • fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) =
          ∑ i : Fin (2 * n), fderiv ℝ (fderiv ℝ v) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Matrix.one_apply_ne hji.symm])
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]
          simp
      rw [hdiag]
      have hua_cd2 : ContDiffAt ℝ 2 (φ ∘ chartPoint b p) ((realifyComplex n).symm x) :=
        ((contDiffOn_comp_chartPoint b φ p).contDiffAt (hU_open.mem_nhds hw)).of_le (by simp)
      have htr4 := sum_fderiv_fderiv_diag_eq_four_trace_leviMatrix hua_cd2
      dsimp only at htr4; rw [(realifyComplex n).apply_symm_apply x] at htr4
      have htr_pert : ((M_fn x).trace).re =
          ((chartHermitian b σ p ((realifyComplex n).symm x)).trace).re +
            2 * ((leviMatrix (Pi.basisFun ℂ (Fin n)) (φ ∘ chartPoint b p)
              ((realifyComplex n).symm x)).trace).re := by
        change ((chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)).trace).re = _
        rw [chartHermitian_perturbedForm b σ φ p hw, Matrix.trace_add, Matrix.trace_smul,
          smul_eq_mul, Complex.add_re, Complex.mul_re]
        simp
      change ∑ i : Fin (2 * n),
        fderiv ℝ (fderiv ℝ ((φ ∘ chartPoint b p) ∘ (realifyComplex n).symm)) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = _
      rw [htr4, htr_pert]; ring
    rw [holderOnWith_iff_dist_le] at hbase ⊢
    intro x hx y hy; rw [hpt x hx, hpt y hy]; exact hbase x hx y hy
  have hH2 : HolderOnWith C_H2 α (iteratedFDeriv ℝ 2 v)
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 4) * r)) :=
    hSch (a := fun _ ↦ (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)) (x₀ := 0)
      (r := (5 / 4) * r) (Ka := 0) (Mu := M₀.toNNReal) (K := K_lap) (u := v)
      (by positivity) (TauCeti.PDE.uniformlyEllipticOn_const_one_one _)
      (fun _ _ ↦ holderOnWith_iff_dist_le.mpr fun _ _ _ _ ↦ by simp) (by simp)
      ((hv_smooth.of_le (by simp)).mono (ball_subset_ball (by linarith)))
      (fun x hx ↦ by
        rw [Real.coe_toNNReal M₀ hM₀]
        exact hφ_c0 x (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)))
      (fun ρ hρ ↦ exists_holderOnWith_iteratedFDeriv_two_of_contDiffOn (R₂ := 4 * r)
        (by linarith) (hv_smooth.of_le (by simp)) hα1.le)
      hlap_hol
  have hC_M0 : M₀ ≤ (C_EK : ℝ) := (Real.coe_toNNReal M₀ hM₀).symm.trans_le
    (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_left _ _)))
  have hC_H2 : C_H2 ≤ C_EK := (le_max_right _ _).trans (le_max_left _ _)
  have hC_grad : C_grad_r ≤ (C_EK : ℝ) := (Real.le_coe_toNNReal _).trans <|
    NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_right _ _))
  have hC_hess : C_hess_r ≤ (C_EK : ℝ) := (Real.le_coe_toNNReal _).trans <|
    NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨fun x hx ↦ ?_, (hH2.mono (closedBall_subset_closedBall (by linarith))).mono_const hC_H2⟩
  have hball_2e : closedBall x (2 * ε_int) ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((5 / 4) * r) := by
    intro y hy; rw [mem_closedBall] at hx hy ⊢
    calc dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
      _ ≤ 2 * ε_int + (9 / 8) * r := add_le_add hy hx
      _ = (5 / 4) * r := by dsimp only [ε_int]; ring
  have hgrad := hH2.norm_fderiv_le_of_contDiffOn isOpen_ball (hv_smooth.of_le (by simp))
    (closedBall_subset_ball (by linarith))
    (fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hφ_c0 y (closedBall_subset_closedBall (by linarith) hy))
    hε_pos ((closedBall_subset_closedBall (by linarith)).trans hball_2e)
  have hhess := hH2.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball (hv_smooth.of_le (by simp))
    (closedBall_subset_ball (by linarith))
    (fun y hy ↦ by
      simpa [Real.norm_eq_abs] using hφ_c0 y (closedBall_subset_closedBall (by linarith) hy))
    hε_pos hball_2e
  exact ⟨(hφ_c0 x (closedBall_subset_closedBall (by linarith) hx)).trans hC_M0,
    hgrad.trans hC_grad, hhess.trans hC_hess⟩

/-- Combine chartwise `(α_a, C_a)` `C^{2, α}` estimates across a finite chart family `Fin N` into
a single uniform pair `(α₀, C_EK)`. -/
private theorem combine_atlas_c2alpha {n N : ℕ} {r : Fin N → ℝ} (hr : ∀ a, 0 < r a)
    {α_a C_a : Fin N → ℝ≥0} (hαa_pos : ∀ a, 0 < α_a a) (hαa_lt1 : ∀ a, α_a a < 1) :
    ∃ (α₀ C_EK : ℝ≥0), 0 < α₀ ∧ α₀ < 1 ∧
      ∀ (a : Fin N) (v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ),
        ((∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a),
            |v x| ≤ C_a a ∧ ‖fderiv ℝ v x‖ ≤ C_a a ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ C_a a) ∧
          HolderOnWith (C_a a) (α_a a) (iteratedFDeriv ℝ 2 v)
            (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a))) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a),
          |v x| ≤ C_EK ∧ ‖fderiv ℝ v x‖ ≤ C_EK ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ C_EK) ∧
        HolderOnWith C_EK α₀ (iteratedFDeriv ℝ 2 v)
          (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · exact ⟨⟨1 / 2, by norm_num⟩, 0, by exact_mod_cast (by norm_num : (0 : ℝ) < 1 / 2),
      by exact_mod_cast (by norm_num : (1 / 2 : ℝ) < 1), fun a ↦ Fin.elim0 a⟩
  let _ : Nonempty (Fin N) := ⟨⟨0, hN_pos⟩⟩
  obtain ⟨a₀, -, ha₀_min⟩ := Finset.exists_min_image Finset.univ α_a Finset.univ_nonempty
  set α₀ : ℝ≥0 := α_a a₀
  let C_scaled : Fin N → ℝ≥0 := fun a ↦
    max (C_a a) (C_a a * ((2 * ((9 / 8) * r a)) ^ ((α_a a : ℝ) - (α₀ : ℝ))).toNNReal)
  obtain ⟨a₁, -, ha₁_max⟩ :=
    Finset.exists_max_image Finset.univ C_scaled Finset.univ_nonempty
  set C_EK : ℝ≥0 := C_scaled a₁
  refine ⟨α₀, C_EK, hαa_pos a₀, hαa_lt1 a₀, fun a v ⟨hC2_a, hHol_a⟩ ↦ ?_⟩
  have hCa_le : C_a a ≤ C_EK := (le_max_left _ _).trans (ha₁_max a (Finset.mem_univ a))
  have hCsc_le :
      C_a a * ((2 * ((9 / 8) * r a)) ^ ((α_a a : ℝ) - (α₀ : ℝ))).toNNReal ≤ C_EK :=
    (le_max_right _ _).trans (ha₁_max a (Finset.mem_univ a))
  refine ⟨fun x hx ↦ ?_,
    (ay_holder_mono_exp (by linarith [hr a]) Subset.rfl (hαa_pos a₀)
      (ha₀_min a (Finset.mem_univ a)) hHol_a).mono_const hCsc_le⟩
  obtain ⟨h0, h1, h2⟩ := hC2_a x hx
  have hcoe : (C_a a : ℝ) ≤ (C_EK : ℝ) := NNReal.coe_le_coe.mpr hCa_le
  exact ⟨h0.trans hcoe, h1.trans hcoe, h2.trans hcoe⟩

/-- **Single-chart Evans–Krylov `C^{2, α}` A Priori Estimate for arbitrary smooth positive
densities**: in a holomorphic chart `(p, r)` on Kähler `(M, σ)`, given a uniform `C⁰` bound `M₀`,
uniform ellipticity `(lam₀, Lam₀)`, and chartwise `C¹`/`C²` bounds `(C_G1, C_G2)` on `log G`,
there exist `α ∈ (0, 1)` and `C_EK ≥ 0` such that every smooth solution `φ ∈ σ.kahlerPotentials`
of `(σ + i∂∂̄ φ)^n = G σ^n` satisfies uniform `C⁰`, `C¹`, `C²`, and `C^{2, α}` bounds on
`closedBall 0 ((9 / 8) * r)`. -/
public theorem evansKrylov_single_chart_estimate [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (hn1 : 1 ≤ n)
    {M₀ lam₀ Lam₀ C_G1 C_G2 : ℝ} (hM₀ : 0 ≤ M₀)
    (hlam0 : 0 < lam₀) (hlamLam : lam₀ ≤ Lam₀)
    (hCG1 : 0 ≤ C_G1) (hCG2 : 0 ≤ C_G2)
    (p : M) (r : ℝ) (hr : 0 < r)
    (hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
      chartCenter b p ((realifyComplex n).symm x) ∈ (chartAt E p).target) :
    ∃ (α : ℝ≥0) (C_EK : ℝ≥0), 0 < α ∧ α < 1 ∧
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, 0 < G x) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          |φ (chartPoint b p ((realifyComplex n).symm x))| ≤ M₀) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          let M_x := chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          let g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
            fun y ↦ Real.log (G (chartPoint b p ((realifyComplex n).symm y)))
          ‖fderiv ℝ g x‖ ≤ C_G1 ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ C_G2) →
        let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
          fun x ↦ φ (chartPoint b p ((realifyComplex n).symm x))
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r),
          |v x| ≤ C_EK ∧ ‖fderiv ℝ v x‖ ≤ C_EK ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ C_EK) ∧
        HolderOnWith C_EK α (iteratedFDeriv ℝ 2 v)
          (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r)) := by
  obtain ⟨α, C_EK, hα0, hα1, hcore⟩ :=
    evansKrylov_single_chart_core hσ b hn1 hM₀ hlam0 hlamLam (by positivity : 0 ≤ 2 * C_G2)
      (β := 1) (C_logG_hol := C_G1.toNNReal) zero_lt_one le_rfl p r hr hmem
  refine ⟨α, C_EK, hα0, hα1, fun φ G hφ hG_pos hMA hφ_c0 hM_quad hG_c2 ↦ ?_⟩
  have hU_open : IsOpen (chartCenter b p ⁻¹' (chartAt E p).target) :=
    (chartAt E p).open_target.preimage (contDiff_chartCenter_real b p).continuous
  let g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    fun y ↦ Real.log (G (chartPoint b p ((realifyComplex n).symm y)))
  have hg_diff (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r)) :
      DifferentiableAt ℝ g x :=
    ((((contDiffOn_comp_chartPoint b G p).contDiffAt (hU_open.mem_nhds
      (hmem x (closedBall_subset_closedBall (by linarith) hx)))).log (hG_pos _).ne').comp
      x (realifyComplex n).symm.contDiff.contDiffAt).differentiableAt (by simp)
  have hG_hol : HolderOnWith C_G1.toNNReal 1 g
      (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r)) := by
    rw [holderOnWith_iff_dist_le]; intro x hx y hy
    simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C_G1 hCG1] using
      Convex.norm_image_sub_le_of_norm_fderiv_le hg_diff
        (fun z hz ↦ (hG_c2 z (closedBall_subset_closedBall (by linarith) hz)).1)
        (convex_closedBall _ _) hy hx
  have hG_vl : ∀ v : Fin n → ℂ, (star v ⬝ᵥ v).re = 1 →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r), -(2 * C_G2) ≤
        vecLap v (fun z ↦ Real.log (G (chartPoint b p z))) ((realifyComplex n).symm x) := by
    intro v hv x hx
    have hlogG_cd2 : ContDiffAt ℝ 2 (fun z ↦ Real.log (G (chartPoint b p z)))
        ((realifyComplex n).symm x) :=
      (((contDiffOn_comp_chartPoint b G p).contDiffAt (hU_open.mem_nhds
        (hmem x (ball_subset_closedBall hx)))).of_le (by simp)).log (hG_pos _).ne'
    have hbd := abs_vecLap_le_two_mul_norm_iteratedFDeriv_two hlogG_cd2 v
    rw [hv, mul_one, (realifyComplex n).apply_symm_apply x] at hbd
    linarith [(abs_le.mp (hbd.trans (mul_le_mul_of_nonneg_left
      (hG_c2 x (ball_subset_closedBall hx)).2 (by norm_num)))).1]
  exact hcore φ G hφ hG_pos hMA hφ_c0 hM_quad hG_hol hG_vl

/-- **Global Evans–Krylov `C^{2, α}` A Priori Estimate for arbitrary smooth positive densities**:
over a fixed finite holomorphic chart family `(p, r)` on a Kähler manifold `(M, σ)`, given a
uniform `C⁰` bound `M₀`, uniform ellipticity `(lam₀, Lam₀)`, and uniform chartwise `C¹`/`C²`
bounds `(C_G1, C_G2)` on `log G`, there exist uniform `α₀ ∈ (0, 1)` and `C_EK ≥ 0` such that every
smooth solution `φ ∈ σ.kahlerPotentials` of `(σ + i∂∂̄ φ)^n = G σ^n` satisfies uniform `C⁰`, `C¹`,
`C²`, and `C^{2, α₀}` bounds on `closedBall 0 ((9 / 8) * r a)` in every chart `a : Fin N`. -/
public theorem evansKrylov_c2alpha_estimate_of_density [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n N : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {M₀ lam₀ Lam₀ C_G1 C_G2 : ℝ} (hM₀ : 0 ≤ M₀)
    (hlam0 : 0 < lam₀) (hlamLam : lam₀ ≤ Lam₀)
    (hCG1 : 0 ≤ C_G1) (hCG2 : 0 ≤ C_G2)
    (p : Fin N → M) (r : Fin N → ℝ)
    (hr : ∀ a, 0 < r a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
      chartCenter (Module.finBasisOfFinrankEq ℂ E hn) (p a) ((realifyComplex n).symm x) ∈
        (chartAt E (p a)).target) :
    let b := Module.finBasisOfFinrankEq ℂ E hn
    ∃ (α₀ : ℝ≥0) (C_EK : ℝ≥0), 0 < α₀ ∧ α₀ < 1 ∧
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, 0 < G x) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        (∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
          |φ (chartPoint b (p a) ((realifyComplex n).symm x))| ≤ M₀) →
        (∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
          let M_x := chartHermitian b (σ.perturbedForm φ) (p a) ((realifyComplex n).symm x)
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        (∀ a : Fin N, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
          let g : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
            fun y ↦ Real.log (G (chartPoint b (p a) ((realifyComplex n).symm y)))
          ‖fderiv ℝ g x‖ ≤ C_G1 ∧ ‖iteratedFDeriv ℝ 2 g x‖ ≤ C_G2) →
        ∀ a : Fin N,
          let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
            fun x ↦ φ (chartPoint b (p a) ((realifyComplex n).symm x))
          (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a),
            |v x| ≤ C_EK ∧ ‖fderiv ℝ v x‖ ≤ C_EK ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ C_EK) ∧
          HolderOnWith C_EK α₀ (iteratedFDeriv ℝ 2 v)
            (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)) := by
  intro b
  have hchart (a : Fin N) :=
    evansKrylov_single_chart_estimate hσ b hn1 hM₀ hlam0 hlamLam hCG1 hCG2
      (p a) (r a) (hr a) (hmem a)
  choose α_a C_a hαa_pos hαa_lt1 hEK_a using hchart
  obtain ⟨α₀, C_EK, hα0_pos, hα0_lt1, hcomb⟩ := combine_atlas_c2alpha hr hαa_pos hαa_lt1
  exact ⟨α₀, C_EK, hα0_pos, hα0_lt1, fun φ G hφ hG_pos hMA hφ_c0 hM_quad hG_c2 a ↦
    hcomb a _ (hEK_a a φ G hφ hG_pos hMA (hφ_c0 a) (hM_quad a) (hG_c2 a))⟩

/-- Uniform chartwise `β`-Hölder and directional `vecLap` lower bounds on `log G` for continuity
path densities `G = exp(lam • φ + t • F)` (`t ∈ [0, 1]`). -/
private theorem exists_continuity_log_bounds
    {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (hn1 : 1 ≤ n)
    {lam M₀ lam₀ Lam₀ C_lap : ℝ} (hlam : 0 < lam) (hM₀ : 0 ≤ M₀)
    (hlam0 : 0 < lam₀) (hClap : 0 ≤ C_lap)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (p : M) (r : ℝ) (hr : 0 < r)
    (hmem : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
      chartCenter b p ((realifyComplex n).symm x) ∈ (chartAt E p).target) :
    ∃ (β C_logG_hol : ℝ≥0) (C_f2 : ℝ), 0 < β ∧ β ≤ 1 ∧ 0 ≤ C_f2 ∧
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        (∀ x : M, G x = Real.exp (lam * φ x + t * F x)) →
        (∀ x : M, |φ x| ≤ M₀) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          let M_x := chartHermitian b (σ.perturbedForm φ) p ((realifyComplex n).symm x)
          ∀ v : Fin n → ℂ,
            lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
            (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re) →
        (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
          |∑ k : Fin (2 * n),
            fderiv ℝ (fderiv ℝ (fun y ↦ φ (chartPoint b p ((realifyComplex n).symm y))))
              x (EuclideanSpace.single k 1) (EuclideanSpace.single k 1)| ≤ C_lap) →
        HolderOnWith C_logG_hol β
          (fun x ↦ Real.log (G (chartPoint b p ((realifyComplex n).symm x))))
          (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (3 * r)) ∧
        ∀ u : Fin n → ℂ, (star u ⬝ᵥ u).re = 1 →
          ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r),
            -C_f2 ≤ vecLap u (fun z ↦ Real.log (G (chartPoint b p z)))
              ((realifyComplex n).symm x) := by
  have hd_pos : 0 < 2 * n := by omega
  let _ : Nonempty (Fin (2 * n)) := ⟨⟨0, hd_pos⟩⟩
  have hU_open : IsOpen (chartCenter b p ⁻¹' (chartAt E p).target) :=
    (chartAt E p).open_target.preimage (contDiff_chartCenter_real b p).continuous
  let fa : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
    fun x ↦ F (chartPoint b p ((realifyComplex n).symm x))
  have hfa_open : IsOpen
      ((realifyComplex n).symm ⁻¹' (chartCenter b p ⁻¹' (chartAt E p).target)) :=
    hU_open.preimage (realifyComplex n).symm.continuous
  have hfa_cd : ContDiffOn ℝ ∞ fa
      ((realifyComplex n).symm ⁻¹' (chartCenter b p ⁻¹' (chartAt E p).target)) :=
    (contDiffOn_comp_chartPoint b F p).comp (realifyComplex n).symm.contDiff.contDiffOn
      (fun _ hx ↦ hx)
  obtain ⟨β, C_u, hβ0, hβ1, hu_hol_gen⟩ :=
    exists_holderOnWith_of_abs_laplacian_le (ι := Fin (2 * n)) hr hM₀ hClap
  obtain ⟨C_f_hol, hf_hol⟩ := exists_holderOnWith_of_contDiffOn_closedBall
    (by linarith : 3 * r < 4 * r)
    ((hfa_cd.of_le (by simp)).mono fun x hx ↦ hmem x (ball_subset_closedBall hx)) hβ1.le
  have hGa_norm_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      ∑ i : Fin n, ∑ j : Fin n, ‖chartHermitian b σ p ((realifyComplex n).symm x) i j‖)
      (closedBall 0 (4 * r)) := fun x hx ↦ tendsto_finset_sum_real _ fun i _ ↦
    tendsto_finset_sum_real _ fun j _ ↦ (((contDiffOn_chartHermitian b σ p i j).continuousOn.comp
      (realifyComplex n).symm.continuous.continuousOn hmem).norm) x hx
  obtain ⟨xG, -, hxG⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n)))
    (4 * r)).exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩ hGa_norm_cont
  set B_G : ℝ := ∑ i : Fin n, ∑ j : Fin n, ‖chartHermitian b σ p ((realifyComplex n).symm xG) i j‖
  have hF2_cont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin (2 * n)) ↦
      ‖iteratedFDeriv ℝ 2 fa x‖) (closedBall 0 (4 * r)) :=
    (((hfa_cd.continuousOn_iteratedFDerivWithin (by simp) hfa_open.uniqueDiffOn).congr
      fun x hx ↦ (iteratedFDerivWithin_of_isOpen 2 hfa_open hx).symm).mono hmem).norm
  obtain ⟨xF, -, hxF⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (2 * n)))
    (4 * r)).exists_isMaxOn ⟨0, mem_closedBall_self (by positivity)⟩ hF2_cont
  set B_F2 : ℝ := ‖iteratedFDeriv ℝ 2 fa xF‖
  set C_f2 : ℝ := 2 * lam * B_G + 2 * B_F2
  set C_logG_hol : ℝ≥0 := lam.toNNReal * C_u + C_f_hol
  have hCf2_nn : 0 ≤ C_f2 := add_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (mul_nonneg (by norm_num) (norm_nonneg _))
  refine ⟨β, C_logG_hol, C_f2, hβ0, hβ1.le, hCf2_nn,
    fun t ht φ G hG_eq hφ_c0 hM_quad hlap_bd ↦ ⟨?_, ?_⟩⟩
  · let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
      fun x ↦ φ (chartPoint b p ((realifyComplex n).symm x))
    have hv_hol3 := hu_hol_gen v (((contDiffOn_comp_chartPoint b φ p).continuousOn).comp
        (realifyComplex n).symm.continuous.continuousOn hmem)
      (((contDiffOn_comp_chartPoint b φ p).comp (realifyComplex n).symm.contDiff.contDiffOn
        (fun x hx ↦ hmem x (ball_subset_closedBall hx))).of_le (by simp))
      (fun x _ ↦ hφ_c0 _) (fun x hx ↦ hlap_bd x (ball_subset_closedBall hx))
    rw [holderOnWith_iff_dist_le]; intro x hx y hy
    simp only [hG_eq, Real.log_exp, Real.dist_eq]
    have h1 := (holderOnWith_iff_dist_le.mp hv_hol3) x hx y hy
    have h2 := (holderOnWith_iff_dist_le.mp hf_hol) x hx y hy
    simp only [Real.dist_eq] at h1 h2
    have h1' : |lam * (v x - v y)| ≤ lam * ((C_u : ℝ) * dist x y ^ (β : ℝ)) := by
      rw [abs_mul, abs_of_pos hlam]; exact mul_le_mul_of_nonneg_left h1 hlam.le
    have h2' : |t * (fa x - fa y)| ≤ (C_f_hol : ℝ) * dist x y ^ (β : ℝ) := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)).trans (by linarith)
    have hbd : |(lam * v x + t * fa x) - (lam * v y + t * fa y)| ≤
        lam * ((C_u : ℝ) * dist x y ^ (β : ℝ)) + (C_f_hol : ℝ) * dist x y ^ (β : ℝ) := by
      rw [show (lam * v x + t * fa x) - (lam * v y + t * fa y) =
        lam * (v x - v y) + t * (fa x - fa y) by ring]
      exact (abs_add_le _ _).trans (add_le_add h1' h2')
    refine hbd.trans_eq ?_
    dsimp only [C_logG_hol]; push_cast; rw [Real.coe_toNNReal lam hlam.le]; ring
  · intro u hu x hx
    have hx_cb := ball_subset_closedBall hx
    let w : Fin n → ℂ := (realifyComplex n).symm x
    have hwU := hmem x hx_cb
    have hua_cd2 : ContDiffAt ℝ 2 (φ ∘ chartPoint b p) w :=
      ((contDiffOn_comp_chartPoint b φ p).contDiffAt (hU_open.mem_nhds hwU)).of_le (by simp)
    have hfa_cd2 : ContDiffAt ℝ 2 (F ∘ chartPoint b p) w :=
      ((contDiffOn_comp_chartPoint b F p).contDiffAt (hU_open.mem_nhds hwU)).of_le (by simp)
    have hlog_eq : (fun z ↦ Real.log (G (chartPoint b p z))) =
        fun z ↦ lam * (φ ∘ chartPoint b p) z + t * (F ∘ chartPoint b p) z := by
      funext z; simp [hG_eq, Real.log_exp]
    rw [hlog_eq, vecLap_add (contDiffAt_const.mul hua_cd2) (contDiffAt_const.mul hfa_cd2),
      vecLap_const_mul lam hua_cd2, vecLap_const_mul t hfa_cd2]
    have hvl_u : vecLap u (φ ∘ chartPoint b p) w =
        2 * ((star u ⬝ᵥ (chartHermitian b (σ.perturbedForm φ) p w *ᵥ u)).re -
          (star u ⬝ᵥ (chartHermitian b σ p w *ᵥ u)).re) := by
      have h1 := re_dotProduct_star_leviMatrix_mulVec (φ ∘ chartPoint b p) w u
      have h2 : (star u ⬝ᵥ (chartHermitian b (σ.perturbedForm φ) p w *ᵥ u)).re =
          (star u ⬝ᵥ (chartHermitian b σ p w *ᵥ u)).re + 2 *
            (star u ⬝ᵥ (leviMatrix (Pi.basisFun ℂ (Fin n)) (φ ∘ chartPoint b p) w *ᵥ u)).re := by
        rw [chartHermitian_perturbedForm b σ φ p hwU, Matrix.add_mulVec, dotProduct_add,
          Complex.add_re, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re]
        simp; rfl
      linarith
    have hMu_nn : 0 ≤ (star u ⬝ᵥ (chartHermitian b (σ.perturbedForm φ) p w *ᵥ u)).re := by
      have hq := (hM_quad x hx_cb u).1; rw [hu, mul_one] at hq; linarith
    have hGu_le : (star u ⬝ᵥ (chartHermitian b σ p w *ᵥ u)).re ≤ B_G := by
      have hui_le (i : Fin n) : ‖u i‖ ≤ 1 := by
        have hsum : ∑ j : Fin n, ‖u j‖ ^ 2 = 1 := by
          simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using hu
        nlinarith [norm_nonneg (u i),
          hsum ▸ Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)]
      calc (star u ⬝ᵥ (chartHermitian b σ p w *ᵥ u)).re
          = ∑ i, ∑ j, (star (u i) * (chartHermitian b σ p w i j * u j)).re := by
              simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
        _ ≤ ∑ i, ∑ j, ‖chartHermitian b σ p w i j‖ := Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun j _ ↦ (Complex.re_le_norm _).trans <| by
                simpa only [norm_mul, norm_star, one_mul, mul_one] using mul_le_mul (hui_le i)
                  (mul_le_mul_of_nonneg_left (hui_le j) (norm_nonneg _))
                  (mul_nonneg (norm_nonneg (chartHermitian b σ p w i j)) (norm_nonneg (u j)))
                  zero_le_one
        _ ≤ B_G := hxG hx_cb
    have hF_bd : |t * vecLap u (F ∘ chartPoint b p) w| ≤ 2 * B_F2 := by
      have hbd := abs_vecLap_le_two_mul_norm_iteratedFDeriv_two hfa_cd2 u
      rw [hu, mul_one, (realifyComplex n).apply_symm_apply x] at hbd
      have h2 := hbd.trans (mul_le_mul_of_nonneg_left (hxF hx_cb) (by norm_num))
      rw [abs_mul, abs_of_nonneg ht.1]
      nlinarith [ht.2, abs_nonneg (vecLap u (F ∘ chartPoint b p) w)]
    have hF_lo := (abs_le.mp hF_bd).1
    dsimp only [C_f2]; rw [hvl_u]; nlinarith

/-- **Global Evans–Krylov `C^{2, α}` A Priori Estimate (continuity path)**:
for a fixed finite holomorphic atlas `(p, r)` on compact Kähler `(M, σ)`, `F ∈ C^∞(M, ℝ)`, and
`lam > 0`, there exist uniform `α₀ ∈ (0, 1)` and `C_EK ≥ 0` (independent of `t ∈ [0, 1]` and
`φ ∈ σ.kahlerPotentials`) such that every smooth solution `φ` of
`(σ + i∂∂̄ φ)^n = exp(lam • φ + t • F) σ^n` satisfies uniform `C⁰`, `C¹`, `C²`, and
`C^{2, α₀}` bounds on `closedBall 0 ((9 / 8) * r a)` in every chart `a : Fin N`. -/
public theorem evansKrylov_c2alpha_estimate [FiniteDimensional ℂ E] [CompactSpace M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n N : ℕ} (hn : Module.finrank ℂ E = n) (hn1 : 1 ≤ n)
    {lam : ℝ} (hlam : 0 < lam)
    (F : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (p : Fin N → M) (r : Fin N → ℝ)
    (hr : ∀ a, 0 < r a)
    (hmem : ∀ a, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
      chartCenter (Module.finBasisOfFinrankEq ℂ E hn) (p a) ((realifyComplex n).symm x) ∈
        (chartAt E (p a)).target)
    (hcov : ∀ x : M, ∃ a : Fin N, ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin (2 * n))) (r a),
      chartPoint (Module.finBasisOfFinrankEq ℂ E hn) (p a) ((realifyComplex n).symm y) = x) :
    let b := Module.finBasisOfFinrankEq ℂ E hn
    ∃ (α₀ : ℝ≥0) (C_EK : ℝ≥0), 0 < α₀ ∧ α₀ < 1 ∧
      ∀ (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ∀ (φ G : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ ∈ σ.kahlerPotentials →
        (∀ x : M, G x = Real.exp (lam * φ x + t * F x)) →
        (σ.perturbedForm φ).wedgePow n = SmoothForm.funSMulₗ G (σ.wedgePow n) →
        ∀ a : Fin N,
          let v : EuclideanSpace ℝ (Fin (2 * n)) → ℝ :=
            fun x ↦ φ (chartPoint b (p a) ((realifyComplex n).symm x))
          (∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a),
            |v x| ≤ C_EK ∧ ‖fderiv ℝ v x‖ ≤ C_EK ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ C_EK) ∧
          HolderOnWith C_EK α₀ (iteratedFDeriv ℝ 2 v)
            (closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) ((9 / 8) * r a)) := by
  intro b
  obtain ⟨M_F, hMF_nn, hMF⟩ : ∃ M_F : ℝ, 0 ≤ M_F ∧ ∀ x : M, |F x| ≤ M_F := by
    by_cases hM : Nonempty M
    · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn
        ⟨Classical.arbitrary M, Set.mem_univ _⟩ F.contMDiff.continuous.abs.continuousOn
      exact ⟨|F x₀|, abs_nonneg _, fun x ↦ hx₀ (Set.mem_univ x)⟩
    · exact ⟨0, le_rfl, fun x ↦ False.elim (hM ⟨x⟩)⟩
  set M₀ : ℝ := M_F / lam
  have hM₀_nn : 0 ≤ M₀ := div_nonneg hMF_nn hlam.le
  obtain ⟨_, _, _, _, B_F2, _, _, _, _, hBF2, hbg⟩ :=
    exists_uniform_background_bounds hσ b hn1 F p (fun a ↦ 4 * r a)
      (fun a ↦ by linarith [hr a]) hmem
  obtain ⟨lam₀, Lam₀, _C_tr, C_lap, hlam0, hlamLam, _hCtr, hClap, hYau⟩ :=
    yau_c2_a_priori_estimate hσ b hn1 hlam p r (fun a ↦ 4 * r a)
      (fun a ↦ by linarith [hr a]) (fun a ↦ by linarith [hr a]) hmem hcov
      M₀ (2 * M_F) B_F2 hBF2
  have hlog_bds (a : Fin N) :=
    exists_continuity_log_bounds (σ := σ) b hn1 hlam hM₀_nn hlam0 hClap
      F (p a) (r a) (hr a) (hmem a) (Lam₀ := Lam₀)
  choose β_a C_logG_a C_f2_a hβa_pos hβa_le1 hCf2a_nn hlog_a using hlog_bds
  have hchart (a : Fin N) :=
    evansKrylov_single_chart_core hσ b hn1 hM₀_nn hlam0 hlamLam (hCf2a_nn a)
      (hβa_pos a) (hβa_le1 a) (p a) (r a) (hr a) (hmem a) (C_logG_hol := C_logG_a a)
  choose α_a C_a hαa_pos hαa_lt1 hEK_a using hchart
  obtain ⟨α₀, C_EK, hα0_pos, hα0_lt1, hcomb⟩ := combine_atlas_c2alpha hr hαa_pos hαa_lt1
  refine ⟨α₀, C_EK, hα0_pos, hα0_lt1, fun t ht φ G hφ hG_eq hMA a ↦ ?_⟩
  have hφ_c0 (x : M) : |φ x| ≤ M₀ := by
    refine mongeAmpere_c0_bound hσ hn hlam (F := fun y ↦ t * F y) hφ hG_eq hMA ?_ x
    intro y; rw [abs_mul, abs_of_nonneg ht.1]
    exact (mul_le_mul_of_nonneg_left (hMF y) ht.1).trans (by nlinarith [ht.2])
  let tF : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun y ↦ t * F y, contMDiff_const.mul F.contMDiff⟩
  have htexp (x : M) : |lam * φ x + tF x| ≤ 2 * M_F := by
    have h1 : |lam * φ x| ≤ M_F := by
      rw [abs_mul, abs_of_pos hlam]
      exact (mul_le_mul_of_nonneg_left (hφ_c0 x) hlam.le).trans_eq (mul_div_cancel₀ M_F hlam.ne')
    have h2 : |t * F x| ≤ M_F := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_left (hMF x) ht.1).trans (by nlinarith [ht.2])
    exact (abs_add_le _ _).trans (by dsimp [tF]; linarith)
  have htF2 (a : Fin N) (x) (hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a)) :
      ‖fderiv ℝ (fderiv ℝ (tF ∘ chartPoint b (p a))) ((realifyComplex n).symm x)‖ ≤ B_F2 := by
    let w := (realifyComplex n).symm x
    have hUo : IsOpen (chartCenter b (p a) ⁻¹' (chartAt E (p a)).target) :=
      (chartAt E (p a)).open_target.preimage (contDiff_chartCenter_real b (p a)).continuous
    have hFc : ContDiffOn ℝ 2 (F ∘ chartPoint b (p a)) _ :=
      (contDiffOn_comp_chartPoint b F (p a)).of_le (by simp)
    have hev : fderiv ℝ (tF ∘ chartPoint b (p a)) =ᶠ[𝓝 w]
        fun z ↦ t • fderiv ℝ (F ∘ chartPoint b (p a)) z := by
      filter_upwards [hUo.mem_nhds (hmem a x hx)] with z hz
      exact fderiv_const_mul ((hFc.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by norm_num)) t
    have h2 : fderiv ℝ (fderiv ℝ (tF ∘ chartPoint b (p a))) w =
        t • fderiv ℝ (fderiv ℝ (F ∘ chartPoint b (p a))) w := by
      rw [hev.fderiv_eq]
      exact fderiv_const_smul (((hFc.contDiffAt (hUo.mem_nhds (hmem a x hx))).fderiv_right
        (m := 1) (by norm_num)).differentiableAt (by norm_num)) t
    rw [h2, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 (hbg a x hx).2.2 (norm_nonneg _) zero_le_one).trans_eq (one_mul B_F2)
  obtain ⟨_htr, hYau_charts⟩ := hYau φ tF G hφ hφ_c0 (fun x ↦ hG_eq x) htexp htF2 hMA
  obtain ⟨hUE_a, _hUE_inv_a, hlap_a⟩ := hYau_charts a
  have hM_quad_a : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (2 * n))) (4 * r a),
      let M_x := chartHermitian b (σ.perturbedForm φ) (p a) ((realifyComplex n).symm x)
      ∀ v : Fin n → ℂ, lam₀ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (M_x *ᵥ v)).re ∧
        (star v ⬝ᵥ (M_x *ᵥ v)).re ≤ Lam₀ * (star v ⬝ᵥ v).re := by
    intro x hx M_x v
    obtain ⟨_, _, hbound⟩ := TauCeti.PDE.uniformlyEllipticOn_iff.mp hUE_a
    have hq := toQuadraticForm'_realifyHermitian M_x v
    have hnrm : ‖realifyComplex n v‖ ^ 2 = (star v ⬝ᵥ v).re :=
      (dotProduct_star_self_re_eq_norm_sq v).symm
    have hlo := (hbound hx).1 (realifyComplex n v)
    have hhi := (le_abs_self _).trans ((hbound hx).2 (realifyComplex n v) (realifyComplex n v))
    rw [hq, hnrm] at hlo
    refine ⟨hlo, ?_⟩
    rw [← hq, ← hnrm]; simpa [Matrix.toQuadraticForm'_apply, sq, mul_assoc] using hhi
  obtain ⟨hG_hol_a, hG_vl_a⟩ := hlog_a a t ht φ G hG_eq hφ_c0 hM_quad_a hlap_a
  exact hcomb a _ (hEK_a a φ G hφ (fun x ↦ by rw [hG_eq x]; exact Real.exp_pos _) hMA
    (fun x _ ↦ hφ_c0 _) hM_quad_a hG_hol_a hG_vl_a)

end GlobalEvansKrylov

end PaperLib.Geometry.ComplexGeometricAnalysis

end
