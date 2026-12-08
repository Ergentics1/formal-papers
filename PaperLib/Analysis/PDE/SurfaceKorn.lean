/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.ShearSystemRigidity

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Covariant Korn Inequality on `(W^{1,2}_0(Ω))^2`

Proves the Riemannian / covariant Korn inequality on $(W^{1,2}_0(\Omega))^2$
(Chen--Jost, *Calc. Var.* 14 (2002), Theorem 5.5) unconditionally under standard Lean axioms for any
bounded open domain $\Omega \subset \mathbb{R}^2$ and $C^3$ immersion $\theta : V \to \mathbb{R}^3$
on an open neighborhood $V \supseteq \overline{\Omega}$:
$$\sum_{\alpha=1}^2 \|v_\alpha\|_{W^{1,2}(\Omega)}
  \le C_S \sum_{\alpha,\beta=1}^2 \|v_{\alpha|\beta} + v_{\beta|\alpha}\|_{L^2(\Omega)}.$$

The proof combines Peetre's compact-error estimate
(`ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate`), Rellich--Kondrachov compactness
(`TauCeti.W1p0.isCompactOperator_valueL`), Korn's first inequality
(`TauCeti.PDE.korn_poincare_coercive_H10`), and coupled first-order PDE rigidity
(`ParametricSurface.firstOrderSystemWithShear_eq_zero_of_w1p0`).

## Main declarations

* `ParametricSurface.riemannianKorn_H10`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace ParametricSurface

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section CovariantKorn

variable {Ω : Opens ℝ²}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma module_diag_eq {M : Type*} [AddCommGroup M] [Module ℝ M]
    (x s : M)
    (h : (x - s) + (x - s) = 0) : x = s := by
  have h1 : (2 : ℝ) • (x - s) = 0 := by
    rw [two_smul]
    exact h
  have h2 := congrArg ((1 / 2 : ℝ) • ·) h1
  rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, smul_zero] at h2
  exact sub_eq_zero.mp h2

private lemma module_sum_eq {M : Type*} [AddCommGroup M]
    (x y s1 s2 s12 : M)
    (h : (y - s1) + (x - s2) = 0)
    (hs : s1 + s2 = s12) : x + y = s12 := by
  have h1 : (x + y) - (s1 + s2) = 0 := by
    calc (x + y) - (s1 + s2)
        = (y - s1) + (x - s2) := by abel
      _ = 0 := h
  rw [← hs]
  exact sub_eq_zero.mp h1

private lemma continuousOnClosureMulL_congr {hb : IsBounded (Ω : Set ℝ²)}
    {g₁ g₂ : ℝ² → ℝ} (hg : g₁ = g₂)
    (hc₁ : ContinuousOn g₁ (closure (Ω : Set ℝ²)))
    (hc₂ : ContinuousOn g₂ (closure (Ω : Set ℝ²)))
    {x₁ x₂ : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))} (hx : x₁ = x₂) :
    continuousOnClosureMulL hb hc₁ x₁ = continuousOnClosureMulL hb hc₂ x₂ := by
  subst hg; subst hx; rfl

private lemma sum_fin2_eq_sum_fin2_add0 {M : Type*} [AddCommMonoid M]
    (f : Fin 2 → M) (g : Fin (2 + 0) → M) (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    ∑ i : Fin 2, f i = ∑ j : Fin (2 + 0), g j := by
  have hs1 : ∑ i : Fin 2, f i = f 0 + f 1 := Fin.sum_univ_two f
  have hs2 : ∑ j : Fin (2 + 0), g j = g 0 + g 1 := Fin.sum_univ_two g
  rw [hs1, hs2, h0, h1]

private lemma riemannianKorn_ker_eq_bot (hb : IsBounded (Ω : Set ℝ²))
    {θ : ℝ² → ℝ³} {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (v : SobolevH10Vec Ω)
    (hp : ∀ α β : Fin 2,
      covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α = 0) :
    v = 0 := by
  have h00 : w1pPartialDerivL 0 (v 0 : W1p volume Ω 2) =
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 0 0) (W1p.value (v σ : W1p volume Ω 2)) := by
    have h := hp 0 0
    rw [covariantDeriv2D_def] at h
    exact module_diag_eq _ _ h
  have h11 : w1pPartialDerivL 1 (v 1 : W1p volume Ω 2) =
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 1 1) (W1p.value (v σ : W1p volume Ω 2)) := by
    have h := hp 1 1
    rw [covariantDeriv2D_def] at h
    exact module_diag_eq _ _ h
  have h01 : w1pPartialDerivL 0 (v 1 : W1p volume Ω 2) +
      w1pPartialDerivL 1 (v 0 : W1p volume Ω 2) =
      ∑ σ : Fin 2,
        continuousOnClosureMulL hb ((hΓ σ 0 1).add (hΓ σ 1 0))
          (W1p.value (v σ : W1p volume Ω 2)) := by
    have h := hp 0 1
    rw [covariantDeriv2D_def, covariantDeriv2D_def] at h
    have hsum_Γ :
        (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 0 1) (W1p.value (v σ : W1p volume Ω 2))) +
        (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 1 0) (W1p.value (v σ : W1p volume Ω 2))) =
        ∑ σ : Fin 2, continuousOnClosureMulL hb ((hΓ σ 0 1).add (hΓ σ 1 0))
          (W1p.value (v σ : W1p volume Ω 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun σ _ ↦ Lp.ext ?_
      filter_upwards [Lp.coeFn_add (continuousOnClosureMulL hb (hΓ σ 0 1) _)
          (continuousOnClosureMulL hb (hΓ σ 1 0) _),
        continuousOnClosureMulL_apply_ae hb (hΓ σ 0 1) (W1p.value (v σ : W1p volume Ω 2)),
        continuousOnClosureMulL_apply_ae hb (hΓ σ 1 0) (W1p.value (v σ : W1p volume Ω 2)),
        continuousOnClosureMulL_apply_ae hb ((hΓ σ 0 1).add (hΓ σ 1 0))
          (W1p.value (v σ : W1p volume Ω 2))] with x hadd ha hb' hab
      rw [hadd, Pi.add_apply, ha, hb', hab, Pi.add_apply]; ring
    exact module_sum_eq _ _ _ _ _ h hsum_Γ
  have hA₀_cd : ∀ j : Fin (2 + 0),
      ContDiffOn ℝ 1 (fun p ↦ christoffelSecond θ p j 0 0) V :=
    fun j ↦ contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc j 0 0
  have hB₁_cd : ∀ j : Fin (2 + 0),
      ContDiffOn ℝ 1 (fun p ↦ christoffelSecond θ p j 1 1) V :=
    fun j ↦ contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc j 1 1
  have hC_cd : ∀ j : Fin (2 + 0),
      ContDiffOn ℝ 1 (fun p ↦ christoffelSecond θ p j 0 1 + christoffelSecond θ p j 1 0) V :=
    fun j ↦ (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc j 0 1).add
      (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc j 1 0)
  let u2 : Fin (2 + 0) → W1p0 volume Ω 2 := fun j ↦ v ⟨j.1, j.2⟩
  have h00' : w1pPartialDerivL 0 (u2 0 : W1p volume Ω 2) =
      ∑ j : Fin (2 + 0),
        continuousOnClosureMulL hb ((hA₀_cd j).continuousOn.mono hclV)
          (W1p.value (u2 j : W1p volume Ω 2)) :=
    h00.trans (sum_fin2_eq_sum_fin2_add0 _ _
      (continuousOnClosureMulL_congr rfl _ _ rfl)
      (continuousOnClosureMulL_congr rfl _ _ rfl))
  have h11' : w1pPartialDerivL 1 (u2 1 : W1p volume Ω 2) =
      ∑ j : Fin (2 + 0),
        continuousOnClosureMulL hb ((hB₁_cd j).continuousOn.mono hclV)
          (W1p.value (u2 j : W1p volume Ω 2)) :=
    h11.trans (sum_fin2_eq_sum_fin2_add0 _ _
      (continuousOnClosureMulL_congr rfl _ _ rfl)
      (continuousOnClosureMulL_congr rfl _ _ rfl))
  have h01' : w1pPartialDerivL 0 (u2 1 : W1p volume Ω 2) +
      w1pPartialDerivL 1 (u2 0 : W1p volume Ω 2) =
      ∑ j : Fin (2 + 0),
        continuousOnClosureMulL hb ((hC_cd j).continuousOn.mono hclV)
          (W1p.value (u2 j : W1p volume Ω 2)) :=
    h01.trans (sum_fin2_eq_sum_fin2_add0 _ _
      (continuousOnClosureMulL_congr rfl _ _ rfl)
      (continuousOnClosureMulL_congr rfl _ _ rfl))
  let D0 : Fin 2 → Fin 0 → Fin 2 → ℝ² → ℝ := fun _ k _ ↦ Fin.elim0 k
  have h0 := firstOrderSystemWithShear_eq_zero_of_w1p0 hb hV hclV (r := 0)
    (fun j p ↦ christoffelSecond θ p j 0 0) hA₀_cd
    (fun j p ↦ christoffelSecond θ p j 1 1) hB₁_cd
    (fun j p ↦ christoffelSecond θ p j 0 1 + christoffelSecond θ p j 1 0) hC_cd
    D0 (fun _ k _ ↦ Fin.elim0 k) le_rfl (fun _ k _ ↦ Fin.elim0 k)
    u2 h00' h11' h01' (fun _ k ↦ Fin.elim0 k)
  exact PiLp.ext fun j ↦ congrFun h0 ⟨j.1, j.2⟩

private lemma module_half_sub_add {M : Type*} [AddCommGroup M] [Module ℝ M]
    (d1 d2 s1 s2 : M) :
    (1 / 2 : ℝ) • (d2 + d1) =
      (1 / 2 : ℝ) • ((d2 - s1) + (d1 - s2)) + (1 / 2 : ℝ) • (s1 + s2) := by
  rw [← smul_add]
  congr 1
  abel

private lemma symmStrain_eq_covariantDeriv_add (hb : IsBounded (Ω : Set ℝ²))
    (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (v : SobolevH10Vec Ω) (α β : Fin 2) :
    sobolevSymmStrainL (sobolevH10VecInclL v) α β =
      (1 / 2 : ℝ) • (covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α) +
        (1 / 2 : ℝ) • ∑ σ : Fin 2,
          (continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) +
            continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2))) := by
  have hL : sobolevSymmStrainL (sobolevH10VecInclL v) α β =
      (1 / 2 : ℝ) • (w1pPartialDerivL β (v α : W1p volume Ω 2) +
        w1pPartialDerivL α (v β : W1p volume Ω 2)) :=
    (sobolevSymmStrainL_apply (sobolevH10VecInclL v) α β).trans
      (congrArg ((1 / 2 : ℝ) • ·)
        (congrArg₂ (· + ·)
          (congrArg (w1pPartialDerivL β) (sobolevH10VecInclL_apply v α))
          (congrArg (w1pPartialDerivL α) (sobolevH10VecInclL_apply v β))))
  have hR : (1 / 2 : ℝ) • (covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α) =
      (1 / 2 : ℝ) •
        ((w1pPartialDerivL β (v α : W1p volume Ω 2) -
            ∑ σ : Fin 2,
              continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2))) +
          (w1pPartialDerivL α (v β : W1p volume Ω 2) -
            ∑ σ : Fin 2,
              continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2)))) :=
    congrArg ((1 / 2 : ℝ) • ·)
      (congrArg₂ (· + ·) (covariantDeriv2D_def hb θ hΓ v α β) (covariantDeriv2D_def hb θ hΓ v β α))
  have hS : (1 / 2 : ℝ) • ∑ σ : Fin 2,
        (continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) +
          continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2))) =
      (1 / 2 : ℝ) •
        ((∑ σ : Fin 2,
            continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2))) +
          (∑ σ : Fin 2,
            continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2)))) :=
    congrArg ((1 / 2 : ℝ) • ·) Finset.sum_add_distrib
  exact hL.trans ((module_half_sub_add
    (w1pPartialDerivL α (v β : W1p volume Ω 2))
    (w1pPartialDerivL β (v α : W1p volume Ω 2))
    (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)))
    (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2)))).trans
    (congrArg₂ (· + ·) hR.symm hS.symm))

private lemma lp2_norm_add_le {μ : Measure ℝ²} (f g : Lp ℝ 2 μ) :
    ‖f + g‖ ≤ ‖f‖ + ‖g‖ :=
  norm_add_le f g

private lemma lp2_norm_half_smul {μ : Measure ℝ²} (f : Lp ℝ 2 μ) :
    ‖(1 / 2 : ℝ) • f‖ = (1 / 2 : ℝ) * ‖f‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]

private lemma sum_fin2_slice_le (f : Fin 2 → Fin 2 → Fin 2 → ℝ) (hf : ∀ i j k, 0 ≤ f i j k)
    (α β : Fin 2) :
    (∑ σ : Fin 2, f σ α β) ≤ ∑ σ : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, f σ a b := by
  refine Finset.sum_le_sum fun σ _ ↦ ?_
  exact (Finset.single_le_sum (fun b _ ↦ hf σ α b) (Finset.mem_univ β)).trans
    (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hf σ a b) (Finset.mem_univ α))

private lemma riemannianKorn_strain_le (hb : IsBounded (Ω : Set ℝ²))
    (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (v : SobolevH10Vec Ω) (α β : Fin 2) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL v) α β‖ ≤
      (1 / 2 : ℝ) * ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖ +
        (∑ σ : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ a b)‖) *
          ∑ σ : Fin 2, ‖W1p.value (v σ : W1p volume Ω 2)‖ := by
  let MΓ : ℝ := ∑ σ : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ a b)‖
  let Nv : ℝ := ∑ σ : Fin 2, ‖W1p.value (v σ : W1p volume Ω 2)‖
  rw [symmStrain_eq_covariantDeriv_add hb θ hΓ v α β]
  have h1 : ‖(1 / 2 : ℝ) • (covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α)‖ =
      (1 / 2 : ℝ) * ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖ :=
    lp2_norm_half_smul _
  have h2 : ‖(1 / 2 : ℝ) • ∑ σ : Fin 2,
      (continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) +
        continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2)))‖ ≤
      MΓ * Nv := by
    rw [lp2_norm_half_smul]
    have hsum : ‖∑ σ : Fin 2,
        (continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) +
          continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2)))‖ ≤
        ∑ σ : Fin 2, (‖continuousOnClosureMulL hb (hΓ σ α β)‖ +
          ‖continuousOnClosureMulL hb (hΓ σ β α)‖) * Nv := by
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
      have hσ : ‖W1p.value (v σ : W1p volume Ω 2)‖ ≤ Nv :=
        Finset.single_le_sum
          (f := fun i : Fin 2 ↦ ‖W1p.value (v i : W1p volume Ω 2)‖)
          (fun i _ ↦ norm_nonneg _) (Finset.mem_univ σ)
      have ha : ‖continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2))‖ ≤
          ‖continuousOnClosureMulL hb (hΓ σ α β)‖ * Nv :=
        ((continuousOnClosureMulL hb (hΓ σ α β)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hσ (norm_nonneg _))
      have hb' : ‖continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2))‖ ≤
          ‖continuousOnClosureMulL hb (hΓ σ β α)‖ * Nv :=
        ((continuousOnClosureMulL hb (hΓ σ β α)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left hσ (norm_nonneg _))
      have htri := lp2_norm_add_le
        (continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)))
        (continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2)))
      linarith only [htri, ha, hb']
    have hM1 : ∑ σ : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ α β)‖ ≤ MΓ :=
      sum_fin2_slice_le (fun σ a b ↦ ‖continuousOnClosureMulL hb (hΓ σ a b)‖)
        (fun _ _ _ ↦ norm_nonneg _) α β
    have hM2 : ∑ σ : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ β α)‖ ≤ MΓ :=
      sum_fin2_slice_le (fun σ a b ↦ ‖continuousOnClosureMulL hb (hΓ σ a b)‖)
        (fun _ _ _ ↦ norm_nonneg _) β α
    have hsum_rhs : (∑ σ : Fin 2, (‖continuousOnClosureMulL hb (hΓ σ α β)‖ +
        ‖continuousOnClosureMulL hb (hΓ σ β α)‖) * Nv) =
        ((∑ σ : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ α β)‖) +
          (∑ σ : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ β α)‖)) * Nv := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
    rw [hsum_rhs] at hsum
    have hNv : 0 ≤ Nv := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    nlinarith only [hsum, hM1, hM2, hNv]
  have htri := lp2_norm_add_le
    ((1 / 2 : ℝ) • (covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α))
    ((1 / 2 : ℝ) • ∑ σ : Fin 2,
      (continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) +
        continuousOnClosureMulL hb (hΓ σ β α) (W1p.value (v σ : W1p volume Ω 2))))
  linarith only [htri, h1, h2]

private lemma riemannianKorn_strain_total (v : SobolevH10Vec Ω) {B : ℝ} (hB : 0 ≤ B)
    (hcomp : ∀ α β : Fin 2, ‖sobolevSymmStrainL (sobolevH10VecInclL v) α β‖ ≤ B) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤ 2 * B := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hinner (α : Fin 2) :
      ‖sobolevSymmStrainL (sobolevH10VecInclL v) α‖ ^ 2 ≤ 2 * B ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have h0 := pow_le_pow_left₀ (norm_nonneg _) (hcomp α 0) 2
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hcomp α 1) 2
    rw [Fin.sum_univ_two]; linarith only [h0, h1]
  rw [Fin.sum_univ_two]; linarith only [hinner 0, hinner 1]

private lemma riemannianKorn_real_algebra {c_K MΓ S V nT nK : ℝ} (hc_K : 0 < c_K)
    (hS_nn : 0 ≤ S) (hnK_nn : 0 ≤ nK)
    (hstrain : S ≤ 2 * (nT + 2 * MΓ * nK))
    (hkorn : c_K * V ^ 2 ≤ S ^ 2) :
    V ≤ (2 / Real.sqrt c_K) * nT + ((4 * MΓ + 1) / Real.sqrt c_K) * nK := by
  have hsq : (Real.sqrt c_K * V) ^ 2 ≤ S ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hc_K.le]; exact hkorn
  have hkorn_lin : Real.sqrt c_K * V ≤ S := by
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ (Real.sqrt_pos.mpr hc_K),
    mul_comm]
  linarith

private lemma riemannianKorn_compact_estimate (hb : IsBounded (Ω : Set ℝ²))
    (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    {c_K : ℝ} (hc_K : 0 < c_K)
    (hkorn : ∀ u : SobolevH10Vec Ω,
      c_K * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2)
    (T : SobolevH10Vec Ω →L[ℝ]
      (Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))))
    (hT_apply : ∀ (v : SobolevH10Vec Ω) (α β : Fin 2),
      T v (α, β) = covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α)
    (K : SobolevH10Vec Ω →L[ℝ] (Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))))
    (hK_apply : ∀ (v : SobolevH10Vec Ω) (σ : Fin 2),
      K v σ = ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
        ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K) •
          W1p.value (v σ : W1p volume Ω 2))
    (v : SobolevH10Vec Ω) :
    ‖v‖ ≤ (2 / Real.sqrt c_K) * ‖T v‖ + ‖K v‖ := by
  have hMΓ : 0 ≤ ∑ σ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ α β)‖ :=
    Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hC₂_pos : 0 < (4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
      ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K := by
    positivity
  have hstrain_total : ‖sobolevSymmStrainL (sobolevH10VecInclL v)‖ ≤
      2 * (‖T v‖ + 2 * (∑ σ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
        ‖continuousOnClosureMulL hb (hΓ σ α β)‖) *
        (‖K v‖ / ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
          ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K))) := by
    refine riemannianKorn_strain_total v (by positivity) fun α β ↦ ?_
    have hbase := riemannianKorn_strain_le hb θ hΓ v α β
    have h1 : ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖ ≤ ‖T v‖ :=
      (congrArg norm (hT_apply v α β)).symm.trans_le (norm_le_pi_norm (T v) (α, β))
    have hcomp (σ : Fin 2) :
        ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
          ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K) *
          ‖W1p.value (v σ : W1p volume Ω 2)‖ ≤ ‖K v‖ := by
      have h1' : ‖K v σ‖ ≤ ‖K v‖ := norm_le_pi_norm (K v) σ
      have h2' : ‖K v σ‖ =
          ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
            ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K) *
            ‖W1p.value (v σ : W1p volume Ω 2)‖ :=
        (congrArg norm (hK_apply v σ)).trans
          ((norm_smul _ _).trans (congrArg (· * _) (Real.norm_of_nonneg hC₂_pos.le)))
      exact h2'.symm.trans_le h1'
    have h2 : ∑ σ : Fin 2, ‖W1p.value (v σ : W1p volume Ω 2)‖ ≤
        2 * (‖K v‖ / ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
          ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K)) := by
      have hsum2 : ∑ σ : Fin 2, ‖W1p.value (v σ : W1p volume Ω 2)‖ =
          ‖W1p.value (v 0 : W1p volume Ω 2)‖ + ‖W1p.value (v 1 : W1p volume Ω 2)‖ :=
        Fin.sum_univ_two _
      have ha : ‖W1p.value (v 0 : W1p volume Ω 2)‖ ≤
          ‖K v‖ / ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
            ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K) :=
        (le_div_iff₀' hC₂_pos).mpr (hcomp 0)
      have hb' : ‖W1p.value (v 1 : W1p volume Ω 2)‖ ≤
          ‖K v‖ / ((4 * (∑ σ' : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2,
            ‖continuousOnClosureMulL hb (hΓ σ' α β)‖) + 1) / Real.sqrt c_K) :=
        (le_div_iff₀' hC₂_pos).mpr (hcomp 1)
      linarith only [hsum2, ha, hb']
    nlinarith only [hbase, h1, h2, hMΓ, norm_nonneg (T v)]
  exact (riemannianKorn_real_algebra hc_K (norm_nonneg _)
    (div_nonneg (norm_nonneg _) hC₂_pos.le)
    hstrain_total (hkorn v)).trans_eq
    (congrArg ((2 / Real.sqrt c_K) * ‖T v‖ + ·) (mul_div_cancel₀ _ hC₂_pos.ne'))

/-- **Covariant Korn inequality on `(W^{1,2}_0(Ω))^2`** (Chen--Jost, *Calc. Var.* 14 (2002),
Theorem 5.5): for any bounded open set `Ω ⊂ ℝ²` and `C³` immersion `θ` on an open neighborhood `V`
of `closure Ω`, there exists `C_S > 0` such that
`∑_α ‖v_α‖_{W^{1,2}(Ω)} ≤ C_S * ∑_{α,β} ‖v_{α|β} + v_{β|α}‖_{L²(Ω)}`
for all `v : SobolevH10Vec Ω`. -/
theorem riemannianKorn_H10 (hb : IsBounded (Ω : Set ℝ²))
    {θ : ℝ² → ℝ³} {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²))) :
    ∃ C_S : ℝ, 0 < C_S ∧
      ∀ v : SobolevH10Vec Ω,
        ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤
          C_S * ∑ α : Fin 2, ∑ β : Fin 2,
            ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖ := by
  -- Principal operator `T v (α, β) = v_{α|β} + v_{β|α}` on `SobolevH10Vec Ω`.
  let T : SobolevH10Vec Ω →L[ℝ]
      (Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :=
    ContinuousLinearMap.pi fun p : Fin 2 × Fin 2 ↦
      covariantDeriv2DL hb θ hΓ p.1 p.2 + covariantDeriv2DL hb θ hΓ p.2 p.1
  -- Compact error operator `K₀ v α = W1p0.valueL (v α)`.
  let K₀ : SobolevH10Vec Ω →L[ℝ] (Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :=
    ContinuousLinearMap.pi fun α : Fin 2 ↦
      (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp
        (PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume Ω 2) α)
  have hK₀ : IsCompactOperator K₀ :=
    IsCompactOperator.pi fun α ↦
      (W1p0.isCompactOperator_valueL (by simp) hb).comp_clm
        (PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume Ω 2) α)
  -- Kernel triviality `T.ker = ⊥` via `riemannianKorn_ker_eq_bot`.
  have hT_ker : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    exact riemannianKorn_ker_eq_bot hb hV hclV hθ hnc hΓ v fun α β ↦ by
      simpa [T] using congrFun hv (α, β)
  -- Compact-error estimate `‖v‖ ≤ C₁ * ‖T v‖ + ‖(C₂ • K₀) v‖` via Korn's first inequality.
  obtain ⟨c_K, hc_K, hkorn⟩ := korn_poincare_coercive_H10 (Ω := Ω) hb
  let MΓ : ℝ := ∑ σ : Fin 2, ∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hΓ σ α β)‖
  let C₂ : ℝ := (4 * MΓ + 1) / Real.sqrt c_K
  obtain ⟨c, hc_pos, hc⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate (hK₀.smul C₂)
      (riemannianKorn_compact_estimate hb θ hΓ hc_K hkorn T
        (fun v α β ↦ by simp [T])
        (C₂ • K₀) (fun v σ ↦ by
          dsimp only [K₀, C₂, MΓ]
          simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.pi_apply,
            ContinuousLinearMap.comp_apply, PiLp.proj_apply, W1p0.valueL_apply]))
      isClosed_univ (disjoint_top.mpr hT_ker)
  refine ⟨2 / c, by positivity, fun v ↦ ?_⟩
  have hL : ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤ 2 * ‖v‖ := by
    rw [Fin.sum_univ_two]
    have h0 : ‖(v 0 : W1p volume Ω 2)‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
    have h1 : ‖(v 1 : W1p volume Ω 2)‖ ≤ ‖v‖ := PiLp.norm_apply_le v 1
    linarith
  have hR : ‖T v‖ ≤ ∑ α : Fin 2, ∑ β : Fin 2,
      ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖ := by
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun ⟨α, β⟩ ↦ ?_
    have hTv : ‖T v (α, β)‖ =
        ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖ := by
      simp [T]
    rw [hTv]
    exact (Finset.single_le_sum
        (f := fun b : Fin 2 ↦ ‖covariantDeriv2D hb θ hΓ v α b + covariantDeriv2D hb θ hΓ v b α‖)
        (fun b _ ↦ norm_nonneg _) (Finset.mem_univ β)).trans
      (Finset.single_le_sum
        (f := fun a : Fin 2 ↦ ∑ b : Fin 2,
          ‖covariantDeriv2D hb θ hΓ v a b + covariantDeriv2D hb θ hΓ v b a‖)
        (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ α))
  have hc_v : c * ‖v‖ ≤ ‖T v‖ := hc v trivial
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos, mul_comm]
  nlinarith only [hL, hR, hc_v, hc_pos]

end CovariantKorn

end ParametricSurface

end
