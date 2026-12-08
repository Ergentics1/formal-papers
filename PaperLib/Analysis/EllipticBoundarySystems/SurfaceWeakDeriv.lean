/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.ShellElasticityTensor

import TauCeti.Analysis.Distribution.TestFunction.LineDeriv

/-!
# Covariant Surface Derivatives, Weak Second Derivatives, and `C¹` Shell Coefficients

Foundational differential operators and regularity lemmas on a bounded open domain
$\Omega \subset \mathbb{R}^2$ and a $C^3$ immersion $\theta : V \to \mathbb{R}^3$:

1. **Covariant surface derivative & weak second derivatives**: defines
   `ParametricSurface.mixedSecondFundForm` ($b^\alpha_\beta$),
   `ParametricSurface.continuousOnClosureMulL`,
   `ParametricSurface.covariantDeriv2D` ($v_{\alpha|\beta}$),
   `ParametricSurface.covariantDeriv2DL`,
   `ParametricSurface.wkpSecondToW1pL : W^{2,2}(\Omega) \toL[\mathbb{R}] W^{1,2}(\Omega)`, and
   `ParametricSurface.wkp0SecondToW1p0L : W^{2,2}_0(\Omega) \toL[\mathbb{R}] W^{1,2}_0(\Omega)`.
2. **`C¹` regularity of shell geometric coefficients**: proves `ContDiffOn ℝ 1` for
   `secondFundFormMat`, `mixedSecondFundForm`, and `christoffelSecond` from a `C³` regular
   parametrization `θ`.

## Main declarations

* `ParametricSurface.mixedSecondFundForm`, `ParametricSurface.mixedSecondFundForm_def`,
  `ParametricSurface.continuousOnClosureMulL`,
  `ParametricSurface.continuousOnClosureMulL_apply_ae`,
  `ParametricSurface.covariantDeriv2D`, `ParametricSurface.covariantDeriv2DL`,
  `ParametricSurface.covariantDeriv2DL_apply`, `ParametricSurface.wkpSecondToW1pL`,
  `ParametricSurface.wkp0SecondToW1p0L`, `ParametricSurface.coe_wkp0SecondToW1p0L`,
  `ParametricSurface.value_wkp0SecondToW1p0L`.
* `ParametricSurface.contDiffOn_secondFundForm_of_contDiffOn`,
  `ParametricSurface.contDiffOn_mixedSecondFundForm_of_contDiffOn`,
  `ParametricSurface.contDiffOn_christoffelSecond_of_contDiffOn`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace LineDeriv Matrix NNReal
open scoped TestFunction Topology

namespace ParametricSurface

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section SurfaceKornOperators

variable {Ω : Opens ℝ²}

/-- Mixed components `b^α_β = ∑_σ I^{ασ} II_{σβ} = -(weingartenMatrix θ p) α β` of the second
fundamental form of `θ` at `p`. -/
def mixedSecondFundForm (θ : ℝ² → ℝ³) (p : ℝ²) (α β : Fin 2) : ℝ :=
  ∑ σ : Fin 2, invFirstFundForm θ p α σ * secondFundFormMat θ p σ β

theorem mixedSecondFundForm_def (θ : ℝ² → ℝ³) (p : ℝ²) (α β : Fin 2) :
    mixedSecondFundForm θ p α β =
      ∑ σ : Fin 2, invFirstFundForm θ p α σ * secondFundFormMat θ p σ β := by
  unfold mixedSecondFundForm; rfl

/-- Bounded `L²(Ω)` multiplication by a continuous function on `closure Ω` when `Ω` is bounded. -/
def continuousOnClosureMulL (hb : IsBounded (Ω : Set ℝ²)) {g : ℝ² → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set ℝ²))) :
    Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (Ω : Set ℝ²), |g x| ≤ M := by
    rcases (Ω : Set ℝ²).eq_empty_or_nonempty with h_empty | hne
    · exact ⟨0, le_rfl, fun x hx ↦ by rw [h_empty] at hx; exact False.elim hx⟩
    · obtain ⟨x₀, hx₀, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure hg.norm
      refine ⟨‖g x₀‖, norm_nonneg _, fun x hx ↦ ?_⟩
      have hle : ‖g x‖ ≤ ‖g x₀‖ := hmax (subset_closure hx)
      simpa only [Real.norm_eq_abs] using hle
  lpMulBound g ((hg.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
    hM.choose_spec.1 ((ae_restrict_mem Ω.isOpen.measurableSet).mono hM.choose_spec.2)

theorem continuousOnClosureMulL_apply_ae (hb : IsBounded (Ω : Set ℝ²)) {g : ℝ² → ℝ}
    (hg : ContinuousOn g (closure (Ω : Set ℝ²))) (u : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    continuousOnClosureMulL hb hg u =ᵐ[volume.restrict (Ω : Set ℝ²)] fun x ↦ g x * u x :=
  lpMulBound_apply_ae g ((hg.mono subset_closure).aestronglyMeasurable Ω.isOpen.measurableSet)
    _ _ u

/-- Covariant surface derivative `v_{α|β} = ∂_β v_α - ∑_σ Γ^σ_{αβ} v_σ` in `L²(Ω)` for a
tangential displacement `v : SobolevH10Vec Ω` on a bounded domain `Ω` where `christoffelSecond` is
continuous on `closure Ω`. -/
def covariantDeriv2D (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (v : SobolevH10Vec Ω) (α β : Fin 2) : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  w1pPartialDerivL β (v α : W1p volume Ω 2) -
    ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2))

theorem covariantDeriv2D_def (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (v : SobolevH10Vec Ω) (α β : Fin 2) :
    covariantDeriv2D hb θ hΓ v α β =
      w1pPartialDerivL β (v α : W1p volume Ω 2) -
        ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) := by
  unfold covariantDeriv2D; rfl

private def sobolevH10Proj (i : Fin 2) : SobolevH10Vec Ω →L[ℝ] W1p volume Ω 2 :=
  (w1p0Submodule volume Ω 2).toSubmodule.subtypeL.comp
    (PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume Ω 2) i)

private def covariantDeriv2DPartialPart (α β : Fin 2) :
    SobolevH10Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  (w1pPartialDerivL β).comp (sobolevH10Proj α)

private def covariantDeriv2DChristoffelPart (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) : SobolevH10Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  ∑ σ : Fin 2,
    (continuousOnClosureMulL hb (hΓ σ α β)).comp (W1p.valueL.comp (sobolevH10Proj σ))

/-- Covariant surface derivative as a continuous linear map `SobolevH10Vec Ω →L[ℝ] L²(Ω)`. -/
def covariantDeriv2DL (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) : SobolevH10Vec Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  covariantDeriv2DPartialPart α β - covariantDeriv2DChristoffelPart hb θ hΓ α β

private lemma covariantDeriv2DPartialPart_apply (α β : Fin 2) (v : SobolevH10Vec Ω) :
    covariantDeriv2DPartialPart α β v =
      w1pPartialDerivL β (v α : W1p volume Ω 2) := by
  dsimp only [covariantDeriv2DPartialPart, sobolevH10Proj]
  simp only [ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, PiLp.proj_apply]

private lemma covariantDeriv2DChristoffelPart_apply (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) (v : SobolevH10Vec Ω) :
    covariantDeriv2DChristoffelPart hb θ hΓ α β v =
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ α β) (W1p.value (v σ : W1p volume Ω 2)) := by
  dsimp only [covariantDeriv2DChristoffelPart, sobolevH10Proj]
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, PiLp.proj_apply, W1p.valueL_apply]

@[simp]
theorem covariantDeriv2DL_apply (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) (v : SobolevH10Vec Ω) :
    covariantDeriv2DL hb θ hΓ α β v = covariantDeriv2D hb θ hΓ v α β :=
  congrArg₂ (· - ·) (covariantDeriv2DPartialPart_apply α β v)
    (covariantDeriv2DChristoffelPart_apply hb θ hΓ α β v)

/-! #### Weak second-order partial derivatives `W^{2,2}_0(Ω) →L[ℝ] W^{1,2}_0(Ω)` -/

private def secondOrderEntryL (α β : Fin 2) : (ℝ² →L[ℝ] ℝ²) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).comp
    (ContinuousLinearMap.apply ℝ ℝ² (EuclideanSpace.single β (1 : ℝ)))

private def secondOrderGradVecL (α : Fin 2) : (ℝ² →L[ℝ] ℝ²) →L[ℝ] ℝ² :=
  ∑ β : Fin 2, (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single β (1 : ℝ))).comp (secondOrderEntryL α β)

private lemma secondOrderGradVecL_inner (α : Fin 2) (H : ℝ² →L[ℝ] ℝ²) (v : ℝ²) :
    innerSL ℝ (secondOrderGradVecL α H) v =
      ((innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).comp H) v := by
  rw [innerSL_apply_apply]
  dsimp only [secondOrderGradVecL, secondOrderEntryL]
  rw [sum_apply, sum_inner]
  have hv : v = ∑ β : Fin 2, v β • (EuclideanSpace.single β (1 : ℝ) : ℝ²) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
  have hsum : (∑ β : Fin 2,
      ⟪((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
            (EuclideanSpace.single β (1 : ℝ))).comp
          ((innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).comp
            (ContinuousLinearMap.apply ℝ ℝ² (EuclideanSpace.single β (1 : ℝ))))) H,
        v⟫_ℝ) =
      ⟪EuclideanSpace.single α (1 : ℝ),
        H (∑ β : Fin 2, v β • (EuclideanSpace.single β (1 : ℝ) : ℝ²))⟫_ℝ := by
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.apply_apply, innerSL_apply_apply]
    rw [real_inner_smul_left, map_smul, inner_smul_right, mul_comm]
    congr 1
    simp [EuclideanSpace.inner_single_left]
  rw [hsum, ← hv]
  simp

private def asSucc (u : Wkp volume Ω 2 2) : Wkp volume Ω 2 (1 + 1) := u

private def wkp2ToW1p (u : Wkp volume Ω 2 2) : W1p volume Ω 2 :=
  Wkp.lowerOrder 1 (asSucc u)

private lemma wkp2ToW1p_add (u v : Wkp volume Ω 2 2) :
    wkp2ToW1p (u + v) = wkp2ToW1p u + wkp2ToW1p v := by
  dsimp only [wkp2ToW1p, asSucc]
  rw [← Wkp.lowerOrderL_apply, map_add, Wkp.lowerOrderL_apply, Wkp.lowerOrderL_apply]; rfl

private lemma wkp2ToW1p_smul (c : ℝ) (u : Wkp volume Ω 2 2) :
    wkp2ToW1p (c • u) = c • wkp2ToW1p u := by
  dsimp only [wkp2ToW1p, asSucc]
  rw [← Wkp.lowerOrderL_apply, map_smul, Wkp.lowerOrderL_apply]; rfl

private def mkW1pSecond (α : Fin 2) (u : Wkp volume Ω 2 2) : W1p volume Ω 2 :=
  let val := w1pPartialDerivL α (wkp2ToW1p u)
  let grad := (secondOrderGradVecL α).compLp (Wkp.iteratedGradient 1 (asSucc u))
  W1p.mk val grad (by
    let T : ℝ² →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single α (1 : ℝ))
    have hw0 : HasWeakFDerivOn volume Ω
        (fun x ↦ T (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (asSucc u)) x))
        (fun x ↦ T.comp (Wkp.iteratedGradient 1 (asSucc u) x)) :=
      (Wkp.hasWeakFDerivOn_iteratedGradient 0 (asSucc u)).clm_comp T
    have hval_ae : val =ᵐ[volume.restrict (Ω : Set ℝ²)]
        fun x ↦ T (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (asSucc u)) x) := by
      filter_upwards [w1pPartialDerivL_apply_ae α (Wkp.lowerOrder 1 (asSucc u))] with x hx
      dsimp only [val, wkp2ToW1p]
      rw [hx, Wkp.iteratedGradient_zero]
      simp only [T, innerSL_apply_apply, real_inner_comm]
    refine (hw0.congr_ae hval_ae.symm).congr_ae_deriv ?_
    filter_upwards [(secondOrderGradVecL α).coeFn_compLp (Wkp.iteratedGradient 1 (asSucc u))]
      with x hx
    rw [hx]
    ext v
    exact (secondOrderGradVecL_inner α (Wkp.iteratedGradient 1 (asSucc u) x) v).symm)

private lemma value_mkW1pSecond (α : Fin 2) (u : Wkp volume Ω 2 2) :
    W1p.value (mkW1pSecond α u) = w1pPartialDerivL α (wkp2ToW1p u) := by
  dsimp only [mkW1pSecond]
  exact W1p.value_mk _ _ _

private lemma gradient_mkW1pSecond (α : Fin 2) (u : Wkp volume Ω 2 2) :
    W1p.gradient (mkW1pSecond α u) =
      (secondOrderGradVecL α).compLp (Wkp.iteratedGradient 1 (asSucc u)) := by
  dsimp only [mkW1pSecond]
  exact W1p.gradient_mk _ _ _

private lemma norm_mkW1pSecond_le (α : Fin 2) (u : Wkp volume Ω 2 2) :
    ‖mkW1pSecond α u‖ ≤ (1 + ‖secondOrderGradVecL α‖) * ‖u‖ := by
  have hlow_norm : ‖wkp2ToW1p u‖ ≤ ‖u‖ := Wkp.norm_lowerOrder_le 1 (asSucc u)
  have hval_norm : ‖W1p.value (mkW1pSecond α u)‖ ≤ ‖u‖ := by
    rw [value_mkW1pSecond]
    exact (norm_w1pPartialDerivL_le α (wkp2ToW1p u)).trans
      ((W1p.norm_gradient_le (wkp2ToW1p u)).trans hlow_norm)
  have hgrad_norm : ‖W1p.gradient (mkW1pSecond α u)‖ ≤ ‖secondOrderGradVecL α‖ * ‖u‖ := by
    rw [gradient_mkW1pSecond]
    exact ((secondOrderGradVecL α).norm_compLp_le (Wkp.iteratedGradient 1 (asSucc u))).trans
      (mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 (asSucc u)) (norm_nonneg _))
  calc ‖mkW1pSecond α u‖
      ≤ ‖W1p.value (mkW1pSecond α u)‖ + ‖W1p.gradient (mkW1pSecond α u)‖ :=
        W1p.norm_le_norm_value_add_norm_gradient (mkW1pSecond α u)
    _ ≤ ‖u‖ + ‖secondOrderGradVecL α‖ * ‖u‖ := add_le_add hval_norm hgrad_norm
    _ = (1 + ‖secondOrderGradVecL α‖) * ‖u‖ := by ring

/-- Weak partial derivative `∂_α : W^{2,2}(Ω) →L[ℝ] W^{1,2}(Ω)`. -/
def wkpSecondToW1pL (α : Fin 2) : Wkp volume Ω 2 2 →L[ℝ] W1p volume Ω 2 :=
  let C : ℝ := 1 + ‖secondOrderGradVecL α‖
  LinearMap.mkContinuous
    { toFun := mkW1pSecond α
      map_add' := fun u v ↦ W1p.ext_value <| by
        have hadd : W1p.value (mkW1pSecond α u + mkW1pSecond α v) =
            W1p.value (mkW1pSecond α u) + W1p.value (mkW1pSecond α v) := by
          rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
        rw [hadd, value_mkW1pSecond, value_mkW1pSecond, value_mkW1pSecond, wkp2ToW1p_add, map_add]
      map_smul' := fun c u ↦ W1p.ext_value <| by
        simp only [RingHom.id_apply]
        have hsmul : W1p.value (c • mkW1pSecond α u) = c • W1p.value (mkW1pSecond α u) := by
          rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
        rw [hsmul, value_mkW1pSecond, value_mkW1pSecond, wkp2ToW1p_smul, map_smul] }
    C
    (norm_mkW1pSecond_le α)

private lemma value_wkpSecondToW1pL (α : Fin 2) (u : Wkp volume Ω 2 2) :
    W1p.value (wkpSecondToW1pL α u) = w1pPartialDerivL α (Wkp.lowerOrder 1 u) := by
  dsimp only [wkpSecondToW1pL]
  rw [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, value_mkW1pSecond]
  rfl

private lemma wkpSecondToW1pL_ofTestFunctionₗ (α : Fin 2) (φ : 𝓓(Ω, ℝ)) :
    wkpSecondToW1pL α (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ) =
      W1p.ofTestFunctionₗ volume Ω 2 (∂_{EuclideanSpace.single α (1 : ℝ)} φ) := by
  apply W1p.ext_value
  rw [value_wkpSecondToW1pL, Wkp.lowerOrder_ofTestFunctionₗ 1 φ, Wkp.ofTestFunctionₗ_one,
    W1p.value_ofTestFunctionₗ]
  let uφ : W1p volume Ω 2 := W1p.ofTestFunctionₗ volume Ω 2 φ
  apply Lp.ext
  filter_upwards [w1pPartialDerivL_apply_ae α uφ,
    gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ,
    testFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2
      (∂_{EuclideanSpace.single α (1 : ℝ)} φ)] with x hx1 hx2 hx3
  change (w1pPartialDerivL α uφ) x = _
  rw [hx1, W1p.gradient_ofTestFunctionₗ, hx2, hx3, TestFunction.lineDerivOp_apply_eq_fderiv]
  have hgrad : ⟪∇ (φ : ℝ² → ℝ) x, EuclideanSpace.single α (1 : ℝ)⟫_ℝ =
      fderiv ℝ (φ : ℝ² → ℝ) x (EuclideanSpace.single α (1 : ℝ)) := by
    have h := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single α (1 : ℝ)))
      (toDual_gradient (f := (φ : ℝ² → ℝ)) (x := x))
    simpa only [InnerProductSpace.toDual_apply_apply] using h
  rw [hgrad]

/-- Weak partial derivative of a `W^{2,2}_0(Ω)` scalar function, landing in `W^{1,2}_0(Ω)`. -/
def wkp0SecondToW1p0L (α : Fin 2) : Wkp0 volume Ω 2 2 →L[ℝ] W1p0 volume Ω 2 :=
  ((wkpSecondToW1pL α).comp (wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL).codRestrict
    (w1p0Submodule volume Ω 2).toSubmodule fun u ↦ by
      have hclosed : IsClosed {v : Wkp volume Ω 2 2 |
          wkpSecondToW1pL α v ∈ w1p0Submodule volume Ω 2} :=
        (w1p0Submodule volume Ω 2).isClosed.preimage (wkpSecondToW1pL α).continuous
      refine wkp0Submodule_subset_of_isClosed 2 hclosed (fun φ ↦ ?_) u.property
      rw [mem_ofPred_eq, wkpSecondToW1pL_ofTestFunctionₗ]
      exact W1p.ofTestFunctionₗ_mem_w1p0Submodule _

theorem coe_wkp0SecondToW1p0L (α : Fin 2) (u : Wkp0 volume Ω 2 2) :
    (wkp0SecondToW1p0L α u : W1p volume Ω 2) =
      wkpSecondToW1pL α (u : Wkp volume Ω 2 2) := by
  dsimp only [wkp0SecondToW1p0L]
  rfl

theorem value_wkp0SecondToW1p0L (α : Fin 2) (u : Wkp0 volume Ω 2 2) :
    W1p.value (wkp0SecondToW1p0L α u : W1p volume Ω 2) =
      w1pPartialDerivL α (Wkp.lowerOrder 1 (u : Wkp volume Ω 2 2)) :=
  value_wkpSecondToW1pL α (u : Wkp volume Ω 2 2)

/-! #### `C¹` Regularity of Shell Geometric Coefficients from `C³` Immersion -/

private lemma contDiffOn_paramTangent_of_contDiffOn {θ : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) {n : WithTop ℕ∞} (hθ : ContDiffOn ℝ (n + 1) θ U) (i : Fin 2) :
    ContDiffOn ℝ n (fun p ↦ paramTangent θ p i) U := by
  have hf := hθ.fderiv_of_isOpen hU le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
    hf

private lemma contDiffOn_paramSecondDeriv_of_contDiffOn {θ : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hθ : ContDiffOn ℝ 3 θ U) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ paramSecondDeriv θ p i j) U := by
  have hθ3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) θ U := by
    have : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
    rwa [this]
  have h1 : ContDiffOn ℝ 2 (fun p ↦ paramTangent θ p j) U :=
    contDiffOn_paramTangent_of_contDiffOn hU hθ3 j
  have hf := h1.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  exact (ContinuousLinearMap.apply ℝ ℝ³ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp_contDiffOn
    hf

private lemma contDiffOn_firstFundForm_of_contDiffOn {θ : ℝ² → ℝ³} {U : Set ℝ²}
    (hU : IsOpen U) (hθ : ContDiffOn ℝ 3 θ U) (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ firstFundForm θ p i j) U := by
  have hθ3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) θ U := by
    have : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
    rwa [this]
  have hi := (contDiffOn_paramTangent_of_contDiffOn hU hθ3 i).of_le
    (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hj := (contDiffOn_paramTangent_of_contDiffOn hU hθ3 j).of_le
    (by decide : (1 : WithTop ℕ∞) ≤ 2)
  exact hi.inner ℝ hj

private lemma contDiffOn_invFirstFundForm_of_contDiffOn {θ : ℝ² → ℝ³} {V : Set ℝ²}
    (hV : IsOpen V) (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ invFirstFundForm θ p i j) V := by
  have hI := contDiffOn_firstFundForm_of_contDiffOn hV hθ
  have hdet : ContDiffOn ℝ 1 (fun p ↦ (firstFundForm θ p).det) V := by
    simp_rw [Matrix.det_fin_two]
    exact ((hI 0 0).mul (hI 1 1)).sub ((hI 0 1).mul (hI 1 0))
  have hdet_ne : ∀ p ∈ V, (firstFundForm θ p).det ≠ 0 := fun p hp ↦
    ((firstFundForm_det_pos_iff θ p).mpr (hnc p hp)).ne'
  have hadj : ContDiffOn ℝ 1 (fun p ↦ (firstFundForm θ p).adjugate i j) V := by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.adjugate_fin_two, Matrix.of_apply]
    · exact hI 1 1
    · exact (hI 0 1).neg
    · exact (hI 1 0).neg
    · exact hI 0 0
  have hfun : ∀ p ∈ V, invFirstFundForm θ p i j =
      ((firstFundForm θ p).det)⁻¹ * (firstFundForm θ p).adjugate i j := fun p _ ↦ by
    rw [invFirstFundForm_def, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
      Ring.inverse_eq_inv]
  exact ((hdet.inv hdet_ne).mul hadj).congr fun p hp ↦ hfun p hp

private def crossBilinL : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ³ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)
          map_add' := fun v w ↦ by ext k; fin_cases k <;> simp [cross_apply] <;> ring
          map_smul' := fun c v ↦ by ext k; fin_cases k <;> simp [cross_apply] }
      map_add' := fun u₁ u₂ ↦ by ext v k; fin_cases k <;> simp [cross_apply]
      map_smul' := fun c u ↦ by ext v k; fin_cases k <;> simp [cross_apply] }
    1
    fun u v ↦ by
      have hsq : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          cross_dot_cross]
        have hu : WithLp.ofLp u ⬝ᵥ WithLp.ofLp u = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hv : WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        have hvu : WithLp.ofLp v ⬝ᵥ WithLp.ofLp u = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v :=
          dotProduct_comm _ _
        rw [hu, hv, hvu]
        nlinarith [sq_nonneg (WithLp.ofLp u ⬝ᵥ WithLp.ofLp v)]
      have hle : ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ ‖u‖ * ‖v‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)),
          mul_nonneg (norm_nonneg u) (norm_nonneg v)]
      change ‖WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)‖ ≤ 1 * ‖u‖ * ‖v‖
      simpa only [one_mul] using hle

/-- Covariant second fundamental form coefficients `b_{ij}` are `C¹` on any open set `V` where `θ`
is `C³` and regular. -/
theorem contDiffOn_secondFundForm_of_contDiffOn {θ : ℝ² → ℝ³} {V : Set ℝ²}
    (hV : IsOpen V) (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ secondFundFormMat θ p i j) V := by
  have hθ3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) θ V := by
    have : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
    rwa [this]
  have ht0 := (contDiffOn_paramTangent_of_contDiffOn hV hθ3 0).of_le
    (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have ht1 := (contDiffOn_paramTangent_of_contDiffOn hV hθ3 1).of_le
    (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have hcross : ContDiffOn ℝ 1 (normalCross θ) V :=
    crossBilinL.isBoundedBilinearMap.contDiff.comp_contDiffOn (ht0.prodMk ht1)
  have hnorm : ContDiffOn ℝ 1 (fun p ↦ ‖normalCross θ p‖) V :=
    hcross.norm ℝ hnc
  have hunit : ContDiffOn ℝ 1 (unitNormal θ) V := by
    refine ((hnorm.inv fun p hp ↦ norm_ne_zero_iff.mpr (hnc p hp)).smul hcross).congr
      fun p _ ↦ ?_
    simp [unitNormal_def]
  have hsec := contDiffOn_paramSecondDeriv_of_contDiffOn hV hθ i j
  exact hsec.inner ℝ hunit

/-- Mixed second fundamental form coefficients `b^α_β` are `C¹` on any open set `V` where `θ` is
`C³` and regular. -/
theorem contDiffOn_mixedSecondFundForm_of_contDiffOn {θ : ℝ² → ℝ³} {V : Set ℝ²}
    (hV : IsOpen V) (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (α β : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ mixedSecondFundForm θ p α β) V := by
  refine ContDiffOn.sum fun σ _ ↦ ?_
  exact (contDiffOn_invFirstFundForm_of_contDiffOn hV hθ hnc α σ).mul
    (contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc σ β)

/-- Christoffel symbols of the second kind `Γ^k_{ij}` are `C¹` on any open set `V` where `θ` is
`C³` and regular. -/
theorem contDiffOn_christoffelSecond_of_contDiffOn {θ : ℝ² → ℝ³} {V : Set ℝ²}
    (hV : IsOpen V) (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (k i j : Fin 2) :
    ContDiffOn ℝ 1 (fun p ↦ christoffelSecond θ p k i j) V := by
  have hθ3 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) θ V := by
    have : ((2 : WithTop ℕ∞) + 1) = 3 := by norm_num
    rwa [this]
  have hsec := contDiffOn_paramSecondDeriv_of_contDiffOn hV hθ i j
  refine ContDiffOn.sum fun l _ ↦ ?_
  have htan := (contDiffOn_paramTangent_of_contDiffOn hV hθ3 l).of_le
    (by decide : (1 : WithTop ℕ∞) ≤ 2)
  exact (contDiffOn_invFirstFundForm_of_contDiffOn hV hθ hnc k l).mul (hsec.inner ℝ htan)

end SurfaceKornOperators

end ParametricSurface

end
