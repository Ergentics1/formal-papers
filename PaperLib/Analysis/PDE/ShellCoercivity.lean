/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SurfaceKorn

import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.Analysis.Sobolev.RellichKondrachov

/-!
# Linear Shell Strain Operators and Coercivity on `(W^{1,2}_0(Ω))^2 × W^{2,2}_0(Ω)`

Defines the linearized thin-shell kinematic operators for a displacement
$\eta = (\eta_1, \eta_2, \eta_3) \in (W^{1,2}_0(\Omega))^2 \times W^{2,2}_0(\Omega)$ on a bounded
open domain $\Omega \subset \mathbb{R}^2$ parametrized by a $C^3$ immersion
$\theta : V \to \mathbb{R}^3$ on an open neighborhood $V \supseteq \overline{\Omega}$:

* `ParametricSurface.shellNormalRot`, `ParametricSurface.shellNormalRotW1p0`: the linearized
  normal-rotation covector
  $\varphi_\beta(\eta) = \partial_\beta \eta_3 - b^\sigma_\beta \eta_\sigma$
  in $L^2(\Omega)$ and $W^{1,2}_0(\Omega)$.
* `ParametricSurface.shellLinearMembraneStrain`: the linearized change of metric tensor
  $\gamma_{\alpha\beta}(\eta) = \eta_{\alpha|\beta} - b_{\alpha\beta} \eta_3 \in L^2(\Omega)$.
* `ParametricSurface.shellModifiedBendingStrain`: the Budiansky--Sanders modified linearized
  change of curvature tensor
  $\rho^{BS}_{\alpha\beta}(\eta) = \frac{1}{2}((\varphi_\alpha(\eta))_{|\beta} +
  (\varphi_\beta(\eta))_{|\alpha}) \in L^2(\Omega)$.
* `ParametricSurface.shellStrainBendingNorm_coercive`: equivalence of the shell strain--bending
  seminorm
  $\sum_{\alpha,\beta} (\|\gamma_{\alpha\beta}(\eta)\|_2 + \|\rho^{BS}_{\alpha\beta}(\eta)\|_2)$
  with the canonical product norm on $(W^{1,2}_0(\Omega))^2 \times W^{2,2}_0(\Omega)$
  (Destuynder--Nédélec, *Math. Meth. Appl. Sci.* 5 (1983), p. 75).

## Main declarations

* `ParametricSurface.c1OnNeighMulW1p0L`, `ParametricSurface.shellNormalRot`,
  `ParametricSurface.shellNormalRotL`, `ParametricSurface.shellNormalRotW1p0`,
  `ParametricSurface.shellNormalRotW1p0L`, `ParametricSurface.shellLinearMembraneStrain`,
  `ParametricSurface.shellLinearMembraneStrainL`, `ParametricSurface.shellModifiedBendingStrain`,
  `ParametricSurface.shellModifiedBendingStrainL`,
  `ParametricSurface.two_smul_shellModifiedBendingStrain`,
  `ParametricSurface.shellStrainBendingNorm_coercive`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix NNReal Topology

namespace ParametricSurface

open TauCeti.PDE

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section ShellOperators

variable {Ω : Opens ℝ²}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-- Continuous `C¹` multiplier on `W^{1,2}_0(Ω)` induced by a `C¹` function on an open
neighborhood `V ⊇ closure Ω` when `Ω` is bounded. -/
def c1OnNeighMulW1p0L (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ V) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 :=
  have hM : ∃ M : ℝ, 0 ≤ M ∧ (∀ x ∈ (Ω : Set ℝ²), |ψ x| ≤ M) ∧
      (∀ x ∈ (Ω : Set ℝ²), ‖fderiv ℝ ψ x‖ ≤ M) := by
    have hcontD : ContinuousOn (fderiv ℝ ψ) V := hψ.continuousOn_fderiv_of_isOpen hV le_rfl
    rcases (closure (Ω : Set ℝ²)).eq_empty_or_nonempty with hemp | hne
    · have hno (x : ℝ²) (hx : x ∈ (Ω : Set ℝ²)) : False := by
        have hm : x ∈ closure (Ω : Set ℝ²) := subset_closure hx
        rw [hemp] at hm; exact hm
      exact ⟨0, le_rfl, fun x hx ↦ (hno x hx).elim, fun x hx ↦ (hno x hx).elim⟩
    · obtain ⟨x₁, hx₁, hmax1⟩ := hb.isCompact_closure.exists_isMaxOn hne
        (hψ.continuousOn.norm.mono hclV)
      obtain ⟨x₂, hx₂, hmax2⟩ := hb.isCompact_closure.exists_isMaxOn hne
        (hcontD.norm.mono hclV)
      refine ⟨max ‖ψ x₁‖ ‖fderiv ℝ ψ x₂‖, le_max_of_le_left (norm_nonneg _),
        fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · have hle : ‖ψ x‖ ≤ ‖ψ x₁‖ := hmax1 (subset_closure hx)
        simpa only [Real.norm_eq_abs] using hle.trans (le_max_left _ _)
      · have hle : ‖fderiv ℝ ψ x‖ ≤ ‖fderiv ℝ ψ x₂‖ := hmax2 (subset_closure hx)
        exact hle.trans (le_max_right _ _)
  ((c1SMulW1pL ψ (hψ.mono (subset_closure.trans hclV)) hM.choose_spec.1
      hM.choose_spec.2.1 hM.choose_spec.2.2).comp
    (w1p0Submodule volume Ω 2).toSubmodule.subtypeL).codRestrict
    (w1p0Submodule volume Ω 2).toSubmodule
    fun w ↦ c1SMulW1pL_mem_w1p0Submodule _ _ _ _ w.property

@[simp]
theorem value_c1OnNeighMulW1p0L (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {ψ : ℝ² → ℝ} (hψ : ContDiffOn ℝ 1 ψ V)
    (w : W1p0 volume Ω 2) :
    W1p.value (c1OnNeighMulW1p0L hb hV hclV hψ w : W1p volume Ω 2) =
      continuousOnClosureMulL hb (hψ.continuousOn.mono hclV) (W1p.value (w : W1p volume Ω 2)) := by
  apply Lp.ext
  filter_upwards [value_c1SMulW1pL_ae (hψ.mono (subset_closure.trans hclV)) _ _ _
      (w : W1p volume Ω 2),
    continuousOnClosureMulL_apply_ae hb (hψ.continuousOn.mono hclV)
      (W1p.value (w : W1p volume Ω 2))] with x h1 h2
  exact h1.trans h2.symm

/-- Linearized normal-rotation covector `φ_β(η) = ∂_β η_3 - ∑_σ b^σ_β η_σ` in `L²(Ω)`. -/
def shellNormalRot (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (β : Fin 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  w1pPartialDerivL β (Wkp.lowerOrder 1 (η₃ : Wkp volume Ω 2 2)) -
    ∑ σ : Fin 2,
      continuousOnClosureMulL hb (hb_mix σ β) (W1p.value (η_tan σ : W1p volume Ω 2))

/-- `shellNormalRot` as a continuous linear map `(SobolevH10Vec Ω × W^{2,2}_0(Ω)) →L[ℝ] L²(Ω)`. -/
def shellNormalRotL (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    (β : Fin 2) :
    (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  let fstL := ContinuousLinearMap.fst ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)
  let sndL := ContinuousLinearMap.snd ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)
  let tanComp (σ : Fin 2) : (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] W1p volume Ω 2 :=
    (w1p0Submodule volume Ω 2).toSubmodule.subtypeL.comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume Ω 2) σ).comp fstL)
  let normComp : (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] W1p volume Ω 2 :=
    (Wkp.lowerOrderL 1).comp ((wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL.comp sndL)
  (w1pPartialDerivL β).comp normComp -
    ∑ σ : Fin 2, (continuousOnClosureMulL hb (hb_mix σ β)).comp (W1p.valueL.comp (tanComp σ))

theorem shellNormalRotL_apply (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    (β : Fin 2) (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) :
    shellNormalRotL hb θ hb_mix β η = shellNormalRot hb θ hb_mix η.1 η.2 β := by
  dsimp only [shellNormalRotL, shellNormalRot]
  simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, PiLp.proj_apply, W1p.valueL_apply]
  exact congrArg₂ (· - ·)
    (congrArg (w1pPartialDerivL β) (Wkp.lowerOrderL_apply 1 (η.2 : Wkp volume Ω 2 2))) rfl

/-- Linearized normal-rotation covector `φ(η) = (φ_0(η), φ_1(η))` valued in `(W^{1,2}_0(Ω))^2`
when `θ` is `C³` on an open neighborhood `V ⊇ closure Ω`. -/
@[expose] def shellNormalRotW1p0 (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) : SobolevH10Vec Ω :=
  WithLp.toLp 2 fun β : Fin 2 ↦
    wkp0SecondToW1p0L β η₃ -
      ∑ σ : Fin 2,
        c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β) (η_tan σ)

theorem shellNormalRotW1p0_apply (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (β : Fin 2) :
    shellNormalRotW1p0 hb hV hclV hθ hnc η_tan η₃ β =
      wkp0SecondToW1p0L β η₃ -
        ∑ σ : Fin 2,
          c1OnNeighMulW1p0L hb hV hclV
            (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β) (η_tan σ) := by
  unfold shellNormalRotW1p0; rfl

private def shellNormalRotW1p0Comp (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0) (β : Fin 2) :
    (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] W1p0 volume Ω 2 :=
  (wkp0SecondToW1p0L β).comp (ContinuousLinearMap.snd ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)) -
    ∑ σ : Fin 2, (c1OnNeighMulW1p0L hb hV hclV
      (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)).comp
      ((PiLp.proj 2 (fun _ : Fin 2 ↦ W1p0 volume Ω 2) σ).comp
        (ContinuousLinearMap.fst ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)))

/-- `shellNormalRotW1p0` as a continuous linear map on `SobolevH10Vec Ω × Wkp0 volume Ω 2 2`. -/
def shellNormalRotW1p0L (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0) :
    (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] SobolevH10Vec Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ W1p0 volume Ω 2)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (shellNormalRotW1p0Comp hb hV hclV hθ hnc))

theorem shellNormalRotW1p0L_apply (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0) (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) :
    shellNormalRotW1p0L hb hV hclV hθ hnc η = shellNormalRotW1p0 hb hV hclV hθ hnc η.1 η.2 := by
  refine PiLp.ext fun β ↦ ?_
  dsimp only [shellNormalRotW1p0L, shellNormalRotW1p0Comp, shellNormalRotW1p0,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    PiLp.continuousLinearEquiv_symm_apply, ContinuousLinearMap.pi_apply, sub_apply, sum_apply,
    ContinuousLinearMap.coe_snd, ContinuousLinearMap.coe_fst, PiLp.proj_apply]
  rfl

private lemma value_sub_sum_fin2 (u : W1p0 volume Ω 2) (f : Fin 2 → W1p0 volume Ω 2) :
    W1p.value ((u - ∑ σ : Fin 2, f σ : W1p0 volume Ω 2) : W1p volume Ω 2) =
      W1p.value (u : W1p volume Ω 2) - ∑ σ : Fin 2, W1p.value (f σ : W1p volume Ω 2) := by
  simp only [Fin.sum_univ_two]
  have h1 : ((u - (f 0 + f 1) : W1p0 volume Ω 2) : W1p volume Ω 2) =
      (u : W1p volume Ω 2) - ((f 0 : W1p volume Ω 2) + (f 1 : W1p volume Ω 2)) :=
    (AddSubgroupClass.coe_sub u (f 0 + f 1)).trans
      (congrArg ((u : W1p volume Ω 2) - ·) (Submodule.coe_add (f 0) (f 1)))
  calc W1p.value ((u - (f 0 + f 1) : W1p0 volume Ω 2) : W1p volume Ω 2)
      = W1p.valueL ((u : W1p volume Ω 2) - ((f 0 : W1p volume Ω 2) + (f 1 : W1p volume Ω 2))) :=
        (W1p.valueL_apply _).symm.trans (congrArg W1p.valueL h1)
    _ = W1p.value (u : W1p volume Ω 2) -
          (W1p.value (f 0 : W1p volume Ω 2) + W1p.value (f 1 : W1p volume Ω 2)) :=
        ((map_sub _ _ _).trans (congrArg (W1p.valueL _ - ·) (map_add _ _ _))).trans
          (congrArg₂ (· - ·) (W1p.valueL_apply _)
            (congrArg₂ (· + ·) (W1p.valueL_apply _) (W1p.valueL_apply _)))

@[simp]
theorem value_shellNormalRotW1p0 (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (β : Fin 2) :
    W1p.value (shellNormalRotW1p0 hb hV hclV hθ hnc η_tan η₃ β : W1p volume Ω 2) =
      shellNormalRot hb θ (fun α γ ↦
        (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α γ).continuousOn.mono hclV)
        η_tan η₃ β := by
  dsimp only [shellNormalRotW1p0, shellNormalRot]
  exact (value_sub_sum_fin2 _ _).trans (congrArg₂ (· - ·) (value_wkp0SecondToW1p0L β η₃)
    (Finset.sum_congr rfl fun σ _ ↦ value_c1OnNeighMulW1p0L hb hV hclV _ (η_tan σ)))

/-- Linearized change-of-metric tensor `γ_{αβ}(η) = (η_tan)_{α|β} - b_{αβ} η_3` in `L²(Ω)`. -/
@[expose] def shellLinearMembraneStrain (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  covariantDeriv2D hb θ hΓ η_tan α β -
    continuousOnClosureMulL hb (hb_cov α β) (Wkp.value 2 (η₃ : Wkp volume Ω 2 2))

theorem shellLinearMembraneStrain_def (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (α β : Fin 2) :
    shellLinearMembraneStrain hb θ hΓ hb_cov η_tan η₃ α β =
      covariantDeriv2D hb θ hΓ η_tan α β -
        continuousOnClosureMulL hb (hb_cov α β) (Wkp.value 2 (η₃ : Wkp volume Ω 2 2)) := rfl

/-- `shellLinearMembraneStrain` as a continuous linear map
`(SobolevH10Vec Ω × W^{2,2}_0(Ω)) →L[ℝ] L²(Ω)`. -/
def shellLinearMembraneStrainL (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) :
    (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  let fstL := ContinuousLinearMap.fst ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)
  let sndL := ContinuousLinearMap.snd ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)
  (covariantDeriv2DL hb θ hΓ α β).comp fstL -
    (continuousOnClosureMulL hb (hb_cov α β)).comp
      ((Wkp.valueL 2).comp ((wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL.comp sndL))

theorem shellLinearMembraneStrainL_apply (hb : IsBounded (Ω : Set ℝ²)) (θ : ℝ² → ℝ³)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) :
    shellLinearMembraneStrainL hb θ hΓ hb_cov α β η =
      shellLinearMembraneStrain hb θ hΓ hb_cov η.1 η.2 α β := by
  dsimp only [shellLinearMembraneStrainL, shellLinearMembraneStrain]
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, covariantDeriv2DL_apply]
  exact congrArg
    (covariantDeriv2D hb θ hΓ η.1 α β - continuousOnClosureMulL hb (hb_cov α β) ·)
    (Wkp.valueL_apply 2 (η.2 : Wkp volume Ω 2 2))

/-- Budiansky--Sanders modified linearized change-of-curvature tensor
`ρ^{BS}_{αβ}(η) = (1/2)((φ_α(η))_{|β} + (φ_β(η))_{|α})` in `L²(Ω)`. -/
@[expose] def shellModifiedBendingStrain (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (α β : Fin 2) :
    Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  let φ := shellNormalRotW1p0 hb hV hclV hθ hnc η_tan η₃
  (1 / 2 : ℝ) • (covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α)

theorem shellModifiedBendingStrain_def (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (α β : Fin 2) :
    shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η_tan η₃ α β =
      let φ := shellNormalRotW1p0 hb hV hclV hθ hnc η_tan η₃
      (1 / 2 : ℝ) • (covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α) := rfl

/-- `shellModifiedBendingStrain` as a continuous linear map
`(SobolevH10Vec Ω × W^{2,2}_0(Ω)) →L[ℝ] L²(Ω)`. -/
def shellModifiedBendingStrainL (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) :
    (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
  let φL := shellNormalRotW1p0L hb hV hclV hθ hnc
  (1 / 2 : ℝ) • ((covariantDeriv2DL hb θ hΓ α β).comp φL + (covariantDeriv2DL hb θ hΓ β α).comp φL)

theorem shellModifiedBendingStrainL_apply (hb : IsBounded (Ω : Set ℝ²)) {V : Set ℝ²} (hV : IsOpen V)
    (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (α β : Fin 2) (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) :
    shellModifiedBendingStrainL hb hV hclV hθ hnc hΓ α β η =
      shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η.1 η.2 α β := by
  dsimp only [shellModifiedBendingStrainL, shellModifiedBendingStrain]
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply, covariantDeriv2DL_apply]
  rw [shellNormalRotW1p0L_apply]

/-- Scaling relation `2 • ρ^{BS}_{αβ}(η) = (φ(η))_{α|β} + (φ(η))_{β|α}` between the
Budiansky--Sanders modified bending strain and the symmetrized covariant derivative of `φ(η)`. -/
theorem two_smul_shellModifiedBendingStrain (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V) {θ : ℝ² → ℝ³}
    (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2) (α β : Fin 2) :
    (2 : ℝ) • shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η_tan η₃ α β =
      covariantDeriv2D hb θ hΓ (shellNormalRotW1p0 hb hV hclV hθ hnc η_tan η₃) α β +
        covariantDeriv2D hb θ hΓ (shellNormalRotW1p0 hb hV hclV hθ hnc η_tan η₃) β α := by
  dsimp only [shellModifiedBendingStrain]
  rw [smul_smul]
  norm_num

/-! #### `W^{2,2}_0(Ω)` Norm Control by First-Order Partial Derivatives `wkp0SecondToW1p0L` -/

private lemma lowerOrder_mem_w1p0Submodule (u : Wkp volume Ω 2 2)
    (hu : u ∈ wkp0Submodule volume Ω 2 2) :
    Wkp.lowerOrder 1 u ∈ w1p0Submodule volume Ω 2 := by
  rw [← Wkp.lowerOrderL_apply 1 u]
  have hclosed : IsClosed {v : Wkp volume Ω 2 2 |
      Wkp.lowerOrderL 1 v ∈ w1p0Submodule volume Ω 2} :=
    (w1p0Submodule volume Ω 2).isClosed.preimage (Wkp.lowerOrderL 1).continuous
  refine wkp0Submodule_subset_of_isClosed 2 hclosed (fun φ ↦ ?_) hu
  rw [mem_ofPred_eq, Wkp.lowerOrderL_apply, Wkp.lowerOrder_ofTestFunctionₗ 1 φ,
    Wkp.ofTestFunctionₗ_one]
  exact W1p.ofTestFunctionₗ_mem_w1p0Submodule _

private def wkp0ToW1p0 (u : Wkp0 volume Ω 2 2) : W1p0 volume Ω 2 :=
  ⟨Wkp.lowerOrder 1 (u : Wkp volume Ω 2 2), lowerOrder_mem_w1p0Submodule _ u.property⟩

private lemma norm_wkp_lowerOrder_one_eq (u : Wkp0 volume Ω 2 2) :
    ‖Wkp.lowerOrder 1 (u : Wkp volume Ω 2 2)‖ = ‖(wkp0ToW1p0 u : W1p volume Ω 2)‖ := rfl

private lemma w1pPartialDerivL_wkp_lowerOrder_one_eq (β : Fin 2) (u : Wkp0 volume Ω 2 2) :
    w1pPartialDerivL β (Wkp.lowerOrder 1 (u : Wkp volume Ω 2 2)) =
      w1pPartialDerivL β (wkp0ToW1p0 u : W1p volume Ω 2) := rfl

private lemma wkp_value_two_eq_wkp0ToW1p0 (u : Wkp0 volume Ω 2 2) :
    Wkp.value 2 (u : Wkp volume Ω 2 2) = W1p.value (wkp0ToW1p0 u : W1p volume Ω 2) :=
  (Wkp.value_succ 1 (u : Wkp volume Ω 2 (1 + 1))).trans (Wkp.value_one _)

private lemma piLp2_fin2_norm_le_sum {E : Type*} [SeminormedAddCommGroup E]
    (v : PiLp 2 (fun _ : Fin 2 ↦ E)) : ‖v‖ ≤ ‖v 0‖ + ‖v 1‖ := by
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  have h0 : 0 ≤ ‖v 0‖ := norm_nonneg _
  have h1 : 0 ≤ ‖v 1‖ := norm_nonneg _
  nlinarith

private lemma norm_symmStrain_diag_w1p0_le (u1 : W1p0 volume Ω 2) :
    ‖sobolevSymmStrainL (sobolevH10VecInclL (WithLp.toLp 2 fun _ : Fin 2 ↦ u1))‖ ≤
      4 * ∑ α : Fin 2, ‖w1pPartialDerivL α (u1 : W1p volume Ω 2)‖ := by
  set M := sobolevSymmStrainL (sobolevH10VecInclL (WithLp.toLp 2 fun _ : Fin 2 ↦ u1))
  set d : ℝ := ∑ γ : Fin 2, ‖w1pPartialDerivL γ (u1 : W1p volume Ω 2)‖ with hd_def
  have hcomp (α β : Fin 2) : ‖M α β‖ ≤ d := by
    have happ : M α β =
        (1 / 2 : ℝ) • (w1pPartialDerivL β (u1 : W1p volume Ω 2) +
          w1pPartialDerivL α (u1 : W1p volume Ω 2)) :=
      (sobolevSymmStrainL_apply (sobolevH10VecInclL (WithLp.toLp 2 fun _ : Fin 2 ↦ u1)) α β).trans
        (congrArg ((1 / 2 : ℝ) • ·)
          (congrArg₂ (· + ·)
            (congrArg (w1pPartialDerivL β)
              (sobolevH10VecInclL_apply (WithLp.toLp 2 fun _ : Fin 2 ↦ u1) α))
            (congrArg (w1pPartialDerivL α)
              (sobolevH10VecInclL_apply (WithLp.toLp 2 fun _ : Fin 2 ↦ u1) β))))
    clear_value M
    have h1 : ‖(1 / 2 : ℝ) • (w1pPartialDerivL β (u1 : W1p volume Ω 2) +
        w1pPartialDerivL α (u1 : W1p volume Ω 2))‖ ≤
        (1 / 2 : ℝ) * (‖w1pPartialDerivL β (u1 : W1p volume Ω 2)‖ +
          ‖w1pPartialDerivL α (u1 : W1p volume Ω 2)‖) := by
      have hsm : ‖(1 / 2 : ℝ) • (w1pPartialDerivL β (u1 : W1p volume Ω 2) +
          w1pPartialDerivL α (u1 : W1p volume Ω 2))‖ =
          (1 / 2 : ℝ) * ‖w1pPartialDerivL β (u1 : W1p volume Ω 2) +
            w1pPartialDerivL α (u1 : W1p volume Ω 2)‖ :=
        (norm_smul (1 / 2 : ℝ) _).trans
          (congrArg (· * _) (Real.norm_of_nonneg (by positivity)))
      exact hsm.le.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity))
    have ha : ‖w1pPartialDerivL β (u1 : W1p volume Ω 2)‖ ≤ d :=
      Finset.single_le_sum
        (fun γ _ ↦ norm_nonneg (w1pPartialDerivL γ (u1 : W1p volume Ω 2))) (Finset.mem_univ β)
    have hb' : ‖w1pPartialDerivL α (u1 : W1p volume Ω 2)‖ ≤ d :=
      Finset.single_le_sum
        (fun γ _ ↦ norm_nonneg (w1pPartialDerivL γ (u1 : W1p volume Ω 2))) (Finset.mem_univ α)
    clear_value d
    calc ‖M α β‖
        = ‖(1 / 2 : ℝ) • (w1pPartialDerivL β (u1 : W1p volume Ω 2) +
            w1pPartialDerivL α (u1 : W1p volume Ω 2))‖ := congrArg norm happ
      _ ≤ (1 / 2 : ℝ) * (‖w1pPartialDerivL β (u1 : W1p volume Ω 2)‖ +
            ‖w1pPartialDerivL α (u1 : W1p volume Ω 2)‖) := h1
      _ ≤ (1 / 2 : ℝ) * (d + d) := mul_le_mul_of_nonneg_left (add_le_add ha hb') (by positivity)
      _ = d := by ring
  clear_value M d
  have hrow (α : Fin 2) : ‖M α‖ ≤ 2 * d := by
    have h0 := hcomp α 0
    have h1 := hcomp α 1
    exact (piLp2_fin2_norm_le_sum (M α)).trans ((add_le_add h0 h1).trans (le_of_eq (by ring)))
  have hr0 := hrow 0
  have hr1 := hrow 1
  exact (piLp2_fin2_norm_le_sum M).trans ((add_le_add hr0 hr1).trans (le_of_eq (by ring)))

private lemma norm_w1p0_le_sum_deriv_w1p0 (hb : IsBounded (Ω : Set ℝ²)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (w : W1p0 volume Ω 2) (d : Fin 2 → W1p0 volume Ω 2),
      (∀ α : Fin 2, W1p.value (d α : W1p volume Ω 2) = w1pPartialDerivL α (w : W1p volume Ω 2)) →
      ‖(w : W1p volume Ω 2)‖ ≤ C₁ * ∑ α : Fin 2, ‖(d α : W1p volume Ω 2)‖ := by
  obtain ⟨c_K, hc_K, hkorn⟩ := korn_poincare_coercive_H10 (Ω := Ω) hb
  refine ⟨4 / Real.sqrt c_K, by positivity, fun w d hd ↦ ?_⟩
  let v1 : SobolevH10Vec Ω := WithLp.toLp 2 fun _ : Fin 2 ↦ w
  have hv1_norm : ‖(w : W1p volume Ω 2)‖ ≤ ‖v1‖ := PiLp.norm_apply_le v1 0
  have hdiag : ‖sobolevSymmStrainL (sobolevH10VecInclL v1)‖ ≤
      4 * ∑ α : Fin 2, ‖w1pPartialDerivL α (w : W1p volume Ω 2)‖ :=
    norm_symmStrain_diag_w1p0_le w
  have hkorn_lin : Real.sqrt c_K * ‖v1‖ ≤ ‖sobolevSymmStrainL (sobolevH10VecInclL v1)‖ :=
    le_of_sq_le_sq
      ((mul_pow (Real.sqrt c_K) ‖v1‖ 2).trans_le
        ((congrArg (· * ‖v1‖ ^ 2) (Real.sq_sqrt hc_K.le)).trans_le (hkorn v1)))
      (norm_nonneg _)
  have h1 : Real.sqrt c_K * ‖(w : W1p volume Ω 2)‖ ≤
      4 * ∑ α : Fin 2, ‖w1pPartialDerivL α (w : W1p volume Ω 2)‖ :=
    (mul_le_mul_of_nonneg_left hv1_norm (Real.sqrt_nonneg _)).trans (hkorn_lin.trans hdiag)
  have h2 : ∑ α : Fin 2, ‖w1pPartialDerivL α (w : W1p volume Ω 2)‖ ≤
      ∑ α : Fin 2, ‖(d α : W1p volume Ω 2)‖ :=
    Finset.sum_le_sum fun α _ ↦
      (congrArg norm (hd α).symm).trans_le (W1p.norm_value_le _)
  have h3 : Real.sqrt c_K * ‖(w : W1p volume Ω 2)‖ ≤
      4 * ∑ α : Fin 2, ‖(d α : W1p volume Ω 2)‖ :=
    h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.mpr hc_K), mul_comm]
  exact h3

private lemma norm_lowerOrder_wkp0_le_sum_wkp0SecondToW1p0L (hb : IsBounded (Ω : Set ℝ²)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : Wkp0 volume Ω 2 2,
      ‖Wkp.lowerOrder 1 (u : Wkp volume Ω 2 2)‖ ≤
        C₁ * ∑ α : Fin 2, ‖(wkp0SecondToW1p0L α u : W1p volume Ω 2)‖ := by
  obtain ⟨C₁, hC₁, hbound⟩ := norm_w1p0_le_sum_deriv_w1p0 (Ω := Ω) hb
  exact ⟨C₁, hC₁, fun u ↦ (norm_wkp_lowerOrder_one_eq u).trans_le
    (hbound (wkp0ToW1p0 u) (fun α ↦ wkp0SecondToW1p0L α u) (fun α ↦ value_wkp0SecondToW1p0L α u))⟩

private lemma norm_iteratedGradient_wkp0_le_sum_wkp0SecondToW1p0L (u : Wkp0 volume Ω 2 2) :
    ‖Wkp.iteratedGradient 1 (u : Wkp volume Ω 2 2)‖ ≤
      2 * ∑ α : Fin 2, ‖(wkp0SecondToW1p0L α u : W1p volume Ω 2)‖ := by
  let u' : Wkp volume Ω 2 (1 + 1) := u
  let G : Fin 2 → Lp ℝ² 2 (volume.restrict (Ω : Set ℝ²)) :=
    fun α ↦ W1p.gradient (wkp0SecondToW1p0L α u : W1p volume Ω 2)
  have hae_grad (α : Fin 2) :
      ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²),
        innerSL ℝ (G α x) =
          (innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).comp
            (Wkp.iteratedGradient 1 u' x) := by
    let Tα : ℝ² →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single α (1 : ℝ))
    have h1 : HasWeakFDerivOn volume Ω
        (fun x ↦ W1p.value (wkp0SecondToW1p0L α u : W1p volume Ω 2) x)
        (fun x ↦ innerSL ℝ (G α x)) :=
      W1p.hasWeakFDerivOn (wkp0SecondToW1p0L α u : W1p volume Ω 2)
    have h2 : HasWeakFDerivOn volume Ω
        (fun x ↦ W1p.value (wkp0SecondToW1p0L α u : W1p volume Ω 2) x)
        (fun x ↦ Tα.comp (Wkp.iteratedGradient 1 u' x)) := by
      refine ((Wkp.hasWeakFDerivOn_iteratedGradient 0 u').clm_comp Tα).congr_ae ?_
      have hval : W1p.value (wkp0SecondToW1p0L α u : W1p volume Ω 2) =
          w1pPartialDerivL α (Wkp.lowerOrder 1 u') := value_wkp0SecondToW1p0L α u
      filter_upwards [w1pPartialDerivL_apply_ae α (Wkp.lowerOrder 1 u')] with x hx
      have hval_x : W1p.value (wkp0SecondToW1p0L α u : W1p volume Ω 2) x =
          (w1pPartialDerivL α (Wkp.lowerOrder 1 u')) x :=
        congrFun (congrArg (fun f : Lp ℝ 2 _ ↦ (f : ℝ² → ℝ)) hval) x
      rw [hval_x, hx, Wkp.iteratedGradient_zero]
      simp only [Tα, innerSL_apply_apply, real_inner_comm]
    exact h1.ae_eq h2
  have hae_norm : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²),
      ‖Wkp.iteratedGradient 1 u' x‖ ≤ ‖(2 : ℝ) • (‖G 0 x‖ + ‖G 1 x‖)‖ := by
    filter_upwards [hae_grad 0, hae_grad 1] with x hg0 hg1
    let H : ℝ² →L[ℝ] ℝ² := Wkp.iteratedGradient 1 u' x
    have hH_op : ‖H‖ ≤
        ∑ α : Fin 2, ∑ β : Fin 2,
          |H (EuclideanSpace.single β 1) α| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
      have hv : v = ∑ β : Fin 2, v β • (EuclideanSpace.single β (1 : ℝ) : ℝ²) := by
        simpa [EuclideanSpace.basisFun_apply] using
          ((EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v).symm
      have hexp (α : Fin 2) : H v α = ∑ β : Fin 2,
          v β * H (EuclideanSpace.single β 1) α := by
        conv_lhs => rw [hv]
        rw [map_sum]
        have hsum_apply (s : Finset (Fin 2)) (g : Fin 2 → ℝ²) :
            (∑ β ∈ s, g β) α = ∑ β ∈ s, g β α := by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => simp [Finset.sum_insert ha, ih]
        rw [hsum_apply]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      calc ‖H v‖
          ≤ ∑ α : Fin 2, ‖H v α‖ := by
            rw [Fin.sum_univ_two]
            have h0 : ‖H v 0‖ ≤ ‖H v‖ := PiLp.norm_apply_le (H v) 0
            have h1 : ‖H v 1‖ ≤ ‖H v‖ := PiLp.norm_apply_le (H v) 1
            rw [Real.norm_eq_abs] at h0 h1 ⊢
            have hlin : ‖H v‖ ≤ |(H v).ofLp 0| + |(H v).ofLp 1| := by
              refine le_of_sq_le_sq ?_ (add_nonneg (abs_nonneg _) (abs_nonneg _))
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
              have ha0 : 0 ≤ |(H v).ofLp 0| := abs_nonneg _
              have ha1 : 0 ≤ |(H v).ofLp 1| := abs_nonneg _
              have hsq0 : ‖(H v).ofLp 0‖ ^ 2 = |(H v).ofLp 0| ^ 2 := by rw [Real.norm_eq_abs]
              have hsq1 : ‖(H v).ofLp 1‖ ^ 2 = |(H v).ofLp 1| ^ 2 := by rw [Real.norm_eq_abs]
              rw [hsq0, hsq1]
              generalize |(H v).ofLp 0| = a at ha0 ⊢
              generalize |(H v).ofLp 1| = b at ha1 ⊢
              nlinarith
            exact hlin
        _ ≤ ∑ α : Fin 2, ∑ β : Fin 2, ‖v‖ * |H (EuclideanSpace.single β 1) α| := by
            refine Finset.sum_le_sum fun α _ ↦ ?_
            rw [Real.norm_eq_abs, hexp α]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
            rw [abs_mul]
            have hvb : |v β| ≤ ‖v‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v β
            exact mul_le_mul_of_nonneg_right hvb (abs_nonneg _)
        _ = (∑ α : Fin 2, ∑ β : Fin 2,
              |H (EuclideanSpace.single β 1) α|) * ‖v‖ := by
            simp_rw [← Finset.mul_sum]; ring
    have hterm (α β : Fin 2) :
        |H (EuclideanSpace.single β 1) α| ≤ ‖G α x‖ := by
      have hα_eq : innerSL ℝ (G α x) =
          (innerSL ℝ (EuclideanSpace.single α (1 : ℝ))).comp (Wkp.iteratedGradient 1 u' x) := by
        fin_cases α
        · exact hg0
        · exact hg1
      have hgα := congrArg (fun L : ℝ² →L[ℝ] ℝ ↦ L (EuclideanSpace.single β (1 : ℝ))) hα_eq
      simp only [innerSL_apply_apply, ContinuousLinearMap.comp_apply] at hgα
      have hinner : ⟪EuclideanSpace.single β (1 : ℝ), G α x⟫_ℝ = (G α x).ofLp β := by
        rw [real_inner_comm]
        exact (EuclideanSpace.inner_single_right β (1 : ℝ) (G α x)).trans (one_mul _)
      have hinner2 :
          ⟪EuclideanSpace.single α (1 : ℝ),
            (Wkp.iteratedGradient 1 u' x) (EuclideanSpace.single β 1)⟫_ℝ =
            (H (EuclideanSpace.single β 1)).ofLp α := by
        rw [real_inner_comm]
        exact (EuclideanSpace.inner_single_right α (1 : ℝ) (H (EuclideanSpace.single β 1))).trans
          (one_mul _)
      have hcoord : (G α x).ofLp β = (H (EuclideanSpace.single β 1)).ofLp α :=
        hinner.symm.trans
          ((real_inner_comm (G α x) (EuclideanSpace.single β (1 : ℝ))).trans
            (hgα.trans hinner2))
      rw [← hcoord]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (G α x) β
    have hsum_le : ∑ α : Fin 2, ∑ β : Fin 2,
        |H (EuclideanSpace.single β 1) α| ≤
        2 * (‖G 0 x‖ + ‖G 1 x‖) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith [hterm 0 0, hterm 0 1, hterm 1 0, hterm 1 1]
    have hg_val : ‖(2 : ℝ) • (‖G 0 x‖ + ‖G 1 x‖)‖ = 2 * (‖G 0 x‖ + ‖G 1 x‖) := by
      rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    rw [hg_val]
    exact hH_op.trans hsum_le
  have heLp : eLpNorm (Wkp.iteratedGradient 1 u') 2 (volume.restrict (Ω : Set ℝ²)) ≤
      (2 : ℝ≥0∞) * (eLpNorm (G 0) 2 (volume.restrict (Ω : Set ℝ²)) +
        eLpNorm (G 1) 2 (volume.restrict (Ω : Set ℝ²))) := by
    have h1 : eLpNorm (Wkp.iteratedGradient 1 u') 2 (volume.restrict (Ω : Set ℝ²)) ≤
        eLpNorm (fun x ↦ (2 : ℝ) • (‖G 0 x‖ + ‖G 1 x‖)) 2 (volume.restrict (Ω : Set ℝ²)) :=
      eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae_norm
    have h2 : eLpNorm (fun x ↦ (2 : ℝ) • (‖G 0 x‖ + ‖G 1 x‖)) 2
        (volume.restrict (Ω : Set ℝ²)) ≤
        ‖(2 : ℝ)‖ₑ * eLpNorm (fun x ↦ ‖G 0 x‖ + ‖G 1 x‖) 2 (volume.restrict (Ω : Set ℝ²)) :=
      eLpNorm_const_smul_le (c := (2 : ℝ)) (f := fun x ↦ ‖G 0 x‖ + ‖G 1 x‖)
    have h3 : eLpNorm (fun x ↦ ‖G 0 x‖ + ‖G 1 x‖) 2 (volume.restrict (Ω : Set ℝ²)) ≤
        eLpNorm (fun x ↦ ‖G 0 x‖) 2 (volume.restrict (Ω : Set ℝ²)) +
          eLpNorm (fun x ↦ ‖G 1 x‖) 2 (volume.restrict (Ω : Set ℝ²)) :=
      eLpNorm_add_le (f := fun x ↦ ‖G 0 x‖) (g := fun x ↦ ‖G 1 x‖) (p := 2) (by norm_num)
    rw [eLpNorm_norm (G 0) (Lp.aestronglyMeasurable (G 0)),
      eLpNorm_norm (G 1) (Lp.aestronglyMeasurable (G 1))] at h3
    simp only [Real.eNorm_eq_ofReal_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2 h3
    have h2_eq : ENNReal.ofReal 2 = (2 : ℝ≥0∞) := by norm_num
    rw [h2_eq] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 zero_le))
  have hfin : (2 : ℝ≥0∞) * (eLpNorm (G 0) 2 (volume.restrict (Ω : Set ℝ²)) +
      eLpNorm (G 1) 2 (volume.restrict (Ω : Set ℝ²))) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num)
      (ENNReal.add_ne_top.mpr ⟨Lp.eLpNorm_ne_top (G 0), Lp.eLpNorm_ne_top (G 1)⟩)
  have hto := ENNReal.toReal_mono hfin heLp
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (Lp.eLpNorm_ne_top (G 0)) (Lp.eLpNorm_ne_top (G 1))]
    at hto
  have h2r : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2r, ← Lp.norm_def, ← Lp.norm_def, ← Lp.norm_def] at hto
  rw [Fin.sum_univ_two]
  linarith [W1p.norm_gradient_le (wkp0SecondToW1p0L 0 u : W1p volume Ω 2),
    W1p.norm_gradient_le (wkp0SecondToW1p0L 1 u : W1p volume Ω 2)]

private lemma norm_wkp0_two_le_sum_wkp0SecondToW1p0L (hb : IsBounded (Ω : Set ℝ²)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : Wkp0 volume Ω 2 2,
      ‖(u : Wkp volume Ω 2 2)‖ ≤ C₂ * ∑ α : Fin 2, ‖(wkp0SecondToW1p0L α u : W1p volume Ω 2)‖ := by
  obtain ⟨C₁, hC₁, hlow⟩ := norm_lowerOrder_wkp0_le_sum_wkp0SecondToW1p0L (Ω := Ω) hb
  refine ⟨C₁ + 2, by positivity, fun u ↦ ?_⟩
  let u' : Wkp volume Ω 2 (1 + 1) := u
  have h0 : ‖u'‖ ≤ ‖Wkp.lowerOrder 1 u'‖ + ‖Wkp.iteratedGradient 1 u'‖ :=
    Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 u'
  exact h0.trans
    ((add_le_add (hlow u) (norm_iteratedGradient_wkp0_le_sum_wkp0SecondToW1p0L u)).trans_eq
      (by ring))

private lemma continuousOnClosureMulL_congr {hb : IsBounded (Ω : Set ℝ²)}
    {f g : ℝ² → ℝ} (hfg : f = g)
    (hf : ContinuousOn f (closure (Ω : Set ℝ²))) (hg : ContinuousOn g (closure (Ω : Set ℝ²)))
    (x : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    continuousOnClosureMulL hb hf x = continuousOnClosureMulL hb hg x := by
  subst hfg; rfl

private lemma continuousOnClosureMulL_zero {hb : IsBounded (Ω : Set ℝ²)}
    (hc : ContinuousOn (fun _ : ℝ² ↦ (0 : ℝ)) (closure (Ω : Set ℝ²)))
    (x : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    continuousOnClosureMulL hb hc x = 0 := by
  apply Lp.ext
  filter_upwards [continuousOnClosureMulL_apply_ae hb hc x,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set ℝ²))] with y h1 h2
  rw [h1, h2]; simp

private lemma sub_sub_eq_zero_iff {G : Type*} [AddCommGroup G] (a b c : G) :
    (a - b) - c = 0 ↔ a = b + c := by
  rw [sub_sub, sub_eq_zero]

private lemma sub_sub_add_sub_sub_eq_zero_iff {G : Type*} [AddCommGroup G]
    (a b c d e f : G) :
    ((a - b) - c) + ((d - e) - f) = 0 ↔ d + a = (b + e) + (c + f) := by
  have hid : ((a - b) - c) + ((d - e) - f) = (d + a) - ((b + e) + (c + f)) := by abel
  rw [hid, sub_eq_zero]

private lemma continuousOnClosureMulL_add (hb : IsBounded (Ω : Set ℝ²))
    {f g : ℝ² → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set ℝ²)))
    (hg : ContinuousOn g (closure (Ω : Set ℝ²)))
    (x : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    continuousOnClosureMulL hb hf x + continuousOnClosureMulL hb hg x =
      continuousOnClosureMulL hb (hf.add hg) x := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (continuousOnClosureMulL hb hf x)
      (continuousOnClosureMulL hb hg x),
    continuousOnClosureMulL_apply_ae hb hf x,
    continuousOnClosureMulL_apply_ae hb hg x,
    continuousOnClosureMulL_apply_ae hb (hf.add hg) x] with y ha1 ha2 ha3 ha4
  exact ha1.trans ((congrArg₂ (· + ·) ha2 ha3).trans
    ((add_mul (f y) (g y) (x y)).symm.trans ha4.symm))

private lemma shellStrainBending_ker_diag_eq (hb : IsBounded (Ω : Set ℝ²))
    {θ : ℝ² → ℝ³}
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (u₁ : W1p0 volume Ω 2) (α : Fin 2)
    (hγ_w1p : covariantDeriv2D hb θ hΓ η_tan α α -
      continuousOnClosureMulL hb (hb_cov α α) (W1p.value (u₁ : W1p volume Ω 2)) = 0) :
    w1pPartialDerivL α (η_tan α : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ α α)
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb (hb_cov α α) (W1p.value (u₁ : W1p volume Ω 2)) := by
  have hc1 := covariantDeriv2D_def hb θ hΓ η_tan α α
  have h' : ((w1pPartialDerivL α (η_tan α : W1p volume Ω 2) -
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ α α)
        (W1p.value (η_tan σ : W1p volume Ω 2))) -
      continuousOnClosureMulL hb (hb_cov α α) (W1p.value (u₁ : W1p volume Ω 2))) = 0 :=
    (congrArg (· - continuousOnClosureMulL hb (hb_cov α α) (W1p.value (u₁ : W1p volume Ω 2)))
      hc1).symm.trans hγ_w1p
  exact (sub_sub_eq_zero_iff _ _ _).mp h'

private lemma shellStrainBending_ker_eqs_w1p0 (hb : IsBounded (Ω : Set ℝ²))
    {θ : ℝ² → ℝ³}
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (u₁ : W1p0 volume Ω 2) (φ : SobolevH10Vec Ω)
    (hφ_zero : φ = 0)
    (hφ_val : ∀ β : Fin 2, W1p.value (φ β : W1p volume Ω 2) =
      w1pPartialDerivL β (u₁ : W1p volume Ω 2) -
        ∑ σ : Fin 2, continuousOnClosureMulL hb (hb_mix σ β)
          (W1p.value (η_tan σ : W1p volume Ω 2)))
    (hγ_w1p : ∀ α β : Fin 2,
      covariantDeriv2D hb θ hΓ η_tan α β -
        continuousOnClosureMulL hb (hb_cov α β) (W1p.value (u₁ : W1p volume Ω 2)) = 0) :
    (w1pPartialDerivL 0 (η_tan 0 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 0 0)
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb (hb_cov 0 0) (W1p.value (u₁ : W1p volume Ω 2))) ∧
    (w1pPartialDerivL 1 (η_tan 1 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 1 1)
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb (hb_cov 1 1) (W1p.value (u₁ : W1p volume Ω 2))) ∧
    (w1pPartialDerivL 0 (η_tan 1 : W1p volume Ω 2) +
      w1pPartialDerivL 1 (η_tan 0 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb ((hΓ σ 0 1).add (hΓ σ 1 0))
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb ((hb_cov 0 1).add (hb_cov 1 0))
          (W1p.value (u₁ : W1p volume Ω 2))) ∧
    (∀ β : Fin 2, w1pPartialDerivL β (u₁ : W1p volume Ω 2) =
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hb_mix σ β)
        (W1p.value (η_tan σ : W1p volume Ω 2))) := by
  have heq00 := shellStrainBending_ker_diag_eq hb hΓ hb_cov η_tan u₁ 0 (hγ_w1p 0 0)
  have heq11 := shellStrainBending_ker_diag_eq hb hΓ hb_cov η_tan u₁ 1 (hγ_w1p 1 1)
  have heq01 : w1pPartialDerivL 0 (η_tan 1 : W1p volume Ω 2) +
      w1pPartialDerivL 1 (η_tan 0 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb ((hΓ σ 0 1).add (hΓ σ 1 0))
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb ((hb_cov 0 1).add (hb_cov 1 0))
          (W1p.value (u₁ : W1p volume Ω 2)) := by
    have hsum0 := (congrArg₂ (· + ·) (hγ_w1p 0 1) (hγ_w1p 1 0)).trans (add_zero 0)
    have hc01 := covariantDeriv2D_def hb θ hΓ η_tan 0 1
    have hc10 := covariantDeriv2D_def hb θ hΓ η_tan 1 0
    have hsum' :
        (((w1pPartialDerivL 1 (η_tan 0 : W1p volume Ω 2) -
          ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 0 1)
            (W1p.value (η_tan σ : W1p volume Ω 2))) -
          continuousOnClosureMulL hb (hb_cov 0 1) (W1p.value (u₁ : W1p volume Ω 2)))) +
        (((w1pPartialDerivL 0 (η_tan 1 : W1p volume Ω 2) -
          ∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 1 0)
            (W1p.value (η_tan σ : W1p volume Ω 2))) -
          continuousOnClosureMulL hb (hb_cov 1 0) (W1p.value (u₁ : W1p volume Ω 2)))) = 0 :=
      (congrArg₂ (· + ·)
        (congrArg (· - continuousOnClosureMulL hb (hb_cov 0 1) (W1p.value (u₁ : W1p volume Ω 2)))
          hc01)
        (congrArg (· - continuousOnClosureMulL hb (hb_cov 1 0) (W1p.value (u₁ : W1p volume Ω 2)))
          hc10)).symm.trans hsum0
    have hsum := (sub_sub_add_sub_sub_eq_zero_iff _ _ _ _ _ _).mp hsum'
    have hΓ_add :
        (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 0 1)
          (W1p.value (η_tan σ : W1p volume Ω 2))) +
        (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 1 0)
          (W1p.value (η_tan σ : W1p volume Ω 2))) =
        ∑ σ : Fin 2, continuousOnClosureMulL hb ((hΓ σ 0 1).add (hΓ σ 1 0))
          (W1p.value (η_tan σ : W1p volume Ω 2)) :=
      (Finset.sum_add_distrib).symm.trans
        (Finset.sum_congr rfl fun σ _ ↦ continuousOnClosureMulL_add hb (hΓ σ 0 1) (hΓ σ 1 0) _)
    have hb_add := continuousOnClosureMulL_add hb (hb_cov 0 1) (hb_cov 1 0)
      (W1p.value (u₁ : W1p volume Ω 2))
    exact hsum.trans (congrArg₂ (· + ·) hΓ_add hb_add)
  have heq_rot (β : Fin 2) : w1pPartialDerivL β (u₁ : W1p volume Ω 2) =
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hb_mix σ β)
        (W1p.value (η_tan σ : W1p volume Ω 2)) := by
    have hφβ : W1p.value (φ β : W1p volume Ω 2) = 0 :=
      (congrArg (fun ψ : SobolevH10Vec Ω ↦ W1p.value (ψ β : W1p volume Ω 2)) hφ_zero).trans
        ((congrArg W1p.value Submodule.coe_zero).trans
          ((W1p.valueL_apply (mu := volume) (Omega := Ω) (p := 2) (0 : W1p volume Ω 2)).symm.trans
            (map_zero (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)))))
    exact sub_eq_zero.mp ((hφ_val β).symm.trans hφβ)
  exact ⟨heq00, heq11, heq01, heq_rot⟩

private lemma shellKer_D_bound (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hclV : closure (Ω : Set ℝ²) ⊆ V)
    (B_mix : Fin 2 → Fin 1 → Fin (2 + 1) → ℝ² → ℝ)
    (hD_mix_cd : ∀ (β : Fin 2) (k : Fin 1) (j : Fin (2 + 1)),
      ContDiffOn ℝ 1 (B_mix β k j) V) :
    ∃ MD : ℝ, 0 ≤ MD ∧ ∀ (α : Fin 2) (k : Fin 1) (j : Fin (2 + 1)),
      ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |B_mix α k j x| ≤ MD := by
  have h1 (α : Fin 2) (k : Fin 1) (j : Fin (2 + 1)) :
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |B_mix α k j x| ≤ C0 := by
    rcases (Ω : Set ℝ²).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, ?_⟩
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      rw [hemp] at hx; exact False.elim hx
    · obtain ⟨x₀, _, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure
        ((hD_mix_cd α k j).continuousOn.mono hclV).norm
      refine ⟨‖B_mix α k j x₀‖, norm_nonneg _, ?_⟩
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      have hle : ‖B_mix α k j x‖ ≤ ‖B_mix α k j x₀‖ := hmax (subset_closure hx)
      simpa only [Real.norm_eq_abs] using hle
  choose C0 hC0_nn hC0 using h1
  refine ⟨∑ p : (Fin 2 × Fin 1) × Fin (2 + 1), C0 p.1.1 p.1.2 p.2,
    Finset.sum_nonneg fun p _ ↦ hC0_nn p.1.1 p.1.2 p.2, fun α k j ↦ ?_⟩
  filter_upwards [hC0 α k j] with x hx
  exact hx.trans (Finset.single_le_sum (fun p _ ↦ hC0_nn p.1.1 p.1.2 p.2)
    (Finset.mem_univ ((α, k), j)))

private lemma lpMulBound_eq_continuousOnClosureMulL (hb : IsBounded (Ω : Set ℝ²))
    {g : ℝ² → ℝ} (hg_cont : ContinuousOn g (closure (Ω : Set ℝ²)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set ℝ²)))
    {MD : ℝ} (hMD : 0 ≤ MD)
    (hDM : ∀ᵐ x ∂volume.restrict (Ω : Set ℝ²), |g x| ≤ MD)
    (u : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) :
    lpMulBound g hg_meas hMD hDM u = continuousOnClosureMulL hb hg_cont u := by
  refine Lp.ext ?_
  filter_upwards [lpMulBound_apply_ae g hg_meas hMD hDM u,
    continuousOnClosureMulL_apply_ae hb hg_cont u] with x h1 h2
  exact h1.trans h2.symm

private def shellKerA₀ (θ : ℝ² → ℝ³) (j : Fin (2 + 1)) (p : ℝ²) : ℝ :=
  match j with
  | 0 => christoffelSecond θ p 0 0 0 | 1 => christoffelSecond θ p 1 0 0
  | 2 => secondFundFormMat θ p 0 0

private def shellKerB₁ (θ : ℝ² → ℝ³) (j : Fin (2 + 1)) (p : ℝ²) : ℝ :=
  match j with
  | 0 => christoffelSecond θ p 0 1 1 | 1 => christoffelSecond θ p 1 1 1
  | 2 => secondFundFormMat θ p 1 1

private def shellKerC (θ : ℝ² → ℝ³) (j : Fin (2 + 1)) (p : ℝ²) : ℝ :=
  match j with
  | 0 => christoffelSecond θ p 0 0 1 + christoffelSecond θ p 0 1 0
  | 1 => christoffelSecond θ p 1 0 1 + christoffelSecond θ p 1 1 0
  | 2 => secondFundFormMat θ p 0 1 + secondFundFormMat θ p 1 0

private def shellKerB_mix (θ : ℝ² → ℝ³) (β : Fin 2) (_ : Fin 1) (j : Fin (2 + 1))
    (p : ℝ²) : ℝ :=
  match j with
  | 0 => mixedSecondFundForm θ p 0 β | 1 => mixedSecondFundForm θ p 1 β | 2 => 0

private lemma shellKer_cd {V : Set ℝ²} (hV : IsOpen V) {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V)
    (hnc : ∀ p ∈ V, normalCross θ p ≠ 0) :
    (∀ j : Fin (2 + 1), ContDiffOn ℝ 1 (shellKerA₀ θ j) V) ∧
    (∀ j : Fin (2 + 1), ContDiffOn ℝ 1 (shellKerB₁ θ j) V) ∧
    (∀ j : Fin (2 + 1), ContDiffOn ℝ 1 (shellKerC θ j) V) ∧
    (∀ (β : Fin 2) (k : Fin 1) (j : Fin (2 + 1)), ContDiffOn ℝ 1 (shellKerB_mix θ β k j) V) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun β _ j ↦ ?_⟩
  · fin_cases j <;> [exact contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 0 0 0;
      exact contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 1 0 0;
      exact contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc 0 0]
  · fin_cases j <;> [exact contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 0 1 1;
      exact contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 1 1 1;
      exact contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc 1 1]
  · fin_cases j
    · exact (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 0 0 1).add
        (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 0 1 0)
    · exact (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 1 0 1).add
        (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc 1 1 0)
    · exact (contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc 0 1).add
        (contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc 1 0)
  · fin_cases j <;> [exact contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc 0 β;
      exact contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc 1 β; exact contDiffOn_const]

private lemma fin2_add_eq_fin3 {M : Type*} [AddCommMonoid M]
    {f : Fin 2 → M} {c : M} (g : Fin (2 + 1) → M)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : c = g 2) :
    (∑ i : Fin 2, f i) + c = ∑ j : Fin (2 + 1), g j :=
  ((congrArg (· + c) (Fin.sum_univ_two f)).trans
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) h0 h1) h2)).trans (Fin.sum_univ_three g).symm

private lemma shellStrainBending_ker_tan_eq_zero (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    (η_tan : SobolevH10Vec Ω) (u₁ : W1p0 volume Ω 2)
    (heq00 : w1pPartialDerivL 0 (η_tan 0 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 0 0)
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb (hb_cov 0 0) (W1p.value (u₁ : W1p volume Ω 2)))
    (heq11 : w1pPartialDerivL 1 (η_tan 1 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb (hΓ σ 1 1)
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb (hb_cov 1 1) (W1p.value (u₁ : W1p volume Ω 2)))
    (heq01 : w1pPartialDerivL 0 (η_tan 1 : W1p volume Ω 2) +
      w1pPartialDerivL 1 (η_tan 0 : W1p volume Ω 2) =
      (∑ σ : Fin 2, continuousOnClosureMulL hb ((hΓ σ 0 1).add (hΓ σ 1 0))
        (W1p.value (η_tan σ : W1p volume Ω 2))) +
        continuousOnClosureMulL hb ((hb_cov 0 1).add (hb_cov 1 0))
          (W1p.value (u₁ : W1p volume Ω 2)))
    (heq_rot : ∀ β : Fin 2, w1pPartialDerivL β (u₁ : W1p volume Ω 2) =
      ∑ σ : Fin 2, continuousOnClosureMulL hb (hb_mix σ β)
        (W1p.value (η_tan σ : W1p volume Ω 2))) :
    η_tan = 0 := by
  obtain ⟨hA₀_cd, hB₁_cd, hC_cd, hD_mix_cd⟩ := shellKer_cd hV hθ hnc
  have hD_meas : ∀ (α : Fin 2) (k : Fin 1) (j : Fin (2 + 1)),
      AEStronglyMeasurable (shellKerB_mix θ α k j) (volume.restrict (Ω : Set ℝ²)) := fun α k j ↦
    (((hD_mix_cd α k j).continuousOn.mono hclV).mono subset_closure).aestronglyMeasurable
      Ω.isOpen.measurableSet
  obtain ⟨MD, hMD, hDM⟩ := shellKer_D_bound hb hclV (shellKerB_mix θ) hD_mix_cd
  let u3 : Fin (2 + 1) → W1p0 volume Ω 2 := fun j ↦
    match j with | 0 => η_tan 0 | 1 => η_tan 1 | 2 => u₁
  have heq_rot' (α : Fin 2) (k : Fin 1) :
      w1pPartialDerivL α (u3 (Fin.natAdd 2 k) : W1p volume Ω 2) =
        ∑ j : Fin (2 + 1),
          lpMulBound (shellKerB_mix θ α k j) (hD_meas α k j) hMD (hDM α k j)
            (W1p.value (u3 j : W1p volume Ω 2)) := by
    have hu_idx : (u3 (Fin.natAdd 2 k) : W1p volume Ω 2) = (u₁ : W1p volume Ω 2) := by
      fin_cases k; rfl
    refine (congrArg (w1pPartialDerivL α) hu_idx).trans ((heq_rot α).trans ?_)
    refine ((add_zero _).symm.trans (fin2_add_eq_fin3
      (fun j : Fin (2 + 1) ↦ continuousOnClosureMulL hb ((hD_mix_cd α k j).continuousOn.mono hclV)
        (W1p.value (u3 j : W1p volume Ω 2)))
      rfl rfl
      (continuousOnClosureMulL_zero ((hD_mix_cd α k 2).continuousOn.mono hclV) _).symm)).trans ?_
    exact Finset.sum_congr rfl fun j _ ↦
      (lpMulBound_eq_continuousOnClosureMulL hb
        ((hD_mix_cd α k j).continuousOn.mono hclV) (hD_meas α k j) hMD (hDM α k j) _).symm
  have hrig := firstOrderSystemWithShear_eq_zero_of_w1p0 hb hV hclV (r := 1)
    (shellKerA₀ θ) hA₀_cd (shellKerB₁ θ) hB₁_cd (shellKerC θ) hC_cd
    (shellKerB_mix θ) hD_meas hMD hDM u3
    (heq00.trans (fin2_add_eq_fin3 _ rfl rfl rfl))
    (heq11.trans (fin2_add_eq_fin3 _ rfl rfl rfl))
    (heq01.trans (fin2_add_eq_fin3 _ rfl rfl rfl))
    heq_rot'
  refine PiLp.ext fun j ↦ ?_
  fin_cases j <;> [exact congrFun hrig 0; exact congrFun hrig 1]

private lemma shellStrainBending_ker_eq_bot_w1p0 (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    {C_S : ℝ}
    (hkorn_ineq : ∀ v : SobolevH10Vec Ω,
      ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤
        C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖)
    (η_tan : SobolevH10Vec Ω) (u₁ : W1p0 volume Ω 2)
    (d : Fin 2 → W1p0 volume Ω 2) (φ : SobolevH10Vec Ω)
    (hφ_def : ∀ β : Fin 2, φ β = d β -
      ∑ σ : Fin 2,
        c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β) (η_tan σ))
    (hφ_val : ∀ β : Fin 2, W1p.value (φ β : W1p volume Ω 2) =
      w1pPartialDerivL β (u₁ : W1p volume Ω 2) -
        ∑ σ : Fin 2, continuousOnClosureMulL hb (hb_mix σ β)
          (W1p.value (η_tan σ : W1p volume Ω 2)))
    (hγ_w1p : ∀ α β : Fin 2,
      covariantDeriv2D hb θ hΓ η_tan α β -
        continuousOnClosureMulL hb (hb_cov α β) (W1p.value (u₁ : W1p volume Ω 2)) = 0)
    (hρ_w1p : ∀ α β : Fin 2,
      covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α = 0) :
    η_tan = 0 ∧ ∀ β : Fin 2, d β = 0 := by
  have hφ_zero : φ = 0 := by
    have hsum := hkorn_ineq φ
    have h0 : ∑ α : Fin 2, ∑ β : Fin 2,
        ‖covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α‖ = 0 := by
      refine Finset.sum_eq_zero fun α _ ↦ Finset.sum_eq_zero fun β _ ↦ ?_
      rw [hρ_w1p α β, norm_zero]
    rw [h0, mul_zero] at hsum
    refine PiLp.ext fun α ↦ Subtype.ext (norm_eq_zero.mp ?_)
    exact le_antisymm ((Finset.single_le_sum (fun i _ ↦ norm_nonneg (φ i : W1p volume Ω 2))
      (Finset.mem_univ α)).trans hsum) (norm_nonneg _)
  obtain ⟨heq00, heq11, heq01, heq_rot⟩ :=
    shellStrainBending_ker_eqs_w1p0 hb hΓ hb_cov hb_mix η_tan u₁ φ hφ_zero hφ_val hγ_w1p
  have htan_zero := shellStrainBending_ker_tan_eq_zero hb hV hclV hθ hnc hΓ hb_cov hb_mix
    η_tan u₁ heq00 heq11 heq01 heq_rot
  refine ⟨htan_zero, fun β ↦ sub_eq_zero.mp ?_⟩
  have h1 := (hφ_def β).symm.trans (congrFun (congrArg WithLp.ofLp hφ_zero) β)
  have h0 : (∑ σ : Fin 2, c1OnNeighMulW1p0L hb hV hclV
      (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β) (η_tan σ)) = 0 := by
    rw [htan_zero]; simp
  exact (congrArg (d β - ·) h0).symm.trans h1

private lemma shellStrainBending_ker_eq_bot (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    (hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)))
    {C_S C_w : ℝ}
    (hkorn_ineq : ∀ v : SobolevH10Vec Ω,
      ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤
        C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖)
    (hwkp : ∀ u : Wkp0 volume Ω 2 2,
      ‖(u : Wkp volume Ω 2 2)‖ ≤ C_w * ∑ α : Fin 2, ‖(wkp0SecondToW1p0L α u : W1p volume Ω 2)‖)
    (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2)
    (hγ : ∀ α β : Fin 2, shellLinearMembraneStrain hb θ hΓ hb_cov η.1 η.2 α β = 0)
    (hρ : ∀ α β : Fin 2, shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η.1 η.2 α β = 0) :
    η = 0 := by
  obtain ⟨htan_zero, hw_zero⟩ := shellStrainBending_ker_eq_bot_w1p0 hb hV hclV hθ hnc hΓ hb_cov
    hb_mix hkorn_ineq η.1 (wkp0ToW1p0 η.2) (fun β ↦ wkp0SecondToW1p0L β η.2)
    (shellNormalRotW1p0 hb hV hclV hθ hnc η.1 η.2) (fun _ ↦ rfl)
    (fun β ↦ (value_shellNormalRotW1p0 hb hV hclV hθ hnc η.1 η.2 β).trans
      (congrArg (· - ∑ σ : Fin 2, continuousOnClosureMulL hb (hb_mix σ β)
        (W1p.value (η.1 σ : W1p volume Ω 2))) (w1pPartialDerivL_wkp_lowerOrder_one_eq β η.2)))
    (fun α β ↦ (congrArg (covariantDeriv2D hb θ hΓ η.1 α β -
        continuousOnClosureMulL hb (hb_cov α β) ·) (wkp_value_two_eq_wkp0ToW1p0 η.2)).symm.trans
      (hγ α β))
    (fun α β ↦
      ((two_smul_shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η.1 η.2 α β).symm).trans
        ((congrArg ((2 : ℝ) • ·) (hρ α β)).trans (smul_zero (2 : ℝ))))
  have hnorm0 : ‖(η.2 : Wkp volume Ω 2 2)‖ = 0 := by
    have hle := hwkp η.2
    simp only [hw_zero, Submodule.coe_zero, norm_zero, Finset.sum_const_zero, mul_zero] at hle
    exact le_antisymm hle (norm_nonneg _)
  exact Prod.ext htan_zero (Subtype.ext
    (p := fun w : Wkp volume Ω 2 2 ↦ w ∈ (wkp0Submodule volume Ω 2 2).toSubmodule)
    (norm_eq_zero.mp hnorm0))

private lemma fin2_double_sum_eq (f : Fin 2 → Fin 2 → ℝ) :
    ∑ α : Fin 2, ∑ β : Fin 2, f α β = f 0 0 + f 0 1 + (f 1 0 + f 1 1) := by
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]

private lemma sub_add_sub_add_add {G : Type*} [AddCommGroup G] (a b c d : G) :
    a + c = (a - b) + (c - d) + (b + d) := by abel

private lemma shellStrainBending_rot_norm_le (hb : IsBounded (Ω : Set ℝ²))
    {θ : ℝ² → ℝ³}
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    {C_S B : ℝ} (hC_S : 0 < C_S)
    (hkorn : ∀ v : SobolevH10Vec Ω,
      ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤
        C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖)
    (φ : SobolevH10Vec Ω)
    (hB : ∀ α β : Fin 2,
      ‖covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α‖ ≤ 2 * B) :
    ∑ α : Fin 2, ‖(φ α : W1p volume Ω 2)‖ ≤ 8 * C_S * B := by
  have hsum : ∑ α : Fin 2, ∑ β : Fin 2,
      ‖covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α‖ ≤ 8 * B := by
    refine (fin2_double_sum_eq _).trans_le ?_
    linarith only [hB 0 0, hB 0 1, hB 1 0, hB 1 1]
  exact (hkorn φ).trans ((mul_le_mul_of_nonneg_left hsum hC_S.le).trans (le_of_eq (by ring)))

private lemma shellStrainBending_tan_norm_le (hb : IsBounded (Ω : Set ℝ²))
    {θ : ℝ² → ℝ³}
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    {C_S B K : ℝ} (hC_S : 0 < C_S)
    (hkorn : ∀ v : SobolevH10Vec Ω,
      ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤
        C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖)
    (η_tan : SobolevH10Vec Ω) (w_val : Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
    (hK : ‖w_val‖ ≤ K)
    (hB : ∀ α β : Fin 2,
      ‖covariantDeriv2D hb θ hΓ η_tan α β - continuousOnClosureMulL hb (hb_cov α β) w_val‖ ≤ B) :
    ∑ α : Fin 2, ‖(η_tan α : W1p volume Ω 2)‖ ≤
      8 * C_S * B +
        2 * C_S * (∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hb_cov α β)‖) * K := by
  let Mb : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hb_cov α β)‖
  have hsum : ∑ α : Fin 2, ∑ β : Fin 2,
      ‖covariantDeriv2D hb θ hΓ η_tan α β + covariantDeriv2D hb θ hΓ η_tan β α‖ ≤
      8 * B + 2 * Mb * K := by
    have hterm (α β : Fin 2) :
        ‖covariantDeriv2D hb θ hΓ η_tan α β + covariantDeriv2D hb θ hΓ η_tan β α‖ ≤
          2 * B +
            (‖continuousOnClosureMulL hb (hb_cov α β)‖ +
              ‖continuousOnClosureMulL hb (hb_cov β α)‖) * K := by
      have hid : covariantDeriv2D hb θ hΓ η_tan α β + covariantDeriv2D hb θ hΓ η_tan β α =
          (covariantDeriv2D hb θ hΓ η_tan α β - continuousOnClosureMulL hb (hb_cov α β) w_val) +
            (covariantDeriv2D hb θ hΓ η_tan β α - continuousOnClosureMulL hb (hb_cov β α) w_val) +
            (continuousOnClosureMulL hb (hb_cov α β) w_val +
              continuousOnClosureMulL hb (hb_cov β α) w_val) :=
        sub_add_sub_add_add _ _ _ _
      have h3 : ‖continuousOnClosureMulL hb (hb_cov α β) w_val‖ ≤
          ‖continuousOnClosureMulL hb (hb_cov α β)‖ * K :=
        ((continuousOnClosureMulL hb (hb_cov α β)).le_opNorm w_val).trans
          (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
      have h4 : ‖continuousOnClosureMulL hb (hb_cov β α) w_val‖ ≤
          ‖continuousOnClosureMulL hb (hb_cov β α)‖ * K :=
        ((continuousOnClosureMulL hb (hb_cov β α)).le_opNorm w_val).trans
          (mul_le_mul_of_nonneg_left hK (norm_nonneg _))
      have ht0 := congrArg norm hid
      have ht1 := norm_add_le
        ((covariantDeriv2D hb θ hΓ η_tan α β - continuousOnClosureMulL hb (hb_cov α β) w_val) +
          (covariantDeriv2D hb θ hΓ η_tan β α - continuousOnClosureMulL hb (hb_cov β α) w_val))
        (continuousOnClosureMulL hb (hb_cov α β) w_val +
          continuousOnClosureMulL hb (hb_cov β α) w_val)
      have ht2 := norm_add_le
        (covariantDeriv2D hb θ hΓ η_tan α β - continuousOnClosureMulL hb (hb_cov α β) w_val)
        (covariantDeriv2D hb θ hΓ η_tan β α - continuousOnClosureMulL hb (hb_cov β α) w_val)
      have ht3 := norm_add_le
        (continuousOnClosureMulL hb (hb_cov α β) w_val)
        (continuousOnClosureMulL hb (hb_cov β α) w_val)
      linarith only [ht0, ht1, ht2, ht3, hB α β, hB β α, h3, h4]
    have hMb_sum : ∑ α : Fin 2, ∑ β : Fin 2,
        (‖continuousOnClosureMulL hb (hb_cov α β)‖ +
          ‖continuousOnClosureMulL hb (hb_cov β α)‖) = 2 * Mb := by
      dsimp only [Mb]; rw [fin2_double_sum_eq, fin2_double_sum_eq]; ring
    calc ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ η_tan α β + covariantDeriv2D hb θ hΓ η_tan β α‖
        ≤ ∑ α : Fin 2, ∑ β : Fin 2,
            (2 * B +
              (‖continuousOnClosureMulL hb (hb_cov α β)‖ +
                ‖continuousOnClosureMulL hb (hb_cov β α)‖) * K) :=
          Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦ hterm α β
      _ = 8 * B +
            (∑ α : Fin 2, ∑ β : Fin 2,
              (‖continuousOnClosureMulL hb (hb_cov α β)‖ +
                ‖continuousOnClosureMulL hb (hb_cov β α)‖)) * K := by
          have hlin (t k : ℝ) (f : Fin 2 → Fin 2 → ℝ) :
              (∑ α : Fin 2, ∑ β : Fin 2, (2 * t + f α β * k)) =
                8 * t + (∑ α : Fin 2, ∑ β : Fin 2, f α β) * k := by
            rw [fin2_double_sum_eq, fin2_double_sum_eq]; ring
          exact hlin B K _
      _ = 8 * B + 2 * Mb * K := congrArg (fun s : ℝ ↦ 8 * B + s * K) hMb_sum
  calc ∑ α : Fin 2, ‖(η_tan α : W1p volume Ω 2)‖
      ≤ C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ η_tan α β + covariantDeriv2D hb θ hΓ η_tan β α‖ := hkorn η_tan
    _ ≤ C_S * (8 * B + 2 * Mb * K) := mul_le_mul_of_nonneg_left hsum hC_S.le
    _ = 8 * C_S * B + 2 * C_S * Mb * K := by ring

private lemma shellStrainBending_deriv_sum_le (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (η_tan φ : SobolevH10Vec Ω) (d : Fin 2 → W1p0 volume Ω 2)
    (hd : ∀ β : Fin 2, d β = φ β +
      ∑ σ : Fin 2,
        c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β) (η_tan σ)) :
    ∑ β : Fin 2, ‖(d β : W1p volume Ω 2)‖ ≤
      (∑ β : Fin 2, ‖(φ β : W1p volume Ω 2)‖) +
        (∑ α : Fin 2, ∑ β : Fin 2,
          ‖c1OnNeighMulW1p0L hb hV hclV
            (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β)‖) *
          ∑ σ : Fin 2, ‖(η_tan σ : W1p volume Ω 2)‖ := by
  let Mmix : ℝ := ∑ α : Fin 2, ∑ β : Fin 2,
    ‖c1OnNeighMulW1p0L hb hV hclV (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β)‖
  have hβ (β : Fin 2) : ‖(d β : W1p volume Ω 2)‖ ≤
      ‖(φ β : W1p volume Ω 2)‖ +
        (∑ σ : Fin 2,
          ‖c1OnNeighMulW1p0L hb hV hclV
            (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)‖) *
          ∑ σ : Fin 2, ‖(η_tan σ : W1p volume Ω 2)‖ := by
    have hid_coe : (d β : W1p volume Ω 2) =
        (φ β : W1p volume Ω 2) +
          ∑ σ : Fin 2,
            (c1OnNeighMulW1p0L hb hV hclV
              (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)
              (η_tan σ) : W1p volume Ω 2) := by
      have hsum_coe : ((∑ σ : Fin 2,
          c1OnNeighMulW1p0L hb hV hclV
            (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β) (η_tan σ) :
          W1p0 volume Ω 2) : W1p volume Ω 2) =
          ∑ σ : Fin 2,
            (c1OnNeighMulW1p0L hb hV hclV
              (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)
              (η_tan σ) : W1p volume Ω 2) := by
        conv_lhs => rw [Fin.sum_univ_two]
        conv_rhs => rw [Fin.sum_univ_two]
        exact Submodule.coe_add _ _
      exact (congrArg Subtype.val (hd β)).trans
        ((Submodule.coe_add (φ β) _).trans (congrArg ((φ β : W1p volume Ω 2) + ·) hsum_coe))
    rw [hid_coe]
    have hsum_op : ‖∑ σ : Fin 2,
        (c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)
          (η_tan σ) : W1p volume Ω 2)‖ ≤
        (∑ σ : Fin 2,
          ‖c1OnNeighMulW1p0L hb hV hclV
            (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)‖) *
          ∑ σ : Fin 2, ‖(η_tan σ : W1p volume Ω 2)‖ := by
      refine (norm_sum_le _ _).trans ?_
      conv_rhs => rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun σ _ ↦ ?_
      have hle1 : ‖(c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)
          (η_tan σ) : W1p volume Ω 2)‖ ≤
          ‖c1OnNeighMulW1p0L hb hV hclV
            (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)‖ *
            ‖(η_tan σ : W1p volume Ω 2)‖ :=
        (c1OnNeighMulW1p0L hb hV hclV _).le_opNorm (η_tan σ)
      exact hle1.trans (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun i _ ↦ norm_nonneg (η_tan i : W1p volume Ω 2))
          (Finset.mem_univ σ))
        (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add le_rfl hsum_op)
  have hMmix_eq : ∑ β : Fin 2, ∑ σ : Fin 2,
      ‖c1OnNeighMulW1p0L hb hV hclV
        (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)‖ = Mmix :=
    Finset.sum_comm
  calc ∑ β : Fin 2, ‖(d β : W1p volume Ω 2)‖
      ≤ ∑ β : Fin 2, (‖(φ β : W1p volume Ω 2)‖ +
          (∑ σ : Fin 2,
            ‖c1OnNeighMulW1p0L hb hV hclV
              (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc σ β)‖) *
            ∑ σ : Fin 2, ‖(η_tan σ : W1p volume Ω 2)‖) :=
        Finset.sum_le_sum fun β _ ↦ hβ β
    _ = (∑ β : Fin 2, ‖(φ β : W1p volume Ω 2)‖) +
          Mmix * ∑ σ : Fin 2, ‖(η_tan σ : W1p volume Ω 2)‖ := by
        conv_lhs => rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        exact congrArg ((∑ β : Fin 2, ‖(φ β : W1p volume Ω 2)‖) + · *
          ∑ σ : Fin 2, ‖(η_tan σ : W1p volume Ω 2)‖) hMmix_eq

private lemma shellStrainBending_compact_estimate (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0)
    (hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)))
    (hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)))
    {C_S C_w : ℝ} (hC_S : 0 < C_S) (hC_w : 0 < C_w)
    (hkorn : ∀ v : SobolevH10Vec Ω,
      ∑ α : Fin 2, ‖(v α : W1p volume Ω 2)‖ ≤
        C_S * ∑ α : Fin 2, ∑ β : Fin 2,
          ‖covariantDeriv2D hb θ hΓ v α β + covariantDeriv2D hb θ hΓ v β α‖)
    (hwkp : ∀ u : Wkp0 volume Ω 2 2,
      ‖(u : Wkp volume Ω 2 2)‖ ≤ C_w * ∑ α : Fin 2, ‖(wkp0SecondToW1p0L α u : W1p volume Ω 2)‖)
    (T : (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ]
      ((Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) ×
        (Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))))
    (hT1 : ∀ (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) (α β : Fin 2),
      (T η).1 (α, β) = shellLinearMembraneStrain hb θ hΓ hb_cov η.1 η.2 α β)
    (hT2 : ∀ (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) (α β : Fin 2),
      (T η).2 (α, β) = shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η.1 η.2 α β)
    (K₀ : (SobolevH10Vec Ω × Wkp0 volume Ω 2 2) →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
    (hK₀ : ∀ η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2,
      K₀ η = Wkp.value 2 (η.2 : Wkp volume Ω 2 2))
    (C₁ C₂ : ℝ)
    (hC₁_eq : C₁ = 8 * C_S + C_w * (8 * C_S +
      (∑ α : Fin 2, ∑ β : Fin 2,
        ‖c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β)‖) *
        (8 * C_S)))
    (hC₂_eq : C₂ = 2 * C_S * (∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hb_cov α β)‖) +
      C_w * (∑ α : Fin 2, ∑ β : Fin 2,
        ‖c1OnNeighMulW1p0L hb hV hclV
          (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β)‖) *
        (2 * C_S * (∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hb_cov α β)‖)) + 1)
    (η : SobolevH10Vec Ω × Wkp0 volume Ω 2 2) :
    ‖η‖ ≤ C₁ * ‖T η‖ + ‖(C₂ • K₀) η‖ := by
  let Mb : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hb_cov α β)‖
  let Mmix : ℝ := ∑ α : Fin 2, ∑ β : Fin 2,
    ‖c1OnNeighMulW1p0L hb hV hclV (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β)‖
  let C_tan : ℝ := 8 * C_S
  let C_Ktan : ℝ := 2 * C_S * Mb
  let C_norm : ℝ := C_w * (8 * C_S + Mmix * C_tan)
  let C_Knorm : ℝ := C_w * Mmix * C_Ktan
  have hK_nn : 0 ≤ ‖K₀ η‖ := norm_nonneg _
  let φ : SobolevH10Vec Ω := shellNormalRotW1p0 hb hV hclV hθ hnc η.1 η.2
  have hφ_le : ∑ α : Fin 2, ‖(φ α : W1p volume Ω 2)‖ ≤ 8 * C_S * ‖T η‖ :=
    shellStrainBending_rot_norm_le hb hΓ hC_S hkorn φ fun α β ↦ by
      have h1 : covariantDeriv2D hb θ hΓ φ α β + covariantDeriv2D hb θ hΓ φ β α =
          (2 : ℝ) • (T η).2 (α, β) :=
        (two_smul_shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η.1 η.2 α β).symm.trans
          (congrArg ((2 : ℝ) • ·) (hT2 η α β).symm)
      have h2 : ‖(2 : ℝ) • (T η).2 (α, β)‖ = 2 * ‖(T η).2 (α, β)‖ :=
        (norm_smul (2 : ℝ) ((T η).2 (α, β))).trans
          (congrArg (· * _) (Real.norm_of_nonneg (by norm_num)))
      exact ((congrArg norm h1).trans h2).trans_le
        (mul_le_mul_of_nonneg_left
          ((norm_le_pi_norm (T η).2 (α, β)).trans (le_max_right _ _)) (by norm_num))
  have htan_le : ∑ α : Fin 2, ‖(η.1 α : W1p volume Ω 2)‖ ≤
      C_tan * ‖T η‖ + C_Ktan * ‖K₀ η‖ := by
    refine (shellStrainBending_tan_norm_le hb hΓ hb_cov (B := ‖T η‖) hC_S hkorn η.1
      (Wkp.value 2 (η.2 : Wkp volume Ω 2 2))
      (le_of_eq (congrArg norm (hK₀ η).symm)) fun α β ↦ ?_).trans_eq ?_
    · exact ((congrArg norm (shellLinearMembraneStrain_def hb θ hΓ hb_cov η.1 η.2 α β).symm).trans
        (congrArg norm (hT1 η α β).symm)).trans_le
        ((norm_le_pi_norm (T η).1 (α, β)).trans (le_max_left _ _))
    · dsimp only [C_tan, C_Ktan, Mb]
  have hη3_le : ‖(η.2 : Wkp volume Ω 2 2)‖ ≤ C_norm * ‖T η‖ + C_Knorm * ‖K₀ η‖ := by
    have hw_sum := shellStrainBending_deriv_sum_le hb hV hclV hθ hnc η.1 φ
      (fun β ↦ wkp0SecondToW1p0L β η.2)
      (fun β ↦ (sub_add_cancel _ _).symm)
    calc ‖(η.2 : Wkp volume Ω 2 2)‖
        ≤ C_w * ∑ β : Fin 2, ‖(wkp0SecondToW1p0L β η.2 : W1p volume Ω 2)‖ := hwkp η.2
      _ ≤ C_w * ((∑ β : Fin 2, ‖(φ β : W1p volume Ω 2)‖) +
            Mmix * ∑ σ : Fin 2, ‖(η.1 σ : W1p volume Ω 2)‖) :=
          mul_le_mul_of_nonneg_left hw_sum hC_w.le
      _ ≤ C_w * (8 * C_S * ‖T η‖ + Mmix * (C_tan * ‖T η‖ + C_Ktan * ‖K₀ η‖)) := by
          have hMmix_nonneg : 0 ≤ Mmix :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          exact mul_le_mul_of_nonneg_left
            (add_le_add hφ_le (mul_le_mul_of_nonneg_left htan_le hMmix_nonneg)) hC_w.le
      _ = C_norm * ‖T η‖ + C_Knorm * ‖K₀ η‖ := by dsimp only [C_norm, C_Knorm]; ring
  have hC₂_pos : 0 < C₂ := by
    have hMb_nn : 0 ≤ Mb := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hMmix_nn : 0 ≤ Mmix :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hC_Ktan_nn : 0 ≤ C_Ktan := by positivity
    have hC_Knorm_nn : 0 ≤ C_Knorm := by positivity
    dsimp only [C_Ktan, C_Knorm, Mb, Mmix] at hC_Ktan_nn hC_Knorm_nn; linarith
  have hsum2 : (∑ α : Fin 2, ‖(η.1 α : W1p volume Ω 2)‖) =
      ‖(η.1 0 : W1p volume Ω 2)‖ + ‖(η.1 1 : W1p volume Ω 2)‖ :=
    Fin.sum_univ_two fun α : Fin 2 ↦ ‖(η.1 α : W1p volume Ω 2)‖
  have hη1_norm : ‖η.1‖ ≤ ∑ α : Fin 2, ‖(η.1 α : W1p volume Ω 2)‖ :=
    (piLp2_fin2_norm_le_sum η.1).trans hsum2.ge
  have hprod_le : ‖η‖ ≤
      (∑ α : Fin 2, ‖(η.1 α : W1p volume Ω 2)‖) + ‖(η.2 : Wkp volume Ω 2 2)‖ :=
    (Prod.norm_def η).trans_le
      (max_le (hη1_norm.trans (le_add_of_nonneg_right (norm_nonneg _)))
        (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  have hK_smul : ‖(C₂ • K₀) η‖ = C₂ * ‖K₀ η‖ :=
    (congrArg norm (congrFun (FunLike.coe_smul C₂ K₀) η)).trans
      ((norm_smul C₂ (K₀ η)).trans (congrArg (· * ‖K₀ η‖) (Real.norm_of_nonneg hC₂_pos.le)))
  have hC₁_mb : C₁ = C_tan + C_norm := by dsimp only [C_tan, C_norm, Mmix]; exact hC₁_eq
  have hC₂_mb : C₂ = C_Ktan + C_Knorm + 1 := by
    dsimp only [C_Ktan, C_Knorm, Mb, Mmix]; exact hC₂_eq
  clear_value Mb Mmix C_tan C_Ktan C_norm C_Knorm
  have hsum_real : ‖η‖ ≤ C₁ * ‖T η‖ + C₂ * ‖K₀ η‖ := by
    rw [hC₁_mb, hC₂_mb]; linarith only [hprod_le, htan_le, hη3_le, hK_nn]
  exact hsum_real.trans_eq (congrArg (C₁ * ‖T η‖ + ·) hK_smul.symm)

attribute [local instance] W1p0.instInnerProductSpace

/-- **Coercivity of the linear shell strain--bending seminorm** on
`(W^{1,2}_0(Ω))^2 × W^{2,2}_0(Ω)` (Destuynder--Nédélec, *Math. Meth. Appl. Sci.* 5 (1983), p. 75):
for a bounded open set `Ω ⊂ ℝ²` and a `C³` immersion `θ : V → ℝ³` on an open neighborhood `V`
of `closure Ω`, there exists `C > 0` such that for every
`η = (η_tan, η₃) ∈ SobolevH10Vec Ω × Wkp0 volume Ω 2 2`,
`∑ α, ‖(η_tan α : W1p volume Ω 2)‖ + ‖(η₃ : Wkp volume Ω 2 2)‖ ≤
  C * ∑ α, ∑ β, (‖γ_{αβ}(η)‖_{L²(Ω)} + ‖ρ^{BS}_{αβ}(η)‖_{L²(Ω)})`. -/
theorem shellStrainBendingNorm_coercive (hb : IsBounded (Ω : Set ℝ²))
    {V : Set ℝ²} (hV : IsOpen V) (hclV : closure (Ω : Set ℝ²) ⊆ V)
    {θ : ℝ² → ℝ³} (hθ : ContDiffOn ℝ 3 θ V) (hnc : ∀ p ∈ V, normalCross θ p ≠ 0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (η_tan : SobolevH10Vec Ω) (η₃ : Wkp0 volume Ω 2 2),
        (∑ α : Fin 2, ‖(η_tan α : W1p volume Ω 2)‖) + ‖(η₃ : Wkp volume Ω 2 2)‖ ≤
          C * ∑ α : Fin 2, ∑ β : Fin 2,
            (‖shellLinearMembraneStrain hb θ
                (fun σ α β ↦
                  (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc σ α β).continuousOn.mono
                    hclV)
                (fun α β ↦
                  (contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc α β).continuousOn.mono
                    hclV)
                η_tan η₃ α β‖ +
              ‖shellModifiedBendingStrain hb hV hclV hθ hnc
                (fun σ α β ↦
                  (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc σ α β).continuousOn.mono
                    hclV)
                η_tan η₃ α β‖) := by
  let hΓ : ∀ σ α β : Fin 2,
      ContinuousOn (fun p ↦ christoffelSecond θ p σ α β) (closure (Ω : Set ℝ²)) :=
    fun σ α β ↦ (contDiffOn_christoffelSecond_of_contDiffOn hV hθ hnc σ α β).continuousOn.mono hclV
  let hb_cov : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ secondFundFormMat θ p α β) (closure (Ω : Set ℝ²)) :=
    fun α β ↦ (contDiffOn_secondFundForm_of_contDiffOn hV hθ hnc α β).continuousOn.mono hclV
  let hb_mix : ∀ α β : Fin 2,
      ContinuousOn (fun p ↦ mixedSecondFundForm θ p α β) (closure (Ω : Set ℝ²)) :=
    fun α β ↦ (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β).continuousOn.mono hclV
  let X := SobolevH10Vec Ω × Wkp0 volume Ω 2 2
  let Y := (Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²))) ×
    (Fin 2 × Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)))
  let T : X →L[ℝ] Y :=
    ContinuousLinearMap.prod
      (ContinuousLinearMap.pi fun p : Fin 2 × Fin 2 ↦
        shellLinearMembraneStrainL hb θ hΓ hb_cov p.1 p.2)
      (ContinuousLinearMap.pi fun p : Fin 2 × Fin 2 ↦
        shellModifiedBendingStrainL hb hV hclV hθ hnc hΓ p.1 p.2)
  let low0 : X →L[ℝ] W1p0 volume Ω 2 :=
    ((Wkp.lowerOrderL 1).comp
      ((wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL.comp
        (ContinuousLinearMap.snd ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)))).codRestrict
      (w1p0Submodule volume Ω 2).toSubmodule fun η ↦ by
        have h1 : ((Wkp.lowerOrderL 1).comp
            ((wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL.comp
              (ContinuousLinearMap.snd ℝ (SobolevH10Vec Ω) (Wkp0 volume Ω 2 2)))) η =
            Wkp.lowerOrder 1 (η.2 : Wkp volume Ω 2 2) :=
          Wkp.lowerOrderL_apply 1 (η.2 : Wkp volume Ω 2 2)
        rw [h1]
        exact lowerOrder_mem_w1p0Submodule _ η.2.property
  let K₀ : X →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ²)) :=
    (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp low0
  have hK₀ : IsCompactOperator K₀ :=
    (W1p0.isCompactOperator_valueL (by simp) hb).comp_clm low0
  obtain ⟨C_S, hC_S, hkorn⟩ := riemannianKorn_H10 hb hV hclV hθ hnc hΓ
  obtain ⟨C_w, hC_w, hwkp⟩ := norm_wkp0_two_le_sum_wkp0SecondToW1p0L (Ω := Ω) hb
  -- Kernel triviality `T.ker = ⊥` via `shellStrainBending_ker_eq_bot`.
  have hT_ker : T.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro η hη
    rw [LinearMap.mem_ker] at hη
    have hη' : T η = 0 := hη
    exact shellStrainBending_ker_eq_bot hb hV hclV hθ hnc hΓ hb_cov hb_mix
      hkorn hwkp η
      (fun α β ↦ (shellLinearMembraneStrainL_apply hb θ hΓ hb_cov α β η).symm.trans
        (congrFun (congrArg Prod.fst hη') (α, β)))
      (fun α β ↦ (shellModifiedBendingStrainL_apply hb hV hclV hθ hnc hΓ α β η).symm.trans
        (congrFun (congrArg Prod.snd hη') (α, β)))
  -- Compact-error estimate `‖η‖ ≤ C₁ * ‖T η‖ + ‖(C₂ • K₀) η‖`.
  let Mb : ℝ := ∑ α : Fin 2, ∑ β : Fin 2, ‖continuousOnClosureMulL hb (hb_cov α β)‖
  let Mmix : ℝ := ∑ α : Fin 2, ∑ β : Fin 2,
    ‖c1OnNeighMulW1p0L hb hV hclV (contDiffOn_mixedSecondFundForm_of_contDiffOn hV hθ hnc α β)‖
  let C_tan : ℝ := 8 * C_S
  let C_Ktan : ℝ := 2 * C_S * Mb
  let C_norm : ℝ := C_w * (8 * C_S + Mmix * C_tan)
  let C_Knorm : ℝ := C_w * Mmix * C_Ktan
  let C₁ : ℝ := C_tan + C_norm
  let C₂ : ℝ := C_Ktan + C_Knorm + 1
  have : CompleteSpace (Wkp0 volume Ω 2 2) :=
    (wkp0Submodule volume Ω 2 2).isClosed.completeSpace_coe
  obtain ⟨c, hc_pos, hc⟩ :=
    T.exists_pos_mul_norm_le_of_compact_estimate (hK₀.smul C₂)
      (shellStrainBending_compact_estimate hb hV hclV hθ hnc hΓ hb_cov hC_S hC_w
        hkorn hwkp T
        (fun η α β ↦ shellLinearMembraneStrainL_apply hb θ hΓ hb_cov α β η)
        (fun η α β ↦ shellModifiedBendingStrainL_apply hb hV hclV hθ hnc hΓ α β η)
        K₀ (fun η ↦ (W1p0.valueL_apply (low0 η)).trans
          ((congrArg W1p.value (Wkp.lowerOrderL_apply 1 (η.2 : Wkp volume Ω 2 2))).trans
            (wkp_value_two_eq_wkp0ToW1p0 η.2).symm))
        C₁ C₂ rfl rfl)
      isClosed_univ (disjoint_top.mpr hT_ker)
  refine ⟨3 / c, by positivity, fun η_tan η₃ ↦ ?_⟩
  let η : X := (η_tan, η₃)
  let S : ℝ := ∑ a : Fin 2, ∑ b : Fin 2,
    (‖shellLinearMembraneStrain hb θ hΓ hb_cov η_tan η₃ a b‖ +
      ‖shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η_tan η₃ a b‖)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum_3 : (∑ α : Fin 2, ‖(η_tan α : W1p volume Ω 2)‖) + ‖(η₃ : Wkp volume Ω 2 2)‖ ≤
      3 * ‖η‖ := by
    rw [Fin.sum_univ_two, show (3 : ℝ) * ‖η‖ = (‖η‖ + ‖η‖) + ‖η‖ by ring]
    exact add_le_add (add_le_add ((PiLp.norm_apply_le η_tan 0).trans (le_max_left ‖η_tan‖ ‖η₃‖))
      ((PiLp.norm_apply_le η_tan 1).trans (le_max_left ‖η_tan‖ ‖η₃‖))) (le_max_right ‖η_tan‖ ‖η₃‖)
  have h_eta_le : ‖η‖ ≤ (1 / c) * ‖T η‖ := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc_pos, mul_comm]; exact hc η trivial
  have hT_le : ‖T η‖ ≤ S := by
    have h_elem (α β : Fin 2) :
        ‖shellLinearMembraneStrain hb θ hΓ hb_cov η_tan η₃ α β‖ +
          ‖shellModifiedBendingStrain hb hV hclV hθ hnc hΓ η_tan η₃ α β‖ ≤ S :=
      (Finset.single_le_sum (fun b _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ β)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦
          add_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ α))
    rw [Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg hS_nn).mpr fun p ↦ ?_,
      (pi_norm_le_iff_of_nonneg hS_nn).mpr fun p ↦ ?_⟩
    · exact (congrArg norm (shellLinearMembraneStrainL_apply hb θ hΓ hb_cov p.1 p.2 η)).trans_le
        ((le_add_of_nonneg_right (norm_nonneg _)).trans (h_elem p.1 p.2))
    · have hm := shellModifiedBendingStrainL_apply hb hV hclV hθ hnc hΓ p.1 p.2 η
      exact (congrArg norm hm).trans_le
        ((le_add_of_nonneg_left (norm_nonneg _)).trans (h_elem p.1 p.2))
  calc (∑ α : Fin 2, ‖(η_tan α : W1p volume Ω 2)‖) + ‖(η₃ : Wkp volume Ω 2 2)‖
      ≤ 3 * ‖η‖ := hsum_3
    _ ≤ 3 * ((1 / c) * ‖T η‖) := mul_le_mul_of_nonneg_left h_eta_le (by norm_num)
    _ = (3 / c) * ‖T η‖ := by ring
    _ ≤ (3 / c) * S := mul_le_mul_of_nonneg_left hT_le (by positivity)
end ShellOperators
end ParametricSurface
end
