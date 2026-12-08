/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.MongeAmpere
public import TauCeti.Analysis.Complex.LeviForm

import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.LocalExactness
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Symplectic.Manifold.Volume

/-!
# Local `i∂∂̄`-Lemma on Complex Manifolds

This module establishes the chart identity linking `realIDelDelBar` to `leviForm`
(`TauCeti.realIDelDelBar_inChartAt_eval`, `TauCeti.realIDelDelBar_inChartAt_eval_I`) and the local
`i∂∂̄`-lemma (`TauCeti.SmoothTwoForm.IsKahler.exists_local_kahlerPotential`) producing a smooth
local Kähler potential around any point of a finite-dimensional complex manifold.
-/

public section
noncomputable section

open Metric Set Filter Bundle Manifold
open scoped ContDiff Manifold NNReal RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

section LocalDDbarLemma

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- In any holomorphic preferred chart at `x₀`, the coordinate expression of `realHalfDC E φ` on
the chart target is `z ↦ (v ↦ -(1/2) * D(φ ∘ e⁻¹)(z)(I • v))`. -/
private lemma realHalfDC_inChartAt_apply (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) (v : E) :
    RoughForm.inChartAt (realHalfDC E φ).1 x₀ z ![v] =
      -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z (Complex.I • v) := by
  rw [RoughForm.inChartAt_apply]
  have hv : (fun i : Fin 1 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
      (range 𝓘(ℝ, E)) z (![v] i)) =
      ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v] := by
    ext i; fin_cases i; rfl
  rw [hv, realHalfDC_apply]
  congr 1
  set w : E := mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z v
  have hJ : SmoothAlmostComplexStructure.ofComplexManifold E M ((extChartAt 𝓘(ℝ, E) x₀).symm z) w =
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z
        (Complex.I • v) := by
    have h1 : SmoothAlmostComplexStructure.ofComplexManifold E M
        ((extChartAt 𝓘(ℝ, E) x₀).symm z) w = Complex.I • w :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ w
    have hsmul := mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hz Complex.I v
    exact h1.trans hsmul.symm
  rw [hJ]
  have hsymm_open : (extChartAt 𝓘(ℝ, E) x₀).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target x₀).mem_nhds hz
  have hsymm_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z :=
    (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x₀ z hz).mdifferentiableWithinAt
      (by simp) |>.mdifferentiableAt hsymm_open
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) φ ((extChartAt 𝓘(ℝ, E) x₀).symm z) :=
    φ.contMDiff.mdifferentiable (by simp) _
  have hcomp := mfderiv_comp z hφ_mdiff hsymm_mdiff
  have hmf : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm z := by
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ]
  rw [hmf]
  have hcomp_v := congrArg
    (fun L : TangentSpace 𝓘(ℝ, E) z →L[ℝ] TangentSpace 𝓘(ℝ, ℝ)
        (φ ((extChartAt 𝓘(ℝ, E) x₀).symm z)) ↦ L (Complex.I • v)) hcomp
  rw [mfderiv_eq_fderiv] at hcomp_v
  exact hcomp_v.symm

/-- In any holomorphic preferred chart at `x₀`, the coordinate expression of `realIDelDelBar E φ`
evaluates on `![v, w]` to `2 * (leviForm (φ ∘ e⁻¹) z v w).im`. -/
theorem realIDelDelBar_inChartAt_eval (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (v w : E) :
    RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ z ![v, w] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v w).im := by
  have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    have htop : (∞ : WithTop ℕ∞) + 1 = ∞ := by simp
    rw [htop]
    infer_instance
  have hzR : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hz
  have hopen : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hz_int : z ∈ interior (extChartAt 𝓘(ℝ, E) x₀).target := by
    rwa [hopen.interior_eq]
  have hΘ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt (realHalfDC E φ).1 x₀)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [hopen.interior_eq] using
      (realHalfDC E φ).isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hΘ_diff : DifferentiableAt ℝ (RoughForm.inChartAt (realHalfDC E φ).1 x₀) z :=
    (hΘ_sm z hzR).contDiffAt (hopen.mem_nhds hzR) |>.differentiableAt (by simp)
  rw [coe_realIDelDelBar,
    ((realHalfDC E φ).isSmoothForm.of_le (by simp)).inChartAt_mextDeriv_eq_extDeriv x₀ hz_int,
    extDeriv_apply_pair_of_differentiableAt hΘ_diff v w]
  have hφ_sm : ContDiffOn ℝ ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (extChartAt 𝓘(ℝ, E) x₀).target := by
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
        (extChartAt 𝓘(ℝ, E) x₀).target :=
      φ.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    exact contMDiffOn_iff_contDiffOn.mp h1
  have hφ_c2 : ContDiffAt ℝ 2 (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) z :=
    ((hφ_sm z hzR).contDiffAt (hopen.mem_nhds hzR)).of_le (by simp)
  have heval (u : E) :
      (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).1 x₀ y (fun _ ↦ u)) =ᶠ[𝓝 z]
        fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y (Complex.I • u) := by
    filter_upwards [hopen.mem_nhds hzR] with y hy
    have hfun : (fun _ : Fin 1 ↦ u) = ![u] := by ext i; fin_cases i; rfl
    rw [hfun, realHalfDC_inChartAt_apply φ x₀ hy u]
  have hder (u a : E) :
      fderiv ℝ (fun y ↦ RoughForm.inChartAt (realHalfDC E φ).1 x₀ y (fun _ ↦ u)) z a =
        -(2⁻¹ : ℝ) *
          fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z a (Complex.I • u) := by
    rw [(heval u).fderiv_eq]
    have hd : DifferentiableAt ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z :=
      (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hd1 : HasFDerivAt
        (fun y ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) y (Complex.I • u))
        (-(2⁻¹ : ℝ) • ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).comp
          (fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z))) z :=
      ((ContinuousLinearMap.apply ℝ ℝ (Complex.I • u)).hasFDerivAt.comp z
        hd.hasFDerivAt).const_mul
        (-(2⁻¹ : ℝ))
    rw [hd1.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hder w v, hder v w, im_leviForm_apply]
  have hsym : fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z w (Complex.I • v) =
      fderiv ℝ (fderiv ℝ (φ ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)) z (Complex.I • v) w :=
    hφ_c2.isSymmSndFDerivAt (by simp) w (Complex.I • v)
  have hchart_eq : (extChartAt 𝓘(ℂ, E) x₀).symm = (extChartAt 𝓘(ℝ, E) x₀).symm := rfl
  rw [hchart_eq, hsym]
  ring

/-- In any holomorphic preferred chart at `x₀`, the coordinate expression of `realIDelDelBar E φ`
evaluates on `![v, Complex.I • w]` to `2 * (leviForm (φ ∘ e⁻¹) z v w).re`. -/
theorem realIDelDelBar_inChartAt_eval_I (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x₀ : M)
    {z : E} (hz : z ∈ (extChartAt 𝓘(ℂ, E) x₀).target) (v w : E) :
    RoughForm.inChartAt (realIDelDelBar E φ).1 x₀ z ![v, Complex.I • w] =
      2 * (leviForm (φ ∘ (extChartAt 𝓘(ℂ, E) x₀).symm) z v w).re := by
  rw [realIDelDelBar_inChartAt_eval φ x₀ hz v (Complex.I • w), map_smul, smul_eq_mul,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

/-- On a model space `E`, `realIDelDelBar E φ` evaluates on `![v, w]` to
`2 * (leviForm φ z v w).im`. -/
private lemma realIDelDelBar_modelSpace_eval (φ : C^∞⟮𝓘(ℝ, E), E; 𝓘(ℝ, ℝ), ℝ⟯) (z v w : E) :
    (realIDelDelBar E φ).1 z ![v, w] = 2 * (leviForm φ z v w).im := by
  have h := realIDelDelBar_inChartAt_eval (M := E) φ z (mem_extChartAt_target z) v w
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    id_eq, Function.comp_id] at h
  have hself : RoughForm.inChartAt (realIDelDelBar E φ).1 z z = (realIDelDelBar E φ).1 z :=
    RoughForm.inChartAt_extChartAt_self (realIDelDelBar E φ).1 z
  rw [hself] at h
  exact h

/-- Pointwise `(1, 1)`-type characterization for the complexification of a real `I`-invariant
two-form on `Fin n → ℂ`. -/
private lemma isOfType_one_one_of_invariant {n : ℕ} (y : Fin n → ℂ)
    (A : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ)
    (hA : ∀ u w : Fin n → ℂ, A ![Complex.I • u, Complex.I • w] = A ![u, w]) :
    ((Complex.ofRealCLM.compContinuousAlternatingMap A :
        TangentSpace 𝓘(ℝ, Fin n → ℂ) y [⋀^Fin 2]→L[ℝ] ℂ)).IsOfType
      ((SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).toEndomorphism y)
      1 1 := by
  rw [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨rfl, ?_⟩
  ext v
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ContinuousLinearMap.alternatingDerivation_apply_vecCons_fin_two]
  simp only [Nat.cast_one, sub_self, zero_mul, zero_smul]
  let v0 : Fin n → ℂ := v 0
  let v1 : Fin n → ℂ := v 1
  have hJ0 : (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).toEndomorphism
      y (v 0) = Complex.I • v0 :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) y v0
  have hJ1 : (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)).toEndomorphism
      y (v 1) = Complex.I • v1 :=
    SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) y v1
  rw [hJ0, hJ1]
  change Complex.ofReal (A ![Complex.I • v0, v1]) + Complex.ofReal (A ![v0, Complex.I • v1]) = 0
  have h1 := hA (Complex.I • v0) v1
  have hII : Complex.I • (Complex.I • v0) = -v0 := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  rw [hII] at h1
  have hneg : A ![-v0, Complex.I • v1] = -A ![v0, Complex.I • v1] := by
    have hu1 : Function.update ![v0, Complex.I • v1] 0 (-v0) = ![-v0, Complex.I • v1] := by
      ext i; fin_cases i <;> rfl
    have hu2 : Function.update ![v0, Complex.I • v1] 0 v0 = ![v0, Complex.I • v1] := by
      ext i; fin_cases i <;> rfl
    rw [← hu1]
    exact (A.toAlternatingMap.map_update_neg ![v0, Complex.I • v1] 0 v0).trans (by rw [hu2]; rfl)
  rw [hneg] at h1
  exact_mod_cast (show A ![Complex.I • v0, v1] + A ![v0, Complex.I • v1] = 0 by linarith)

/-- For a smooth complex `0`-form `f` on `Fin n → ℂ` with real potential `ρ = 2 * Im f`, the
exterior derivative of `∂ f̄ + ∂̄ f` equals the complexification of `realIDelDelBar ρ`. -/
private lemma mextDeriv_del_conj_add_delBar_eq_realIDelDelBar {n : ℕ}
    (f : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 0)
    (ρ : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℝ), ℝ⟯)
    (hρ : ∀ y, ρ y = 2 * (f.1 y 0).im) :
    let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)
    mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1
      (J.del (SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) f) + J.delBar f) =
      SmoothForm.mapCoeff Complex.ofRealCLM (realIDelDelBar (Fin n → ℂ) ρ) := by
  intro J
  let fbar : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 0 :=
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
  have hfsub : f - fbar =
      Complex.I • SmoothForm.mapCoeff Complex.ofRealCLM (SmoothForm.ofFunction ρ) := by
    ext w v
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
      SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, fbar, Complex.ofRealCLM_apply,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul]
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply, hρ w]
    change (f.1 w 0) - starRingEnd ℂ (f.1 w 0) = Complex.I * (2 * (f.1 w 0).im : ℝ)
    apply Complex.ext <;> simp; ring
  rw [map_add, SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    SmoothAlmostComplexStructure.del_del_ofComplexManifold,
    SmoothAlmostComplexStructure.delBar_delBar_ofComplexManifold,
    zero_add, add_zero, SmoothAlmostComplexStructure.delBar_del_ofComplexManifold]
  have hcomb : -J.del (J.delBar fbar) + J.del (J.delBar f) = J.del (J.delBar (f - fbar)) := by
    rw [map_sub, map_sub]; abel
  change -J.del (J.delBar fbar) + J.del (J.delBar f) = _
  rw [hcomb, hfsub, map_smul, map_smul, mapCoeff_ofReal_realIDelDelBar]

/-- Flat `i∂∂̄`-lemma on `Fin n → ℂ`: a smooth closed `I`-invariant real two-form on
`ball 0 (2 * r)` admits a globally smooth potential `ρ` with `realIDelDelBar ρ = η` on
`ball 0 r`. -/
private lemma exists_flat_kahlerPotential_on_pi {n : ℕ} {r : ℝ} (hr : 0 < r)
    {η : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    (hη_sm : ContDiffOn ℝ ∞ η (ball (0 : Fin n → ℂ) (2 * r)))
    (hη_closed : ∀ y ∈ ball (0 : Fin n → ℂ) (2 * r), extDeriv η y = 0)
    (hη_inv : ∀ y ∈ ball (0 : Fin n → ℂ) (2 * r), ∀ u w : Fin n → ℂ,
      η y ![Complex.I • u, Complex.I • w] = η y ![u, w]) :
    ∃ ρ : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
      ∀ y ∈ ball (0 : Fin n → ℂ) r, (realIDelDelBar (Fin n → ℂ) ρ).1 y = η y := by
  -- Step 1: Real Poincaré lemma on `ball 0 (2 * r)`.
  obtain ⟨α₀, hα₀_sm, -, hα₀_d⟩ :=
    (convex_ball (0 : Fin n → ℂ) (2 * r)).starConvex (Metric.mem_ball_self (by positivity))
      |>.exists_contDiffOn_forall_extDeriv_eq isOpen_ball le_top hη_sm hη_closed
  -- Step 2: Cut off `α₀` from `closedBall 0 ((3/2) * r)` to a globally smooth 1-form `α`.
  have hKsub : closedBall (0 : Fin n → ℂ) ((3 / 2) * r) ⊆ ball (0 : Fin n → ℂ) (2 * r) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨α_fun, hα_sm, -, -, -, hα_eq⟩ := hα₀_sm.exists_contDiff_eventuallyEq_on_isCompact
    (isCompact_closedBall _ _) isOpen_ball hKsub
  let α : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℝ 1 :=
    ⟨α_fun, (isSmoothForm_modelSpace_iff (φ := α_fun)).mpr hα_sm |>.mem_smoothBundleForms⟩
  have hdα_eq : ∀ y ∈ ball (0 : Fin n → ℂ) ((3 / 2) * r),
      (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 α).1 y = η y := by
    intro y hy
    have heq : α_fun =ᶠ[𝓝 y] α₀ := hα_eq y (ball_subset_closedBall hy)
    rw [mextDerivₗ_apply, mextDeriv_eq_extDeriv]
    change extDeriv α_fun y = η y
    rw [heq.extDeriv_eq, hα₀_d y (hKsub (ball_subset_closedBall hy))]
  -- Step 3: Complexify `α` and solve `∂̄ f = α^{0,1}` on the polydisc `closedBall 0 r`.
  let J := SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)
  let αℂ : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 1 :=
    SmoothForm.mapCoeff Complex.ofRealCLM α
  let α01 : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 1 := J.typeProjection 0 1 αℂ
  let α10 : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 1 := J.typeProjection 1 0 αℂ
  have hα01_type : α01.IsOfType J 0 1 := J.isOfType_typeProjection (by norm_num) αℂ
  have hα_conj : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) αℂ = αℂ := by
    ext y v; simp [αℂ]
  have hconj_01 : SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) α01 = α10 := by
    have h := J.mapCoeff_typeProjection_of_map_smul_conj (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      (fun c v ↦ by simp) (p := 0) (q := 1) αℂ
    rw [hα_conj] at h
    exact h
  have hα_sum : αℂ = α10 + α01 := by
    have hs := (J.sum_typeProjection αℂ).symm
    have hanti : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    rw [hanti, Finset.sum_pair (by decide)] at hs
    rw [add_comm] at hs
    exact hs
  have hU_eq : Set.univ.pi (fun _ : Fin n ↦ ball (0 : ℂ) ((3 / 2) * r)) =
      ball (0 : Fin n → ℂ) ((3 / 2) * r) := by
    ext y
    simp only [Set.mem_univ_pi, Metric.mem_ball, dist_zero_right]
    rw [pi_norm_lt_iff (by positivity)]
  have hK_eq : Set.univ.pi (fun _ : Fin n ↦ closedBall (0 : ℂ) r) =
      closedBall (0 : Fin n → ℂ) r := by
    ext y
    simp only [Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg hr.le]
  have hdelBar_zero : ∀ y ∈ Set.univ.pi (fun _ : Fin n ↦ ball (0 : ℂ) ((3 / 2) * r)),
      (J.delBar α01).1 y = 0 := by
    intro y hy
    rw [hU_eq] at hy
    have hd_proj : J.typeProjection 0 2 (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 αℂ) = J.delBar α01 := by
      rw [SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
        map_add, SmoothAlmostComplexStructure.typeProjection_zero_left_del_eq_zero, zero_add,
        SmoothAlmostComplexStructure.typeProjection_delBar]
    rw [← hd_proj, SmoothAlmostComplexStructure.coe_typeProjection]
    dsimp only
    have hdαℂ_y : (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 αℂ).1 y =
        Complex.ofRealCLM.compContinuousAlternatingMap (η y) := by
      have hm := SmoothForm.mextDerivₗ_mapCoeff Complex.ofRealCLM α
      rw [show αℂ = SmoothForm.mapCoeff Complex.ofRealCLM α from rfl, hm]
      ext v
      simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, hdα_eq y hy]
      rfl
    rw [hdαℂ_y]
    exact (isOfType_one_one_of_invariant y (η y)
      (hη_inv y (hKsub (ball_subset_closedBall hy)))).typeProjection_of_ne (by decide)
  obtain ⟨f, -, hf_eq⟩ := hα01_type.exists_delBar_eventually_eq_of_pi
    (fun _ ↦ isOpen_ball) (fun _ ↦ isCompact_closedBall _ _)
    (fun _ ↦ closedBall_subset_ball (x := (0 : ℂ)) (by linarith : r < 3 / 2 * r))
    hdelBar_zero
  -- Step 4: Set `ρ := 2 * Im f` and verify `realIDelDelBar ρ = η` on `ball 0 r`.
  let ρ : C^∞⟮𝓘(ℝ, Fin n → ℂ), Fin n → ℂ; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y ↦ 2 * (f.1 y 0).im, by
      have hf_sm : ContDiff ℝ ∞ (fun y ↦ f.1 y 0) :=
        ((ContinuousAlternatingMap.apply ℝ (Fin n → ℂ) ℂ (0 : Fin 0 → Fin n → ℂ)).contDiff).comp
          (isSmoothForm_modelSpace_iff.mp f.isSmoothForm)
      exact (contDiff_const.mul (Complex.imCLM.contDiff.comp hf_sm)).contMDiff⟩
  refine ⟨ρ, fun y hy ↦ ?_⟩
  have hK_mem : y ∈ Set.univ.pi (fun _ : Fin n ↦ closedBall (0 : ℂ) r) := by
    rw [hK_eq]; exact ball_subset_closedBall hy
  have hnhds : ∀ᶠ w in 𝓝 y, (J.delBar f).1 w = α01.1 w :=
    (eventually_nhdsSet_iff_forall.mp hf_eq) y hK_mem
  let fbar : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 0 :=
    SmoothForm.mapCoeff (Complex.conjCLE : ℂ →L[ℝ] ℂ) f
  have hnhds_conj : ∀ᶠ w in 𝓝 y, (J.del fbar).1 w = α10.1 w := by
    filter_upwards [hnhds] with w hw
    have h1 := J.mapCoeff_delBar_of_map_smul_conj (L := (Complex.conjCLE : ℂ →L[ℝ] ℂ))
      (fun _ _ ↦ by simp) f
    have h2 := congrArg (fun γ : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 1 ↦ γ.1 w) h1
    have h3 := congrArg (fun γ : SmoothForm 𝓘(ℝ, Fin n → ℂ) (Fin n → ℂ) ℂ 1 ↦ γ.1 w) hconj_01
    simp only [SmoothForm.coe_mapCoeff] at h2 h3
    rw [← h2, ← h3]
    ext v
    simp only [RoughForm.mapCoeff_apply, hw]
  let g1 : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := (J.del fbar + J.delBar f).1
  let g2 : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 1]→L[ℝ] ℂ := αℂ.1
  have hnhds_sum : g1 =ᶠ[𝓝 y] g2 := by
    filter_upwards [hnhds_conj, hnhds] with w hw1 hw2
    change (J.del fbar).1 w + (J.delBar f).1 w = αℂ.1 w
    rw [hα_sum]
    change (J.del fbar).1 w + (J.delBar f).1 w = α10.1 w + α01.1 w
    rw [hw1, hw2]
  have hd_eq : (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 (J.del fbar + J.delBar f)).1 y =
      (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 αℂ).1 y := by
    rw [mextDerivₗ_apply, mextDerivₗ_apply, mextDeriv_eq_extDeriv, mextDeriv_eq_extDeriv]
    exact hnhds_sum.extDeriv_eq
  rw [mextDeriv_del_conj_add_delBar_eq_realIDelDelBar f ρ (fun _ ↦ rfl)] at hd_eq
  have hrhs : (mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 αℂ).1 y =
      Complex.ofRealCLM.compContinuousAlternatingMap (η y) := by
    have hm := SmoothForm.mextDerivₗ_mapCoeff Complex.ofRealCLM α
    rw [show αℂ = SmoothForm.mapCoeff Complex.ofRealCLM α from rfl, hm]
    ext v
    simp only [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
      hdα_eq y (ball_subset_ball (by linarith) hy)]
    rfl
  rw [hrhs] at hd_eq
  ext v
  have hpt := congrArg (fun A : TangentSpace 𝓘(ℝ, Fin n → ℂ) y [⋀^Fin 2]→L[ℝ] ℂ ↦ A v) hd_eq
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] at hpt
  exact Complex.ofReal_injective hpt

/-- **Local `i∂∂̄`-lemma on a complex manifold**: around every point `x₀` of a finite-dimensional
complex manifold `M`, every Kähler form `σ` admits a smooth local potential `ρ : E → ℝ` on a ball
`ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R)` whose closed ball lies in the chart target, satisfying
`RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • w] = 2 * (leviForm ρ z v w).re` for all `z` in that
ball and all `v, w : E`. -/
theorem SmoothTwoForm.IsKahler.exists_local_kahlerPotential [FiniteDimensional ℂ E]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (x₀ : M) :
    ∃ (R : ℝ) (ρ : E → ℝ), 0 < R ∧
      closedBall (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target ∧
      ContDiff ℝ ∞ ρ ∧
      ∀ z ∈ ball (extChartAt 𝓘(ℂ, E) x₀ x₀) (4 * R), ∀ v w : E,
        RoughForm.inChartAt σ.1 x₀ z ![v, Complex.I • w] = 2 * (leviForm ρ z v w).re := by
  have _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M := by
    have htop : (∞ : WithTop ℕ∞) + 1 = ∞ := by simp
    rw [htop]
    infer_instance
  set z₀ : E := extChartAt 𝓘(ℂ, E) x₀ x₀
  have hopen_tgt : IsOpen (extChartAt 𝓘(ℝ, E) x₀).target := isOpen_extChartAt_target x₀
  have hz₀_tgt : z₀ ∈ (extChartAt 𝓘(ℝ, E) x₀).target := mem_extChartAt_target x₀
  obtain ⟨ρ₀, hρ₀, hball_tgt⟩ := Metric.isOpen_iff.mp hopen_tgt z₀ hz₀_tgt
  -- Identify `E` with `Fin n → ℂ` via a complex continuous linear equivalence.
  set n := Module.finrank ℂ E
  let bC : Module.Basis (Fin n) ℂ E := Module.finBasis ℂ E
  let e : (Fin n → ℂ) ≃L[ℂ] E := bC.equivFun.symm.toContinuousLinearEquiv
  let eR : (Fin n → ℂ) →L[ℝ] E := (e : (Fin n → ℂ) →L[ℂ] E).restrictScalars ℝ
  set M₁ : ℝ := max ‖eR‖ 1
  set M₂ : ℝ := max ‖(e.symm : E →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ‖ 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set rPoly : ℝ := ρ₀ / (3 * M₁)
  have hrPoly : 0 < rPoly := by positivity
  set R : ℝ := min (rPoly / (5 * M₂)) (ρ₀ / 5)
  have hR : 0 < R := lt_min (by positivity) (by positivity)
  have hclosed_tgt : closedBall z₀ (4 * R) ⊆ (extChartAt 𝓘(ℂ, E) x₀).target := by
    intro z hz
    refine hball_tgt (Metric.mem_ball.mpr ?_)
    have hRle : R ≤ ρ₀ / 5 := min_le_right _ _
    linarith [Metric.mem_closedBall.mp hz]
  let φ_aff : (Fin n → ℂ) → E := fun y ↦ z₀ + e y
  have hmaps_big : MapsTo φ_aff (ball (0 : Fin n → ℂ) (2 * rPoly)) (ball z₀ ρ₀) := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [φ_aff, add_sub_cancel_left]
    have h1 : ‖e y‖ ≤ M₁ * ‖y‖ :=
      (eR.le_opNorm y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg y))
    have h2 : M₁ * (2 * rPoly) = 2 / 3 * ρ₀ := by
      simp only [rPoly]; field_simp [hM₁.ne']
    nlinarith
  have hmaps_tgt : MapsTo φ_aff (ball (0 : Fin n → ℂ) (2 * rPoly))
      (extChartAt 𝓘(ℝ, E) x₀).target :=
    hmaps_big.mono_right hball_tgt
  let ω_flat : (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun y ↦ (RoughForm.inChartAt σ.1 x₀ (φ_aff y)).compContinuousLinearMap eR
  have hσ_sm : ContDiffOn ℝ ∞ (RoughForm.inChartAt σ.1 x₀) (extChartAt 𝓘(ℝ, E) x₀).target := by
    simpa only [hopen_tgt.interior_eq] using
      σ.isSmoothForm.contDiffOn_inChartAt_interior_target x₀
  have hω_sm : ContDiffOn ℝ ∞ ω_flat (ball (0 : Fin n → ℂ) (2 * rPoly)) := by
    have hcomp : ContDiffOn ℝ ∞ (fun y ↦ RoughForm.inChartAt σ.1 x₀ (φ_aff y))
        (ball (0 : Fin n → ℂ) (2 * rPoly)) :=
      hσ_sm.comp (contDiff_const.add eR.contDiff).contDiffOn hmaps_tgt
    exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin 2) eR).contDiff
      |>.comp_contDiffOn hcomp
  have hω_closed : ∀ y ∈ ball (0 : Fin n → ℂ) (2 * rPoly), extDeriv ω_flat y = 0 := by
    intro y hy
    have hφy : φ_aff y ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hmaps_tgt hy
    have hdiff : DifferentiableAt ℝ (fun w ↦ RoughForm.inChartAt σ.1 x₀ (z₀ + w)) (eR y) := by
      have h1 : DifferentiableAt ℝ (RoughForm.inChartAt σ.1 x₀) (z₀ + eR y) :=
        (hσ_sm (φ_aff y) hφy).contDiffAt (hopen_tgt.mem_nhds hφy) |>.differentiableAt (by simp)
      exact h1.comp (eR y) (differentiableAt_const z₀ |>.add differentiableAt_id)
    have hshift : extDeriv (fun w ↦ RoughForm.inChartAt σ.1 x₀ (z₀ + w)) (eR y) =
        extDeriv (RoughForm.inChartAt σ.1 x₀) (z₀ + eR y) := by
      simp only [extDeriv, fderiv_comp_add_left]
    have h0 : extDeriv (RoughForm.inChartAt σ.1 x₀) (φ_aff y) = 0 :=
      hσ.isClosed.extDeriv_inChartAt_eq_zero x₀ (by rwa [hopen_tgt.interior_eq])
    exact eR.extDeriv_pullback_eq_zero hdiff (hshift.trans h0)
  have hω_inv : ∀ y ∈ ball (0 : Fin n → ℂ) (2 * rPoly), ∀ u w : Fin n → ℂ,
      ω_flat y ![Complex.I • u, Complex.I • w] = ω_flat y ![u, w] := by
    intro y hy u w
    have hφy : φ_aff y ∈ (extChartAt 𝓘(ℝ, E) x₀).target := hmaps_tgt hy
    simp only [ω_flat, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      RoughForm.inChartAt_apply, Function.comp_apply]
    have hcomp (a : Fin n → ℂ) :
        mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (φ_aff y)
          (eR (Complex.I • a)) =
        SmoothAlmostComplexStructure.ofComplexManifold E M
          ((extChartAt 𝓘(ℝ, E) x₀).symm (φ_aff y))
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
            (φ_aff y) (eR a)) := by
      have heI : eR (Complex.I • a) = (Complex.I • ContinuousLinearMap.id ℝ E) (eR a) :=
        e.map_smul Complex.I a
      rw [heI]
      have hsmul := mfderivWithin_extChartAt_symm_smul (x := x₀) ℝ (𝕜' := ℂ) hφy Complex.I (eR a)
      have hJ : SmoothAlmostComplexStructure.ofComplexManifold E M
          ((extChartAt 𝓘(ℝ, E) x₀).symm (φ_aff y))
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
            (φ_aff y) (eR a)) =
          (Complex.I • ContinuousLinearMap.id ℝ E)
            (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
              (φ_aff y) (eR a)) :=
        SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) _ _
      exact hsmul.trans hJ.symm
    have hvec1 : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) (φ_aff y) (eR (![Complex.I • u, Complex.I • w] i))) =
        ![SmoothAlmostComplexStructure.ofComplexManifold E M
            ((extChartAt 𝓘(ℝ, E) x₀).symm (φ_aff y))
            (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
              (φ_aff y) (eR u)),
          SmoothAlmostComplexStructure.ofComplexManifold E M
            ((extChartAt 𝓘(ℝ, E) x₀).symm (φ_aff y))
            (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
              (φ_aff y) (eR w))] := by
      ext i; fin_cases i
      · exact hcomp u
      · exact hcomp w
    have hvec2 : (fun i : Fin 2 ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
        (range 𝓘(ℝ, E)) (φ_aff y) (eR (![u, w] i))) =
        ![mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
            (φ_aff y) (eR u),
          mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E))
            (φ_aff y) (eR w)] := by
      ext i; fin_cases i <;> rfl
    rw [hvec1, hvec2]
    have hinv := SmoothTwoForm.invariant_iff.mp hσ.invariant
      ((extChartAt 𝓘(ℝ, E) x₀).symm (φ_aff y))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (φ_aff y) (eR u))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm (range 𝓘(ℝ, E)) (φ_aff y) (eR w))
    simpa only [SmoothBundleForm.eval₂_apply] using hinv
  obtain ⟨ρ_flat_map, hρ_flat_d⟩ := exists_flat_kahlerPotential_on_pi hrPoly hω_sm hω_closed hω_inv
  let ρ : E → ℝ := fun z ↦ ρ_flat_map (e.symm (z - z₀))
  have hρ_sm : ContDiff ℝ ∞ ρ :=
    (contMDiff_iff_contDiff.mp ρ_flat_map.contMDiff).comp
      (((e.symm : E →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ).contDiff.comp
        (contDiff_id.sub contDiff_const))
  refine ⟨R, ρ, hR, hclosed_tgt, hρ_sm, fun z hz v w ↦ ?_⟩
  set y : Fin n → ℂ := e.symm (z - z₀)
  have hy : y ∈ ball (0 : Fin n → ℂ) rPoly := by
    rw [Metric.mem_ball, dist_zero_right]
    have hz' : ‖z - z₀‖ < 4 * R := by rwa [Metric.mem_ball, dist_eq_norm] at hz
    have h1 : ‖y‖ ≤ M₂ * ‖z - z₀‖ :=
      (((e.symm : E →L[ℂ] (Fin n → ℂ)).restrictScalars ℝ).le_opNorm (z - z₀)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hRle : R ≤ rPoly / (5 * M₂) := min_le_left _ _
    have h2 : M₂ * (4 * R) ≤ 4 / 5 * rPoly := by
      calc M₂ * (4 * R) ≤ M₂ * (4 * (rPoly / (5 * M₂))) := by gcongr
        _ = 4 / 5 * rPoly := by field_simp [hM₂.ne']
    nlinarith
  have hφy : φ_aff y = z := by
    simp only [φ_aff, y, ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
  have hhol : ContDiffAt ℂ 2 (fun ζ : E ↦ e.symm (ζ - z₀)) z :=
    (e.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  have hρ_f2 : ContDiffAt ℝ 2 (ρ_flat_map : (Fin n → ℂ) → ℝ) y :=
    ((contMDiff_iff_contDiff.mp ρ_flat_map.contMDiff).of_le (by simp)).contDiffAt
  have hfd : fderiv ℂ (fun ζ : E ↦ e.symm (ζ - z₀)) z = (e.symm : E →L[ℂ] (Fin n → ℂ)) := by
    have h1 : HasFDerivAt (fun ζ : E ↦ ζ - z₀) (ContinuousLinearMap.id ℂ E) z :=
      (hasFDerivAt_id z).sub_const z₀
    exact (e.symm.hasFDerivAt.comp z h1).fderiv.trans (ContinuousLinearMap.comp_id _)
  have hlevi : leviForm ρ z v w = leviForm ρ_flat_map y (e.symm v) (e.symm w) := by
    have h := leviForm_comp_apply hρ_f2 hhol v w
    rw [hfd] at h
    exact h
  rw [hlevi]
  have hval := congrArg (fun A : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![e.symm v, Complex.I • e.symm w])
    (hρ_flat_d y hy)
  have hmodel := realIDelDelBar_modelSpace_eval (E := Fin n → ℂ) ρ_flat_map y
    (e.symm v) (Complex.I • e.symm w)
  have hre : (leviForm ρ_flat_map y (e.symm v) (Complex.I • e.symm w)).im =
      (leviForm ρ_flat_map y (e.symm v) (e.symm w)).re := by
    rw [map_smul, smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]; ring
  have hmatch : (ω_flat y) ![e.symm v, Complex.I • e.symm w] =
      2 * (leviForm ρ_flat_map y (e.symm v) (e.symm w)).re :=
    hval.symm.trans (hmodel.trans (by rw [hre]))
  rw [← hmatch]
  simp only [ω_flat, ContinuousAlternatingMap.compContinuousLinearMap_apply, hφy]
  congr 1
  ext i; fin_cases i
  · simp [eR]
  · simp [eR]

end LocalDDbarLemma

end TauCeti
