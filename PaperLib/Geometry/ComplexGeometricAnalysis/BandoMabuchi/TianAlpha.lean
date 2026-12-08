/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.ComplexBallBound
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.DiscJensen
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity
import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric

/-!
# Tian's α-Invariant and `sup - avg` Bound on Compact Connected Kähler Manifolds

Pure-proof under standard Lean axioms of Tian's uniform exponential integrability (`α`-invariant)
and the `sup - avg`
estimate for smooth Kähler potentials on a compact connected complex manifold `(M, σ)`:

1. **Holomorphic-curve `i∂∂̄` formula**:
   - `lap2D_comp_holomorphic_curve_eq`:
     `(realIDelDelBar E φ).eval₂ (γ ζ₀) (mfderiv γ ζ₀ 1) (mfderiv γ ζ₀ I) = (1/2) lap2D (φ ∘ γ) ζ₀`.
2. **Global compact connected patching**:
   - Finite open ball cover + explicit quadratic plurisubharmonic correction
     `K_i * ∑ k, ‖b.repr y k‖²` (no local `∂∂̄`-lemma required) + finite-graph Harnack propagation
     from connectedness of `M` + complex-Euclidean ball estimates (`ComplexBallBound.lean`).
   - `exists_tian_alpha_invariant_normalized`, `exists_tian_alpha_invariant`,
     `exists_sSup_sub_avg_le_of_isKahler`, `exists_sub_avg_le_of_isKahler`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Manifold NNReal Real TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Holomorphic-Curve `i∂∂̄` Formula and Quadratic Plurisubharmonicity -/

section HolomorphicCurveLaplacian

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- **Holomorphic-curve `i∂∂̄` formula**:
for any smooth real function `φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯` and any curve `γ : ℂ → M` that is
`C²` holomorphic on an open neighborhood `U` of `ζ₀ : ℂ`,
`(realIDelDelBar E φ).eval₂ (γ ζ₀) (mfderiv γ ζ₀ 1) (mfderiv γ ζ₀ I) = (1/2) lap2D (φ ∘ γ) ζ₀`. -/
theorem lap2D_comp_holomorphic_curve_eq (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    {U : Set ℂ} {γ : ℂ → M} {ζ₀ : ℂ} (hU : IsOpen U) (hζ₀ : ζ₀ ∈ U)
    (hγ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) 2 γ U) :
    (realIDelDelBar E φ).eval₂ (γ ζ₀)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (Complex.I : ℂ)) =
      (2⁻¹ : ℝ) * lap2D (φ ∘ γ) ζ₀ := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hγ_at : ∀ ζ ∈ U, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, E) 2 γ ζ := fun ζ hζ ↦
    hγ.contMDiffAt (hU.mem_nhds hζ)
  have hγ_r_at : ∀ ζ ∈ U, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 γ ζ := fun ζ hζ ↦ by
    simpa only [modelWithCornersSelf_restrictScalars] using (hγ_at ζ hζ).restrictScalars ℝ
  have hγ_r : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 γ ζ₀ := hγ_r_at ζ₀ hζ₀
  have hφ_c2 : ContDiffAt ℝ 2 (φ ∘ γ) ζ₀ := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 2 (φ ∘ γ) ζ₀ :=
      (φ.contMDiff.contMDiffAt.of_le (by simp)).comp ζ₀ hγ_r
    exact contMDiffAt_iff_contDiffAt.1 h1
  let β : RoughForm 𝓘(ℝ, ℂ) ℂ ℝ 1 := mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ (realHalfDC E φ).1
  have hhalf_c1 : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) 1
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ) y ((realHalfDC E φ).1 y)) (γ ζ₀) :=
    ((realHalfDC E φ).isSmoothForm.contMDiff.contMDiffAt).of_le (by simp)
  have hpull_eq := mpullback_mextDeriv_at (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) hγ_r hhalf_c1
  have hlhs : (realIDelDelBar E φ).eval₂ (γ ζ₀)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (1 : ℂ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (Complex.I : ℂ)) =
      extDeriv (E := ℂ) (F := ℝ) β ζ₀ ![(1 : ℂ), Complex.I] := by
    let v2 : Fin 2 → TangentSpace 𝓘(ℝ, ℂ) ζ₀ := ![(1 : ℂ), Complex.I]
    have htuple : (fun i : Fin 2 ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (v2 i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (1 : ℂ),
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ₀ (Complex.I : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar, ← htuple,
      ← mpullback_apply (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) γ (mextDeriv (realHalfDC E φ).1) ζ₀ v2,
      hpull_eq, mextDeriv_eq_extDeriv]
    rfl
  rw [hlhs]
  have hβ_ev : ∀ᶠ ζ in 𝓝 ζ₀, ∀ v : ℂ,
      β ζ ![v] = -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ γ) ζ (Complex.I * v) := by
    filter_upwards [hU.mem_nhds hζ₀] with ζ hζ v
    have hJ := isPseudoholomorphicAt_ofComplexManifold_iff.2
      ((hγ_at ζ hζ).mdifferentiableAt (by norm_num))
    have hcomm := hJ.mfderiv_apply_commute v
    simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hcomm
    let v1 : Fin 1 → TangentSpace 𝓘(ℝ, ℂ) ζ := ![v]
    have hcomp1 : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ (v1 i)) =
        ![mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ v] := by
      ext i; fin_cases i; rfl
    change mpullback 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ (realHalfDC E φ).1 ζ v1 = _
    rw [mpullback_apply, hcomp1, realHalfDC_apply]
    have hcomm' : ((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism (γ ζ))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ (Complex.I • v) := hcomm.symm
    change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) φ (γ ζ)
        (((SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism (γ ζ))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ ζ v)) = _
    rw [hcomm']
    have hchain := mvfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, ℂ)) (x := ζ)
      (φ.contMDiff.mdifferentiableAt (by simp))
      ((hγ_r_at ζ hζ).mdifferentiableAt (by norm_num))
    have hmv : mvfderiv 𝓘(ℝ, ℂ) (φ ∘ γ) ζ (Complex.I • v) =
        fderiv ℝ (φ ∘ γ) ζ (Complex.I * v) := by
      rw [mvfderiv_eq_fderiv]; rfl
    rw [← hmv, hchain]; rfl
  let rotI : ℂ →L[ℝ] ℂ := (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  let ofSub : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap
  let α₀ : ℂ → (ℂ [⋀^Fin 1]→L[ℝ] ℝ) := fun ζ ↦
    -(2⁻¹ : ℝ) • ofSub ((fderiv ℝ (φ ∘ γ) ζ).comp rotI)
  have hβα : (fun ζ : ℂ ↦ (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) =ᶠ[𝓝 ζ₀] α₀ := by
    filter_upwards [hβ_ev] with ζ hζ
    ext u
    have hu : u = ![u 0] := (FinVec.etaExpand_eq u).symm
    let u0 : ℂ := u 0
    have hzu : (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ) u = -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ γ) ζ (Complex.I * u0) := by
      rw [hu]; exact hζ u0
    rw [hzu]
    change -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ γ) ζ (Complex.I * u0) =
      (-(2⁻¹ : ℝ)) * fderiv ℝ (φ ∘ γ) ζ (rotI u0)
    rfl
  have hα₀_diff : DifferentiableAt ℝ α₀ ζ₀ := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (φ ∘ γ)) ζ₀ :=
      (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let L : (ℂ →L[ℝ] ℝ) →L[ℝ] (ℂ [⋀^Fin 1]→L[ℝ] ℝ) :=
      -(2⁻¹ : ℝ) • ofSub.comp ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip rotI)
    exact L.differentiableAt.comp ζ₀ hfd_diff
  have hβ_diff : DifferentiableAt ℝ (fun ζ : ℂ ↦ (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ)) ζ₀ :=
    hα₀_diff.congr_of_eventuallyEq hβα
  rw [extDeriv_apply hβ_diff, Fin.sum_univ_two]
  have hrem0 : (0 : Fin 2).removeNth ![(1 : ℂ), Complex.I] = ![Complex.I] := by
    ext i; fin_cases i; rfl
  have hrem1 : (1 : Fin 2).removeNth ![(1 : ℂ), Complex.I] = ![(1 : ℂ)] := by
    ext i; fin_cases i; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hrem0, hrem1]
  have hfd_ev0 : (fun ζ : ℂ ↦ (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ) ![Complex.I]) =ᶠ[𝓝 ζ₀]
      fun ζ ↦ (2⁻¹ : ℝ) * fderiv ℝ (φ ∘ γ) ζ 1 := by
    filter_upwards [hβ_ev] with ζ hζ
    rw [hζ Complex.I, Complex.I_mul_I, map_neg]; ring
  have hfd_ev1 : (fun ζ : ℂ ↦ (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ) ![(1 : ℂ)]) =ᶠ[𝓝 ζ₀]
      fun ζ ↦ -(2⁻¹ : ℝ) * fderiv ℝ (φ ∘ γ) ζ Complex.I := by
    filter_upwards [hβ_ev] with ζ hζ
    rw [hζ 1, mul_one]
  have hD2_ev (v : ℂ) : fderiv ℝ (fun ζ ↦ fderiv ℝ (φ ∘ γ) ζ v) ζ₀ =
      (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ (φ ∘ γ)) ζ₀) := by
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (φ ∘ γ)) ζ₀ :=
      (hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp ζ₀ hfd_diff.hasFDerivAt).fderiv
  have hdiff0 : DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ (φ ∘ γ) ζ (1 : ℂ)) ζ₀ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).differentiableAt.comp ζ₀
      ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hdiff1 : DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ (φ ∘ γ) ζ Complex.I) ζ₀ :=
    (ContinuousLinearMap.apply ℝ ℝ Complex.I).differentiableAt.comp ζ₀
      ((hφ_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  change fderiv ℝ (fun ζ : ℂ ↦ (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ) ![Complex.I]) ζ₀ (1 : ℂ) +
      -(fderiv ℝ (fun ζ : ℂ ↦ (β ζ : ℂ [⋀^Fin 1]→L[ℝ] ℝ) ![(1 : ℂ)]) ζ₀ Complex.I) =
    (2⁻¹ : ℝ) * lap2D (φ ∘ γ) ζ₀
  rw [hfd_ev0.fderiv_eq, hfd_ev1.fderiv_eq,
    fderiv_const_mul hdiff0, fderiv_const_mul hdiff1, hD2_ev 1, hD2_ev Complex.I]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, smul_eq_mul]
  change (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (φ ∘ γ)) ζ₀ 1 1 +
      -(-(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ (φ ∘ γ)) ζ₀ Complex.I Complex.I) =
    (2⁻¹ : ℝ) * (fderiv ℝ (fderiv ℝ (φ ∘ γ)) ζ₀ 1 1 +
      fderiv ℝ (fderiv ℝ (φ ∘ γ)) ζ₀ Complex.I Complex.I)
  ring

private theorem lap2D_add {f g : ℂ → ℝ} {ζ : ℂ}
    (hf : ContDiffAt ℝ 2 f ζ) (hg : ContDiffAt ℝ 2 g ζ) :
    lap2D (fun u ↦ f u + g u) ζ = lap2D f ζ + lap2D g ζ := by
  have hf_ev : ∀ᶠ u in 𝓝 ζ, DifferentiableAt ℝ f u :=
    (hf.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hg_ev : ∀ᶠ u in 𝓝 ζ, DifferentiableAt ℝ g u :=
    (hg.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have h1_ev : fderiv ℝ (fun u ↦ f u + g u) =ᶠ[𝓝 ζ] fun u ↦ fderiv ℝ f u + fderiv ℝ g u := by
    filter_upwards [hf_ev, hg_ev] with u hfu hgu
    exact fderiv_add hfu hgu
  have h2 : fderiv ℝ (fderiv ℝ (fun u ↦ f u + g u)) ζ =
      fderiv ℝ (fderiv ℝ f) ζ + fderiv ℝ (fderiv ℝ g) ζ := by
    rw [h1_ev.fderiv_eq]
    exact fderiv_add
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  change fderiv ℝ (fderiv ℝ (fun u ↦ f u + g u)) ζ 1 1 +
      fderiv ℝ (fderiv ℝ (fun u ↦ f u + g u)) ζ Complex.I Complex.I =
    (fderiv ℝ (fderiv ℝ f) ζ 1 1 + fderiv ℝ (fderiv ℝ f) ζ Complex.I Complex.I) +
    (fderiv ℝ (fderiv ℝ g) ζ 1 1 + fderiv ℝ (fderiv ℝ g) ζ Complex.I Complex.I)
  rw [h2]
  simp only [add_apply]
  ring

private theorem lap2D_const_mul {f : ℂ → ℝ} {c : ℝ} {ζ : ℂ} (hf : ContDiffAt ℝ 2 f ζ) :
    lap2D (fun u ↦ c * f u) ζ = c * lap2D f ζ := by
  have hf_ev : ∀ᶠ u in 𝓝 ζ, DifferentiableAt ℝ f u :=
    (hf.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have h1_ev : fderiv ℝ (fun u ↦ c * f u) =ᶠ[𝓝 ζ] fun u ↦ c • fderiv ℝ f u := by
    filter_upwards [hf_ev] with u hfu
    exact fderiv_const_mul hfu c
  have h2 : fderiv ℝ (fderiv ℝ (fun u ↦ c * f u)) ζ = c • fderiv ℝ (fderiv ℝ f) ζ := by
    rw [h1_ev.fderiv_eq]
    exact fderiv_const_smul
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero) c
  change fderiv ℝ (fderiv ℝ (fun u ↦ c * f u)) ζ 1 1 +
      fderiv ℝ (fderiv ℝ (fun u ↦ c * f u)) ζ Complex.I Complex.I =
    c * (fderiv ℝ (fderiv ℝ f) ζ 1 1 + fderiv ℝ (fderiv ℝ f) ζ Complex.I Complex.I)
  rw [h2]
  simp only [smul_apply, smul_eq_mul]
  ring

private theorem lap2D_add_const (f : ℂ → ℝ) (c : ℝ) (ζ : ℂ) :
    lap2D (fun u ↦ f u + c) ζ = lap2D f ζ := by
  have h1_ev : fderiv ℝ (fun u ↦ f u + c) =ᶠ[𝓝 ζ] fderiv ℝ f :=
    Filter.Eventually.of_forall fun _ ↦ fderiv_add_const c
  change fderiv ℝ (fderiv ℝ (fun u ↦ f u + c)) ζ 1 1 +
      fderiv ℝ (fderiv ℝ (fun u ↦ f u + c)) ζ Complex.I Complex.I =
    fderiv ℝ (fderiv ℝ f) ζ 1 1 + fderiv ℝ (fderiv ℝ f) ζ Complex.I Complex.I
  rw [h1_ev.fderiv_eq]

private theorem lap2D_norm_sq (z : ℂ) : lap2D (fun w : ℂ ↦ ‖w‖ ^ 2) z = 4 := by
  have hsq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 := by
    funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hD1 (w : ℂ) : HasFDerivAt (fun u : ℂ ↦ ‖u‖ ^ 2)
      ((2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM) w := by
    rw [hsq]
    have h1 : HasFDerivAt (fun u : ℂ ↦ u.re ^ 2) ((2 * w.re) • Complex.reCLM) w := by
      have h := (Complex.reCLM.hasFDerivAt (x := w)).pow 2
      simpa only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, Complex.reCLM_apply]
        using h
    have h2 : HasFDerivAt (fun u : ℂ ↦ u.im ^ 2) ((2 * w.im) • Complex.imCLM) w := by
      have h := (Complex.imCLM.hasFDerivAt (x := w)).pow 2
      simpa only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, Complex.imCLM_apply]
        using h
    exact h1.add h2
  have hfd1 : fderiv ℝ (fun u : ℂ ↦ ‖u‖ ^ 2) =
      fun w ↦ (2 * w.re) • Complex.reCLM + (2 * w.im) • Complex.imCLM :=
    funext fun w ↦ (hD1 w).fderiv
  have hD2 : HasFDerivAt (fderiv ℝ (fun u : ℂ ↦ ‖u‖ ^ 2))
      (((2 : ℝ) • Complex.reCLM).smulRight Complex.reCLM +
        ((2 : ℝ) • Complex.imCLM).smulRight Complex.imCLM) z := by
    rw [hfd1]
    have h1 : HasFDerivAt (fun w : ℂ ↦ 2 * w.re) ((2 : ℝ) • Complex.reCLM) z :=
      (Complex.reCLM.hasFDerivAt (x := z)).const_mul 2
    have h2 : HasFDerivAt (fun w : ℂ ↦ 2 * w.im) ((2 : ℝ) • Complex.imCLM) z :=
      (Complex.imCLM.hasFDerivAt (x := z)).const_mul 2
    exact (h1.smul_const Complex.reCLM).add (h2.smul_const Complex.imCLM)
  change fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2)) z 1 1 +
      fderiv ℝ (fderiv ℝ (fun w : ℂ ↦ ‖w‖ ^ 2)) z Complex.I Complex.I = 4
  rw [hD2.fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  norm_num

private theorem lap2D_norm_sq_affine (a c : ℂ) :
    lap2D (fun ζ : ℂ ↦ ‖a + ζ * c‖ ^ 2) 0 = 4 * ‖c‖ ^ 2 := by
  have hsq_c2 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) (a + 0 * c) := by
    have hsq : (fun w : ℂ ↦ ‖w‖ ^ 2) = fun w : ℂ ↦ w.re ^ 2 + w.im ^ 2 := by
      funext w; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]
    exact ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).contDiffAt
  have hf_cd : ContDiffAt ℂ 2 (fun ζ : ℂ ↦ a + ζ * c) 0 :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffAt
  have hcomp := lap2D_holomorphic_comp (h := fun w : ℂ ↦ ‖w‖ ^ 2)
    (T := fun ζ : ℂ ↦ a + ζ * c) (w := 0) hsq_c2 hf_cd
  have hder : deriv (fun ζ : ℂ ↦ a + ζ * c) 0 = c := by
    have hd : HasDerivAt (fun ζ : ℂ ↦ a + ζ * c) (1 * c) 0 :=
      ((hasDerivAt_id (0 : ℂ)).mul_const c).const_add a
    simpa only [one_mul] using hd.deriv
  rw [hder, lap2D_norm_sq] at hcomp
  simpa only [Function.comp_def, mul_comm] using hcomp

omit [FiniteDimensional ℂ E] in
private theorem lap2D_basis_quad_sum {n : ℕ} (b : Module.Basis (Fin n) ℂ E) (y v : E) :
    lap2D (fun ζ : ℂ ↦ ∑ k : Fin n, ‖b.repr (y + ζ • v) k‖ ^ 2) 0 =
      4 * ∑ k : Fin n, ‖b.repr v k‖ ^ 2 := by
  have hterm (k : Fin n) :
      (fun ζ : ℂ ↦ ‖b.repr (y + ζ • v) k‖ ^ 2) =
        fun ζ : ℂ ↦ ‖b.repr y k + ζ * b.repr v k‖ ^ 2 := by
    funext ζ; simp [map_add, map_smul]
  have hcd (k : Fin n) : ContDiff ℝ 2 (fun ζ : ℂ ↦ ‖b.repr (y + ζ • v) k‖ ^ 2) := by
    rw [hterm k]
    have hsq : (fun ζ : ℂ ↦ ‖b.repr y k + ζ * b.repr v k‖ ^ 2) =
        fun ζ : ℂ ↦ ((b.repr y k + ζ * b.repr v k).re) ^ 2 +
          ((b.repr y k + ζ * b.repr v k).im) ^ 2 := by
      funext ζ; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]
    have hlin : ContDiff ℝ 2 (fun ζ : ℂ ↦ b.repr y k + ζ * b.repr v k) :=
      contDiff_const.add (contDiff_id.mul contDiff_const)
    exact ((Complex.reCLM.contDiff.comp hlin).pow 2).add
      ((Complex.imCLM.contDiff.comp hlin).pow 2)
  have hsum : ∀ s : Finset (Fin n),
      lap2D (fun ζ : ℂ ↦ ∑ k ∈ s, ‖b.repr (y + ζ • v) k‖ ^ 2) 0 =
        4 * ∑ k ∈ s, ‖b.repr v k‖ ^ 2 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty =>
      change fderiv ℝ (fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ))) 0 1 1 +
        fderiv ℝ (fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ))) 0 Complex.I Complex.I = 4 * 0
      simp
    | @insert k s hks ih =>
      have h1 : (fun ζ : ℂ ↦ ∑ j ∈ insert k s, ‖b.repr (y + ζ • v) j‖ ^ 2) =
          fun ζ : ℂ ↦ ‖b.repr (y + ζ • v) k‖ ^ 2 + ∑ j ∈ s, ‖b.repr (y + ζ • v) j‖ ^ 2 := by
        funext ζ; exact Finset.sum_insert hks
      have hcds : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ ∑ j ∈ s, ‖b.repr (y + ζ • v) j‖ ^ 2) 0 :=
        (ContDiff.sum fun j _ ↦ hcd j).contDiffAt
      rw [h1, lap2D_add (hcd k).contDiffAt hcds, hterm k, lap2D_norm_sq_affine, ih,
        Finset.sum_insert hks]
      ring
  exact hsum Finset.univ

end HolomorphicCurveLaplacian

/-! ### Part 2: Compact Connected Kähler Patching, Tian's α-Invariant, and `sup - avg` Bound -/

section TianAlphaMain

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

@[instance_reducible]
private def kahlerRiemannianBundleAux {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
  ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
private theorem exists_fin_cover_balls [CompactSpace M] [Nonempty M] :
    ∃ (N : ℕ) (_ : 0 < N) (p : Fin N → M) (r : Fin N → ℝ),
      (∀ i, 0 < r i) ∧
      (∀ i, closedBall (extChartAt 𝓘(ℝ, E) (p i) (p i)) (8 * r i) ⊆
        (extChartAt 𝓘(ℝ, E) (p i)).target) ∧
      (⋃ i : Fin N, (extChartAt 𝓘(ℝ, E) (p i)).source ∩
        (extChartAt 𝓘(ℝ, E) (p i)) ⁻¹'
          Metric.ball (extChartAt 𝓘(ℝ, E) (p i) (p i)) (r i)) = Set.univ := by
  have hrad : ∀ x : M, ∃ r : ℝ, 0 < r ∧
      closedBall (extChartAt 𝓘(ℝ, E) x x) (8 * r) ⊆ (extChartAt 𝓘(ℝ, E) x).target := by
    intro x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) x)
      (extChartAt 𝓘(ℝ, E) x x) (mem_extChartAt_target x)
    refine ⟨ε / 9, by positivity, ?_⟩
    exact (closedBall_subset_ball (by linarith)).trans hsub
  choose rad hrad_pos hrad_sub using hrad
  let U : M → Set M := fun x ↦ (extChartAt 𝓘(ℝ, E) x).source ∩
    (extChartAt 𝓘(ℝ, E) x) ⁻¹' Metric.ball (extChartAt 𝓘(ℝ, E) x x) (rad x)
  have hU_open : ∀ x : M, IsOpen (U x) := fun x ↦
    (continuousOn_extChartAt (I := 𝓘(ℝ, E)) x).isOpen_inter_preimage
      (isOpen_extChartAt_source x) isOpen_ball
  have hU_cov : (Set.univ : Set M) ⊆ ⋃ x : M, U x := fun x _ ↦
    mem_iUnion.2 ⟨x, mem_extChartAt_source x, mem_ball_self (hrad_pos x)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty M›
    obtain ⟨y, hyt, _⟩ := mem_iUnion₂.1 (ht (mem_univ x₀))
    exact ⟨y, hyt⟩
  let e := t.equivFin
  refine ⟨t.card, Finset.card_pos.2 ht_ne, fun i ↦ (e.symm i).1, fun i ↦ rad (e.symm i).1,
    fun i ↦ hrad_pos _, fun i ↦ hrad_sub _, ?_⟩
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using hxy

private theorem exists_chart_kahler_bound (σ : SmoothTwoForm 𝓘(ℝ, E) M) (p : M) (r : ℝ)
    (hsub : closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r) ⊆ (extChartAt 𝓘(ℝ, E) p).target) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r), ∀ v : E,
        σ.eval₂ ((extChartAt 𝓘(ℝ, E) p).symm y)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y (Complex.I • v)) ≤
          A * ‖v‖ ^ 2 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hcont : ContinuousOn (fun y : E ↦ ‖RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 p y‖)
      (closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r)) :=
    ((σ.isSmoothForm.continuousOn_inChartAt p).mono hsub).norm
  obtain ⟨B, hB⟩ :=
    (isCompact_closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r)).exists_bound_of_continuousOn hcont
  refine ⟨max B 0, le_max_right B 0, fun y hy v ↦ ?_⟩
  have hnorm_le : ‖RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 p y‖ ≤ max B 0 := by
    have h1 := hB y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left B 0)
  have heq : σ.eval₂ ((extChartAt 𝓘(ℝ, E) p).symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y (Complex.I • v)) =
      RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 p y ![v, Complex.I • v] := by
    rw [SmoothBundleForm.eval₂_apply, RoughForm.inChartAt_apply]
    have hrange : Set.range (𝓘(ℝ, E) : E → E) = Set.univ := Set.range_id
    rw [hrange, mfderivWithin_univ]
    congr 1; ext j; fin_cases j <;> rfl
  rw [heq]
  have hop := (RoughForm.inChartAt (I := 𝓘(ℝ, E)) σ.1 p y).le_opNorm ![v, Complex.I • v]
  have hprod : (∏ j : Fin 2, ‖(![v, Complex.I • v] : Fin 2 → E) j‖) = ‖v‖ ^ 2 := by
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_smul,
      Complex.norm_I, one_mul, sq]
  rw [hprod, Real.norm_eq_abs] at hop
  exact (le_abs_self _).trans <| hop.trans (mul_le_mul_of_nonneg_right hnorm_le (sq_nonneg _))

private theorem exists_basis_quad_lower {n : ℕ} (hn1 : 1 ≤ n) (b : Module.Basis (Fin n) ℂ E) :
    ∃ c_min : ℝ, 0 < c_min ∧ ∀ v : E, c_min * ‖v‖ ^ 2 ≤ ∑ k : Fin n, ‖b.repr v k‖ ^ 2 := by
  let L : E ≃L[ℂ] (Fin n → ℂ) := b.equivFun.toContinuousLinearEquiv
  let Ls : (Fin n → ℂ) →L[ℂ] E := L.symm.toContinuousLinearMap
  have hL_pos : 0 < ‖Ls‖ := by
    have hne : Ls ≠ 0 := by
      intro h0
      have hv : L.symm (fun _ ↦ (1 : ℂ)) = 0 := by
        have := congrArg (fun f : (Fin n → ℂ) →L[ℂ] E ↦ f (fun _ ↦ 1)) h0
        simpa [Ls] using this
      have h1 : (fun _ : Fin n ↦ (1 : ℂ)) = 0 := L.symm.injective (hv.trans (map_zero _).symm)
      have := congrFun h1 ⟨0, hn1⟩
      norm_num at this
    exact norm_pos_iff.2 hne
  refine ⟨(‖Ls‖ ^ 2)⁻¹, by positivity, fun v ↦ ?_⟩
  have hv_le : ‖v‖ ≤ ‖Ls‖ * ‖L v‖ := by
    simpa only [Ls, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using Ls.le_opNorm (L v)
  have hmax : ‖L v‖ ^ 2 ≤ ∑ k : Fin n, ‖b.repr v k‖ ^ 2 := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn1⟩, Finset.mem_univ _⟩
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' hne (fun j : Fin n ↦ ‖L v j‖₊)
    have hLv : ‖L v‖ = ‖b.repr v k‖ := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup hne, hk]
      rfl
    rw [hLv]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖b.repr v j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hsq : ‖v‖ ^ 2 ≤ ‖Ls‖ ^ 2 * ‖L v‖ ^ 2 := by nlinarith [norm_nonneg v, norm_nonneg (L v)]
  calc (‖Ls‖ ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ (‖Ls‖ ^ 2)⁻¹ * (‖Ls‖ ^ 2 * ‖L v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = ‖L v‖ ^ 2 := by field_simp [hL_pos.ne']
    _ ≤ ∑ k : Fin n, ‖b.repr v k‖ ^ 2 := hmax

private theorem chart_psh_of_kahlerPotential {n : ℕ} (b : Module.Basis (Fin n) ℂ E)
    {c_min A Q : ℝ} (hc_min : 0 < c_min) (hA : 0 ≤ A)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials)
    (hq_ge : ∀ v : E, c_min * ‖v‖ ^ 2 ≤ ∑ k : Fin n, ‖b.repr v k‖ ^ 2)
    {p : M} {r : ℝ}
    (hsub : closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r) ⊆ (extChartAt 𝓘(ℝ, E) p).target)
    (hA_le : ∀ y ∈ closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r), ∀ v : E,
      σ.eval₂ ((extChartAt 𝓘(ℝ, E) p).symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm y (Complex.I • v)) ≤ A * ‖v‖ ^ 2)
    {y : E} (hy : y ∈ closedBall (extChartAt 𝓘(ℝ, E) p p) (8 * r)) (v : E) :
    0 ≤ lap2D (fun ζ : ℂ ↦
      φ ((extChartAt 𝓘(ℝ, E) p).symm (y + ζ • v)) +
        (A / (2 * c_min)) * (∑ k : Fin n, ‖b.repr (y + ζ • v) k‖ ^ 2) - Q) 0 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let e := extChartAt 𝓘(ℝ, E) p
  let q : E → ℝ := fun u ↦ ∑ k : Fin n, ‖b.repr u k‖ ^ 2
  have hq_c2 : ContDiff ℝ 2 q := by
    refine ContDiff.sum fun k _ ↦ ?_
    have hlin : ContDiff ℝ 2 (fun u : E ↦ b.repr u k) :=
      ((b.coord k).restrictScalars ℝ).toContinuousLinearMap.contDiff
    have hsq : (fun u : E ↦ ‖b.repr u k‖ ^ 2) =
        fun u : E ↦ ((b.repr u k).re) ^ 2 + ((b.repr u k).im) ^ 2 := by
      funext u; rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsq]
    exact ((Complex.reCLM.contDiff.comp hlin).pow 2).add
      ((Complex.imCLM.contDiff.comp hlin).pow 2)
  have hy_tgt : y ∈ e.target := hsub hy
  let Uγ : Set ℂ := (fun ζ : ℂ ↦ y + ζ • v) ⁻¹' e.target
  have hUγ : IsOpen Uγ := (isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).preimage
    (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℂ) ∈ Uγ := by simpa only [Uγ, mem_preimage, zero_smul, add_zero] using hy_tgt
  let γ : ℂ → M := fun ζ ↦ e.symm (y + ζ • v)
  have hγ_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) 2 γ Uγ := by
    have hlin : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, E) 2 (fun ζ : ℂ ↦ y + ζ • v) Uγ :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn.contMDiffOn
    exact ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) p).of_le
      (by simp)).comp hlin (mapsTo_preimage _ _)
  have hdd := lap2D_comp_holomorphic_curve_eq φ hUγ h0_mem hγ_hol
  have hmf1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ 0 (1 : ℂ) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v := by
    have hlin_d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ : ℂ ↦ y + ζ • v) 0 :=
      (((contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffAt (𝕜 := ℝ) (n := 2)
        (x := (0 : ℂ))).contMDiffAt).mdifferentiableAt (by norm_num)
    have hsym_d : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (y + (0 : ℂ) • v) := by
      rw [zero_smul, add_zero]
      exact (((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) p).of_le
        (by simp)).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ, E)) p).mem_nhds hy_tgt)).mdifferentiableAt
        (n := 2) (by norm_num)
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E))
      (x := (0 : ℂ)) hsym_d hlin_d
    have hlin1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ : ℂ ↦ y + ζ • v) 0 (1 : ℂ) = v := by
      have hd : HasFDerivAt (fun ζ : ℂ ↦ y + ζ • v)
          (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ) 0 :=
        (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ).hasFDerivAt.const_add y
      have hmd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ : ℂ ↦ y + ζ • v) 0
          (((ContinuousLinearMap.id ℂ ℂ).smulRight v).restrictScalars ℝ) :=
        hasMFDerivAt_iff_hasFDerivAt.2 hd
      rw [hmd.mfderiv]
      exact one_smul ℂ v
    have heval := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) (0 : ℂ) →L[ℝ]
        TangentSpace 𝓘(ℝ, E) (γ 0) ↦ L (1 : ℂ)) hcomp
    have hcomp_val : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ 0 (1 : ℂ) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (y + (0 : ℂ) • v)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun ζ : ℂ ↦ y + ζ • v) 0 (1 : ℂ)) := heval
    rw [hcomp_val, hlin1, zero_smul, add_zero]
  have hsym_hol_d : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) e.symm y :=
    (((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (n := (∞ : WithTop ℕ∞)) p).of_le
      (by simp)).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓘(ℂ, E)) p).mem_nhds hy_tgt)).mdifferentiableAt
      (n := 2) (by norm_num)
  have hJe := isPseudoholomorphicAt_ofComplexManifold_iff.2 hsym_hol_d
  have hJ_symm : SmoothAlmostComplexStructure.ofComplexManifold E M (e.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Complex.I • v) := by
    have hc2 := hJe.mfderiv_apply_commute v
    simpa only [SmoothAlmostComplexStructure.ofComplexManifold_apply] using hc2.symm
  have hγ0 : γ 0 = e.symm y := by simp [γ]
  have hmfI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) γ 0 (Complex.I : ℂ) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Complex.I • v) := by
    have hJγ := isPseudoholomorphicAt_ofComplexManifold_iff.2
      ((hγ_hol.contMDiffAt (hUγ.mem_nhds h0_mem)).mdifferentiableAt (by norm_num))
    have hc1 := hJγ.mfderiv_apply_commute (1 : ℂ)
    simp only [SmoothAlmostComplexStructure.ofComplexManifold_apply, smul_eq_mul, mul_one] at hc1
    rw [hc1, hmf1]
    exact (congrArg (fun x ↦
      (SmoothAlmostComplexStructure.ofComplexManifold E M).toEndomorphism x
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)) hγ0).trans hJ_symm
  rw [hmf1, hmfI, hγ0] at hdd
  have htame_nn : 0 ≤ (σ.perturbedForm φ).eval₂ (e.symm y)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Complex.I • v)) := by
    rw [← hJ_symm]
    by_cases hw0 : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v = 0
    · rw [hw0]
      have hJ0 : SmoothAlmostComplexStructure.ofComplexManifold E M (e.symm y) 0 = 0 :=
        map_zero _
      rw [hJ0]; simp
    · exact (SmoothTwoForm.tames_iff.1 (SmoothTwoForm.mem_kahlerPotentials_iff.1 hφ)
        (e.symm y) _ hw0).le
  have hpert : (σ.perturbedForm φ).eval₂ (e.symm y)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Complex.I • v)) =
      σ.eval₂ (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Complex.I • v)) +
      (realIDelDelBar E φ).eval₂ (e.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm y (Complex.I • v)) := by
    rw [SmoothTwoForm.perturbedForm_def, SmoothBundleForm.eval₂_add]
  have hφ_lap : -2 * A * ‖v‖ ^ 2 ≤ lap2D (φ ∘ γ) 0 := by
    have := hA_le y hy v; linarith
  have hφγ_c2 : ContDiffAt ℝ 2 (φ ∘ γ) 0 := by
    have hγ_r : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) 2 γ 0 := by
      simpa only [modelWithCornersSelf_restrictScalars] using
        (hγ_hol.contMDiffAt (hUγ.mem_nhds h0_mem)).restrictScalars ℝ
    exact contMDiffAt_iff_contDiffAt.1 ((φ.contMDiff.contMDiffAt.of_le (by simp)).comp 0 hγ_r)
  have hqγ_c2 : ContDiffAt ℝ 2 (fun ζ : ℂ ↦ q (y + ζ • v)) 0 :=
    (hq_c2.comp (contDiff_const.add (contDiff_id.smul contDiff_const))).contDiffAt
  have hrew : (fun ζ : ℂ ↦ φ (e.symm (y + ζ • v)) +
        (A / (2 * c_min)) * q (y + ζ • v) - Q) =
      fun ζ : ℂ ↦ ((φ ∘ γ) ζ + (A / (2 * c_min)) * q (y + ζ • v)) + (-Q) := by
    funext ζ; dsimp only [γ, Function.comp_apply]; ring
  change 0 ≤ lap2D (fun ζ : ℂ ↦ φ (e.symm (y + ζ • v)) + (A / (2 * c_min)) * q (y + ζ • v) - Q) 0
  rw [hrew, lap2D_add_const, lap2D_add hφγ_c2 (contDiffAt_const.mul hqγ_c2),
    lap2D_const_mul hqγ_c2, lap2D_basis_quad_sum b y v]
  have hK_ge : 2 * A * ‖v‖ ^ 2 ≤ 4 * (A / (2 * c_min)) * ∑ k : Fin n, ‖b.repr v k‖ ^ 2 := by
    have h1 : 4 * (A / (2 * c_min)) * (c_min * ‖v‖ ^ 2) = 2 * A * ‖v‖ ^ 2 := by
      field_simp [hc_min.ne']; ring
    have h2 := mul_le_mul_of_nonneg_left (hq_ge v) (by positivity : 0 ≤ 4 * (A / (2 * c_min)))
    linarith
  linarith

/-- **Tian's α-invariant (normalized potentials)**:
on a compact connected nonempty Hausdorff complex manifold `M` with a Kähler form `σ`, there exist
`α > 0` and `C > 0` (depending only on `M` and `σ`) such that for every smooth Kähler potential
`φ ∈ σ.kahlerPotentials` with `φ ≤ 0` everywhere and `φ x₀ = 0` at some point `x₀`,
`∫ x : KahlerSpace hσ, Real.exp (-α * φ x.ofWithMetric) ∂kahlerVolume hσ ≤ C`. -/
theorem exists_tian_alpha_invariant_normalized [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ φ ∈ σ.kahlerPotentials, (∀ x : M, φ x ≤ 0) → (∃ x₀ : M, φ x₀ = 0) →
        ∫ x : KahlerSpace hσ, Real.exp (-α * φ x.ofWithMetric) ∂kahlerVolume hσ ≤ C := by
  classical
  let _ : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let _ := kahlerRiemannianBundleAux hσ
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 0 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContinuousRiemannianBundle
      hσ.toContMDiffRiemannianMetric.toContinuousRiemannianMetric
  let _ : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M :=
    IsManifold.of_le (n := (∞ : WithTop ℕ∞))
      (by rw [show (∞ : WithTop ℕ∞) + 1 = (∞ : WithTop ℕ∞) from by norm_cast])
  set n : ℕ := Module.finrank ℂ E
  by_cases hn0 : n = 0
  · have : Subsingleton E := Module.finrank_zero_iff.1 hn0
    have hdisc : ∀ x : M, IsOpen ({x} : Set M) := fun x ↦ by
      have heq : (extChartAt 𝓘(ℝ, E) x).source = {x} := by
        ext y
        simp only [mem_singleton_iff]
        refine ⟨fun hy ↦ (extChartAt 𝓘(ℝ, E) x).injOn hy (mem_extChartAt_source x)
          (Subsingleton.elim _ _), fun hy ↦ ?_⟩
        rw [hy]; exact mem_extChartAt_source x
      rw [← heq]; exact isOpen_extChartAt_source x
    have hsub : Subsingleton M := by
      refine ⟨fun x y ↦ ?_⟩
      by_contra hxy
      have h1 : IsOpen ({x} : Set M) := hdisc x
      have h2 : IsOpen ({x}ᶜ : Set M) := isOpen_compl_iff.2 isClosed_singleton
      have hconn := isPreconnected_univ {x} ({x}ᶜ) h1 h2 (fun z _ ↦ em (z = x))
        ⟨x, mem_univ x, rfl⟩ ⟨y, mem_univ y, fun hy ↦ hxy hy.symm⟩
      rcases hconn with ⟨z, _, hz1, hz2⟩
      exact hz2 hz1
    have hvol_pos : 0 < riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ) := by
      have : Nonempty (KahlerSpace hσ) :=
        Nonempty.map (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) inferInstance
      exact riemannianTotalVolume_pos
    refine ⟨1, riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ), one_pos, hvol_pos, ?_⟩
    rintro φ _ _ ⟨x₀, hx₀⟩
    have hφ0 : ∀ x : M, φ x = 0 := fun x ↦ by rw [Subsingleton.elim x x₀, hx₀]
    simp_rw [hφ0, mul_zero, Real.exp_zero, integral_const, smul_eq_mul, mul_one,
      ← riemannianTotalVolume_def]
    exact le_rfl
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    let b : Module.Basis (Fin n) ℂ E := Module.finBasisOfFinrankEq ℂ E rfl
    let q : E → ℝ := fun y ↦ ∑ k : Fin n, ‖b.repr y k‖ ^ 2
    have hq_nn : ∀ y : E, 0 ≤ q y := fun y ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hq_c2 : ContDiff ℝ 2 q := by
      refine ContDiff.sum fun k _ ↦ ?_
      have hlin : ContDiff ℝ 2 (fun y : E ↦ b.repr y k) :=
        ((b.coord k).restrictScalars ℝ).toContinuousLinearMap.contDiff
      have hsq : (fun y : E ↦ ‖b.repr y k‖ ^ 2) =
          fun y : E ↦ ((b.repr y k).re) ^ 2 + ((b.repr y k).im) ^ 2 := by
        funext y; rw [Complex.sq_norm, Complex.normSq_apply]; ring
      rw [hsq]
      exact ((Complex.reCLM.contDiff.comp hlin).pow 2).add
        ((Complex.imCLM.contDiff.comp hlin).pow 2)
    obtain ⟨c_min, hc_min, hq_ge⟩ := exists_basis_quad_lower hn1 b
    obtain ⟨N, hN, p, r, hr_pos, hr_sub, hcover⟩ := exists_fin_cover_balls (E := E) (M := M)
    let e : Fin N → PartialEquiv M E := fun i ↦ extChartAt 𝓘(ℝ, E) (p i)
    let y₀ : Fin N → E := fun i ↦ e i (p i)
    let U : Fin N → Set M := fun i ↦ (e i).source ∩ (e i) ⁻¹' Metric.ball (y₀ i) (r i)
    have hU_open : ∀ i : Fin N, IsOpen (U i) := fun i ↦
      (continuousOn_extChartAt (I := 𝓘(ℝ, E)) (p i)).isOpen_inter_preimage
        (isOpen_extChartAt_source (p i)) isOpen_ball
    have hp_mem : ∀ i : Fin N, p i ∈ U i := fun i ↦
      ⟨mem_extChartAt_source (p i), mem_ball_self (hr_pos i)⟩
    let μ : Measure E := (Module.finBasis ℝ E).addHaar
    choose A_c hA_nn hA_le using fun i ↦ exists_chart_kahler_bound σ (p i) (r i) (hr_sub i)
    let K_c : Fin N → ℝ := fun i ↦ A_c i / (2 * c_min)
    have hK_nn : ∀ i : Fin N, 0 ≤ K_c i := fun i ↦ div_nonneg (hA_nn i) (by positivity)
    have hex_Q : ∀ i : Fin N, ∃ Q : ℝ, 0 ≤ Q ∧
        ∀ y ∈ closedBall (y₀ i) (8 * r i), K_c i * q y ≤ Q := fun i ↦ by
      obtain ⟨M_q, hMq⟩ := (isCompact_closedBall (y₀ i) (8 * r i)).exists_bound_of_continuousOn
        (continuous_const.mul hq_c2.continuous).continuousOn
      refine ⟨max M_q 0, le_max_right M_q 0, fun y hy ↦ ?_⟩
      have h1 : |K_c i * q y| ≤ M_q := by
        have := hMq y hy
        simpa only [Real.norm_eq_abs, Pi.mul_apply] using this
      exact (le_abs_self _).trans (h1.trans (le_max_left M_q 0))
    choose Q_c hQ_nn hQ_le using hex_Q
    have hex_D : ∀ i : Fin N, ∃ D : ℝ, 0 < D ∧
        ∀ y ∈ Metric.ball (y₀ i) (r i),
          TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y) ≤ D := fun i ↦ by
      have hsub_r : closedBall (y₀ i) (r i) ⊆ (e i).target :=
        (closedBall_subset_closedBall (by linarith [hr_pos i])).trans (hr_sub i)
      have hρ_cont : ContinuousOn
          (fun y : E ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y))
          (closedBall (y₀ i) (r i)) :=
        (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) (p i)).continuousOn.comp
          ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).mono hsub_r)
          fun y hy ↦ by
            have hsrc : (e i).symm y ∈ (chartAt E (p i)).source :=
              (extChartAt_source (I := 𝓘(ℝ, E)) (p i)) ▸ (e i).map_target (hsub_r hy)
            simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
      obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall (y₀ i) (r i)).exists_bound_of_continuousOn hρ_cont
      refine ⟨max D₀ 1, lt_of_lt_of_le one_pos (le_max_right D₀ 1), fun y hy ↦ ?_⟩
      have h1 : |TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y)| ≤ D₀ := by
        simpa only [Real.norm_eq_abs] using hD₀ y (ball_subset_closedBall hy)
      exact (le_abs_self _).trans (h1.trans (le_max_left D₀ 1))
    choose D_c hD_pos hD_le using hex_D
    have hex_m : ∃ m_min : ℝ, 0 < m_min ∧
        ∀ i j : Fin N, (U i ∩ U j).Nonempty → m_min ≤ μ.real ((e i) '' (U i ∩ U j)) := by
      let ov : Fin N × Fin N → ℝ := fun ij ↦
        if (U ij.1 ∩ U ij.2).Nonempty then μ.real ((e ij.1) '' (U ij.1 ∩ U ij.2)) else 1
      have hov_pos : ∀ ij : Fin N × Fin N, 0 < ov ij := fun ij ↦ by
        dsimp only [ov]
        split_ifs with hne
        · have hopen_img : IsOpen ((e ij.1) '' (U ij.1 ∩ U ij.2)) := by
            have hsub_src : U ij.1 ∩ U ij.2 ⊆ (e ij.1).source :=
              inter_subset_left.trans inter_subset_left
            have hpre : (e ij.1) '' (U ij.1 ∩ U ij.2) =
                (e ij.1).target ∩ (e ij.1).symm ⁻¹' (U ij.1 ∩ U ij.2) := by
              ext y
              constructor
              · rintro ⟨x, hx, rfl⟩
                exact ⟨(e ij.1).map_source (hsub_src hx),
                  mem_preimage.2 (by rwa [(e ij.1).left_inv (hsub_src hx)])⟩
              · rintro ⟨hy, hxy⟩
                exact ⟨(e ij.1).symm y, hxy, (e ij.1).right_inv hy⟩
            rw [hpre]
            exact (continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p ij.1)).isOpen_inter_preimage
              (isOpen_extChartAt_target (p ij.1)) ((hU_open ij.1).inter (hU_open ij.2))
          have himg_sub : (e ij.1) '' (U ij.1 ∩ U ij.2) ⊆ Metric.ball (y₀ ij.1) (r ij.1) := by
            rintro y ⟨x, hx, rfl⟩; exact hx.1.2
          rw [Measure.real_def]
          exact ENNReal.toReal_pos (hopen_img.measure_pos μ (hne.image _)).ne'
            (lt_of_le_of_lt (measure_mono himg_sub) measure_ball_lt_top).ne
        · exact one_pos
      have hne_fin : (Finset.univ : Finset (Fin N × Fin N)).Nonempty :=
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
      refine ⟨Finset.univ.inf' hne_fin ov, (Finset.lt_inf'_iff hne_fin).2 fun ij _ ↦ hov_pos ij,
        fun i j hne ↦ ?_⟩
      have hle := Finset.inf'_le ov (Finset.mem_univ (i, j))
      simpa only [ov, hne, ↓reduceIte] using hle
    obtain ⟨m_min, hm_pos, hm_le⟩ := hex_m
    let V_c : Fin N → ℝ := fun i ↦ μ.real (Metric.ball (0 : E) (2 * r i))
    have hV_pos : ∀ i : Fin N, 0 < V_c i := fun i ↦ by
      have h2r : 0 < 2 * r i := mul_pos two_pos (hr_pos i)
      dsimp only [V_c]; rw [Measure.real_def]
      exact ENNReal.toReal_pos (isOpen_ball.measure_pos μ (nonempty_ball.2 h2r)).ne'
        measure_ball_lt_top.ne
    have hne_N : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    let L : ℝ := Finset.univ.sup' hne_N (fun i ↦ V_c i / m_min) + 1
    have hL_ge1 : 1 ≤ L := by
      have : 0 ≤ Finset.univ.sup' hne_N (fun i ↦ V_c i / m_min) :=
        le_trans (div_nonneg (hV_pos ⟨0, hN⟩).le hm_pos.le)
          (Finset.le_sup' (fun i ↦ V_c i / m_min) (Finset.mem_univ ⟨0, hN⟩))
      linarith
    let Q_max : ℝ := Finset.univ.sup' hne_N Q_c
    have hQ_max_nn : 0 ≤ Q_max :=
      le_trans (hQ_nn ⟨0, hN⟩) (Finset.le_sup' Q_c (Finset.mem_univ ⟨0, hN⟩))
    have hQ_max_ge : ∀ i : Fin N, Q_c i ≤ Q_max := fun i ↦
      Finset.le_sup' Q_c (Finset.mem_univ i)
    let B : ℕ → ℝ := Nat.rec 0 (fun _ acc ↦ L * (acc + Q_max))
    have hB_nn : ∀ k : ℕ, 0 ≤ B k := fun k ↦ by
      induction k with
      | zero => exact le_rfl
      | succ k ih => change 0 ≤ L * (B k + Q_max); nlinarith
    have hB_mono : ∀ k : ℕ, B k ≤ B (k + 1) := fun k ↦ by
      change B k ≤ L * (B k + Q_max); nlinarith [hB_nn k]
    let M_unif : ℝ := B N + Q_max
    have hM_unif_nn : 0 ≤ M_unif := add_nonneg (hB_nn N) hQ_max_nn
    let α : ℝ := Real.log (6 / 5) / (M_unif + 1)
    have hα_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (by linarith)
    let C_ball : ℝ := (2 * Real.pi * Real.log 2)⁻¹ * μ.real (Metric.ball (0 : E) 2) *
      (50 * Real.pi * Real.exp (981 * Real.log (6 / 5)))
    have hC_ball_pos : 0 < C_ball := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hvol2 : 0 < μ.real (Metric.ball (0 : E) 2) := by
        rw [Measure.real_def]
        exact ENNReal.toReal_pos (isOpen_ball.measure_pos μ (nonempty_ball.2 (by norm_num))).ne'
          measure_ball_lt_top.ne
      dsimp only [C_ball]; positivity
    let C_tot : ℝ := ∑ i : Fin N, D_c i * (2 * r i) ^ (2 * n) * C_ball
    have hC_tot_pos : 0 < C_tot :=
      Finset.sum_pos (fun i _ ↦ by have := hD_pos i; have := hr_pos i; positivity) hne_N
    refine ⟨α, C_tot, hα_pos, hC_tot_pos, ?_⟩
    rintro φ hφ hφ_le0 ⟨x₀, hx₀⟩
    let h_c : Fin N → E → ℝ := fun i y ↦ φ ((e i).symm y) + K_c i * q y - Q_c i
    have hh_cd : ∀ i : Fin N, ContDiffOn ℝ 2 (h_c i) (e i).target := fun i ↦ by
      have hφ_chart : ContDiffOn ℝ 2 (fun y : E ↦ φ ((e i).symm y)) (e i).target := by
        have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (φ ∘ (e i).symm) (e i).target :=
          ((φ.contMDiff.contMDiffOn (s := Set.univ)).of_le (by simp)).comp
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := (∞ : WithTop ℕ∞)) (p i)).of_le
              (by simp))
            (fun _ _ ↦ mem_univ _)
        exact contMDiffOn_iff_contDiffOn.1 h1
      exact (hφ_chart.add (contDiffOn_const.mul hq_c2.contDiffOn)).sub contDiffOn_const
    have hh_le_φ : ∀ i : Fin N, ∀ y ∈ closedBall (y₀ i) (8 * r i),
        h_c i y ≤ φ ((e i).symm y) := fun i y hy ↦ by
      dsimp only [h_c]; linarith [hQ_le i y hy]
    have hh_le0 : ∀ i : Fin N, ∀ y ∈ closedBall (y₀ i) (8 * r i), h_c i y ≤ 0 := fun i y hy ↦
      (hh_le_φ i y hy).trans (hφ_le0 _)
    have hh_ge : ∀ i : Fin N, ∀ y ∈ closedBall (y₀ i) (8 * r i),
        φ ((e i).symm y) - Q_c i ≤ h_c i y := fun i y _ ↦ by
      dsimp only [h_c]; nlinarith [hK_nn i, hq_nn y]
    have hh_psh : ∀ i : Fin N, ∀ y ∈ closedBall (y₀ i) (8 * r i), ∀ v : E,
        0 ≤ lap2D (fun ζ : ℂ ↦ h_c i (y + ζ • v)) 0 := fun i y hy v ↦
      chart_psh_of_kahlerPotential b hc_min (hA_nn i) hφ hq_ge (hr_sub i) (hA_le i) hy v
    -- One-step Harnack propagation across overlapping charts
    have hstep : ∀ i j : Fin N, ∀ M_cur : ℝ, 0 ≤ M_cur →
        (∃ x ∈ U i, -M_cur ≤ φ x) → (U i ∩ U j).Nonempty →
        ∃ x ∈ U j, -(L * (M_cur + Q_max)) ≤ φ x := by
      rintro i j M_cur hM_nn ⟨x_i, hx_i, hφ_xi⟩ hne
      let z₀ : E := e i x_i
      have hz₀_ball : z₀ ∈ Metric.ball (y₀ i) (r i) := hx_i.2
      have hz₀_norm : ‖z₀ - y₀ i‖ < r i := by simpa only [mem_ball, dist_eq_norm] using hz₀_ball
      have hcb_sub : closedBall z₀ (2 * r i) ⊆ closedBall (y₀ i) (8 * r i) := fun y hy ↦ by
        rw [mem_closedBall, dist_eq_norm] at hy ⊢
        calc ‖y - y₀ i‖ ≤ ‖y - z₀‖ + ‖z₀ - y₀ i‖ := norm_sub_le_norm_sub_add_norm_sub y z₀ (y₀ i)
          _ ≤ 2 * r i + r i := add_le_add hy hz₀_norm.le
          _ ≤ 8 * r i := by linarith [hr_pos i]
      have h2r : 0 < 2 * r i := mul_pos two_pos (hr_pos i)
      have hmv := ball_meanValue_le μ (isOpen_extChartAt_target (p i)) h2r
        (hcb_sub.trans (hr_sub i)) (hh_cd i) (fun z hz v ↦ hh_psh i z (hcb_sub hz) v)
      have hz₀_val : -(M_cur + Q_c i) ≤ h_c i z₀ := by
        have h1 := hh_ge i z₀ (hcb_sub (mem_closedBall_self h2r.le))
        rw [(e i).left_inv hx_i.1] at h1
        linarith
      have hvol_eq : μ.real (Metric.ball z₀ (2 * r i)) = V_c i := by
        simp [V_c, Measure.real_def, Measure.addHaar_ball_center]
      rw [hvol_eq] at hmv
      have hint_bound : ∫ y in Metric.ball z₀ (2 * r i), -h_c i y ∂μ ≤ V_c i * (M_cur + Q_c i) := by
        rw [integral_neg]
        have h1 : -(M_cur + Q_c i) ≤ (V_c i)⁻¹ * ∫ y in Metric.ball z₀ (2 * r i), h_c i y ∂μ :=
          hz₀_val.trans hmv
        have h2 := mul_le_mul_of_nonneg_left h1 (hV_pos i).le
        rw [← mul_assoc, mul_inv_cancel₀ (hV_pos i).ne', one_mul] at h2
        linarith
      let W : Set E := (e i) '' (U i ∩ U j)
      have hW_sub : W ⊆ Metric.ball z₀ (2 * r i) := by
        rintro y ⟨x, hx, rfl⟩
        rw [mem_ball, dist_eq_norm]
        have hx_norm : ‖e i x - y₀ i‖ < r i := by
          simpa only [mem_ball, dist_eq_norm] using mem_preimage.1 hx.1.2
        calc ‖e i x - z₀‖ ≤ ‖e i x - y₀ i‖ + ‖y₀ i - z₀‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ = ‖e i x - y₀ i‖ + ‖z₀ - y₀ i‖ := by rw [norm_sub_rev (y₀ i) z₀]
          _ < r i + r i := add_lt_add hx_norm hz₀_norm
          _ = 2 * r i := by ring
      have hW_meas : MeasurableSet W := by
        have hsub_src : U i ∩ U j ⊆ (e i).source := inter_subset_left.trans inter_subset_left
        have hpre : W = (e i).target ∩ (e i).symm ⁻¹' (U i ∩ U j) := by
          ext y
          constructor
          · rintro ⟨x, hx, rfl⟩
            exact ⟨(e i).map_source (hsub_src hx),
              mem_preimage.2 (by rwa [(e i).left_inv (hsub_src hx)])⟩
          · rintro ⟨hy, hxy⟩
            exact ⟨(e i).symm y, hxy, (e i).right_inv hy⟩
        rw [hpre]
        exact ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).isOpen_inter_preimage
          (isOpen_extChartAt_target (p i)) ((hU_open i).inter (hU_open j))).measurableSet
      have hh_int_ball : IntegrableOn (fun y : E ↦ -h_c i y) (Metric.ball z₀ (2 * r i)) μ :=
        (((hh_cd i).continuousOn.mono (hcb_sub.trans (hr_sub i))).neg.integrableOn_compact
          (isCompact_closedBall z₀ (2 * r i))).mono_set ball_subset_closedBall
      have hW_int : ∫ y in W, -h_c i y ∂μ ≤ V_c i * (M_cur + Q_c i) := by
        refine (setIntegral_mono_set hh_int_ball ?_ hW_sub.eventuallySubset).trans hint_bound
        exact ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
          neg_nonneg.2 (hh_le0 i y (hcb_sub (ball_subset_closedBall hy)))
      have hW_vol : m_min ≤ μ.real W := hm_le i j hne
      have hW_vol_pos : 0 < μ.real W := lt_of_lt_of_le hm_pos hW_vol
      by_contra hcontra
      push Not at hcontra
      have hgt : ∀ y ∈ W, L * (M_cur + Q_max) < -h_c i y := by
        rintro y ⟨x, hx, rfl⟩
        have hφx : φ x < -(L * (M_cur + Q_max)) := hcontra x hx.2
        have hmem8 : e i x ∈ closedBall (y₀ i) (8 * r i) :=
          hcb_sub (ball_subset_closedBall (hW_sub ⟨x, hx, rfl⟩))
        have hle := hh_le_φ i (e i x) hmem8
        rw [(e i).left_inv hx.1.1] at hle
        linarith
      have hlt_int : μ.real W * (L * (M_cur + Q_max)) ≤ ∫ y in W, -h_c i y ∂μ := by
        have hW_fin : μ W ≠ ⊤ := (lt_of_le_of_lt (measure_mono hW_sub) measure_ball_lt_top).ne
        have h1 : ∫ _y in W, L * (M_cur + Q_max) ∂μ ≤ ∫ y in W, -h_c i y ∂μ :=
          setIntegral_mono_on (integrableOn_const (hs := hW_fin))
            (hh_int_ball.mono_set hW_sub) hW_meas fun y hy ↦ (hgt y hy).le
        rwa [setIntegral_const, smul_eq_mul] at h1
      have hQ : M_cur + Q_c i ≤ M_cur + Q_max := by linarith [hQ_max_ge i]
      have hL_strict : V_c i / m_min < L := by
        have := Finset.le_sup' (fun k ↦ V_c k / m_min) (Finset.mem_univ i)
        linarith
      have hVm : V_c i < m_min * L :=
        ((div_lt_iff₀ hm_pos).1 hL_strict).trans_eq (mul_comm _ _)
      have hVW : V_c i < μ.real W * L :=
        lt_of_lt_of_le hVm (mul_le_mul_of_nonneg_right hW_vol (by linarith))
      rcases eq_or_lt_of_le (add_nonneg hM_nn hQ_max_nn) with hzero | hpos
      · have hMc0 : M_cur + Q_c i = 0 := by linarith [hQ_nn i]
        have h3 : ∫ y in W, -h_c i y ∂μ = 0 := by
          have hle0' : ∫ y in W, -h_c i y ∂μ ≤ 0 := by
            rw [hMc0, mul_zero] at hW_int; exact hW_int
          have hge0' : 0 ≤ ∫ y in W, -h_c i y ∂μ :=
            setIntegral_nonneg hW_meas fun y hy ↦
              neg_nonneg.2 (hh_le0 i y (hcb_sub (ball_subset_closedBall (hW_sub hy))))
          linarith
        have hne_pt : ∀ᵐ y ∂(μ.restrict W), -h_c i y = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae
            (ae_restrict_of_forall_mem hW_meas fun y hy ↦
              neg_nonneg.2 (hh_le0 i y (hcb_sub (ball_subset_closedBall (hW_sub hy)))))
            (hh_int_ball.mono_set hW_sub)).1 h3
        have hW_pos : μ W ≠ 0 := by
          intro h0; rw [Measure.real_def, h0] at hW_vol_pos; simp at hW_vol_pos
        have hae_gt : ∀ᵐ y ∂(μ.restrict W), 0 < -h_c i y :=
          ae_restrict_of_forall_mem hW_meas fun y hy ↦ by
            have h1 := hgt y hy
            rw [← hzero, mul_zero] at h1
            exact h1
        have hfalse : ∀ᵐ y ∂(μ.restrict W), False := by
          filter_upwards [hne_pt, hae_gt] with y h1 h2; linarith
        rw [ae_iff] at hfalse
        simp only [not_false_eq_true, ofPred_true, Measure.restrict_apply_univ] at hfalse
        exact hW_pos hfalse
      · have hstrict : V_c i * (M_cur + Q_c i) < μ.real W * (L * (M_cur + Q_max)) := by
          calc V_c i * (M_cur + Q_c i) ≤ V_c i * (M_cur + Q_max) :=
                mul_le_mul_of_nonneg_left hQ (hV_pos i).le
            _ < (μ.real W * L) * (M_cur + Q_max) := mul_lt_mul_of_pos_right hVW hpos
            _ = μ.real W * (L * (M_cur + Q_max)) := by ring
        linarith
    -- Finite-graph connectedness induction
    let S : ℕ → Finset (Fin N) := fun k ↦
      Finset.univ.filter fun i ↦ ∃ x ∈ U i, -B k ≤ φ x
    have hS0_ne : (S 0).Nonempty := by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x₀)
      exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, x₀, hi₀, by simp [B, hx₀]⟩⟩
    have hS_sub : ∀ k : ℕ, S k ⊆ S (k + 1) := fun k i hi ↦ by
      rcases Finset.mem_filter.1 hi with ⟨_, x, hx, hle⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, x, hx, by linarith [hB_mono k]⟩
    have hSk_ne : ∀ k : ℕ, (S k).Nonempty := fun k ↦ by
      induction k with
      | zero => exact hS0_ne
      | succ m ih => exact ih.mono (hS_sub m)
    have hS_grow : ∀ k : ℕ, S k = Finset.univ ∨ (S k).card < (S (k + 1)).card := fun k ↦ by
      by_cases hall : S k = Finset.univ
      · exact Or.inl hall
      · refine Or.inr ?_
        have hcomp_ne : (Finset.univ \ S k).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub; exact hall (Finset.eq_univ_iff_forall.2 fun i ↦ hsub (Finset.mem_univ i))
        let O₁ : Set M := ⋃ i ∈ S k, U i
        let O₂ : Set M := ⋃ j ∈ Finset.univ \ S k, U j
        have hO₁_open : IsOpen O₁ := isOpen_biUnion fun i _ ↦ hU_open i
        have hO₂_open : IsOpen O₂ := isOpen_biUnion fun j _ ↦ hU_open j
        have hO_cov : (Set.univ : Set M) ⊆ O₁ ∪ O₂ := fun x _ ↦ by
          obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x)
          by_cases his : i ∈ S k
          · exact Or.inl (mem_biUnion his hi)
          · exact Or.inr (mem_biUnion (Finset.mem_sdiff.2 ⟨Finset.mem_univ i, his⟩) hi)
        have hO₁_ne : (Set.univ ∩ O₁).Nonempty := by
          obtain ⟨i, hi⟩ := hSk_ne k; exact ⟨p i, mem_univ _, mem_biUnion hi (hp_mem i)⟩
        have hO₂_ne : (Set.univ ∩ O₂).Nonempty := by
          obtain ⟨j, hj⟩ := hcomp_ne; exact ⟨p j, mem_univ _, mem_biUnion hj (hp_mem j)⟩
        obtain ⟨x, _, hx1, hx2⟩ :=
          isPreconnected_univ O₁ O₂ hO₁_open hO₂_open hO_cov hO₁_ne hO₂_ne
        obtain ⟨i, hiS, hxi⟩ := mem_iUnion₂.1 hx1
        obtain ⟨j, hjS, hxj⟩ := mem_iUnion₂.1 hx2
        have hj_not : j ∉ S k := (Finset.mem_sdiff.1 hjS).2
        obtain ⟨_, x_i, hx_i, hφ_i⟩ := Finset.mem_filter.1 hiS
        obtain ⟨x_j, hx_j, hφ_j⟩ := hstep i j (B k) (hB_nn k) ⟨x_i, hx_i, hφ_i⟩ ⟨x, hxi, hxj⟩
        have hj_in : j ∈ S (k + 1) := Finset.mem_filter.2 ⟨Finset.mem_univ j, x_j, hx_j, hφ_j⟩
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨hS_sub k, fun heq ↦ hj_not (heq ▸ hj_in)⟩)
    have hcard_ge : ∀ k : ℕ, S k = Finset.univ ∨ k + 1 ≤ (S k).card := fun k ↦ by
      induction k with
      | zero => exact Or.inr (Finset.card_pos.2 hS0_ne)
      | succ k ih =>
        rcases ih with hall | hcard
        · left
          exact Finset.eq_univ_iff_forall.2 fun i ↦ hS_sub k (hall.symm ▸ Finset.mem_univ i)
        · rcases hS_grow k with hall | hlt
          · left
            exact Finset.eq_univ_iff_forall.2 fun i ↦ hS_sub k (hall.symm ▸ Finset.mem_univ i)
          · right; omega
    have hSN : S N = Finset.univ := by
      rcases hcard_ge N with hall | hcard
      · exact hall
      · exfalso
        have hle : (S N).card ≤ N := by
          simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ (S N)
        omega
    -- Local exponential integral on each chart U i
    have hchart_exp : ∀ i : Fin N,
        ∫ x in U i, Real.exp (-α * φ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
          D_c i * (2 * r i) ^ (2 * n) * C_ball := by
      intro i
      have hi_mem : i ∈ S N := hSN.symm ▸ Finset.mem_univ i
      obtain ⟨_, x_i, hx_i, hφ_xi⟩ := Finset.mem_filter.1 hi_mem
      have h2r : 0 < 2 * r i := mul_pos two_pos (hr_pos i)
      let z₀ : E := e i x_i
      have hz₀_ball : z₀ ∈ Metric.ball (y₀ i) (r i) := hx_i.2
      have hz₀_norm : ‖z₀ - y₀ i‖ < r i := by simpa only [mem_ball, dist_eq_norm] using hz₀_ball
      let T : E → E := fun w ↦ z₀ + (2 * r i) • w
      let g : E → ℝ := fun w ↦ h_c i (T w)
      let Ug : Set E := T ⁻¹' (e i).target
      have hUg : IsOpen Ug := (isOpen_extChartAt_target (p i)).preimage
        (continuous_const.add (continuous_const.smul continuous_id))
      have hT_sub8 : ∀ w ∈ closedBall (0 : E) 3, T w ∈ closedBall (y₀ i) (8 * r i) := fun w hw ↦ by
        rw [mem_closedBall, dist_eq_norm]
        have hw3 : ‖w‖ ≤ 3 := mem_closedBall_zero_iff.1 hw
        calc ‖z₀ + (2 * r i) • w - y₀ i‖
            = ‖(z₀ - y₀ i) + (2 * r i) • w‖ := by congr 1; abel
          _ ≤ ‖z₀ - y₀ i‖ + ‖(2 * r i) • w‖ := norm_add_le _ _
          _ ≤ r i + 2 * r i * 3 := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2r]
              nlinarith [hr_pos i, hz₀_norm]
          _ ≤ 8 * r i := by linarith [hr_pos i]
      have hsubg : closedBall (0 : E) 3 ⊆ Ug := fun w hw ↦ hr_sub i (hT_sub8 w hw)
      have hhg : ContDiffOn ℝ 2 g Ug :=
        (hh_cd i).comp (contDiff_const.add (contDiff_const.smul contDiff_id)).contDiffOn
          (mapsTo_preimage _ _)
      have hpshg : ∀ w ∈ closedBall (0 : E) 3, ∀ v : E,
          0 ≤ lap2D (fun ζ : ℂ ↦ g (w + ζ • v)) 0 := fun w hw v ↦ by
        have hrew : (fun ζ : ℂ ↦ g (w + ζ • v)) =
            fun ζ : ℂ ↦ h_c i (T w + ζ • ((2 * r i) • v)) := by
          funext ζ; dsimp only [g, T]
          rw [smul_add, ← add_assoc, smul_comm]
        rw [hrew]
        exact hh_psh i (T w) (hT_sub8 w hw) ((2 * r i) • v)
      have hleg : ∀ w ∈ closedBall (0 : E) 3, g w ≤ 0 := fun w hw ↦ hh_le0 i (T w) (hT_sub8 w hw)
      have h0g : -M_unif ≤ g 0 := by
        have hT0 : T 0 = z₀ := by simp [T]
        have hz0_8 : z₀ ∈ closedBall (y₀ i) (8 * r i) :=
          hT0 ▸ hT_sub8 0 (mem_closedBall_self (by norm_num))
        have hge := hh_ge i z₀ hz0_8
        rw [(e i).left_inv hx_i.1] at hge
        have hQ := hQ_max_ge i
        dsimp only [g, M_unif]; rw [hT0]; linarith
      have hball_exp := ball_exp_integral_le μ hn1 hUg hsubg hhg hpshg hleg hM_unif_nn h0g
        hα_pos.le le_rfl
      have hsub_img : Metric.ball (y₀ i) (r i) ⊆ T '' Metric.ball (0 : E) 1 := by
        intro y hy
        refine ⟨(2 * r i)⁻¹ • (y - z₀), ?_, ?_⟩
        · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 h2r)]
          have hy_norm : ‖y - y₀ i‖ < r i := by simpa only [mem_ball, dist_eq_norm] using hy
          have hd : ‖y - z₀‖ < 2 * r i := by
            calc ‖y - z₀‖ ≤ ‖y - y₀ i‖ + ‖y₀ i - z₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ = ‖y - y₀ i‖ + ‖z₀ - y₀ i‖ := by rw [norm_sub_rev (y₀ i) z₀]
              _ < r i + r i := add_lt_add hy_norm hz₀_norm
              _ = 2 * r i := by ring
          exact (inv_mul_lt_iff₀ h2r).2 (by simpa only [mul_one] using hd)
        · dsimp only [T]; rw [smul_smul, mul_inv_cancel₀ h2r.ne', one_smul, add_sub_cancel]
      have hchg_T : ∫ y in T '' Metric.ball (0 : E) 1, Real.exp (-α * h_c i y) ∂μ =
          (2 * r i) ^ (2 * n) * ∫ w in Metric.ball (0 : E) 1, Real.exp (-α * g w) ∂μ := by
        have hL : T = fun w ↦ z₀ + (((2 * r i : ℝ) : ℂ) • w) := by
          funext w; dsimp only [T]; rw [Complex.coe_smul]
        let fT : E →L[ℝ] E :=
          (((2 * r i : ℝ) : ℂ) • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
        have hfd : ∀ w ∈ Metric.ball (0 : E) 1,
            HasFDerivWithinAt T fT (Metric.ball (0 : E) 1) w := fun w _ ↦ by
          have h1 : HasFDerivAt T fT w := by rw [hL]; exact fT.hasFDerivAt.const_add z₀
          exact h1.hasFDerivWithinAt
        have hinj : InjOn T (Metric.ball (0 : E) 1) := fun w₁ _ w₂ _ heq ↦
          smul_right_injective E h2r.ne' (add_left_cancel heq)
        rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ measurableSet_ball
          hfd hinj]
        have hdet : |fT.det| = (2 * r i) ^ (2 * n) := by
          rw [det_real_complex_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h2r,
            abs_of_nonneg (by positivity)]
        simp_rw [hdet, smul_eq_mul]
        rw [integral_const_mul]
      have hU_sub_src : U i ⊆ (chartAt E (p i)).source := by
        rw [← extChartAt_source (I := 𝓘(ℝ, E))]; exact inter_subset_left
      have heU : (e i) '' (U i) = Metric.ball (y₀ i) (r i) := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx.2
        · intro hy
          have hyt : y ∈ (e i).target :=
            hr_sub i (ball_subset_closedBall (ball_subset_ball (by linarith [hr_pos i]) hy))
          refine ⟨(e i).symm y, ⟨(e i).map_target hyt, ?_⟩, (e i).right_inv hyt⟩
          change (e i) ((e i).symm y) ∈ Metric.ball (y₀ i) (r i)
          rwa [(e i).right_inv hyt]
      rw [TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓘(ℝ, E)) hU_sub_src
        (hU_open i).measurableSet, heU]
      have hφ_int_r : IntegrableOn (fun y : E ↦
            TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y) •
              Real.exp (-α * φ ((e i).symm y))) (Metric.ball (y₀ i) (r i)) μ := by
        have hsub_r : closedBall (y₀ i) (r i) ⊆ (e i).target :=
          (closedBall_subset_closedBall (by linarith [hr_pos i])).trans (hr_sub i)
        have hρ_c : ContinuousOn
            (fun y : E ↦ TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y))
            (closedBall (y₀ i) (r i)) :=
          (TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓘(ℝ, E)) (n := ∞) (p i)).continuousOn.comp
            ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).mono hsub_r)
            fun y hy ↦ by
              have hsrc : (e i).symm y ∈ (chartAt E (p i)).source :=
                (extChartAt_source (I := 𝓘(ℝ, E)) (p i)) ▸ (e i).map_target (hsub_r hy)
              simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
        have he_c : ContinuousOn (fun y : E ↦ Real.exp (-α * φ ((e i).symm y)))
            (closedBall (y₀ i) (r i)) :=
          Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (φ.contMDiff.continuous.comp_continuousOn
              ((continuousOn_extChartAt_symm (I := 𝓘(ℝ, E)) (p i)).mono hsub_r)))
        exact ((hρ_c.smul he_c).integrableOn_compact
          (isCompact_closedBall (y₀ i) (r i))).mono_set ball_subset_closedBall
      have hh_int_T : IntegrableOn (fun y : E ↦ Real.exp (-α * h_c i y))
          (T '' Metric.ball (0 : E) 1) μ := by
        have hsub_cb : T '' Metric.ball (0 : E) 1 ⊆ closedBall (y₀ i) (8 * r i) := by
          rintro y ⟨w, hw, rfl⟩
          exact hT_sub8 w (ball_subset_closedBall (ball_subset_ball (by norm_num) hw))
        exact ((Real.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((hh_cd i).continuousOn.mono (hr_sub i)))).integrableOn_compact
          (isCompact_closedBall (y₀ i) (8 * r i))).mono_set hsub_cb
      have h1 : ∫ y in Metric.ball (y₀ i) (r i),
            TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y) •
              Real.exp (-α * φ ((e i).symm y)) ∂μ ≤
          D_c i * ∫ y in Metric.ball (y₀ i) (r i), Real.exp (-α * h_c i y) ∂μ := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hφ_int_r ((hh_int_T.mono_set hsub_img).const_mul (D_c i))
          measurableSet_ball fun y hy ↦ ?_
        rw [smul_eq_mul]
        have hmem8 : y ∈ closedBall (y₀ i) (8 * r i) :=
          ball_subset_closedBall (ball_subset_ball (by linarith [hr_pos i]) hy)
        have hexp_le : Real.exp (-α * φ ((e i).symm y)) ≤ Real.exp (-α * h_c i y) :=
          Real.exp_le_exp.mpr (by nlinarith [hh_le_φ i y hmem8, hα_pos])
        exact mul_le_mul (hD_le i y hy) hexp_le (Real.exp_pos _).le (hD_pos i).le
      have h2 : ∫ y in Metric.ball (y₀ i) (r i), Real.exp (-α * h_c i y) ∂μ ≤
          ∫ y in T '' Metric.ball (0 : E) 1, Real.exp (-α * h_c i y) ∂μ :=
        setIntegral_mono_set hh_int_T (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          hsub_img.eventuallySubset
      calc ∫ y in Metric.ball (y₀ i) (r i),
              TauCeti.chartVolumeDensity (I := 𝓘(ℝ, E)) (p i) ((e i).symm y) •
                Real.exp (-α * φ ((e i).symm y)) ∂μ
          ≤ D_c i * ∫ y in Metric.ball (y₀ i) (r i), Real.exp (-α * h_c i y) ∂μ := h1
        _ ≤ D_c i * ∫ y in T '' Metric.ball (0 : E) 1, Real.exp (-α * h_c i y) ∂μ :=
            mul_le_mul_of_nonneg_left h2 (hD_pos i).le
        _ = D_c i * ((2 * r i) ^ (2 * n) * ∫ w in Metric.ball (0 : E) 1, Real.exp (-α * g w) ∂μ) :=
            by rw [hchg_T]
        _ ≤ D_c i * ((2 * r i) ^ (2 * n) * C_ball) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hball_exp (by positivity)) (hD_pos i).le
        _ = D_c i * (2 * r i) ^ (2 * n) * C_ball := by ring
    rw [WithMetric.integral_comp_ofWithMetric hσ.toContMDiffRiemannianMetric
      (fun x : M ↦ Real.exp (-α * φ x))]
    have hexp_int_M : Integrable (fun x : M ↦ Real.exp (-α * φ x)) (riemannianVolume 𝓘(ℝ, E) M) :=
      (Real.continuous_exp.comp
        (continuous_const.mul φ.contMDiff.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum_le : ∫ x : M, Real.exp (-α * φ x) ∂riemannianVolume 𝓘(ℝ, E) M ≤
        ∑ i : Fin N, ∫ x in U i, Real.exp (-α * φ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
      have hind_int (i : Fin N) : Integrable
          ((U i).indicator fun x : M ↦ Real.exp (-α * φ x)) (riemannianVolume 𝓘(ℝ, E) M) :=
        hexp_int_M.indicator (hU_open i).measurableSet
      have hsum_ind : ∀ s : Finset (Fin N),
          Integrable (fun x : M ↦ ∑ i ∈ s, (U i).indicator (fun z : M ↦ Real.exp (-α * φ z)) x)
            (riemannianVolume 𝓘(ℝ, E) M) ∧
          ∫ x : M, (∑ i ∈ s, (U i).indicator (fun z : M ↦ Real.exp (-α * φ z)) x)
            ∂riemannianVolume 𝓘(ℝ, E) M =
            ∑ i ∈ s, ∫ x in U i, Real.exp (-α * φ x) ∂riemannianVolume 𝓘(ℝ, E) M := by
        intro s
        induction s using Finset.induction with
        | empty => simp
        | @insert i s his ih =>
          have hfn : (fun x : M ↦ ∑ j ∈ insert i s,
                (U j).indicator (fun z : M ↦ Real.exp (-α * φ z)) x) =
              fun x : M ↦ (U i).indicator (fun z : M ↦ Real.exp (-α * φ z)) x +
                ∑ j ∈ s, (U j).indicator (fun z : M ↦ Real.exp (-α * φ z)) x := by
            funext x; exact Finset.sum_insert his
          rw [hfn]
          refine ⟨(hind_int i).add ih.1, ?_⟩
          rw [integral_add (hind_int i) ih.1, integral_indicator (hU_open i).measurableSet,
            ih.2, Finset.sum_insert his]
      have hpt_sum : ∀ x : M, Real.exp (-α * φ x) ≤
          ∑ i : Fin N, (U i).indicator (fun z : M ↦ Real.exp (-α * φ z)) x := fun x ↦ by
        obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x)
        have h1 : Real.exp (-α * φ x) =
            (U i₀).indicator (fun z : M ↦ Real.exp (-α * φ z)) x :=
          (indicator_of_mem (show x ∈ U i₀ from hi₀) (fun z : M ↦ Real.exp (-α * φ z))).symm
        rw [h1]
        exact Finset.single_le_sum (fun i _ ↦ indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) x)
          (Finset.mem_univ i₀)
      have hfin := hsum_ind Finset.univ
      exact (integral_mono hexp_int_M hfin.1 hpt_sum).trans_eq hfin.2
    exact hsum_le.trans (Finset.sum_le_sum fun i _ ↦ hchart_exp i)

/-- **Tian's α-invariant (general smooth Kähler potentials)**:
on a compact connected nonempty Hausdorff complex manifold `M` with a Kähler form `σ`, there exist
`α > 0` and `C > 0` such that for EVERY `φ ∈ σ.kahlerPotentials`,
`∫ x : KahlerSpace hσ, exp (-α * (φ x.ofWithMetric - sSup (Set.range φ))) ∂kahlerVolume hσ ≤ C`. -/
theorem exists_tian_alpha_invariant [CompactSpace M] [ConnectedSpace M] [Nonempty M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ φ ∈ σ.kahlerPotentials,
        ∫ x : KahlerSpace hσ,
          Real.exp (-α * (φ x.ofWithMetric - sSup (Set.range φ))) ∂kahlerVolume hσ ≤ C := by
  obtain ⟨α, C, hα, hC, hbound⟩ := exists_tian_alpha_invariant_normalized hσ
  refine ⟨α, C, hα, hC, fun φ hφ ↦ ?_⟩
  obtain ⟨x₀, _, hx₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    φ.contMDiff.continuous.continuousOn
  have hle_x₀ : ∀ x : M, φ x ≤ φ x₀ := fun x ↦ isMaxOn_iff.1 hx₀_max x (mem_univ x)
  have hsup_eq : sSup (Set.range φ) = φ x₀ := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (Set.range_nonempty φ) ?_
      rintro _ ⟨x, rfl⟩; exact hle_x₀ x
    · exact le_csSup ⟨φ x₀, by rintro _ ⟨x, rfl⟩; exact hle_x₀ x⟩ (Set.mem_range_self x₀)
  let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ + ContMDiffMap.const (-φ x₀)
  have hψ_mem : ψ ∈ σ.kahlerPotentials :=
    (SmoothTwoForm.add_const_mem_kahlerPotentials_iff (-φ x₀)).2 hφ
  have hψ_le0 : ∀ x : M, ψ x ≤ 0 := fun x ↦ by
    change φ x + (-φ x₀) ≤ 0; linarith [hle_x₀ x]
  have hψ_0 : ∃ x : M, ψ x = 0 := ⟨x₀, by change φ x₀ + (-φ x₀) = 0; ring⟩
  have hrew : (fun x : KahlerSpace hσ ↦
        Real.exp (-α * (φ x.ofWithMetric - sSup (Set.range φ)))) =
      fun x : KahlerSpace hσ ↦ Real.exp (-α * ψ x.ofWithMetric) := by
    funext x; rw [hsup_eq]; change Real.exp (-α * (φ x.ofWithMetric - φ x₀)) =
      Real.exp (-α * (φ x.ofWithMetric + (-φ x₀))); ring_nf
  rw [hrew]
  exact hbound ψ hψ_mem hψ_le0 hψ_0

/-- **`sSup - avg` estimate for Kähler potentials**:
there exists `C > 0` (depending only on `M` and `σ`) such that for every `φ ∈ σ.kahlerPotentials`,
`sSup (Set.range φ) - (riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ))⁻¹ * ∫ φ ≤ C`. -/
theorem exists_sSup_sub_avg_le_of_isKahler [CompactSpace M] [ConnectedSpace M] [Nonempty M]
    [T2Space M] {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ∃ C : ℝ, 0 < C ∧ ∀ φ ∈ σ.kahlerPotentials,
      sSup (Set.range φ) -
          (riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ))⁻¹ *
            ∫ x : KahlerSpace hσ, φ x.ofWithMetric ∂kahlerVolume hσ ≤ C := by
  intro _
  obtain ⟨α, C_exp, hα, hC_exp, htian⟩ := exists_tian_alpha_invariant hσ
  have : Nonempty (KahlerSpace hσ) :=
    Nonempty.map (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) inferInstance
  have hvol_pos : 0 < riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ) := riemannianTotalVolume_pos
  refine ⟨C_exp / (α * riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ)), by positivity,
    fun φ hφ ↦ ?_⟩
  set m : ℝ := sSup (Set.range φ)
  set V : ℝ := riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ)
  have hφ_cont : Continuous (fun x : KahlerSpace hσ ↦ φ x.ofWithMetric) :=
    φ.contMDiff.continuous.comp WithMetric.continuous_ofWithMetric
  have hφ_int : Integrable (fun x : KahlerSpace hσ ↦ φ x.ofWithMetric) (kahlerVolume hσ) :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hexp_int : Integrable (fun x : KahlerSpace hσ ↦ Real.exp (-α * (φ x.ofWithMetric - m)))
      (kahlerVolume hσ) :=
    (Real.continuous_exp.comp (continuous_const.mul (hφ_cont.sub continuous_const))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlin_le : ∫ x : KahlerSpace hσ, α * (m - φ x.ofWithMetric) ∂kahlerVolume hσ ≤
      ∫ x : KahlerSpace hσ, Real.exp (-α * (φ x.ofWithMetric - m)) ∂kahlerVolume hσ := by
    refine integral_mono ((integrable_const m |>.sub hφ_int).const_mul α) hexp_int fun x ↦ ?_
    have h1 := Real.add_one_le_exp (-α * (φ x.ofWithMetric - m))
    linarith
  have h1 : α * (V * m - ∫ x : KahlerSpace hσ, φ x.ofWithMetric ∂kahlerVolume hσ) ≤ C_exp := by
    have hrew : ∫ x : KahlerSpace hσ, α * (m - φ x.ofWithMetric) ∂kahlerVolume hσ =
        α * (V * m - ∫ x : KahlerSpace hσ, φ x.ofWithMetric ∂kahlerVolume hσ) := by
      rw [integral_const_mul, integral_sub (integrable_const m) hφ_int, integral_const,
        smul_eq_mul, ← riemannianTotalVolume_def]
    rw [← hrew]
    exact hlin_le.trans (htian φ hφ)
  have hmul : (m - V⁻¹ * ∫ x : KahlerSpace hσ, φ x.ofWithMetric ∂kahlerVolume hσ) * (α * V) =
      α * (V * m - ∫ x : KahlerSpace hσ, φ x.ofWithMetric ∂kahlerVolume hσ) := by
    field_simp [hvol_pos.ne']
  rw [le_div_iff₀ (mul_pos hα hvol_pos), hmul]
  exact h1

/-- **Pointwise `φ(x) - avg φ ≤ C` estimate for Kähler potentials** on a compact connected
Kähler manifold `(M, σ)`. -/
theorem exists_sub_avg_le_of_isKahler [CompactSpace M] [ConnectedSpace M] [Nonempty M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    ∃ C : ℝ, 0 < C ∧ ∀ φ ∈ σ.kahlerPotentials, ∀ x : M,
      φ x -
          (riemannianTotalVolume 𝓘(ℝ, E) (KahlerSpace hσ))⁻¹ *
            ∫ y : KahlerSpace hσ, φ y.ofWithMetric ∂kahlerVolume hσ ≤ C := by
  intro _
  obtain ⟨C, hC, hsup⟩ := exists_sSup_sub_avg_le_of_isKahler hσ
  refine ⟨C, hC, fun φ hφ x ↦ ?_⟩
  have hle_sup : φ x ≤ sSup (Set.range φ) := by
    obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      φ.contMDiff.continuous.continuousOn
    exact le_csSup ⟨φ x₀, by rintro _ ⟨y, rfl⟩; exact isMaxOn_iff.1 hx₀ y (mem_univ y)⟩
      (Set.mem_range_self x)
  linarith [hsup φ hφ]

end TianAlphaMain

end BandoMabuchi
end TauCeti

end
