/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.Automorphism
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerIntegration
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.KahlerLichnerowicz
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Geometry.Manifold.BumpFunction
import TauCeti.Geometry.Diffeomorphism.Topology
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Maximal
import TauCeti.Geometry.Manifold.Riemannian.Hessian.WithMetric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.IntegralCurve
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Global Holomorphic Flows on Compact Kähler Manifolds

Under standard Lean axioms, holomorphic flow construction for the Bando–Mabuchi uniqueness
theorem:
1. The first eigenspace `Λ₁(σ) = {u ∈ C^∞(M, ℝ) | Δ_σ u + 2 u = 0}` and real-holomorphicity
   of `∇_σ u` for `u ∈ Λ₁(σ)` on compact connected Kähler–Einstein manifolds (`Ric(σ) = σ`).
2. Reverse weak Whitney continuity for `toRealDiffHom`.
3. Gronwall proof that the global flow of every smooth real-holomorphic vector field `X` on a
   compact Kähler manifold consists of `J`-pseudoholomorphic diffeomorphisms, lifting to a
   continuous 1-parameter subgroup `holomorphicFlow hσ X hX : ℝ → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M`
   taking values in `identityComponent E M`.
-/

@[expose] public section
noncomputable section

open Bundle ContMDiffSection CovariantDerivative FiberBundle Filter MeasureTheory Set VectorField
open PaperLib.Geometry.Complex (IsKahlerEinstein isKahlerEinstein_iff_ricciTensor_eq)
open PaperLib.Diffeomorph (toRealDiffHom identityComponent mem_identityComponent_iff
  ofIsPseudoholomorphic toRealDiffHom_ofIsPseudoholomorphic)
open PaperLib.SmoothAlmostComplexStructure (applyField IsRealHolomorphicField
  isRealHolomorphicField_applyField_ofComplexManifold_iff)
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology
open scoped TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney TauCeti.ManifoldWeakWhitney

namespace TauCeti
namespace BandoMabuchi

open _root_.TauCeti.Manifold

section HolomorphicFlows

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- The first eigenspace `Λ₁(σ) = {u ∈ C^∞(M, ℝ) | Δ_σ u + 2 u = 0}` of a Kähler metric `σ`. -/
def kahlerEigenOneSpace {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) :
    Submodule ℝ C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ where
  carrier := {u | ∀ x, kahlerLaplacian hσ u x + 2 * u x = 0}
  zero_mem' x := by
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
        (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    change Manifold.laplaceBeltrami 𝓘(ℝ, E)
      ((0 : M → ℝ) ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)
      (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) + 2 * 0 = 0
    have h0 : ((0 : M → ℝ) ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) = 0 := rfl
    rw [h0, Manifold.laplaceBeltrami_zero, mul_zero, add_zero]
  add_mem' {u v} hu hv x := by
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
        (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hu' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) :=
      (u.contMDiff.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric
    have hv' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (v ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) :=
      (v.contMDiff.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric
    have hadd : kahlerLaplacian hσ (u + v) x =
        kahlerLaplacian hσ u x + kahlerLaplacian hσ v x := by
      have hfn : ((⇑u + ⇑v : M → ℝ) ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) =
          (⇑u ∘ WithMetric.ofWithMetric) + (⇑v ∘ WithMetric.ofWithMetric) := rfl
      change Manifold.laplaceBeltrami 𝓘(ℝ, E)
        ((⇑u + ⇑v : M → ℝ) ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) = _
      rw [hfn, Manifold.laplaceBeltrami_add 𝓘(ℝ, E) hu' hv']
      rfl
    change kahlerLaplacian hσ (u + v) x + 2 * (u x + v x) = 0
    have hux := hu x
    have hvx := hv x
    linarith
  smul_mem' c {u} hu x := by
    have : FiniteDimensional ℝ E := .trans ℝ ℂ E
    let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
        (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
      IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
    have hu' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 (u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) :=
      (u.contMDiff.of_le (by simp)).comp WithMetric.contMDiff_ofWithMetric
    have hlap : kahlerLaplacian hσ (c • u) x = c * kahlerLaplacian hσ u x := by
      have hfn : ((c • ⇑u : M → ℝ) ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ) =
          c • (⇑u ∘ WithMetric.ofWithMetric) := rfl
      change Manifold.laplaceBeltrami 𝓘(ℝ, E)
        ((c • ⇑u : M → ℝ) ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) = _
      rw [hfn, Manifold.laplaceBeltrami_smul 𝓘(ℝ, E) c hu']
      rfl
    change kahlerLaplacian hσ (c • u) x + 2 * (c * u x) = 0
    have hx := hu x
    rw [hlap]
    calc c * kahlerLaplacian hσ u x + 2 * (c * u x)
        = c * (kahlerLaplacian hσ u x + 2 * u x) := by ring
      _ = 0 := by rw [hx, mul_zero]

@[simp]
theorem mem_kahlerEigenOneSpace_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} :
    u ∈ kahlerEigenOneSpace hσ ↔ ∀ x, kahlerLaplacian hσ u x + 2 * u x = 0 := Iff.rfl

/-- The smooth gradient vector field `∇_σ u` of `u ∈ C^∞(M, ℝ)` on `M` with respect to `hσ`. -/
def kahlerGradientSection {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯ :=
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  SmoothAlmostComplexStructure.smoothGradientSection (I := 𝓘(ℝ, E)) u

@[simp]
theorem kahlerGradientSection_apply {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    kahlerGradientSection hσ u x = kahlerGradient hσ u x := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  apply ext_inner_right ℝ; intro v
  rw [show kahlerGradientSection hσ u x = Manifold.mgradient 𝓘(ℝ, E) u x from rfl,
    Manifold.inner_mgradient]
  have h1 : inner ℝ (kahlerGradient hσ u x) v =
      inner ℝ (Manifold.mgradient 𝓘(ℝ, E) (u ∘ WithMetric.ofWithMetric)
          (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v) := by
    rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
    rfl
  rw [h1, Manifold.inner_mgradient, WithMetric.mvfderiv_comp_ofWithMetric_apply,
    WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]

/-- On a compact connected Kähler–Einstein manifold (`Ric(σ) = σ`), every `u ∈ Λ₁(σ)` has a
real-holomorphic gradient vector field `∇_σ u`. -/
theorem isRealHolomorphicField_kahlerGradientSection_of_mem_kahlerEigenOneSpace
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hKE : IsKahlerEinstein hσ 1)
    {u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hu : u ∈ kahlerEigenOneSpace hσ) :
    IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (kahlerGradientSection hσ u) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun y : M ↦ TangentSpace 𝓘(ℝ, E) y)
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hHerm : J.IsRiemannianHermitian := fun x a b ↦ by
    change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x a b
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a _
  have hJ : J.IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
    have hfund : J.fundamentalTwoForm = σ := SmoothBundleForm.ext_eval₂ fun x a b ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq]
      change hσ.toContMDiffRiemannianMetric.inner x _ b = σ.eval₂ x a b
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a b
    rwa [hfund]
  have hRic : ∀ (x : M) (a b : TangentSpace 𝓘(ℝ, E) x),
      (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x a b = inner ℝ a b := fun x a b ↦ by
    have h1 := (isKahlerEinstein_iff_ricciTensor_eq hσ 1).mp hKE x a b
    rw [one_mul] at h1
    have h2 := hσ.ricciTensor_eq_leviCivitaConnection x a b
    change (leviCivitaConnection 𝓘(ℝ, E) M).ricciTensor x a b =
      hσ.toContMDiffRiemannianMetric.inner x a b
    rw [← h1, h2]
  have hlap : ∀ x, Manifold.laplaceBeltrami 𝓘(ℝ, E) u x + 2 * u x = 0 := fun x ↦ by
    have hx := hu x
    have hwm : kahlerLaplacian hσ u x = Manifold.laplaceBeltrami 𝓘(ℝ, E) u x := by
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
          (fun y : KahlerSpace hσ ↦ TangentSpace 𝓘(ℝ, E) y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E
          (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
        IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
      change Manifold.laplaceBeltrami 𝓘(ℝ, E)
        (u ∘ WithMetric.ofWithMetric : KahlerSpace hσ → ℝ)
        (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) =
        Manifold.laplaceBeltrami 𝓘(ℝ, E) u x
      let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace 𝓘(ℝ, E) x) :=
        stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x)
      let e : TangentSpace 𝓘(ℝ, E) x ≃ₗᵢ[ℝ]
          TangentSpace 𝓘(ℝ, E) (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x) :=
        { toLinearEquiv :=
            LinearEquiv.ofLinearMap
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
                (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x).toLinearMap
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) WithMetric.ofWithMetric
                (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric x)).toLinearMap
              (LinearMap.ext fun v ↦
                WithMetric.mfderiv_toWithMetric_mfderiv_ofWithMetric _ v)
              (LinearMap.ext fun v ↦
                WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric x v)
          norm_map' := fun v ↦ by
            change ‖mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
              (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v‖ = ‖v‖
            have hsq : inner ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
                (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v)
                (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
                (WithMetric.toWithMetric hσ.toContMDiffRiemannianMetric) x v) = inner ℝ v v := by
              rw [WithMetric.inner_def, WithMetric.mfderiv_ofWithMetric_mfderiv_toWithMetric]
              rfl
            simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] using
              congrArg Real.sqrt hsq }
      rw [Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ (b.map e),
        Manifold.laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E) _ _ b]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact WithMetric.hessian_comp_ofWithMetric (g := hσ.toContMDiffRiemannianMetric) (by simp)
        (u.contMDiff.contMDiffAt.of_le (by simp)) (b i) (b i)
    linarith
  have hK : J.IsKillingPotential u :=
    ((laplaceBeltrami_add_two_mul_eq_zero_iff_isKillingPotential hJ hRic u).mp hlap).1
  have hrot : IsRealHolomorphicField J (J.rotatedGradient u) :=
    hK.isRealHolomorphicField_rotatedGradient hJ
  exact isRealHolomorphicField_applyField_ofComplexManifold_iff.mp hrot

omit [FiniteDimensional ℂ E] in
/-- **Weak Whitney reverse continuity for `toRealDiffHom`**: a family of biholomorphisms
`g : P → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M` is continuous in the complex weak Whitney topology whenever
`fun p ↦ toRealDiffHom (g p)` is continuous in the real weak Whitney topology. -/
theorem continuous_of_continuous_toRealDiffHom [CompactSpace M]
    {P : Type*} [TopologicalSpace P] {g : P → M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M}
    (hg : Continuous fun p ↦ toRealDiffHom (g p)) : Continuous g := by
  rw [Diffeomorph.continuous_weakWhitney_iff, ContMDiffMap.continuous_manifoldWeakWhitney_iff]
  intro x y m _ K hK V hV
  let R : (E [×m]→L[ℂ] E) → (E [×m]→L[ℝ] E) := ContinuousMultilinearMap.restrictScalars ℝ
  have hR_isom : Isometry R := Isometry.of_dist_eq fun a b ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : R a - R b = R (a - b) := by ext v; rfl
    rw [hsub]
    exact ContinuousMultilinearMap.norm_restrictScalars (a - b)
  obtain ⟨V', hV', hpre⟩ := hR_isom.isEmbedding.isOpen_iff.mp hV
  let K' : Set (extChartAt 𝓘(ℝ, E) x).target := K
  have hK' : IsCompact K' := hK
  have hgR := ContMDiffMap.continuous_manifoldWeakWhitney_iff.mp
    (Diffeomorph.continuous_weakWhitney_iff.mp hg) x y m (by simp) K' hK' V' hV'
  have hset : (fun p ↦ (g p).toContMDiffMap) ⁻¹'
      ContMDiffMap.chartJetSet (I := 𝓘(ℂ, E)) (J := 𝓘(ℂ, E)) (n := ∞) x y m K V =
      (fun p ↦ (toRealDiffHom (g p)).toContMDiffMap) ⁻¹'
      ContMDiffMap.chartJetSet (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, E)) (n := ∞) x y m K' V' := by
    ext p
    simp only [mem_preimage]
    rw [ContMDiffMap.mem_chartJetSet, ContMDiffMap.mem_chartJetSet]
    have hfun : (⇑(toRealDiffHom (g p)).toContMDiffMap : M → M) = ⇑(g p).toContMDiffMap :=
      PaperLib.Diffeomorph.coe_toRealDiffHom (g p)
    rw [hfun]
    refine forall₂_congr fun z _ ↦ and_congr_right fun hz_src ↦ ?_
    have hcd : ContDiffAt ℂ m
        (extChartAt 𝓘(ℂ, E) y ∘ (g p) ∘ (extChartAt 𝓘(ℂ, E) x).symm) z := by
      have hcmd : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞
          (extChartAt 𝓘(ℂ, E) y ∘ (g p) ∘ (extChartAt 𝓘(ℂ, E) x).symm) z :=
        (contMDiffAt_extChartAt' (I := 𝓘(ℂ, E))
          (by rw [← extChartAt_source 𝓘(ℂ, E) y]; exact hz_src)).comp (z : E)
          (((g p).contMDiff.contMDiffAt).comp (z : E)
            ((contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, E)) (x := x)).contMDiffAt
              ((isOpen_extChartAt_target x).mem_nhds z.2)))
      exact (contMDiffAt_iff_contDiffAt.mp hcmd).of_le (by simp)
    have hopenT : IsOpen (extChartAt 𝓘(ℂ, E) x).target := isOpen_extChartAt_target x
    have hopenT' : IsOpen (extChartAt 𝓘(ℝ, E) x).target := isOpen_extChartAt_target x
    have hz' : (z : E) ∈ (extChartAt 𝓘(ℝ, E) x).target := z.2
    rw [iteratedFDerivWithin_of_isOpen m hopenT z.2,
      iteratedFDerivWithin_of_isOpen m hopenT' hz', ← hpre, mem_preimage]
    change (ContinuousMultilinearMap.restrictScalars ℝ ∘
      iteratedFDeriv ℂ m (extChartAt 𝓘(ℂ, E) y ∘ ⇑(g p) ∘
        (extChartAt 𝓘(ℂ, E) x).symm)) z ∈ V' ↔ _
    rw [hcd.restrictScalars_iteratedFDeriv (𝕜 := ℝ)]
    rfl
  rw [hset]
  exact hgR

/-- On a Kähler manifold, a smooth vector field `X` is real-holomorphic iff
`∇_{J u} X = J (∇_u X)`. -/
theorem isRealHolomorphicField_iff_leviCivita_comm
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [T2Space M'] [IsManifold I' ∞ M']
    [RiemannianBundle (fun x : M' ↦ TangentSpace I' x)]
    [IsContMDiffRiemannianBundle I' ∞ E' (fun x : M' ↦ TangentSpace I' x)]
    {J' : SmoothAlmostComplexStructure I' M'} (hJ' : J'.IsKahlerStructure)
    (X : Cₛ^∞⟮I'; E', (TangentSpace I' : M' → Type _)⟯) :
    IsRealHolomorphicField J' X ↔
      ∀ (x : M') (u : TangentSpace I' x),
        leviCivitaConnection I' M' X x (J' x u) =
          J' x (leviCivitaConnection I' M' X x u) := by
  let _ : IsManifold I' (∞ + 1) M' := by simpa using (inferInstance : IsManifold I' ∞ M')
  have hLC := isLeviCivitaConnection_leviCivitaConnection I' (M := M')
  have hbr (Y : Cₛ^∞⟮I'; E', (TangentSpace I' : M' → Type _)⟯) (x : M') :
      mlieBracket I' X (applyField J' Y) x - J' x (mlieBracket I' X Y x) =
        J' x (leviCivitaConnection I' M' X x (Y x)) -
          leviCivitaConnection I' M' X x (J' x (Y x)) := by
    have hX := X.contMDiff.mdifferentiableAt (x := x) (by simp)
    have hY := Y.contMDiff.mdifferentiableAt (x := x) (by simp)
    have hJY := (applyField J' Y).contMDiff.mdifferentiableAt (x := x) (by simp)
    have h1 := ((leviCivitaConnection I' M').torsion_eq_zero_iff.mp hLC.torsion hX hJY).symm
    have h2 := ((leviCivitaConnection I' M').torsion_eq_zero_iff.mp hLC.torsion hX hY).symm
    have hpar : leviCivitaConnection I' M' (applyField J' Y) x (X x) =
        J' x (leviCivitaConnection I' M' Y x (X x)) := by
      rw [PaperLib.SmoothAlmostComplexStructure.coe_applyField]
      exact leviCivita_apply_J_local hJ' hY (X x)
    rw [h1, h2, PaperLib.SmoothAlmostComplexStructure.applyField_apply]
    change leviCivitaConnection I' M' (applyField J' Y) x (X x) -
        leviCivitaConnection I' M' X x (J' x (Y x)) -
        J'.toEndomorphism x (leviCivitaConnection I' M' Y x (X x) -
          leviCivitaConnection I' M' X x (Y x)) = _
    rw [(J'.toEndomorphism x).map_sub, hpar]
    change J' x (leviCivitaConnection I' M' Y x (X x)) -
        leviCivitaConnection I' M' X x (J' x (Y x)) -
        (J' x (leviCivitaConnection I' M' Y x (X x)) -
          J' x (leviCivitaConnection I' M' X x (Y x))) = _
    abel
  rw [PaperLib.SmoothAlmostComplexStructure.isRealHolomorphicField_iff]
  constructor
  · intro hhol x u
    obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I' E' ∞ u
    let Ys : Cₛ^∞⟮I'; E', (TangentSpace I' : M' → Type _)⟯ := ⟨Y, hY⟩
    have h0 := hhol Ys x
    have h := hbr Ys x
    rw [h0, sub_self] at h
    exact (sub_eq_zero.mp h.symm).symm
  · intro hcomm Y x
    have h := hbr Y x
    rw [hcomm x (Y x), sub_self] at h
    exact sub_eq_zero.mp h

/-- Gronwall helper: a differentiable nonnegative function `g : ℝ → ℝ` with `g 0 = 0` and
`|g' t| ≤ C * g t` for all `t` vanishes identically. -/
private theorem eq_zero_of_abs_deriv_le_mul {g : ℝ → ℝ} {C : ℝ}
    (hnn : ∀ t, 0 ≤ g t) (h0 : g 0 = 0)
    (hd : ∀ t, ∃ d, HasDerivAt g d t ∧ |d| ≤ C * g t) (t : ℝ) : g t = 0 := by
  by_cases ht : 0 ≤ t
  · let h : ℝ → ℝ := fun s ↦ Real.exp (-C * s) * g s
    have hh_anti : Antitone h := antitone_of_deriv_nonpos
      (fun s ↦ by
        obtain ⟨d, hds, _⟩ := hd s
        exact (((hasDerivAt_id s).const_mul (-C)).exp.mul hds).differentiableAt)
      (fun s ↦ by
        obtain ⟨d, hds, hbd⟩ := hd s
        have hderiv : HasDerivAt h (Real.exp (-C * s) * (d - C * g s)) s := by
          have h1 := ((hasDerivAt_id s).const_mul (-C)).exp.mul hds
          refine h1.congr_deriv ?_
          simp only [id_eq, mul_one]; ring
        rw [hderiv.deriv]
        have hdle : d ≤ C * g s := (le_abs_self d).trans hbd
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hdle))
    have hle : h t ≤ h 0 := hh_anti ht
    have h0' : h 0 = 0 := by simp [h, h0]
    have hge : 0 ≤ h t := mul_nonneg (Real.exp_pos _).le (hnn t)
    have hzero : Real.exp (-C * t) * g t = 0 := le_antisymm (h0' ▸ hle) hge
    exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne'
  · let h : ℝ → ℝ := fun s ↦ Real.exp (C * s) * g s
    have hh_mono : Monotone h := monotone_of_deriv_nonneg
      (fun s ↦ by
        obtain ⟨d, hds, _⟩ := hd s
        exact (((hasDerivAt_id s).const_mul C).exp.mul hds).differentiableAt)
      (fun s ↦ by
        obtain ⟨d, hds, hbd⟩ := hd s
        have hderiv : HasDerivAt h (Real.exp (C * s) * (d + C * g s)) s := by
          have h1 := ((hasDerivAt_id s).const_mul C).exp.mul hds
          refine h1.congr_deriv ?_
          simp only [id_eq, mul_one]; ring
        rw [hderiv.deriv]
        have hdge : -(C * g s) ≤ d := neg_le.mp ((neg_le_abs d).trans hbd)
        exact mul_nonneg (Real.exp_pos _).le (by linarith))
    have hle : h t ≤ h 0 := hh_mono (le_of_lt (not_le.mp ht))
    have h0' : h 0 = 0 := by simp [h, h0]
    have hge : 0 ≤ h t := mul_nonneg (Real.exp_pos _).le (hnn t)
    have hzero : Real.exp (C * t) * g t = 0 := le_antisymm (h0' ▸ hle) hge
    exact (mul_eq_zero.mp hzero).resolve_left (Real.exp_pos _).ne'

/-- Uniform operator-norm bound `‖∇_w X‖ ≤ C ‖w‖` for a smooth vector field `X` on a compact
Riemannian manifold. -/
private theorem exists_norm_leviCivita_le_mul_norm
    {E' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace M'] [ChartedSpace E' M'] [T2Space M'] [CompactSpace M']
    [IsManifold 𝓘(ℝ, E') ∞ M']
    [RiemannianBundle (fun y : M' ↦ TangentSpace 𝓘(ℝ, E') y)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : M' ↦ TangentSpace 𝓘(ℝ, E') y)]
    (X : Cₛ^∞⟮𝓘(ℝ, E'); E', (TangentSpace 𝓘(ℝ, E') : M' → Type _)⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : M') (w : TangentSpace 𝓘(ℝ, E') y),
      ‖leviCivitaConnection 𝓘(ℝ, E') M' X y w‖ ≤ C * ‖w‖ := by
  let _ : IsManifold 𝓘(ℝ, E') (∞ + 1) M' := by
    simpa using (inferInstance : IsManifold 𝓘(ℝ, E') ∞ M')
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') 1 E' (fun y : M' ↦ TangentSpace 𝓘(ℝ, E') y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  let _ : IsContinuousRiemannianBundle E' (fun y : M' ↦ TangentSpace 𝓘(ℝ, E') y) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E')) (n := ∞) (F := E') (V := fun y : M' ↦ TangentSpace 𝓘(ℝ, E') y)
  rcases isEmpty_or_nonempty M' with hE | hne
  · exact ⟨0, le_rfl, fun y ↦ isEmptyElim y⟩
  obtain ⟨y_init⟩ := hne
  set cov := leviCivitaConnection 𝓘(ℝ, E') M'
  have hloc (y₀ : M') : ∃ U : Set M', IsOpen U ∧ y₀ ∈ U ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ y ∈ U, ∀ w : TangentSpace 𝓘(ℝ, E') y, ‖cov X y w‖ ≤ C₀ * ‖w‖ := by
    let e := trivializationAt E' (TangentSpace 𝓘(ℝ, E')) y₀
    let β := Module.finBasis ℝ E'
    have hy₀ : y₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E' _ y₀
    have hsymm := eventually_norm_symmL_trivializationAt_self_comp_lt E'
      (fun x : M' ↦ TangentSpace 𝓘(ℝ, E') x) y₀ one_lt_two
    obtain ⟨ρ, -, hρ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, E')) y₀).mem_iff.mp
        (e.open_baseSet.mem_nhds hy₀)
    have hcov_frame_bd (i : Fin (Module.finrank ℝ E')) :
        ∀ᶠ y in 𝓝 y₀, ‖cov X y (e.localFrame β i y)‖ ≤
          ‖cov X y₀ (e.localFrame β i y₀)‖ + 1 := by
      have hFi : CMDiff ∞ (T% ((ρ : M' → ℝ) • e.localFrame β i)) :=
        (ρ.contMDiff.of_le (by simp)).contMDiffOn.smul_section_of_tsupport
          e.open_baseSet hρ ((e.isLocalFrameOn_localFrame_baseSet 𝓘(ℝ, E') ∞ β).contMDiffOn i)
      have hZ : CMDiff ∞ (T% (fun y ↦ cov X y (((ρ : M' → ℝ) • e.localFrame β i) y))) :=
        cov.contMDiff_apply hFi X.contMDiff
      have hsq : ContinuousAt
          (fun y ↦ ‖cov X y (((ρ : M' → ℝ) • e.localFrame β i) y)‖ ^ 2) y₀ := by
        have hmd := hZ.mdifferentiableAt (x := y₀) (by simp)
        simpa only [real_inner_self_eq_norm_sq] using (mdifferentiableAt_inner hmd hmd).continuousAt
      have hnorm : ContinuousAt
          (fun y ↦ ‖cov X y (((ρ : M' → ℝ) • e.localFrame β i) y)‖) y₀ :=
        ((Real.continuous_sqrt.continuousAt).comp hsq).congr
          (Filter.Eventually.of_forall fun y ↦ Real.sqrt_sq (norm_nonneg _))
      have hlt := hnorm.eventually_lt continuousAt_const (lt_add_one _)
      filter_upwards [hlt, ρ.eventuallyEq_one] with y hy hρy
      have hρ0 : ρ y₀ = 1 := ρ.eventuallyEq_one.self_of_nhds
      have heqy : ((ρ : M' → ℝ) • e.localFrame β i) y = e.localFrame β i y := by
        change ρ y • e.localFrame β i y = e.localFrame β i y
        rw [hρy, Pi.one_apply, one_smul]
      have heq0 : ((ρ : M' → ℝ) • e.localFrame β i) y₀ = e.localFrame β i y₀ := by
        change ρ y₀ • e.localFrame β i y₀ = e.localFrame β i y₀
        rw [hρ0, one_smul]
      simpa only [heqy, heq0] using hy.le
    have hall : ∀ᶠ y in 𝓝 y₀, y ∈ e.baseSet ∧
        ‖e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y‖ < 2 ∧
        ∀ i : Fin (Module.finrank ℝ E'),
          ‖cov X y (e.localFrame β i y)‖ ≤ ‖cov X y₀ (e.localFrame β i y₀)‖ + 1 :=
      Filter.Eventually.and (e.open_baseSet.mem_nhds hy₀)
        (hsymm.and (Filter.eventually_all.mpr hcov_frame_bd))
    obtain ⟨U, hUsub, hUopen, hy₀U⟩ := mem_nhds_iff.mp hall
    let Mcoord (i : Fin (Module.finrank ℝ E')) : ℝ :=
      ‖(LinearMap.toContinuousLinearMap (β.coord i)) ∘L e.continuousLinearMapAt ℝ y₀‖
    let C₀ : ℝ := ∑ i : Fin (Module.finrank ℝ E'),
      (2 * Mcoord i) * (‖cov X y₀ (e.localFrame β i y₀)‖ + 1)
    refine ⟨U, hUopen, hy₀U, C₀, Finset.sum_nonneg fun i _ ↦ by positivity, fun y hy w ↦ ?_⟩
    obtain ⟨hy_base, hsymm_y, hcov_y⟩ := hUsub hy
    have hw : w = ∑ i, β.repr (e.continuousLinearMapAt ℝ y w) i • e.localFrame β i y :=
      β.eq_sum_repr_continuousLinearMapAt_smul_localFrame hy_base w
    calc ‖cov X y w‖
        = ‖∑ i, β.repr (e.continuousLinearMapAt ℝ y w) i • cov X y (e.localFrame β i y)‖ := by
          conv_lhs => rw [hw]
          rw [map_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact map_smul _ _ _
      _ ≤ ∑ i, ‖β.repr (e.continuousLinearMapAt ℝ y w) i • cov X y (e.localFrame β i y)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ i, ((2 * Mcoord i) * (‖cov X y₀ (e.localFrame β i y₀)‖ + 1)) * ‖w‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
          have hfac : e.continuousLinearMapAt ℝ y w =
              e.continuousLinearMapAt ℝ y₀
                ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w) := by
            simp only [ContinuousLinearMap.comp_apply, e.continuousLinearMapAt_symmL hy₀]
          have hc_le : |β.repr (e.continuousLinearMapAt ℝ y w) i| ≤ 2 * Mcoord i * ‖w‖ := by
            have hval : β.repr (e.continuousLinearMapAt ℝ y w) i =
                ((LinearMap.toContinuousLinearMap (β.coord i)) ∘L e.continuousLinearMapAt ℝ y₀)
                  ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w) := by
              change β.coord i (e.continuousLinearMapAt ℝ y w) =
                β.coord i (e.continuousLinearMapAt ℝ y₀
                  ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w))
              rw [← hfac]
            rw [hval, ← Real.norm_eq_abs]
            calc ‖((LinearMap.toContinuousLinearMap (β.coord i)) ∘L e.continuousLinearMapAt ℝ y₀)
                  ((e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w)‖
                ≤ Mcoord i * ‖(e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y) w‖ :=
                  ContinuousLinearMap.le_opNorm _ _
              _ ≤ Mcoord i * (‖e.symmL ℝ y₀ ∘L e.continuousLinearMapAt ℝ y‖ * ‖w‖) :=
                  mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ Mcoord i * (2 * ‖w‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hsymm_y.le (norm_nonneg _)) (norm_nonneg _)
              _ = 2 * Mcoord i * ‖w‖ := by ring
          have h1 := mul_le_mul hc_le (hcov_y i) (norm_nonneg _) (by positivity)
          linarith
      _ = C₀ * ‖w‖ := (Finset.sum_mul _ _ _).symm
  choose U hUopen hmemU C_loc hC_loc0 hC_loc using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hmemU y⟩)
  obtain ⟨z₀, hz₀, -⟩ := Set.mem_iUnion₂.mp (hs (mem_univ y_init))
  have hsne : s.Nonempty := ⟨z₀, hz₀⟩
  refine ⟨s.sup' hsne C_loc, le_trans (hC_loc0 z₀) (Finset.le_sup' C_loc hz₀), fun y w ↦ ?_⟩
  obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (hs (mem_univ y))
  exact (hC_loc z y hyz w).trans
    (mul_le_mul_of_nonneg_right (Finset.le_sup' C_loc hz) (norm_nonneg _))

/-- On a compact Kähler manifold, the global flow of a smooth real-holomorphic vector field
consists of `J`-pseudoholomorphic diffeomorphisms. -/
theorem isPseudoholomorphic_globalFlowDiffeomorph [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X) (t : ℝ) :
    let hcomplete : IsCompleteVectorField (I := 𝓘(ℝ, E)) ⇑X :=
      isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by simp))
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (SmoothAlmostComplexStructure.ofComplexManifold E M)
      (globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : IsManifold 𝓘(ℝ, E) (∞ + 1) M := by simpa using (inferInstance : IsManifold 𝓘(ℝ, E) ∞ M)
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  intro hcomplete
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hHerm : J.IsRiemannianHermitian := fun x a b ↦ by
    change hσ.toContMDiffRiemannianMetric.inner x _ _ = hσ.toContMDiffRiemannianMetric.inner x a b
    simp only [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
    exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a _
  have hJ : J.IsKahlerStructure := by
    rw [SmoothAlmostComplexStructure.isKahlerStructure_ofComplexManifold_iff hHerm]
    have hfund : J.fundamentalTwoForm = σ := SmoothBundleForm.ext_eval₂ fun x a b ↦ by
      rw [hHerm.fundamentalTwoForm_eval₂_eq]
      change hσ.toContMDiffRiemannianMetric.inner x _ b = σ.eval₂ x a b
      rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner]
      exact SmoothTwoForm.invariant_iff.mp hσ.invariant x a b
    rwa [hfund]
  have hcomm := (isRealHolomorphicField_iff_leviCivita_comm hJ X).mp hX
  set cov := leviCivitaConnection 𝓘(ℝ, E) M
  have hLC := isLeviCivitaConnection_leviCivitaConnection 𝓘(ℝ, E) (M := M)
  have ht : cov.IsTorsionFree := (isTorsionFree_iff_torsion_eq_zero cov).2 hLC.torsion
  have hX1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    X.contMDiff.of_le (by simp)
  have hX2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    X.contMDiff.of_le (by simp)
  obtain ⟨C, -, hCbd⟩ := exists_norm_leviCivita_le_mul_norm X
  rw [isPseudoholomorphic_iff]
  intro p
  rw [isPseudoholomorphicAt_iff_mfderiv]
  refine ⟨(globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t).contMDiff.mdifferentiableAt
    (by simp), fun v ↦ ?_⟩
  obtain ⟨s₁, hs₁, c₁, hc₁⟩ :=
    TauCeti.Manifold.exists_geodesicCurveOnFrom (I := 𝓘(ℝ, E)) (M := M) p v
  obtain ⟨s₂, hs₂, c₂, hc₂⟩ :=
    TauCeti.Manifold.exists_geodesicCurveOnFrom (I := 𝓘(ℝ, E)) (M := M) p (J p v)
  have hc₁_0 : c₁ 0 = p := hc₁.base_eq
  have hc₂_0 : c₂ 0 = p := hc₂.base_eq
  have hc₁_cd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 c₁ 0 :=
    hc₁.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs₁
  have hc₂_cd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 2 c₂ 0 :=
    hc₂.isGeodesicCurveOn.contMDiffOn.contMDiffAt hs₂
  have hc₁_md : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₁ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) :=
    hc₁.hasMFDerivAt_zero hs₁
  have hc₂_md : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c₂ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (J p v)) :=
    hc₂.hasMFDerivAt_zero hs₂
  let φ : ℝ → M → M := fun r x ↦ globalFlow ⇑X hX1 hcomplete r x
  have hφ_cd : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) 2 (fun z : ℝ × M ↦ φ z.1 z.2) :=
    contMDiff_globalFlow_uncurry hcomplete (n := 2) (by norm_num) hX2
  let F₁ : ℝ → ℝ → M := fun q r ↦ φ r (c₁ q)
  let F₂ : ℝ → ℝ → M := fun q r ↦ φ r (c₂ q)
  let γ : ℝ → M := fun r ↦ φ r p
  have hF₁0 (r : ℝ) : F₁ 0 r = γ r := by simp [F₁, γ, hc₁_0]
  have hF₂0 (r : ℝ) : F₂ 0 r = γ r := by simp [F₂, γ, hc₂_0]
  let V : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (γ r) := fun r ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ r) p v
  let W : ∀ r : ℝ, TangentSpace 𝓘(ℝ, E) (γ r) := fun r ↦
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ r) p (J p v)
  have hF₁_cd (r : ℝ) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) 2 (fun z : ℝ × ℝ ↦ F₁ z.1 z.2) (0, r) :=
    hφ_cd.contMDiffAt.comp (0, r)
      ((contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.prodMk
        (hc₁_cd.comp (0, r) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt))
  have hF₂_cd (r : ℝ) :
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) 2 (fun z : ℝ × ℝ ↦ F₂ z.1 z.2) (0, r) :=
    hφ_cd.contMDiffAt.comp (0, r)
      ((contMDiff_iff_contDiff.mpr contDiff_snd).contMDiffAt.prodMk
        (hc₂_cd.comp (0, r) (contMDiff_iff_contDiff.mpr contDiff_fst).contMDiffAt))
  have hF₁_curve (r : ℝ) : ∀ᶠ q in 𝓝 (0 : ℝ), curveVelocity 𝓘(ℝ, E) (F₁ q) r = X (F₁ q r) :=
    Filter.Eventually.of_forall fun q ↦ by
      have hd := isMIntegralCurve_globalFlow hX1 hcomplete (c₁ q) r
      simpa only [curveVelocityWithin_univ, F₁, φ] using
        curveVelocityWithin_eq_of_hasMFDerivWithinAt hd.hasMFDerivWithinAt uniqueDiffWithinAt_univ
  have hF₂_curve (r : ℝ) : ∀ᶠ q in 𝓝 (0 : ℝ), curveVelocity 𝓘(ℝ, E) (F₂ q) r = X (F₂ q r) :=
    Filter.Eventually.of_forall fun q ↦ by
      have hd := isMIntegralCurve_globalFlow hX1 hcomplete (c₂ q) r
      simpa only [curveVelocityWithin_univ, F₂, φ] using
        curveVelocityWithin_eq_of_hasMFDerivWithinAt hd.hasMFDerivWithinAt uniqueDiffWithinAt_univ
  have hV_eq (r : ℝ) : curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q r) 0 =
      cast (congrArg (TangentSpace 𝓘(ℝ, E)) (hF₁0 r).symm) (V r) := by
    have hφr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ r) p :=
      (contMDiff_globalFlow_apply hcomplete (n := 2) (by norm_num) hX2 r).mdifferentiableAt
        (by norm_num)
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun q ↦ φ r (c₁ q)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (V r)) := by
      have h1 := (hc₁_0 ▸ hφr.hasMFDerivAt).comp 0 hc₁_md
      rw [hc₁_0] at h1
      refine h1.congr_mfderiv ?_
      ext
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ r) p) ((1 : ℝ) • v) = (1 : ℝ) • V r
      rw [one_smul, one_smul]
    have hvel := curveVelocityWithin_eq_of_hasMFDerivWithinAt hcomp.hasMFDerivWithinAt
      (uniqueDiffWithinAt_univ (𝕜 := ℝ))
    rw [curveVelocityWithin_univ] at hvel
    exact hvel.trans (cast_eq (rfl : E = E) (V r)).symm
  have hW_eq (r : ℝ) : curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q r) 0 =
      cast (congrArg (TangentSpace 𝓘(ℝ, E)) (hF₂0 r).symm) (W r) := by
    have hφr : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (φ r) p :=
      (contMDiff_globalFlow_apply hcomplete (n := 2) (by norm_num) hX2 r).mdifferentiableAt
        (by norm_num)
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun q ↦ φ r (c₂ q)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (W r)) := by
      have h1 := (hc₂_0 ▸ hφr.hasMFDerivAt).comp 0 hc₂_md
      rw [hc₂_0] at h1
      refine h1.congr_mfderiv ?_
      ext
      change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (φ r) p) ((1 : ℝ) • J p v) = (1 : ℝ) • W r
      rw [one_smul, one_smul]
    have hvel := curveVelocityWithin_eq_of_hasMFDerivWithinAt hcomp.hasMFDerivWithinAt
      (uniqueDiffWithinAt_univ (𝕜 := ℝ))
    rw [curveVelocityWithin_univ] at hvel
    exact hvel.trans (cast_eq (rfl : E = E) (W r)).symm
  have hF₁_eq_γ : F₁ 0 = γ := funext hF₁0
  have hF₂_eq_γ : F₂ 0 = γ := funext hF₂0
  let g : ℝ → ℝ := fun r ↦ ‖W r - J (γ r) (V r)‖ ^ 2
  have hg0 : g 0 = 0 := by
    have hφ0 : φ 0 = id := funext fun x ↦ Flow.map_zero_apply _ x
    have hγ0 : γ 0 = p := Flow.map_zero_apply _ p
    have hid_mf : ∀ (f : M → M) (hf : f = id) (w : TangentSpace 𝓘(ℝ, E) p),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f p w =
          cast (congrArg (TangentSpace 𝓘(ℝ, E)) (congrFun hf.symm p)) w := by
      rintro _ rfl w
      simp [mfderiv_id]
    have hV0 : V 0 = cast (congrArg (TangentSpace 𝓘(ℝ, E)) hγ0.symm) v := hid_mf (φ 0) hφ0 v
    have hW0 : W 0 = cast (congrArg (TangentSpace 𝓘(ℝ, E)) hγ0.symm) (J p v) :=
      hid_mf (φ 0) hφ0 (J p v)
    dsimp only [g]
    have hsub : W 0 - J (γ 0) (V 0) = 0 := by
      rw [hW0, hV0]
      clear hW0 hV0
      revert hγ0
      generalize γ 0 = y
      rintro rfl
      simp
    simp [hsub]
  have hinner_cast : ∀ {x y : M} (h : y = x) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) u)
        (cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) w) = inner ℝ u w := by
    rintro x _ rfl u w; rfl
  have hcov_cast : ∀ {x y : M} (h : y = x) (u w : TangentSpace 𝓘(ℝ, E) x),
      inner ℝ (cov X y (cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) u))
        (cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) w) = inner ℝ (cov X x u) w := by
    rintro x _ rfl u w; rfl
  have htriv_cast : ∀ {x y z : M} (h : y = x) (u : TangentSpace 𝓘(ℝ, E) x),
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z).continuousLinearMapAt ℝ y
        (cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) u) =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z).continuousLinearMapAt ℝ x u := by
    rintro x _ z rfl u; rfl
  have hcast_eq_cov : ∀ {x y : M} (h : y = x) (u w : TangentSpace 𝓘(ℝ, E) x),
      cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) u =
        cov X y (cast (congrArg (TangentSpace 𝓘(ℝ, E)) h.symm) w) → u = cov X x w := by
    rintro x _ rfl u w h; exact h
  have halong_cast : ∀ {c₁ c₂ : ℝ → M} (hc : c₁ = c₂) (r : ℝ)
      (W₁ : ∀ s, TangentSpace 𝓘(ℝ, E) (c₁ s)) (W₂ : ∀ s, TangentSpace 𝓘(ℝ, E) (c₂ s)),
      (∀ s, W₁ s = cast (congrArg (TangentSpace 𝓘(ℝ, E)) (congrFun hc.symm s)) (W₂ s)) →
      alongCurve cov c₁ W₁ r =
        cast (congrArg (TangentSpace 𝓘(ℝ, E)) (congrFun hc.symm r)) (alongCurve cov c₂ W₂ r) := by
    rintro c _ rfl r W₁ W₂ hW
    have hWeq : W₁ = W₂ := funext fun s ↦ by simpa using hW s
    subst hWeq; rfl
  have hderiv (r : ℝ) : ∃ d : ℝ, HasDerivAt g d r ∧ |d| ≤ (2 * C) * g r := by
    let D : TangentSpace 𝓘(ℝ, E) (γ r) := W r - J (γ r) (V r)
    refine ⟨2 * inner ℝ (cov X (γ r) D) D, ?_, ?_⟩
    · have hg_eq : g = fun s ↦ inner ℝ (W s) (W s) + inner ℝ (V s) (V s) -
          2 * inner ℝ (J (γ s) (V s)) (W s) := by
        funext s
        dsimp only [g]
        rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          hHerm (γ s) (V s) (V s), real_inner_comm (W s) (J (γ s) (V s))]
        ring
      have hdV : HasDerivAt (fun s ↦ inner ℝ (V s) (V s))
          (2 * inner ℝ (cov X (γ r) (V r)) (V r)) r := by
        have h1 := hLC.isMetricCompatible.hasDerivAt_inner_curveVelocity_self_of_integralCurve ht
          (hF₁_cd r) (X.contMDiff.mdifferentiableAt (by simp)) (hF₁_curve r)
        have heq1 : (fun s ↦ inner ℝ (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q s) 0)
            (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q s) 0)) = fun s ↦ inner ℝ (V s) (V s) := by
          funext s; rw [hV_eq s]; exact hinner_cast (hF₁0 s) (V s) (V s)
        have heq2 : 2 * inner ℝ (cov X (F₁ 0 r) (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q r) 0))
            (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q r) 0) =
            2 * inner ℝ (cov X (γ r) (V r)) (V r) := by
          rw [hV_eq r, hcov_cast (hF₁0 r) (V r) (V r)]
        rw [heq1, heq2] at h1
        exact h1
      have hdW : HasDerivAt (fun s ↦ inner ℝ (W s) (W s))
          (2 * inner ℝ (cov X (γ r) (W r)) (W r)) r := by
        have h1 := hLC.isMetricCompatible.hasDerivAt_inner_curveVelocity_self_of_integralCurve ht
          (hF₂_cd r) (X.contMDiff.mdifferentiableAt (by simp)) (hF₂_curve r)
        have heq1 : (fun s ↦ inner ℝ (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q s) 0)
            (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q s) 0)) = fun s ↦ inner ℝ (W s) (W s) := by
          funext s; rw [hW_eq s]; exact hinner_cast (hF₂0 s) (W s) (W s)
        have heq2 : 2 * inner ℝ (cov X (F₂ 0 r) (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q r) 0))
            (curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q r) 0) =
            2 * inner ℝ (cov X (γ r) (W r)) (W r) := by
          rw [hW_eq r, hcov_cast (hF₂0 r) (W r) (W r)]
        rw [heq1, heq2] at h1
        exact h1
      let b : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ :=
        fun x ↦
          (innerSL ℝ : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ).comp
            (J.toEndomorphism x)
      have hb_apply (x : M) (u w : TangentSpace 𝓘(ℝ, E) x) :
          b x u w = inner ℝ (J x u) w := rfl
      have hγ_md : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ univ r :=
        ((hφ_cd.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiable
          (by norm_num) r).mdifferentiableWithinAt
      have hV_sc : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ V (γ r)) univ r := by
        have h1 := (hF₁_cd r).differentiableAt_sectionCoord_curveVelocity_fst
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) (F₁ 0 r))
        have hsc : sectionCoord ℝ (F := E) (F₁ 0)
            (fun s ↦ curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q s) 0) (F₁ 0 r) =
            sectionCoord ℝ (F := E) γ V (γ r) := by
          funext s
          simp only [sectionCoord_apply, hF₁0 r, hV_eq s]
          exact htriv_cast (hF₁0 s) (V s)
        rw [hsc] at h1
        exact h1.differentiableWithinAt
      have hW_sc : DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ W (γ r)) univ r := by
        have h1 := (hF₂_cd r).differentiableAt_sectionCoord_curveVelocity_fst
          (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E)) (F₂ 0 r))
        have hsc : sectionCoord ℝ (F := E) (F₂ 0)
            (fun s ↦ curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q s) 0) (F₂ 0 r) =
            sectionCoord ℝ (F := E) γ W (γ r) := by
          funext s
          simp only [sectionCoord_apply, hF₂0 r, hW_eq s]
          exact htriv_cast (hF₂0 s) (W s)
        rw [hsc] at h1
        exact h1.differentiableWithinAt
      have hpair := hasDerivWithinAt_apply_alongCurveWithin (cov := cov) (b := b) (s := univ)
        (fun Y Z hY hZ ↦ by
          have hJY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
              (fun y ↦ (⟨y, J y (Y y)⟩ : TangentBundle 𝓘(ℝ, E) M)) (γ r) :=
            (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)).clm_bundle_apply hY
          exact mdifferentiableAt_inner hJY hZ)
        (fun Y Z hY hZ u ↦ by
          have hJY : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
              (fun y ↦ (⟨y, J y (Y y)⟩ : TangentBundle 𝓘(ℝ, E) M)) (γ r) :=
            (J.toEndomorphism.contMDiff.mdifferentiableAt (by simp)).clm_bundle_apply hY
          have hmetric := hLC.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ u) hJY hZ
          have hpar := leviCivita_apply_J_local hJ hY u
          simpa only [hb_apply, hpar] using hmetric)
        hγ_md hV_sc hW_sc
      rw [hasDerivWithinAt_univ] at hpair
      have hDV : alongCurveWithin cov γ V univ r = cov X (γ r) (V r) := by
        have h1 := alongCurve_curveVelocity_eq_covariantDerivative cov ht
          (hF₁_cd r) (X.contMDiff.mdifferentiableAt (by simp)) (hF₁_curve r)
        have hsc := halong_cast hF₁_eq_γ r
          (fun s ↦ curveVelocity 𝓘(ℝ, E) (fun q ↦ F₁ q s) 0) V hV_eq
        rw [hsc, hV_eq r] at h1
        rw [alongCurveWithin_univ]
        exact hcast_eq_cov (hF₁0 r) _ _ h1
      have hDW : alongCurveWithin cov γ W univ r = cov X (γ r) (W r) := by
        have h1 := alongCurve_curveVelocity_eq_covariantDerivative cov ht
          (hF₂_cd r) (X.contMDiff.mdifferentiableAt (by simp)) (hF₂_curve r)
        have hsc := halong_cast hF₂_eq_γ r
          (fun s ↦ curveVelocity 𝓘(ℝ, E) (fun q ↦ F₂ q s) 0) W hW_eq
        rw [hsc, hW_eq r] at h1
        rw [alongCurveWithin_univ]
        exact hcast_eq_cov (hF₂0 r) _ _ h1
      rw [hDV, hDW] at hpair
      rw [hg_eq]
      have hcomb := (hdW.add hdV).sub (hpair.const_mul 2)
      refine hcomb.congr_deriv ?_
      have h1 : inner ℝ (cov X (γ r) (V r)) (V r) =
          inner ℝ (cov X (γ r) (J (γ r) (V r))) (J (γ r) (V r)) := by
        rw [← hHerm (γ r) (cov X (γ r) (V r)) (V r), ← hcomm (γ r) (V r)]
      have h2 : inner ℝ (J (γ r) (cov X (γ r) (V r))) (W r) =
          inner ℝ (cov X (γ r) (J (γ r) (V r))) (W r) := by
        rw [← hcomm (γ r) (V r)]
      have h3 : inner ℝ (cov X (γ r) D) D =
          inner ℝ (cov X (γ r) (W r)) (W r) -
          inner ℝ (cov X (γ r) (W r)) (J (γ r) (V r)) -
          inner ℝ (cov X (γ r) (J (γ r) (V r))) (W r) +
          inner ℝ (cov X (γ r) (J (γ r) (V r))) (J (γ r) (V r)) := by
        dsimp only [D]
        rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
        ring
      have hsym : inner ℝ (J (γ r) (V r)) (cov X (γ r) (W r)) =
          inner ℝ (cov X (γ r) (W r)) (J (γ r) (V r)) := real_inner_comm _ _
      simp only [hb_apply]
      linarith
    · rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |inner ℝ (cov X (γ r) D) D|
          ≤ 2 * (‖cov X (γ r) D‖ * ‖D‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
        _ ≤ 2 * ((C * ‖D‖) * ‖D‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hCbd (γ r) D) (norm_nonneg _)) (by norm_num)
        _ = (2 * C) * g r := by dsimp only [g, D]; ring
  have hgt := eq_zero_of_abs_deriv_le_mul (g := g) (fun _ ↦ sq_nonneg _) hg0 hderiv t
  have hsub0 : W t - J (γ t) (V t) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgt)
  have hW_eq_JV : W t = J (γ t) (V t) := sub_eq_zero.mp hsub0
  have hfun : (⇑(globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t) : M → M) = φ t :=
    funext fun x ↦ globalFlowDiffeomorph_apply hcomplete (by simp) X.contMDiff t x
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
      (⇑(globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t)) p) (J p v) =
    J ((⇑(globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t)) p)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E)
        (⇑(globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t)) p) v)
  rw [hfun]
  exact hW_eq_JV

/-- The time-`t` biholomorphism generated by a smooth real-holomorphic vector field `X` on a
compact Kähler manifold. -/
def holomorphicFlow [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X) (t : ℝ) :
    M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M :=
  have hcomplete : IsCompleteVectorField (I := 𝓘(ℝ, E)) ⇑X :=
    isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by simp))
  ofIsPseudoholomorphic
    (globalFlowDiffeomorph hcomplete (by simp) X.contMDiff t)
    (isPseudoholomorphic_globalFlowDiffeomorph hσ X hX t)

@[simp]
theorem toRealDiffHom_holomorphicFlow [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X) (t : ℝ) :
    toRealDiffHom (holomorphicFlow hσ X hX t) =
      globalFlowDiffeomorph
        (isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by simp)))
        (by simp) X.contMDiff t :=
  toRealDiffHom_ofIsPseudoholomorphic _
    (isPseudoholomorphic_globalFlowDiffeomorph hσ X hX t)

@[simp]
theorem holomorphicFlow_apply [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X)
    (t : ℝ) (x : M) :
    holomorphicFlow hσ X hX t x =
      globalFlow ⇑X (X.contMDiff.of_le (by simp))
        (isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by simp))) t x := by
  rw [holomorphicFlow, PaperLib.Diffeomorph.ofIsPseudoholomorphic_apply,
    globalFlowDiffeomorph_apply]

@[simp]
theorem holomorphicFlow_zero [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X) :
    holomorphicFlow hσ X hX 0 = 1 :=
  Diffeomorph.ext fun x ↦ by
    simp only [holomorphicFlow_apply, Diffeomorph.one_apply, Flow.map_zero_apply]

theorem holomorphicFlow_add [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X)
    (s t : ℝ) :
    holomorphicFlow hσ X hX (s + t) =
      holomorphicFlow hσ X hX s * holomorphicFlow hσ X hX t :=
  Diffeomorph.ext fun x ↦ by
    simp only [holomorphicFlow_apply, Diffeomorph.mul_apply, Flow.map_add]

/-- The 1-parameter holomorphic flow `t ↦ holomorphicFlow hσ X hX t` is continuous in the complex
weak Whitney topology. -/
theorem continuous_holomorphicFlow [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X) :
    Continuous (holomorphicFlow hσ X hX) := by
  refine continuous_of_continuous_toRealDiffHom ?_
  have hreal : (fun t ↦ toRealDiffHom (holomorphicFlow hσ X hX t)) =
      fun t ↦ globalFlowDiffeomorph
        (isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by simp)))
        (by simp) X.contMDiff t :=
    funext fun t ↦ toRealDiffHom_holomorphicFlow hσ X hX t
  rw [hreal]
  refine ContMDiff.continuous_diffeomorphWeakWhitney (I' := 𝓘(ℝ, ℝ)) ?_
  simpa only [globalFlowDiffeomorph_apply] using
    contMDiff_globalFlow_uncurry
      (isCompleteVectorField_of_compactSpace (X.contMDiff.of_le (by simp)))
      (n := (⊤ : ℕ∞)) (by simp) X.contMDiff

/-- Every time-`t` map of the holomorphic flow of a smooth real-holomorphic vector field lies in
the identity component `Aut₀(M)`. -/
theorem holomorphicFlow_mem_identityComponent [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯)
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X) (t : ℝ) :
    holomorphicFlow hσ X hX t ∈ identityComponent E M := by
  rw [mem_identityComponent_iff, ← holomorphicFlow_zero hσ X hX]
  exact (continuous_holomorphicFlow hσ X hX).mapsTo_connectedComponent 0
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

/-- On a compact connected Kähler–Einstein manifold (`Ric(σ) = σ`), the gradient flow of any
`u ∈ Λ₁(σ)` consists of biholomorphisms in `Aut₀(M)`. -/
theorem holomorphicFlow_kahlerGradientSection_mem_identityComponent
    [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) (hKE : IsKahlerEinstein hσ 1)
    {u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hu : u ∈ kahlerEigenOneSpace hσ) (t : ℝ) :
    holomorphicFlow hσ (kahlerGradientSection hσ u)
      (isRealHolomorphicField_kahlerGradientSection_of_mem_kahlerEigenOneSpace hσ hKE hu) t ∈
      identityComponent E M :=
  holomorphicFlow_mem_identityComponent hσ _ _ t

end HolomorphicFlows

end BandoMabuchi
end TauCeti

end
