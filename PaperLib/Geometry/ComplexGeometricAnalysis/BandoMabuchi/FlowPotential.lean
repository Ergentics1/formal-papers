/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.HolomorphicFlow
public import PaperLib.Geometry.ComplexGeometricAnalysis.BandoMabuchi.VerticalPositivity
public import PaperLib.Geometry.ComplexGeometricAnalysis.MabuchiEnergy.DelignePairing
public import TauCeti.Geometry.Manifold.DifferentialForm.Interior
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import TauCeti.Geometry.Manifold.DifferentialForm.Flow
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.VectorField
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Biholomorphic Pullbacks, Cartan Formula, and `Aut₀(M)` Flow Potentials

Under standard Lean axioms, pullback naturality and holomorphic flow potential infrastructure for
the Bando–Mabuchi
continuity method:
1. Pullback naturality of `realHalfDC`, `realIDelDelBar`, `perturbedForm`, `volumeRatioFun`, and
   `kahlerLaplacian` under biholomorphisms, plus constant-shift invariance of `archimedeanAubinJ`.
2. Cartan formula `L_{(1/2) ∇_σ u} σ = i ∂ ∂̄ u` and the smooth `Aut₀(M)` flow potential
   `φ_s(x) = φ₀(x) + ∫_0^s v(Φ_r x) dr` satisfying `Φ_s^* σ₂ = σ₁.perturbedForm φ_s`.
-/

@[expose] public section
noncomputable section

open Bundle FiberBundle VectorField CovariantDerivative MeasureTheory Set Filter
open PaperLib.Geometry.Complex (IsKahlerEinstein)
open PaperLib.Diffeomorph (identityComponent)
open PaperLib.SmoothAlmostComplexStructure (applyField IsRealHolomorphicField)
open scoped ContDiff Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti
namespace BandoMabuchi

/-! ### Part 1: Biholomorphic pullback naturality and Aubin shift invariance -/

section PullbackNaturality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Smooth real function `u ∘ Φ` obtained by pulling back `u ∈ C^∞(M, ℝ)` along a biholomorphism
`Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M`. -/
def compBiholomorph (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ u (Φ x), u.contMDiff.comp (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
@[simp]
theorem compBiholomorph_apply (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M) (x : M) :
    compBiholomorph u Φ x = u (Φ x) := rfl

omit [FiniteDimensional ℂ E] in
/-- Pullback naturality of `realHalfDC` under any biholomorphism `Φ`. -/
theorem mpullback_realHalfDC (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff (realHalfDC E u) =
      realHalfDC E (compBiholomorph u Φ) := by
  have hΦ_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ :=
    (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (Φ.contMDiff.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, SmoothForm.coe_mpullback, mpullback_apply]
  have hcomp : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x ((![v 0] : Fin 1 → _) i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (v 0)] := by
    ext i; fin_cases i; rfl
  rw [hcomp, realHalfDC_apply, realHalfDC_apply,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)]
  congr 1
  have hchain := mvfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := x)
    (u.contMDiff.mdifferentiable (by simp) (Φ x)) (hΦ_real.mdifferentiable (by simp) x)
  exact (congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦
    L (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0))) hchain).symm

omit [FiniteDimensional ℂ E] in
/-- Pullback naturality of `realIDelDelBar` under any biholomorphism `Φ`. -/
theorem mpullback_realIDelDelBar (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (realIDelDelBar E u) =
      realIDelDelBar E (compBiholomorph u Φ) := by
  have hΦ_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ :=
    (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have hdd (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      realIDelDelBar E f = mextDerivₗ 𝓘(ℝ, E) 1 (realHalfDC E f) := by
    apply Subtype.ext
    rw [coe_realIDelDelBar, mextDerivₗ_apply]
  rw [hdd, hdd, ← SmoothForm.mextDerivₗ_mpullback Φ hΦ_real 1 (realHalfDC E u),
    mpullback_realHalfDC]

omit [FiniteDimensional ℂ E] in
/-- Pullback naturality of `SmoothTwoForm.perturbedForm` under any biholomorphism `Φ`. -/
theorem mpullback_perturbedForm (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
        (σ.perturbedForm u) =
      SmoothTwoForm.perturbedForm
        (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ)
        (compBiholomorph u Φ) := by
  rw [SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def,
    map_add, mpullback_realIDelDelBar]

omit [FiniteDimensional ℂ E] in
private lemma mpullback_wedgePow (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    (σ : SmoothTwoForm 𝓘(ℝ, E) M) (k : ℕ) :
    SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff (σ.wedgePow k) =
      SmoothForm.wedgePow
        (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ) k := by
  have hΦ_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ :=
    (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  induction k with
  | zero =>
    ext x v
    simp only [SmoothForm.coe_mpullback, mpullback_apply, SmoothForm.wedgePow_apply]
    exact (ContinuousAlternatingMap.wedgePow_zero_apply _ _).trans
      (ContinuousAlternatingMap.wedgePow_zero_apply _ _).symm
  | succ k ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.wedgePow_succ, SmoothForm.mpullback_wedge, ih]

/-- Pullback naturality of `volumeRatioFun` under any biholomorphism `Φ`. -/
theorem volumeRatioFun_mpullback (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    {σ τ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    {n : ℕ} (hn : Module.finrank ℂ E = n) (x : M) :
    volumeRatioFun
        (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ)
        (SmoothForm.mpullback Φ (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff τ) hn x =
      volumeRatioFun σ τ hn (Φ x) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hΦ_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ :=
    (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  set σ' : SmoothTwoForm 𝓘(ℝ, E) M := SmoothForm.mpullback Φ hΦ_real σ
  set τ' : SmoothTwoForm 𝓘(ℝ, E) M := SmoothForm.mpullback Φ hΦ_real τ
  have hσ' : σ'.IsKahlerForm E := hσ.mpullback_diffeomorph Φ
  have hvol_pull (ρ : SmoothTwoForm 𝓘(ℝ, E) M) :
      (SmoothTwoForm.volumeForm (SmoothForm.mpullback Φ hΦ_real ρ) n).1 x =
        ((ρ.volumeForm n).1 (Φ x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x) := by
    ext v
    have h1 := congrArg (fun α : SmoothForm 𝓘(ℝ, E) M ℝ (2 * n) ↦ α.1 x v)
      (mpullback_wedgePow Φ ρ n)
    simp only [SmoothTwoForm.volumeForm_apply,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    rw [← SmoothForm.wedgePow_apply, ← SmoothForm.wedgePow_apply, ← h1,
      SmoothForm.coe_mpullback, mpullback_apply]
    rfl
  have h1 : (τ'.volumeForm n).1 x = volumeRatioFun σ τ hn (Φ x) • (σ'.volumeForm n).1 x := by
    rw [hvol_pull τ, hvol_pull σ, volumeForm_eq_volumeRatioFun_smul hσ hn (τ := τ) (Φ x)]
    ext v; simp
  have h2 := volumeForm_eq_volumeRatioFun_smul hσ' hn (τ := τ') x
  have hdiff : (volumeRatioFun σ' τ' hn x - volumeRatioFun σ τ hn (Φ x)) •
      (σ'.volumeForm n).1 x = 0 := by
    rw [sub_smul, ← h2, ← h1, sub_self]
  have hne : (σ'.volumeForm n).1 x ≠ 0 := hσ'.isNondegenerate.volumeForm_apply_ne_zero
    ((_root_.finrank_real_of_complex E).trans (congrArg (2 * ·) hn)) x
  exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hne)

/-- Biholomorphic pullback invariance of the Kähler Laplacian:
`Δ_{Φ^* σ}(u ∘ Φ)(x) = (Δ_σ u)(Φ x)`. -/
theorem kahlerLaplacian_compBiholomorph (Φ : M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M)
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (x : M) :
    kahlerLaplacian (hσ.mpullback_diffeomorph Φ) (compBiholomorph u Φ) x =
      kahlerLaplacian hσ u (Φ x) := by
  have hΦ_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ :=
    (Φ.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have hΦinv_real : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ.symm :=
    (Φ.symm.isLocalDiffeomorph.restrictScalars ℝ).contMDiff
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (Φ.contMDiff.mdifferentiable (by simp))
  have hJinv := isPseudoholomorphic_ofComplexManifold_iff.mpr
    (Φ.symm.contMDiff.mdifferentiable (by simp))
  let f1 : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ x)
  let f2 : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x
  let L : E →ₗ[ℂ] E :=
    { toFun := fun v ↦ f1 v
      map_add' := fun v w ↦ f1.map_add v w
      map_smul' := fun z v ↦ by
        have hI : f1 (Complex.I • v) = Complex.I • f1 v := by
          have h := (isPseudoholomorphic_iff.mp hJinv (Φ x)).mfderiv_apply_commute v
          have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) (Φ x) v
          have h2 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M)
            (Φ.symm (Φ x)) (f1 v)
          exact ((congrArg f1 h1.symm).trans h).trans h2
        have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        change f1 (z • v) = z • f1 v
        conv_lhs => rw [hz, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        conv_rhs => rw [hz, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [f1.map_add, f1.map_smul, f1.map_smul, hI] }
  let Linv : E →ₗ[ℂ] E :=
    { toFun := fun v ↦ f2 v
      map_add' := fun v w ↦ f2.map_add v w
      map_smul' := fun z v ↦ by
        have hI : f2 (Complex.I • v) = Complex.I • f2 v := by
          have h := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute v
          have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x v
          have h2 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M)
            (Φ x) (f2 v)
          exact ((congrArg f2 h1.symm).trans h).trans h2
        have hz : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
        change f2 (z • v) = z • f2 v
        conv_lhs => rw [hz, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        conv_rhs => rw [hz, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [f2.map_add, f2.map_smul, f2.map_smul, hI] }
  have hcomp_l (v : E) : f2 (f1 v) = v := by
    have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := Φ x)
      (hΦ_real.mdifferentiable (by simp) (Φ.symm (Φ x)))
      (hΦinv_real.mdifferentiable (by simp) (Φ x))
    have hid : (⇑Φ ∘ ⇑Φ.symm : M → M) = id := funext fun y ↦ Φ.apply_symm_apply y
    rw [hid, mfderiv_id, Φ.symm_apply_apply] at h
    exact (congrArg (fun T : E →L[ℝ] E ↦ T v) h).symm
  have hcomp_r (v : E) : f1 (f2 v) = v := by
    have h := mfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) (x := x)
      (hΦinv_real.mdifferentiable (by simp) (Φ x)) (hΦ_real.mdifferentiable (by simp) x)
    have hid : (⇑Φ.symm ∘ ⇑Φ : M → M) = id := funext fun y ↦ Φ.symm_apply_apply y
    rw [hid, mfderiv_id] at h
    exact (congrArg (fun T : E →L[ℝ] E ↦ T v) h).symm
  let eL : E ≃ₗ[ℂ] E :=
    LinearEquiv.ofLinearMap L Linv (LinearMap.ext hcomp_r) (LinearMap.ext hcomp_l)
  obtain ⟨c, hc00, hc11, hc01⟩ := exists_unitaryBasis hσ (rfl : Module.finrank ℂ E = _) (Φ x)
  let c' : Module.Basis (Fin (Module.finrank ℂ E)) ℂ E := c.map eL
  have hΦ_eval (α : SmoothTwoForm 𝓘(ℝ, E) M) (v w : E) :
      (SmoothForm.mpullback Φ hΦ_real α).eval₂ x v w = α.eval₂ (Φ x) (f2 v) (f2 w) := by
    exact SmoothForm.eval₂_mpullback Φ hΦ_real α x v w
  have hc'map (i : Fin (Module.finrank ℂ E)) : f2 (c' i) = c i := hcomp_l (c i)
  have hc'Imap (i : Fin (Module.finrank ℂ E)) : f2 (Complex.I • c' i) = Complex.I • c i := by
    have h := (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (c' i)
    have h1 := SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) x (c' i)
    have h2 :=
      SmoothAlmostComplexStructure.ofComplexManifold_apply (E := E) (M := M) (Φ x) (f2 (c' i))
    exact (((congrArg f2 h1.symm).trans h).trans h2).trans (congrArg (Complex.I • ·) (hc'map i))
  have hc'00 (i j : Fin (Module.finrank ℂ E)) :
      (SmoothForm.mpullback Φ hΦ_real σ).eval₂ x (c' i) (c' j) = 0 := by
    rw [hΦ_eval, hc'map, hc'map]; exact hc00 i j
  have hc'11 (i j : Fin (Module.finrank ℂ E)) :
      (SmoothForm.mpullback Φ hΦ_real σ).eval₂ x (Complex.I • c' i) (Complex.I • c' j) = 0 := by
    rw [hΦ_eval, hc'Imap, hc'Imap]; exact hc11 i j
  have hc'01 (i j : Fin (Module.finrank ℂ E)) :
      (SmoothForm.mpullback Φ hΦ_real σ).eval₂ x (c' i) (Complex.I • c' j) =
        if i = j then 1 else 0 := by
    rw [hΦ_eval, hc'map, hc'Imap]; exact hc01 i j
  have htr1 := sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian (hσ.mpullback_diffeomorph Φ)
    (compBiholomorph u Φ) x hc'00 hc'11 hc'01
  have htr2 := sum_realIDelDelBar_eval₂_eq_half_kahlerLaplacian hσ u (Φ x) hc00 hc11 hc01
  have hsum : ∑ j : Fin (Module.finrank ℂ E),
      (realIDelDelBar E (compBiholomorph u Φ)).eval₂ x (c' j) (Complex.I • c' j) =
      ∑ j : Fin (Module.finrank ℂ E),
      (realIDelDelBar E u).eval₂ (Φ x) (c j) (Complex.I • c j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mpullback_realIDelDelBar Φ u, hΦ_eval, hc'map, hc'Imap]
  linarith

/-- Constant-shift invariance of `archimedeanAubinJ` in its second argument:
`J_σ(0, φ + c) = J_σ(0, φ)`. -/
theorem archimedeanAubinJ_zero_add_const [CompactSpace M] [T2Space M]
    {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (c : ℝ) :
    σ.archimedeanAubinJ hn 0 (φ + ContMDiffMap.const c) = σ.archimedeanAubinJ hn 0 φ := by
  set o := complexOrientationFin E M hn
  have hvol_eq : (n.factorial : ℝ)⁻¹ *
      integralTopForm o ((σ.perturbedForm φ).wedgePow n).1 = σ.mongeAmpereTotalVolume hn := by
    have h1 := SmoothTwoForm.archimedeanMongeAmpereEnergy_add_const hσ.isClosed hn φ 1
    have h2 := SmoothTwoForm.archimedeanMongeAmpereEnergy_sub_eq hσ.isClosed hσ.invariant hn
      (φ + ContMDiffMap.const 1) φ
    have hsub : φ + ContMDiffMap.const 1 - φ = ContMDiffMap.const 1 := by ext x; simp
    rw [hsub] at h2
    have h3 := SmoothTwoForm.archimedeanMongeAmpereEnergy_add_const
      (hσ.isClosed.perturbedForm φ) hn 0 1
    rw [zero_add, SmoothTwoForm.archimedeanMongeAmpereEnergy_zero, zero_add, one_mul] at h3
    rw [h3] at h2
    have h4 : (σ.perturbedForm φ).mongeAmpereTotalVolume hn = σ.mongeAmpereTotalVolume hn := by
      linarith
    rw [SmoothTwoForm.mongeAmpereTotalVolume_def] at h4
    exact h4
  rw [SmoothTwoForm.archimedeanAubinJ_def, SmoothTwoForm.archimedeanAubinJ_def,
    SmoothTwoForm.perturbedForm_add_const,
    SmoothTwoForm.archimedeanMongeAmpereEnergy_add_const hσ.isClosed hn φ c]
  have hsplit : SmoothForm.funSMulₗ (0 - (φ + ContMDiffMap.const c))
      ((σ.perturbedForm φ).wedgePow n) =
      SmoothForm.funSMulₗ (0 - φ) ((σ.perturbedForm φ).wedgePow n) +
        (-c) • (σ.perturbedForm φ).wedgePow n := by
    ext x v
    simp only [Submodule.coe_add, SmoothForm.coe_funSMulₗ, SmoothForm.smul_toRoughForm,
      Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul, ContMDiffMap.coe_sub,
      ContMDiffMap.coe_zero, ContMDiffMap.coe_add, Pi.sub_apply, Pi.zero_apply]
    change (0 - (φ x + c)) * ((σ.perturbedForm φ).wedgePow n).1 x v =
      (0 - φ x) * ((σ.perturbedForm φ).wedgePow n).1 x v +
        (-c) * ((σ.perturbedForm φ).wedgePow n).1 x v
    ring
  change (n.factorial : ℝ)⁻¹ *
      integralTopForm o
        (SmoothForm.funSMulₗ (0 - (φ + ContMDiffMap.const c))
          ((σ.perturbedForm φ).wedgePow n)).1 -
      (σ.archimedeanMongeAmpereEnergy hn 0 -
        (σ.archimedeanMongeAmpereEnergy hn φ + c * σ.mongeAmpereTotalVolume hn)) =
    (n.factorial : ℝ)⁻¹ *
      integralTopForm o
        (SmoothForm.funSMulₗ (0 - φ) ((σ.perturbedForm φ).wedgePow n)).1 -
      (σ.archimedeanMongeAmpereEnergy hn 0 - σ.archimedeanMongeAmpereEnergy hn φ)
  rw [hsplit, Submodule.coe_add,
    integralTopForm_add_of_compactSpace o
      ((SmoothForm.funSMulₗ (0 - φ) ((σ.perturbedForm φ).wedgePow n)).isSmoothForm.of_le bot_le)
      (((-c) • (σ.perturbedForm φ).wedgePow n).isSmoothForm.of_le bot_le),
    SmoothForm.smul_toRoughForm, integralTopForm_smul, ← hvol_eq]
  ring

end PullbackNaturality

/-! ### Part 2: Cartan formula for `(1/2) ∇_σ u` and the `Aut₀(M)` flow potential -/

section FlowPotential

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Interior contraction of `σ` with `(1/2) ∇_σ u` equals `realHalfDC E u`. -/
theorem interior_half_kahlerGradientSection {σ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ : σ.IsKahlerForm E)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    RoughForm.interior (fun x ↦ (2⁻¹ : ℝ) • kahlerGradientSection hσ u x) σ.1 =
      (realHalfDC E u).1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    ⟨hσ.toContMDiffRiemannianMetric.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle hσ.toContMDiffRiemannianMetric
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  funext x; ext v
  have hv : v = ![v 0] := (FinVec.etaExpand_eq v).symm
  rw [hv, RoughForm.interior_apply, realHalfDC_apply]
  have heval : σ.1 x ![(2⁻¹ : ℝ) • kahlerGradientSection hσ u x, v 0] =
      σ.eval₂ x ((2⁻¹ : ℝ) • kahlerGradientSection hσ u x) (v 0) :=
    (SmoothBundleForm.eval₂_apply σ x _ _).symm
  rw [heval, SmoothBundleForm.eval₂_smul_left]
  have hneg : σ.eval₂ x (kahlerGradientSection hσ u x) (v 0) =
      -σ.eval₂ x (kahlerGradientSection hσ u x) (J x (J x (v 0))) := by
    rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right, neg_neg]
  rw [hneg]
  have hinner : σ.eval₂ x (kahlerGradientSection hσ u x) (J x (J x (v 0))) =
      inner ℝ (Manifold.mgradient 𝓘(ℝ, E) u x) (J x (v 0)) := by
    rw [← hσ.toContMDiffRiemannianMetric_inner]
    rfl
  rw [hinner, Manifold.inner_mgradient]; ring

/-- Cartan's formula for the Kähler gradient vector field: `L_{(1/2) ∇_σ u} σ = i ∂ ∂̄ u`. -/
theorem mlieDerivForm_half_kahlerGradientSection {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsKahlerForm E) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    mlieDerivForm (fun x ↦ (2⁻¹ : ℝ) • kahlerGradientSection hσ u x) σ.1 =
      (realIDelDelBar E u).1 := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun y : M ↦ (((2⁻¹ : ℝ) • kahlerGradientSection hσ u y : TangentSpace 𝓘(ℝ, E) y) :
        TangentBundle 𝓘(ℝ, E) M)) :=
    ((2⁻¹ : ℝ) • kahlerGradientSection hσ u).contMDiff
  rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior (hX.mdifferentiable (by simp)) hσ.isClosed,
    interior_half_kahlerGradientSection, coe_realIDelDelBar]

/-- Scaling a real-holomorphic vector field by a real constant preserves real-holomorphicity. -/
theorem isRealHolomorphicField_smul
    {X : Cₛ^∞⟮𝓘(ℝ, E); E, (TangentSpace 𝓘(ℝ, E) : M → Type _)⟯}
    (hX : IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) X)
    (c : ℝ) :
    IsRealHolomorphicField (SmoothAlmostComplexStructure.ofComplexManifold E M) (c • X) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [PaperLib.SmoothAlmostComplexStructure.isRealHolomorphicField_iff] at hX ⊢
  intro Y x
  have hY : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y : M ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) := Y.contMDiff.mdifferentiable (by simp)
  have hJY : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y : M ↦ (⟨y, (applyField J Y) y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    (applyField J Y).contMDiff.mdifferentiable (by simp)
  have hXmd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := X.contMDiff.mdifferentiable (by simp)
  have h1 : mlieBracket 𝓘(ℝ, E) (⇑(c • X)) (⇑(applyField J Y)) x =
      c • mlieBracket 𝓘(ℝ, E) (⇑X) (⇑(applyField J Y)) x :=
    mlieBracket_const_smul_left (hXmd x)
  have h2 : mlieBracket 𝓘(ℝ, E) (⇑(c • X)) (⇑Y) x =
      c • mlieBracket 𝓘(ℝ, E) (⇑X) (⇑Y) x :=
    mlieBracket_const_smul_left (hXmd x)
  have h3 := hX Y x
  change mlieBracket 𝓘(ℝ, E) (⇑(c • X)) (⇑(applyField J Y)) x =
    J x (mlieBracket 𝓘(ℝ, E) (⇑(c • X)) (⇑Y) x)
  rw [h1, h2]
  exact (congrArg (c • ·) h3).trans ((J.toEndomorphism x).map_smul c _).symm

omit [FiniteDimensional ℂ E] in
/-- Smoothness of `x ↦ ∫ r in 0..s, g (r, x)` on a manifold when `g : ℝ × M → ℝ` is smooth. -/
theorem contMDiff_intervalIntegral_manifold
    {g : ℝ × M → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ g) (s : ℝ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun x ↦ ∫ r in (0 : ℝ)..s, g (r, x)) := by
  intro x₀
  let e := extChartAt 𝓘(ℝ, E) x₀
  have hx₀ : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hopen : IsOpen e.target := isOpen_extChartAt_target x₀
  have hchart : ContDiffOn ℝ ∞ (fun p : E × ℝ ↦ g (p.2, e.symm p.1))
      (e.target ×ˢ Set.uIcc 0 s) := by
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun p : E × ℝ ↦ p.1) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.fst ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : E × ℝ ↦ p.2) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : E × ℝ ↦ (p.2, e.symm p.1)) (e.target ×ˢ Set.univ) :=
      hsnd.prodMk ((contMDiffOn_extChartAt_symm x₀).comp hfst (fun p hp ↦ hp.1))
    exact (contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn h1)).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hint_cd : ContDiffOn ℝ ∞ (fun y : E ↦ ∫ r in (0 : ℝ)..s, g (r, e.symm y)) e.target :=
    ContDiffOn.parametric_intervalIntegral (f := fun y r ↦ g (r, e.symm y)) hopen hchart
  have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞
      (fun x ↦ ∫ r in (0 : ℝ)..s, g (r, e.symm (e x))) x₀ :=
    (hint_cd.contDiffAt (hopen.mem_nhds (mem_extChartAt_target x₀))).contMDiffAt.comp x₀
      (contMDiffAt_extChartAt (x := x₀))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hx₀] with x hx
  simp only [e.left_inv hx]

omit [FiniteDimensional ℂ E] in
/-- Joint smoothness of `(s, x) ↦ ∫ r in 0..s, g (r, x)` on `ℝ × M` when `g : ℝ × M → ℝ` is
smooth. -/
theorem contMDiff_intervalIntegral_manifold_uncurry
    {g : ℝ × M → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ ∫ r in (0 : ℝ)..p.1, g (r, p.2)) := by
  have heq : (fun p : ℝ × M ↦ ∫ r in (0 : ℝ)..p.1, g (r, p.2)) =
      fun p : ℝ × M ↦ p.1 * ∫ u in (0 : ℝ)..(1 : ℝ), g (p.1 * u, p.2) := by
    funext ⟨s, x⟩
    by_cases hs : s = 0
    · subst hs; simp
    · have h := intervalIntegral.integral_comp_mul_left (fun r ↦ g (r, x)) hs
        (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, mul_one] at h
      rw [h, smul_eq_mul, mul_inv_cancel_left₀ hs]
  rw [heq]
  refine contMDiff_fst.mul ?_
  intro ⟨s₀, x₀⟩
  let e := extChartAt 𝓘(ℝ, E) x₀
  have hx₀ : x₀ ∈ e.source := mem_extChartAt_source x₀
  have hopen : IsOpen (Set.univ ×ˢ e.target : Set (ℝ × E)) :=
    isOpen_univ.prod (isOpen_extChartAt_target x₀)
  have hchart : ContDiffOn ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ g (q.1.1 * q.2, e.symm q.1.2))
      ((Set.univ ×ˢ e.target) ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hq11 : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : (ℝ × E) × ℝ ↦ q.1.1)
        ((Set.univ ×ˢ e.target) ×ˢ Set.univ) :=
      ((ContinuousLinearMap.fst ℝ ℝ E).comp
        (ContinuousLinearMap.fst ℝ (ℝ × E) ℝ)).contDiff.contMDiff.contMDiffOn
    have hq12 : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, E) ∞ (fun q : (ℝ × E) × ℝ ↦ q.1.2)
        ((Set.univ ×ˢ e.target) ×ˢ Set.univ) :=
      ((ContinuousLinearMap.snd ℝ ℝ E).comp
        (ContinuousLinearMap.fst ℝ (ℝ × E) ℝ)).contDiff.contMDiff.contMDiffOn
    have hq2 : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, ℝ) ∞ (fun q : (ℝ × E) × ℝ ↦ q.2)
        ((Set.univ ×ˢ e.target) ×ˢ Set.univ) :=
      (ContinuousLinearMap.snd ℝ (ℝ × E) ℝ).contDiff.contMDiff.contMDiffOn
    have hmul : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, ℝ) ∞
        (fun q : (ℝ × E) × ℝ ↦ q.1.1 * q.2) ((Set.univ ×ˢ e.target) ×ˢ Set.univ) :=
      hq11.mul hq2
    have hsym : ContMDiffOn 𝓘(ℝ, (ℝ × E) × ℝ) 𝓘(ℝ, E) ∞
        (fun q : (ℝ × E) × ℝ ↦ e.symm q.1.2) ((Set.univ ×ˢ e.target) ×ˢ Set.univ) :=
      (contMDiffOn_extChartAt_symm x₀).comp hq12 (fun q hq ↦ hq.1.2)
    exact (contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn (hmul.prodMk hsym))).mono
      (Set.prod_mono Subset.rfl (Set.subset_univ _))
  have hint_cd : ContDiffOn ℝ ∞
      (fun z : ℝ × E ↦ ∫ u in (0 : ℝ)..(1 : ℝ), g (z.1 * u, e.symm z.2))
      (Set.univ ×ˢ e.target) :=
    ContDiffOn.parametric_intervalIntegral
      (f := fun (z : ℝ × E) u ↦ g (z.1 * u, e.symm z.2)) hopen hchart
  have hchart_at : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
      (fun z : ℝ × E ↦ ∫ u in (0 : ℝ)..(1 : ℝ), g (z.1 * u, e.symm z.2)) (s₀, e x₀) :=
    (hint_cd.contDiffAt (hopen.mem_nhds
      (show (s₀, e x₀) ∈ Set.univ ×ˢ e.target from
        ⟨trivial, mem_extChartAt_target x₀⟩))).contMDiffAt
  have harg : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
      (fun p : ℝ × M ↦ (p.1, e p.2)) (s₀, x₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
        (fun p : ℝ × M ↦ (p.1, (0 : E))) (s₀, x₀) :=
      ((ContinuousLinearMap.inl ℝ ℝ E).contDiff.contMDiff.contMDiffAt (x := s₀)).comp
        (s₀, x₀) (contMDiffAt_fst (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E)))
    have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
        (fun p : ℝ × M ↦ ((0 : ℝ), e p.2)) (s₀, x₀) :=
      ((ContinuousLinearMap.inr ℝ ℝ E).contDiff.contMDiff.contMDiffAt (x := e x₀)).comp
        (s₀, x₀) ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := x₀)).comp (s₀, x₀)
          (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, E))))
    have hsum := h1.add h2
    refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ ?_)
    ext <;> simp
  have hcomp : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞
      (fun p : ℝ × M ↦ ∫ u in (0 : ℝ)..(1 : ℝ), g (p.1 * u, e.symm (e p.2))) (s₀, x₀) :=
    hchart_at.comp (s₀, x₀) harg
  refine hcomp.congr_of_eventuallyEq ?_
  have hnhds : (Set.univ ×ˢ e.source) ∈ 𝓝 (s₀, x₀) :=
    (isOpen_univ.prod (isOpen_extChartAt_source x₀)).mem_nhds ⟨trivial, hx₀⟩
  filter_upwards [hnhds] with p hp
  simp only [e.left_inv hp.2]

/-- Commutativity of `realIDelDelBar` with `intervalIntegral` along a smooth family `g : ℝ × M → ℝ`.
-/
theorem realIDelDelBar_intervalIntegral_eval₂ [T2Space M]
    {g : ℝ × M → ℝ} (hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ g)
    (s : ℝ) (x : M) (a b : TangentSpace 𝓘(ℝ, E) x) :
    (realIDelDelBar E ⟨fun y ↦ ∫ r in (0 : ℝ)..s, g (r, y),
        contMDiff_intervalIntegral_manifold hg s⟩).eval₂ x a b =
      ∫ r in (0 : ℝ)..s, (realIDelDelBar E ⟨fun y ↦ g (r, y),
        hg.comp (contMDiff_const.prodMk contMDiff_id)⟩).eval₂ x a b := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  obtain ⟨X, hX_cm, hXx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ a
  obtain ⟨Y, hY_cm, hYx⟩ := FiberBundle.exists_contMDiff_section_eq 𝓘(ℝ, E) E ∞ b
  have hX_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% X) x :=
    hX_cm.mdifferentiable (by simp) x
  have hY_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent (T% Y) x :=
    hY_cm.mdifferentiable (by simp) x
  let e := extChartAt 𝓘(ℝ, E) x
  have hx_src : x ∈ e.source := mem_extChartAt_source x
  have hy₀ : e x ∈ e.target := mem_extChartAt_target x
  have hopen : IsOpen e.target := isOpen_extChartAt_target x
  have hopen2 : IsOpen (e.target ×ˢ Set.univ : Set (E × ℝ)) := hopen.prod isOpen_univ
  let G : E → ℝ → ℝ := fun y r ↦ g (r, e.symm y)
  have hG_cd2 : ContDiffOn ℝ ∞ G.uncurry (e.target ×ˢ Set.univ) := by
    have hfst : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun p : E × ℝ ↦ p.1) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.fst ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have hsnd : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : E × ℝ ↦ p.2) (e.target ×ˢ Set.univ) :=
      (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contMDiff.contMDiffOn
    have h1 : ContMDiffOn 𝓘(ℝ, E × ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
        (fun p : E × ℝ ↦ (p.2, e.symm p.1)) (e.target ×ˢ Set.univ) :=
      hsnd.prodMk ((contMDiffOn_extChartAt_symm x).comp hfst (fun p hp ↦ hp.1))
    exact contMDiffOn_iff_contDiffOn.mp (hg.comp_contMDiffOn h1)
  have hG_cd : ContDiffOn ℝ ∞ G.uncurry (e.target ×ˢ Set.uIcc 0 s) :=
    hG_cd2.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
  let F : E → ℝ := fun y ↦ ∫ r in (0 : ℝ)..s, G y r
  have hF_fd (y : E) (hy : y ∈ e.target) :
      fderiv ℝ F y = ∫ r in (0 : ℝ)..s, fderiv ℝ (fun z ↦ G z r) y :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (hopen.mem_nhds hy)
      (hG_cd.of_le (by simp))).fderiv
  let DG : E → ℝ → (E →L[ℝ] ℝ) := fun y r ↦ fderiv ℝ (fun z ↦ G z r) y
  let ev_in : (E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (E × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ E ℝ)
  have hlin : (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] ℝ) =
      ContinuousLinearMap.inl ℝ E ℝ := by
    ext v <;> simp
  have hDG_eq_all (y : E) (hy : y ∈ e.target) (r : ℝ) :
      DG y r = ev_in (fderiv ℝ G.uncurry (y, r)) := by
    have hda : DifferentiableAt ℝ G.uncurry (y, r) :=
      (hG_cd2.contDiffAt (hopen2.mem_nhds ⟨hy, trivial⟩)).differentiableAt (by simp)
    have hcomp := hda.hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const r y))
    rw [hlin] at hcomp
    exact hcomp.fderiv
  have hG1 : ContDiffOn ℝ ∞ (fderiv ℝ G.uncurry) (e.target ×ˢ Set.univ) :=
    hG_cd2.fderiv_of_isOpen hopen2 (by simp)
  have hDG_cd : ContDiffOn ℝ 1 DG.uncurry (e.target ×ˢ Set.uIcc 0 s) := by
    have hprod_cd : ContDiffOn ℝ ∞ (fderiv ℝ G.uncurry) (e.target ×ˢ Set.uIcc 0 s) :=
      hG1.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    exact (ev_in.contDiff.comp_contDiffOn (hprod_cd.of_le (by simp))).congr fun p hp ↦
      hDG_eq_all p.1 hp.1 p.2
  have hDF_fd : fderiv ℝ (fderiv ℝ F) (e x) =
      ∫ r in (0 : ℝ)..s, fderiv ℝ (fun y ↦ DG y r) (e x) := by
    have h1 := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (hopen.mem_nhds hy₀) hDG_cd).fderiv
    have heq : fderiv ℝ F =ᶠ[𝓝 (e x)] fun y ↦ ∫ r in (0 : ℝ)..s, DG y r := by
      filter_upwards [hopen.mem_nhds hy₀] with y hy
      exact hF_fd y hy
    rw [heq.fderiv_eq, h1]
  have hint1 : IntervalIntegrable (fun r ↦ DG (e x) r) volume 0 s :=
    (hDG_cd.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun r hr ↦ ⟨hy₀, hr⟩)).intervalIntegrable (μ := volume)
  have hint2 : IntervalIntegrable (fun r ↦ fderiv ℝ (fun y ↦ DG y r) (e x)) volume 0 s := by
    have hG2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G.uncurry)) (e.target ×ˢ Set.univ) :=
      hG1.fderiv_of_isOpen hopen2 (by simp)
    have hcd2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ G.uncurry)) (e.target ×ˢ Set.uIcc 0 s) :=
      hG2.mono (Set.prod_mono Subset.rfl (Set.subset_univ _))
    let ev : (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ E (E × ℝ) (E →L[ℝ] ℝ)).flip
        (ContinuousLinearMap.inl ℝ E ℝ)).comp
        (ContinuousLinearMap.compL ℝ (E × ℝ) (E × ℝ →L[ℝ] ℝ) (E →L[ℝ] ℝ) ev_in)
    have hcont0 : ContinuousOn (fun r ↦ ev (fderiv ℝ (fderiv ℝ G.uncurry) (e x, r)))
        (Set.uIcc 0 s) :=
      ev.continuous.comp_continuousOn (hcd2.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun r hr ↦ ⟨hy₀, hr⟩))
    refine (hcont0.congr fun r _ ↦ ?_).intervalIntegrable (μ := volume)
    have hDG_eq : (fun y ↦ DG y r) =ᶠ[𝓝 (e x)] fun y ↦ ev_in (fderiv ℝ G.uncurry (y, r)) := by
      filter_upwards [hopen.mem_nhds hy₀] with y hy
      exact hDG_eq_all y hy r
    rw [hDG_eq.fderiv_eq]
    have hda2 : DifferentiableAt ℝ (fderiv ℝ G.uncurry) (e x, r) :=
      (hG1.contDiffAt (hopen2.mem_nhds ⟨hy₀, trivial⟩)).differentiableAt (by simp)
    have hpart := (ev_in.hasFDerivAt.comp (e x, r) hda2.hasFDerivAt).comp (e x)
      ((hasFDerivAt_id (𝕜 := ℝ) (e x)).prodMk (hasFDerivAt_const r (e x)))
    rw [hlin] at hpart
    exact hpart.fderiv
  have hmvf_chart (f : M → ℝ) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x)
      (v : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ (f ∘ e.symm) (e x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v) := by
    have heq : (f ∘ e.symm) ∘ e =ᶠ[𝓝 x] f := by
      filter_upwards [(isOpen_extChartAt_source x).mem_nhds hx_src] with z hz
      simp only [Function.comp_apply, e.left_inv hz]
    have hsym_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x).contMDiffAt
        (hopen.mem_nhds hy₀)).mdifferentiableAt (by simp)
    have he_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x :=
      (contMDiffAt_extChartAt (n := ∞) (x := x)).mdifferentiableAt (by simp)
    have hf_sym : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (e.symm (e x)) := by
      rwa [e.left_inv hx_src]
    have hf_comp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ e.symm) (e x) :=
      hf_sym.comp (e x) hsym_md
    have hchain := mvfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := x) hf_comp he_md
    have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ ↦ L v)
      (heq.mvfderiv_eq.symm.trans hchain)
    simpa only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
      ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply] using h1
  have hsec_comm (Z : (y : M) → TangentSpace 𝓘(ℝ, E) y)
      (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Z))
      (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ∫ r in (0 : ℝ)..s, g (r, z)) y (Z y))
        x w =
      ∫ r in (0 : ℝ)..s, mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) y (Z y))
        x w ∧
      IntervalIntegrable (fun r ↦ mvfderiv 𝓘(ℝ, E)
        (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) y (Z y)) x w) volume 0 s := by
    let ζ : E → E := fun y ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (e.symm y) (Z (e.symm y))
    have hζ_cd : ContDiffAt ℝ 1 ζ (e x) := by
      have htm : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
          (tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e) ⟨x, Z x⟩ :=
        (contMDiffAt_extChartAt (n := ∞) (x := x)).contMDiffAt_tangentMap
          (X := ⟨x, Z x⟩) (by simp)
      have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y : E ↦ (⟨e.symm y, Z (e.symm y)⟩ : TangentBundle 𝓘(ℝ, E) M)) (e x) :=
        (hZ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contMDiffAt (hopen.mem_nhds hy₀)
      have hsec0 : (⟨e.symm (e x), Z (e.symm (e x))⟩ : TangentBundle 𝓘(ℝ, E) M) = ⟨x, Z x⟩ := by
        rw [e.left_inv hx_src]
      rw [← hsec0] at htm
      have hcomp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun y : E ↦ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) e ⟨e.symm y, Z (e.symm y)⟩) (e x) :=
        htm.comp (e x) hsec
      have hsnd : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ζ (e x) :=
        (contMDiffAt_totalSpace_iff.mp hcomp).2.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ by
            simp only [trivializationAt_model_space_apply]; rfl)
      exact hsnd.contDiffAt.of_le (by simp)
    have hφ_eq (h : M → ℝ) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) :
        (fun y ↦ mvfderiv 𝓘(ℝ, E) h (e.symm y) (Z (e.symm y))) =ᶠ[𝓝 (e x)]
          fun y ↦ fderiv ℝ (h ∘ e.symm) y (ζ y) := by
      filter_upwards [hopen.mem_nhds hy₀] with y hy
      have hmem : e.symm y ∈ e.source := e.map_target hy
      have hhe : (h ∘ e.symm) ∘ e =ᶠ[𝓝 (e.symm y)] h := by
        filter_upwards [(isOpen_extChartAt_source x).mem_nhds hmem] with z hz
        simp only [Function.comp_apply, e.left_inv hz]
      have hsym_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e (e.symm y)) :=
        (contMDiffOn_extChartAt_symm x).contMDiffAt (hopen.mem_nhds (by rwa [e.right_inv hy]))
      have he_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e (e.symm y) :=
        (contMDiffOn_extChartAt (x := x)).contMDiffAt
          (by
            rw [← extChartAt_source (I := 𝓘(ℝ, E))]
            exact (isOpen_extChartAt_source x).mem_nhds hmem)
      have hchain := mvfderiv_comp (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) (x := e.symm y)
        ((hh.contMDiffAt.comp (e (e.symm y)) hsym_at).mdifferentiableAt (by simp))
        (he_at.mdifferentiableAt (by simp))
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, E) (e.symm y) →L[ℝ] ℝ ↦ L (Z (e.symm y)))
        (hhe.mvfderiv_eq.symm.trans hchain)
      simpa only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
        ContinuousLinearEquiv.coe_coe, NormedSpace.fromTangentSpace_apply, e.right_inv hy,
        ζ] using h1
    let w' : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w
    have hformula (h : M → ℝ) (hh : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ h) :
        mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) h y (Z y)) x w =
          fderiv ℝ (fderiv ℝ (h ∘ e.symm)) (e x) w' (ζ (e x)) +
            fderiv ℝ (h ∘ e.symm) (e x) (fderiv ℝ ζ (e x) w') := by
      have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y ↦ mvfderiv 𝓘(ℝ, E) h y (Z y)) :=
        (hh.contMDiff_mvfderiv_apply (by simp)).comp hZ
      rw [hmvf_chart _ (hsm.mdifferentiable (by simp) x) w]
      have hfeq : ((fun y ↦ mvfderiv 𝓘(ℝ, E) h y (Z y)) ∘ e.symm) =ᶠ[𝓝 (e x)]
          fun y ↦ fderiv ℝ (h ∘ e.symm) y (ζ y) := hφ_eq h hh
      rw [hfeq.fderiv_eq]
      have hcd_h : ContDiffAt ℝ 2 (h ∘ e.symm) (e x) :=
        ((hh.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contMDiffAt
          (hopen.mem_nhds hy₀)).contDiffAt.of_le (by simp)
      have hda1 : DifferentiableAt ℝ (fderiv ℝ (h ∘ e.symm)) (e x) :=
        (hcd_h.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hda2 : DifferentiableAt ℝ ζ (e x) := hζ_cd.differentiableAt (by norm_num)
      have hclm := hda1.hasFDerivAt.clm_apply hda2.hasFDerivAt
      have hclm_eval := congrArg (fun L : E →L[ℝ] ℝ ↦ L w') hclm.fderiv
      simp only [add_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.comp_apply] at hclm_eval
      exact hclm_eval.trans (add_comm _ _)
    have hcongr : ∀ r, mvfderiv 𝓘(ℝ, E)
        (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) y (Z y)) x w =
        fderiv ℝ (fun y ↦ DG y r) (e x) w' (ζ (e x)) +
          DG (e x) r (fderiv ℝ ζ (e x) w') := fun r ↦
      hformula _ (hg.comp (contMDiff_const.prodMk contMDiff_id))
    let ev2 : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ (ζ (e x))).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) w')
    let ev1 : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (fderiv ℝ ζ (e x) w')
    have hi2 : IntervalIntegrable (fun r ↦ ev2 (fderiv ℝ (fun y ↦ DG y r) (e x))) volume 0 s :=
      ⟨ev2.integrable_comp hint2.1, ev2.integrable_comp hint2.2⟩
    have hi1 : IntervalIntegrable (fun r ↦ ev1 (DG (e x) r)) volume 0 s :=
      ⟨ev1.integrable_comp hint1.1, ev1.integrable_comp hint1.2⟩
    refine ⟨?_, by
      simpa only [hcongr, ev2, ev1, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply] using hi2.add hi1⟩
    rw [hformula _ (contMDiff_intervalIntegral_manifold hg s)]
    change ev2 (fderiv ℝ (fderiv ℝ F) (e x)) + ev1 (fderiv ℝ F (e x)) = _
    rw [hDF_fd, hF_fd (e x) hy₀, ← ev2.intervalIntegral_comp_comm hint2,
      ← ev1.intervalIntegral_comp_comm hint1, ← intervalIntegral.integral_add hi2 hi1]
    exact intervalIntegral.integral_congr fun r _ ↦ (hcongr r).symm
  have hfirst_comm (w : TangentSpace 𝓘(ℝ, E) x) :
      mvfderiv 𝓘(ℝ, E) (fun z ↦ ∫ r in (0 : ℝ)..s, g (r, z)) x w =
        ∫ r in (0 : ℝ)..s, mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) x w ∧
      IntervalIntegrable (fun r ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) x w) volume 0 s := by
    let ev1 : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x w)
    have hcongr (r : ℝ) : mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) x w = ev1 (DG (e x) r) :=
      hmvf_chart _ ((hg.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) x) w
    have hi1 : IntervalIntegrable (fun r ↦ ev1 (DG (e x) r)) volume 0 s :=
      ⟨ev1.integrable_comp hint1.1, ev1.integrable_comp hint1.2⟩
    refine ⟨?_, by simpa only [hcongr] using hi1⟩
    rw [hmvf_chart _ ((contMDiff_intervalIntegral_manifold hg s).mdifferentiable (by simp) x) w]
    change ev1 (fderiv ℝ F (e x)) = _
    rw [hF_fd (e x) hy₀, ← ev1.intervalIntegral_comp_comm hint1]
    exact intervalIntegral.integral_congr fun r _ ↦ (hcongr r).symm
  have hddbar (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
      (realIDelDelBar E f).eval₂ x a b =
        -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (J y (Y y))) x a +
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (J y (X y))) x b +
        (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) f x (J x (mlieBracket 𝓘(ℝ, E) X Y x)) := by
    rw [← hXx, ← hYx, SmoothBundleForm.eval₂_apply, coe_realIDelDelBar,
      SmoothForm.mextDeriv_apply_one (φ := realHalfDC E f) hX_md hY_md]
    have hsmY : mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E f).1 y ![Y y]) x (X x) =
        -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (J y (Y y))) x (X x) := by
      have hfn : (fun y ↦ (realHalfDC E f).1 y ![Y y]) =
          (-(2⁻¹ : ℝ)) • fun y ↦ mvfderiv 𝓘(ℝ, E) f y (J y (Y y)) := by
        funext y; exact realHalfDC_apply f y (Y y)
      rw [hfn, mvfderiv_const_smul_field]; rfl
    have hsmX : mvfderiv 𝓘(ℝ, E) (fun y ↦ (realHalfDC E f).1 y ![X y]) x (Y x) =
        -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) f y (J y (X y))) x (Y x) := by
      have hfn : (fun y ↦ (realHalfDC E f).1 y ![X y]) =
          (-(2⁻¹ : ℝ)) • fun y ↦ mvfderiv 𝓘(ℝ, E) f y (J y (X y)) := by
        funext y; exact realHalfDC_apply f y (X y)
      rw [hfn, mvfderiv_const_smul_field]; rfl
    rw [hsmY, hsmX, realHalfDC_apply, hXx, hYx]; ring
  let fInt : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y ↦ ∫ r in (0 : ℝ)..s, g (r, y), contMDiff_intervalIntegral_manifold hg s⟩
  let fSlice : ℝ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := fun r ↦
    ⟨fun y ↦ g (r, y), hg.comp (contMDiff_const.prodMk contMDiff_id)⟩
  change (realIDelDelBar E fInt).eval₂ x a b =
    ∫ r in (0 : ℝ)..s, (realIDelDelBar E (fSlice r)).eval₂ x a b
  rw [hddbar fInt]
  simp_rw [hddbar (fSlice _)]
  have hJY_cm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun y ↦ J y (Y y))) := by
    have h : (fun y ↦ (⟨y, J y (Y y)⟩ : TangentBundle 𝓘(ℝ, E) M)) =
        fun y ↦ ⟨y, (applyField J ⟨Y, hY_cm⟩) y⟩ :=
      funext fun y ↦ by simp [PaperLib.SmoothAlmostComplexStructure.applyField_apply]
    rw [h]; exact (applyField J ⟨Y, hY_cm⟩).contMDiff
  have hJX_cm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% (fun y ↦ J y (X y))) := by
    have h : (fun y ↦ (⟨y, J y (X y)⟩ : TangentBundle 𝓘(ℝ, E) M)) =
        fun y ↦ ⟨y, (applyField J ⟨X, hX_cm⟩) y⟩ :=
      funext fun y ↦ by simp [PaperLib.SmoothAlmostComplexStructure.applyField_apply]
    rw [h]; exact (applyField J ⟨X, hX_cm⟩).contMDiff
  obtain ⟨h1_eq, h1_int⟩ := hsec_comm (fun y ↦ J y (Y y)) hJY_cm a
  obtain ⟨h2_eq, h2_int⟩ := hsec_comm (fun y ↦ J y (X y)) hJX_cm b
  obtain ⟨h3_eq, h3_int⟩ := hfirst_comm (J x (mlieBracket 𝓘(ℝ, E) X Y x))
  have hI1 := h1_int.const_mul (-(2⁻¹ : ℝ))
  have hI2 := h2_int.const_mul (2⁻¹ : ℝ)
  have hI3 := h3_int.const_mul (2⁻¹ : ℝ)
  have hrhs : (fun r ↦
      -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) (fSlice r) y (J y (Y y))) x a +
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun y ↦ mvfderiv 𝓘(ℝ, E) (fSlice r) y (J y (X y))) x b +
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fSlice r) x (J x (mlieBracket 𝓘(ℝ, E) X Y x))) =
      fun r ↦
      -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E)
        (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) y (J y (Y y))) x a +
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E)
        (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ g (r, z)) y (J y (X y))) x b +
      (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E)
        (fun z ↦ g (r, z)) x (J x (mlieBracket 𝓘(ℝ, E) X Y x)) := rfl
  change -(2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E)
      (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ∫ r in (0 : ℝ)..s, g (r, z)) y (J y (Y y))) x a +
    (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E)
      (fun y ↦ mvfderiv 𝓘(ℝ, E) (fun z ↦ ∫ r in (0 : ℝ)..s, g (r, z)) y (J y (X y))) x b +
    (2⁻¹ : ℝ) * mvfderiv 𝓘(ℝ, E) (fun z ↦ ∫ r in (0 : ℝ)..s, g (r, z)) x
      (J x (mlieBracket 𝓘(ℝ, E) X Y x)) = _
  rw [hrhs, intervalIntegral.integral_add (hI1.add hI2) hI3, intervalIntegral.integral_add hI1 hI2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h1_eq, h2_eq, h3_eq]

/-- The half-gradient holomorphic flow `Φ_s` generated by `(1/2) ∇_{σ₂} v` for `v ∈ Λ₁(σ₂)`. -/
def halfGradFlow [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (s : ℝ) :
    M ≃ₘ^∞⟮𝓘(ℂ, E), 𝓘(ℂ, E)⟯ M :=
  holomorphicFlow hσ₂ ((2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v)
    (isRealHolomorphicField_smul
      (isRealHolomorphicField_kahlerGradientSection_of_mem_kahlerEigenOneSpace hσ₂ hKE₂ hv) _) s

theorem halfGradFlow_mem_identityComponent [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (s : ℝ) :
    halfGradFlow hσ₂ hKE₂ v hv s ∈ identityComponent E M :=
  holomorphicFlow_mem_identityComponent hσ₂ _ _ s

@[simp]
theorem halfGradFlow_zero [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) :
    halfGradFlow hσ₂ hKE₂ v hv 0 = 1 :=
  holomorphicFlow_zero hσ₂ _ _

theorem contMDiff_halfGradFlow_uncurry [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
      (fun p : ℝ × M ↦ halfGradFlow hσ₂ hKE₂ v hv p.1 p.2) := by
  have hfn : (fun p : ℝ × M ↦ halfGradFlow hσ₂ hKE₂ v hv p.1 p.2) =
      fun p : ℝ × M ↦ globalFlow ⇑((2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v)
        (((2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v).contMDiff.of_le (by simp))
        (isCompleteVectorField_of_compactSpace
          (((2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v).contMDiff.of_le (by simp))) p.1 p.2 :=
    funext fun p ↦ holomorphicFlow_apply hσ₂ _ _ p.1 p.2
  rw [hfn]
  exact contMDiff_globalFlow_uncurry _ (n := (⊤ : ℕ∞)) (by simp)
    ((2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v).contMDiff

/-- The smooth Kähler potential `φ_s(x) = φ₀(x) + ∫_0^s v(Φ_r x) dr` along `halfGradFlow`. -/
def flowPotential [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (s : ℝ) :
    C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
  ⟨fun x ↦ φ₀ x + ∫ r in (0 : ℝ)..s, v (halfGradFlow hσ₂ hKE₂ v hv r x),
    φ₀.contMDiff.add (contMDiff_intervalIntegral_manifold
      (v.contMDiff.comp (contMDiff_halfGradFlow_uncurry hσ₂ hKE₂ v hv)) s)⟩

@[simp]
theorem flowPotential_apply [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (s : ℝ) (x : M) :
    flowPotential hσ₂ hKE₂ φ₀ v hv s x =
      φ₀ x + ∫ r in (0 : ℝ)..s, v (halfGradFlow hσ₂ hKE₂ v hv r x) := rfl

@[simp]
theorem flowPotential_zero [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    (φ₀ v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) :
    flowPotential hσ₂ hKE₂ φ₀ v hv 0 = φ₀ := by
  ext x; simp

/-- Pulling back `σ₂ = σ₁.perturbedForm φ₀` along `halfGradFlow` equals
`σ₁.perturbedForm (flowPotential ... s)`. -/
theorem mpullback_halfGradFlow_eq_perturbedForm [CompactSpace M] [ConnectedSpace M] [T2Space M]
    {σ₁ σ₂ : SmoothTwoForm 𝓘(ℝ, E) M} (hσ₂ : σ₂.IsKahlerForm E) (hKE₂ : IsKahlerEinstein hσ₂ 1)
    {φ₀ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ₀ : σ₂ = σ₁.perturbedForm φ₀)
    (v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (hv : v ∈ kahlerEigenOneSpace hσ₂) (s : ℝ) :
    SmoothForm.mpullback (halfGradFlow hσ₂ hKE₂ v hv s)
        ((halfGradFlow hσ₂ hKE₂ v hv s).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂ =
      σ₁.perturbedForm (flowPotential hσ₂ hKE₂ φ₀ v hv s) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  let X := (2⁻¹ : ℝ) • kahlerGradientSection hσ₂ v
  have hX_c2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 2
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := X.contMDiff.of_le (by simp)
  have hX_c1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX_c2.of_le one_le_two
  let hc : IsCompleteVectorField (I := 𝓘(ℝ, E)) ⇑X := isCompleteVectorField_of_compactSpace hX_c1
  let Φ := halfGradFlow hσ₂ hKE₂ v hv
  have hΦ_eq (r : ℝ) : (⇑(Φ r) : M → M) = globalFlow ⇑X hX_c1 hc r :=
    funext fun y ↦ holomorphicFlow_apply hσ₂ X _ r y
  let g : ℝ × M → ℝ := fun p ↦ v (Φ p.1 p.2)
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ g :=
    v.contMDiff.comp (contMDiff_halfGradFlow_uncurry hσ₂ hKE₂ v hv)
  let I_s : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun y ↦ ∫ r in (0 : ℝ)..s, g (r, y), contMDiff_intervalIntegral_manifold hg s⟩
  have hpot : flowPotential hσ₂ hKE₂ φ₀ v hv s = φ₀ + I_s := by ext y; rfl
  have hpert_split : σ₁.perturbedForm (flowPotential hσ₂ hKE₂ φ₀ v hv s) =
      σ₂ + realIDelDelBar E I_s := by
    rw [hpot, SmoothTwoForm.perturbedForm_def, map_add, ← add_assoc, hφ₀,
      SmoothTwoForm.perturbedForm_def]
  rw [hpert_split]
  refine SmoothBundleForm.ext_eval₂ fun x a b ↦ ?_
  rw [SmoothBundleForm.eval₂_add, realIDelDelBar_intervalIntegral_eval₂ hg s x a b]
  let aE : E := a
  let bE : E := b
  have hblm : IsBoundedLinearMap ℝ (fun A : E [⋀^Fin 2]→L[ℝ] ℝ ↦ A ![aE, bE]) :=
    ⟨⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩,
      ⟨‖aE‖ * ‖bE‖ + 1, by positivity, fun A ↦ by
        calc ‖A ![aE, bE]‖
            ≤ ‖A‖ * ∏ i : Fin 2, ‖(![aE, bE] : Fin 2 → E) i‖ := A.le_opNorm _
          _ = ‖A‖ * (‖aE‖ * ‖bE‖) := by rw [Fin.prod_univ_two]; rfl
          _ ≤ (‖aE‖ * ‖bE‖ + 1) * ‖A‖ := by nlinarith [norm_nonneg A]⟩⟩
  let ev : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.mk
      { toFun := fun A ↦ A ![aE, bE]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      hblm.continuous
  let f : ℝ → ℝ := fun r ↦
    (SmoothForm.mpullback (Φ r)
      ((Φ r).isLocalDiffeomorph.restrictScalars ℝ).contMDiff σ₂).eval₂ x a b
  let f' : ℝ → ℝ := fun r ↦
    (realIDelDelBar E ⟨fun y ↦ g (r, y),
      hg.comp (contMDiff_const.prodMk contMDiff_id)⟩).eval₂ x a b
  have hg_eq (r : ℝ) :
      (⟨fun y ↦ g (r, y), hg.comp (contMDiff_const.prodMk contMDiff_id)⟩ :
        C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) = compBiholomorph v (Φ r) := by
    ext y; rfl
  have hf'_eq : f' = fun r ↦ ev (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
      (globalFlow ⇑X hX_c1 hc r) (realIDelDelBar E v).1 x) := by
    funext r
    change (realIDelDelBar E ⟨fun y ↦ g (r, y),
      hg.comp (contMDiff_const.prodMk contMDiff_id)⟩).eval₂ x a b =
      mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (globalFlow ⇑X hX_c1 hc r) (realIDelDelBar E v).1 x ![a, b]
    rw [hg_eq r, ← hΦ_eq r]
    have hpull := congrArg (fun α : SmoothTwoForm 𝓘(ℝ, E) M ↦ α.eval₂ x a b)
      (mpullback_realIDelDelBar (Φ r) v)
    simpa only [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback] using hpull.symm
  have hlie : mlieDerivForm ⇑X σ₂.1 = (realIDelDelBar E v).1 :=
    mlieDerivForm_half_kahlerGradientSection hσ₂ v
  have hderiv (r : ℝ) : HasDerivAt f (f' r) r := by
    have h1 := hasDerivAt_mpullback_globalFlow (Z := ⇑X) (α := σ₂.1) hc hX_c2 x r
      (σ₂.mdifferentiableAt _)
    have h2 : HasDerivAt (fun t ↦ ev (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (globalFlow ⇑X hX_c1 hc t) σ₂.1 x))
        (ev (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (globalFlow ⇑X hX_c1 hc r)
          (mlieDerivForm ⇑X σ₂.1) x)) r :=
      ev.hasFDerivAt.comp_hasDerivAt r h1
    have hfeq : (fun t ↦ ev (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E)
        (globalFlow ⇑X hX_c1 hc t) σ₂.1 x)) = f := by
      funext t
      dsimp only [ev, f]
      rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback, hΦ_eq t]
      rfl
    have hdeq : ev (mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (globalFlow ⇑X hX_c1 hc r)
        (mlieDerivForm ⇑X σ₂.1) x) = f' r := by
      rw [hf'_eq, hlie]
    rwa [hfeq, hdeq] at h2
  have hf'_cont : Continuous f' := by
    rw [hf'_eq]
    exact continuous_iff_continuousAt.mpr fun r ↦
      (ev.hasFDerivAt.comp_hasDerivAt r
        (hasDerivAt_mpullback_globalFlow (Z := ⇑X) (α := (realIDelDelBar E v).1) hc hX_c2 x r
          ((realIDelDelBar E v).mdifferentiableAt _))).continuousAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (hf'_cont.intervalIntegrable 0 s)
  have hf0 : f 0 = σ₂.eval₂ x a b := by
    have h0 : Φ 0 = 1 := halfGradFlow_zero hσ₂ hKE₂ v hv
    dsimp only [f]
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, SmoothForm.coe_mpullback, h0,
      Diffeomorph.coe_one, mpullback_id]
  change f s = σ₂.eval₂ x a b + ∫ r in (0 : ℝ)..s, f' r
  linarith

end FlowPotential

end BandoMabuchi
end TauCeti

end
