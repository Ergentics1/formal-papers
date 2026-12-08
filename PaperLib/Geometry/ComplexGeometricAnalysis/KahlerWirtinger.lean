/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerDDbar
public import PaperLib.Geometry.ComplexGeometricAnalysis.KahlerRicci.Basic
public import PaperLib.Geometry.Complex.KahlerRicci.Models
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Holomorphic Pullbacks, Wirtinger Calculus, and Kähler Hermitian Matrices

Under standard Lean axioms, local holomorphic coordinate foundations on Kähler manifolds:

1. **Holomorphic pullbacks and local holomorphic charts**:
   `TauCeti.mpullback_realHalfDC`, `TauCeti.mpullback_realIDelDelBar`,
   `TauCeti.mpullback_wedgePow`,
   `TauCeti.SmoothTwoForm.IsKahler.ricciForm_mpullback_of_isLocalDiffeomorph`,
   `TauCeti.exists_holomorphicChart`.
2. **Wirtinger calculus and Jacobi's determinant formula**:
   `TauCeti.stdReVec`, `TauCeti.stdImVec`, `TauCeti.stdRealBasis`, `TauCeti.extZero`,
   `TauCeti.wirtDel`, `TauCeti.wirtDelBar`, Schwarz commutativity, real log derivative,
   and `TauCeti.wirtDel_det_eq_det_mul_trace`.
3. **Hermitian matrix representation and determinant–volume identity**:
   `TauCeti.hermMat`, `TauCeti.constVF`, `TauCeti.hermMat_isHermitian`,
   `TauCeti.hermMat_posDef`, `TauCeti.hermMat_realIDelDelBar`, and
   `TauCeti.wedgePow_interleaveStd_eq_factorial_mul_det_re`.
-/

@[expose] public section
noncomputable section

open Bundle ContinuousLinearMap FiberBundle Finset Matrix Module Set
open TopologicalSpace VectorField
open scoped ComplexOrder ContDiff InnerProductSpace Manifold Matrix
open scoped Matrix.Norms.Elementwise Topology TauCeti.ComplexManifold

namespace TauCeti

/-! ### Part 1: Holomorphic pullbacks and local holomorphic charts -/

section HolomorphicPullbacks

variable {E E' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E'] [NormedSpace ℂ E']
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E' N] [IsManifold 𝓘(ℂ, E') ∞ N]

/-- Pullback along a holomorphic map commutes with `realHalfDC`. -/
theorem mpullback_realHalfDC {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realHalfDC E' φ) =
      realHalfDC E (φ.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.mdifferentiable (by simp))
  ext x v
  have hv : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  rw [hv, SmoothForm.coe_mpullback, TauCeti.mpullback_apply, realHalfDC_apply]
  have hcomp_v : (fun i : Fin 1 ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (![v 0] i)) =
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x (v 0)] := funext fun i ↦ by fin_cases i; rfl
  rw [hcomp_v, realHalfDC_apply,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute (v 0)]
  have hchain : mvfderiv 𝓘(ℝ, E) (φ.comp ⟨f, hfR⟩) x
      (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0)) =
      mvfderiv 𝓘(ℝ, E') φ (f x)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x
          (SmoothAlmostComplexStructure.ofComplexManifold E M x (v 0))) := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ) (φ ∘ f) x _ = mfderiv 𝓘(ℝ, E') 𝓘(ℝ) φ (f x) _
    rw [mfderiv_comp x (φ.contMDiff.mdifferentiableAt (by simp))
      (hfR.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply]
  rw [hchain]

/-- Pullback along a holomorphic map commutes with `realIDelDelBar`. -/
theorem mpullback_realIDelDelBar {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f)
    (φ : C^∞⟮𝓘(ℝ, E'), N; 𝓘(ℝ, ℝ), ℝ⟯) :
    SmoothForm.mpullback f (by simpa using hf.restrictScalars ℝ) (realIDelDelBar E' φ) =
      realIDelDelBar E (φ.comp ⟨f, by simpa using hf.restrictScalars ℝ⟩) := by
  have hfR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := by simpa using hf.restrictScalars ℝ
  rw [realIDelDelBar_def, ← SmoothForm.mextDerivₗ_mpullback f hfR 1,
    mpullback_realHalfDC hf φ, realIDelDelBar_def]

/-- Pullback commutes with wedge powers of smooth real forms. -/
theorem mpullback_wedgePow {E₁ H₁ M₁ E₂ H₂ M₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]
    {k : ℕ} (f : M₁ → M₂) (hf : ContMDiff I₁ I₂ ∞ f)
    (α : SmoothForm I₂ M₂ ℝ k) (m : ℕ) :
    SmoothForm.mpullback f hf (α.wedgePow m) = (SmoothForm.mpullback f hf α).wedgePow m := by
  induction m with
  | zero =>
    ext x v
    rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, SmoothForm.wedgePow_apply,
      SmoothForm.wedgePow_apply]
    exact (ContinuousAlternatingMap.wedgePow_zero_apply _ _).trans
      (ContinuousAlternatingMap.wedgePow_zero_apply _ _).symm
  | succ m ih =>
    rw [SmoothForm.wedgePow_succ, SmoothForm.mpullback_wedge f hf, ih, SmoothForm.wedgePow_succ]

/-- Naturality of the Kähler Ricci form under smooth local biholomorphisms. -/
theorem SmoothTwoForm.IsKahler.ricciForm_mpullback_of_isLocalDiffeomorph
    [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] [T2Space M] [T2Space N]
    {τ : SmoothTwoForm 𝓘(ℝ, E') N} (hτ : τ.IsKahlerForm E')
    {f : M → N} (hf : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E') ∞ f) :
    (hτ.mpullback_of_isLocalDiffeomorph hf).ricciForm =
      SmoothForm.mpullback f (hf.restrictScalars ℝ).contMDiff hτ.ricciForm := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : FiniteDimensional ℝ E' := .trans ℝ ℂ E'
  have hfR : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f := hf.restrictScalars ℝ
  have hJ := isPseudoholomorphic_ofComplexManifold_iff.mpr (hf.contMDiff.mdifferentiable (by simp))
  let g₁ := (hτ.mpullback_of_isLocalDiffeomorph hf).toContMDiffRiemannianMetric
  let g₂ := hτ.toContMDiffRiemannianMetric
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) := ⟨g₁.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun y : M ↦ TangentSpace 𝓘(ℝ, E) y) :=
    Bundle.instIsContMDiffRiemannianBundle g₁
  let _ : RiemannianBundle (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) := ⟨g₂.toRiemannianMetric⟩
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, E') ∞ E' (fun y : N ↦ TangentSpace 𝓘(ℝ, E') y) :=
    Bundle.instIsContMDiffRiemannianBundle g₂
  have hisom : IsLocalRiemannianIsometry 𝓘(ℝ, E) 𝓘(ℝ, E') f :=
    { contMDiff := hfR.contMDiff
      isInvertible_mfderiv := fun y ↦ hfR.isInvertible_mfderiv (by simp) y
      inner_mfderiv := fun y u v ↦ by
        change g₂.inner (f y) _ _ = g₁.inner y u v
        rw [SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          SmoothTwoForm.IsKahler.toContMDiffRiemannianMetric_inner,
          SmoothForm.eval₂_mpullback, (isPseudoholomorphic_iff.mp hJ y).mfderiv_apply_commute] }
  refine SmoothBundleForm.ext_eval₂ fun x u v ↦ ?_
  rw [SmoothTwoForm.IsKahler.ricciForm_eval₂, SmoothForm.eval₂_mpullback, hτ.ricciForm_eval₂,
    ← (isPseudoholomorphic_iff.mp hJ x).mfderiv_apply_commute u,
    SmoothTwoForm.IsKahler.ricciTensor_eq_leviCivitaConnection,
    SmoothTwoForm.IsKahler.ricciTensor_eq_leviCivitaConnection]
  exact (hisom.ricciTensor_mfderiv x _ v).symm

/-- Every point `x₀` of an `n`-dimensional complex manifold admits a centered local holomorphic
coordinate parametrization `ψ : U → M` from an open neighborhood `U` of `0 ∈ Fin n → ℂ`. -/
theorem exists_holomorphicChart [FiniteDimensional ℂ E] {n : ℕ}
    (hn : Module.finrank ℂ E = n) (x₀ : M) :
    ∃ (U : Opens (Fin n → ℂ)) (z₀ : U) (ψ : U → M),
      (z₀ : Fin n → ℂ) = 0 ∧ ψ z₀ = x₀ ∧ IsLocalDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ := by
  classical
  let b : Module.Basis (Fin n) ℂ E := (Module.finBasis ℂ E).reindex (finCongr hn)
  let L : (Fin n → ℂ) ≃L[ℂ] E := b.equivFun.symm.toContinuousLinearEquiv
  let e₀ := chartAt E x₀
  let T : (Fin n → ℂ) ≃ₜ E :=
    { toFun := fun w ↦ L w + e₀ x₀
      invFun := fun y ↦ L.symm (y - e₀ x₀)
      left_inv := fun w ↦ by simp
      right_inv := fun y ↦ by simp
      continuous_toFun := L.continuous.add continuous_const
      continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const) }
  let e : OpenPartialHomeomorph (Fin n → ℂ) M := T.toOpenPartialHomeomorph.trans e₀.symm
  have h0_mem : (0 : Fin n → ℂ) ∈ e.source := by
    refine ⟨mem_univ _, ?_⟩
    change L 0 + e₀ x₀ ∈ e₀.target
    rw [map_zero, zero_add]
    exact e₀.map_source (mem_chart_source E x₀)
  let U : Opens (Fin n → ℂ) := ⟨e.source, e.open_source⟩
  let z₀ : U := ⟨0, h0_mem⟩
  let ψ : U → M := fun z ↦ e₀.symm (T z.1)
  have hT_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ T :=
    (L.contDiff.add contDiff_const).contMDiff
  have hTinv_smooth : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ T.symm :=
    (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
  have hψ_smooth : ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ ψ := by
    intro z
    have hz : T z.1 ∈ e₀.target := z.2.2
    have h1 : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀.symm (T z.1) :=
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, E)) (x := x₀) (T z.1) hz).contMDiffAt
        (e₀.open_target.mem_nhds hz)
    have h2 : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (fun w : U ↦ T w.1) z :=
      (hT_smooth z.1).comp z (contMDiff_subtype_val (U := U) z)
    exact h1.comp z h2
  let invF : M → U := fun y ↦ if hy : y ∈ e₀.source then ⟨T.symm (e₀ y), ⟨mem_univ _, by
    change T (T.symm (e₀ y)) ∈ e₀.target
    rw [T.apply_symm_apply]
    exact e₀.map_source hy⟩⟩ else z₀
  let Φ : PartialDiffeomorph 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) U M ∞ :=
    { toFun := ψ
      invFun := invF
      source := Set.univ
      target := e₀.source
      map_source' := fun z _ ↦ e₀.map_target z.2.2
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun z _ ↦ by
        have hmem : ψ z ∈ e₀.source := e₀.map_target z.2.2
        have hzT : T z.1 ∈ e₀.target := z.2.2
        simp only [invF, hmem, ↓reduceDIte]
        apply Subtype.ext
        change T.symm (e₀ (e₀.symm (T z.1))) = z.1
        rw [e₀.right_inv hzT, T.symm_apply_apply]
      right_inv' := fun y hy ↦ by
        simp only [invF, hy, ↓reduceDIte, ψ]
        rw [T.apply_symm_apply, e₀.left_inv hy]
      open_source := isOpen_univ
      open_target := e₀.open_source
      contMDiffOn_toFun := hψ_smooth.contMDiffOn
      contMDiffOn_invFun := fun y hy ↦ by
        have hchart : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ e₀ y :=
          (contMDiffOn_chart (I := 𝓘(ℂ, E)) (x := x₀) y hy).contMDiffAt
            (e₀.open_source.mem_nhds hy)
        have hval : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin n → ℂ) ∞ (fun w ↦ T.symm (e₀ w)) y :=
          (hTinv_smooth (e₀ y)).comp y hchart
        refine ((TauCeti.ContMDiffAt.subtypeVal_comp_iff U _ y).mp ?_).contMDiffWithinAt
        refine hval.congr_of_eventuallyEq ?_
        filter_upwards [e₀.open_source.mem_nhds hy] with w hw
        simp only [Function.comp_apply, invF, hw, ↓reduceDIte] }
  refine ⟨U, z₀, ψ, rfl, ?_, fun z ↦ Φ.isLocalDiffeomorphAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, E) ∞ (mem_univ z)⟩
  change e₀.symm (L 0 + e₀ x₀) = x₀
  rw [map_zero, zero_add]
  exact e₀.left_inv (mem_chart_source E x₀)

end HolomorphicPullbacks

/-! ### Part 2: Wirtinger calculus and Jacobi's determinant formula -/

section WirtingerCalculus

variable {n : ℕ}

/-- Standard real coordinate vector `e_a` in `Fin n → ℂ`. -/
def stdReVec (a : Fin n) : Fin n → ℂ := Pi.single a (1 : ℂ)

/-- Standard imaginary coordinate vector `i e_a` in `Fin n → ℂ`. -/
def stdImVec (a : Fin n) : Fin n → ℂ := Pi.single a Complex.I

@[simp] theorem stdReVec_apply (a k : Fin n) : stdReVec a k = if k = a then 1 else 0 := by
  simp [stdReVec, Pi.single_apply]

@[simp] theorem stdImVec_apply (a k : Fin n) : stdImVec a k = if k = a then Complex.I else 0 := by
  simp [stdImVec, Pi.single_apply]

@[simp] theorem I_smul_stdReVec (a : Fin n) : Complex.I • stdReVec a = stdImVec a := by
  ext k; simp [Pi.smul_apply]

@[simp] theorem I_smul_stdImVec (a : Fin n) : Complex.I • stdImVec a = -stdReVec a := by
  ext k; by_cases h : k = a <;> simp [h]

/-- Standard real coordinate basis `(e_a, i e_a)_{a : Fin n}` of `Fin n → ℂ`. -/
def stdRealBasis (n : ℕ) : Module.Basis (Fin n × Fin 2) ℝ (Fin n → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun v p ↦ if p.2 = 0 then (v p.1).re else (v p.1).im
      map_add' := fun u v ↦ by ext ⟨a, c⟩; fin_cases c <;> simp
      map_smul' := fun r v ↦ by ext ⟨a, c⟩; fin_cases c <;> simp
      invFun := fun f a ↦ ⟨f (a, 0), f (a, 1)⟩
      left_inv := fun v ↦ by ext a; exact Complex.eta (v a)
      right_inv := fun f ↦ by ext ⟨a, c⟩; fin_cases c <;> simp }

@[simp] theorem stdRealBasis_zero (a : Fin n) : stdRealBasis n (a, 0) = stdReVec a := by
  ext k
  have h0 : ((0 : Fin 2) : Fin 2) = 0 := rfl
  by_cases hk : k = a
  · subst hk
    apply Complex.ext <;> simp [stdRealBasis, stdReVec]
  · apply Complex.ext <;> simp [stdRealBasis, stdReVec, hk]

@[simp] theorem stdRealBasis_one (a : Fin n) : stdRealBasis n (a, 1) = stdImVec a := by
  ext k
  by_cases hk : k = a
  · subst hk
    apply Complex.ext <;> simp [stdRealBasis, stdImVec]
  · apply Complex.ext <;> simp [stdRealBasis, stdImVec, hk]

@[simp] theorem stdRealBasis_repr_zero (v : Fin n → ℂ) (a : Fin n) :
    (stdRealBasis n).repr v (a, 0) = (v a).re := by
  simp [stdRealBasis]

@[simp] theorem stdRealBasis_repr_one (v : Fin n → ℂ) (a : Fin n) :
    (stdRealBasis n).repr v (a, 1) = (v a).im := by
  simp [stdRealBasis]

/-- Interleaved standard real basis `(e_0, i e_0, …, e_{n-1}, i e_{n-1})` of `Fin n → ℂ`. -/
def interleaveStd (n : ℕ) : Fin (2 * n) → (Fin n → ℂ) := interleave (stdRealBasis n)

/-- Zero extension of a function on an open subset `U ⊆ Fin n → ℂ` to all of `Fin n → ℂ`. -/
def extZero {F : Type*} [Zero F] {U : Opens (Fin n → ℂ)} (f : U → F) (w : Fin n → ℂ) : F := by
  classical exact if h : w ∈ U then f ⟨w, h⟩ else 0

theorem extZero_coe {F : Type*} [Zero F] {U : Opens (Fin n → ℂ)} (f : U → F) (z : U) :
    extZero f z.1 = f z := by
  classical simp [extZero, z.2]

@[simp] theorem extZero_of_mem {F : Type*} [Zero F] {U : Opens (Fin n → ℂ)} (f : U → F)
    {w : Fin n → ℂ} (hw : w ∈ U) : extZero f w = f ⟨w, hw⟩ := by
  classical simp [extZero, hw]

theorem dotProduct_star_stdReVec (a : Fin n) (v : Fin n → ℂ) :
    star (stdReVec a) ⬝ᵥ v = v a := by
  simp [dotProduct, stdReVec, Pi.single_apply]

theorem extZero_eventuallyEq_of_mem {F : Type*} [Zero F] {U : Opens (Fin n → ℂ)}
    {f g : U → F} (hfg : ∀ z : U, f z = g z) : extZero f = extZero g := by
  classical ext w; by_cases hw : w ∈ U <;> simp [extZero, hw, hfg]

theorem contDiffAt_extZero_of_contMDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (Fin n → ℂ)} {k : ℕ∞ω} {f : U → F} {z : U}
    (hf : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F) k f z) :
    ContDiffAt ℝ k (extZero f) z.1 := by
  have hsub : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F) k (extZero f ∘ Subtype.val) z := by
    simpa only [Function.comp_def, extZero_coe] using hf
  have hopen := ((contDiffWithinAt_localInvariantProp (I := 𝓘(ℝ, Fin n → ℂ)) (I' := 𝓘(ℝ, F))
    (n := k)).liftPropAt_iff_comp_subtype_val (U := U) (extZero f) z).2 hsub
  exact contMDiffAt_iff_contDiffAt.mp hopen

theorem mvfderiv_eq_fderiv_extZero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Opens (Fin n → ℂ)} {f : U → F} {z : U}
    (hf : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F) f z) (v : Fin n → ℂ) :
    mvfderiv 𝓘(ℝ, Fin n → ℂ) f z v = fderiv ℝ (extZero f) z.1 v := by
  have hsub : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F) (extZero f ∘ Subtype.val) z := by
    simpa only [Function.comp_def, extZero_coe] using hf
  have hdiff_m : MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, F) (extZero f) z.1 :=
    ((differentiableWithinAt_localInvariantProp (I := 𝓘(ℝ, Fin n → ℂ))
      (I' := 𝓘(ℝ, F))).liftPropAt_iff_comp_subtype_val (U := U) (extZero f) z).2 hsub
  have hdiff : DifferentiableAt ℝ (extZero f) z.1 :=
    mdifferentiableAt_iff_differentiableAt.mp hdiff_m
  have hcomp : f = extZero f ∘ Subtype.val := funext fun w ↦ (extZero_coe f w).symm
  let vt : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := v
  change mvfderiv 𝓘(ℝ, Fin n → ℂ) f z vt = fderiv ℝ (extZero f) z.1 v
  conv_lhs => rw [hcomp]
  rw [mvfderiv_comp_apply_of_differentiableAt hdiff
    (contMDiff_subtype_val.mdifferentiableAt one_ne_zero) vt,
    TauCeti.Manifold.mvfderiv_subtype_val_apply]

/-- Holomorphic Wirtinger derivative `∂_a f = (1/2)(∂_{x_a} f - i ∂_{y_a} f)`. -/
def wirtDel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (Fin n → ℂ) → F) (z : Fin n → ℂ) (a : Fin n) : F :=
  (2⁻¹ : ℂ) • (fderiv ℝ f z (stdReVec a) - Complex.I • fderiv ℝ f z (stdImVec a))

theorem wirtDel_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (Fin n → ℂ) → F) (z : Fin n → ℂ) (a : Fin n) :
    wirtDel f z a =
      (2⁻¹ : ℂ) • (fderiv ℝ f z (stdReVec a) - Complex.I • fderiv ℝ f z (stdImVec a)) := rfl

/-- Antiholomorphic Wirtinger derivative `∂_{ā} f = (1/2)(∂_{x_a} f + i ∂_{y_a} f)`. -/
def wirtDelBar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (Fin n → ℂ) → F) (z : Fin n → ℂ) (a : Fin n) : F :=
  (2⁻¹ : ℂ) • (fderiv ℝ f z (stdReVec a) + Complex.I • fderiv ℝ f z (stdImVec a))

theorem wirtDelBar_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (Fin n → ℂ) → F) (z : Fin n → ℂ) (a : Fin n) :
    wirtDelBar f z a =
      (2⁻¹ : ℂ) • (fderiv ℝ f z (stdReVec a) + Complex.I • fderiv ℝ f z (stdImVec a)) := rfl

theorem wirtDel_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hfg : f =ᶠ[nhds z] g) (a : Fin n) :
    wirtDel f z a = wirtDel g z a := by
  simp only [wirtDel, hfg.fderiv_eq]

theorem wirtDelBar_congr_of_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hfg : f =ᶠ[nhds z] g) (a : Fin n) :
    wirtDelBar f z a = wirtDelBar g z a := by
  simp only [wirtDelBar, hfg.fderiv_eq]

@[simp] theorem wirtDel_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : F) (z : Fin n → ℂ) (a : Fin n) : wirtDel (fun _ ↦ c) z a = 0 := by
  simp [wirtDel]

@[simp] theorem wirtDelBar_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (c : F) (z : Fin n → ℂ) (a : Fin n) : wirtDelBar (fun _ ↦ c) z a = 0 := by
  simp [wirtDelBar]

theorem wirtDel_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : (Fin n → ℂ) → F} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin n) :
    wirtDel (fun w ↦ f w + g w) z a = wirtDel f z a + wirtDel g z a := by
  simp only [wirtDel, fderiv_fun_add hf hg, add_apply, smul_add, smul_sub]
  abel

theorem wirtDelBar_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : (Fin n → ℂ) → F} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin n) :
    wirtDelBar (fun w ↦ f w + g w) z a = wirtDelBar f z a + wirtDelBar g z a := by
  simp only [wirtDelBar, fderiv_fun_add hf hg, add_apply, smul_add]
  abel

theorem wirtDel_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Fin n) :
    wirtDel (fun w ↦ c • f w) z a = c • wirtDel f z a := by
  have h1 : fderiv ℝ (fun w ↦ c • f w) z =
      (ContinuousLinearMap.lsmul ℂ ℂ c |>.restrictScalars ℝ).comp (fderiv ℝ f z) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c |>.restrictScalars ℝ).hasFDerivAt.comp z
      hf.hasFDerivAt).fderiv
  simp only [wirtDel, h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.lsmul_apply, smul_sub, smul_comm Complex.I c, smul_comm (2⁻¹ : ℂ) c]

theorem wirtDelBar_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (c : ℂ)
    (hf : DifferentiableAt ℝ f z) (a : Fin n) :
    wirtDelBar (fun w ↦ c • f w) z a = c • wirtDelBar f z a := by
  have h1 : fderiv ℝ (fun w ↦ c • f w) z =
      (ContinuousLinearMap.lsmul ℂ ℂ c |>.restrictScalars ℝ).comp (fderiv ℝ f z) :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c |>.restrictScalars ℝ).hasFDerivAt.comp z
      hf.hasFDerivAt).fderiv
  simp only [wirtDelBar, h1, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.lsmul_apply,
    smul_add, smul_comm Complex.I c, smul_comm (2⁻¹ : ℂ) c]

theorem wirtDel_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) {f : ι → (Fin n → ℂ) → F} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (a : Fin n) :
    wirtDel (fun w ↦ ∑ i ∈ s, f i w) z a = ∑ i ∈ s, wirtDel (f i) z a := by
  simp only [wirtDel, fderiv_fun_sum hf, sum_apply, Finset.smul_sum, ← Finset.sum_sub_distrib]

theorem wirtDelBar_sum {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) {f : ι → (Fin n → ℂ) → F} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (a : Fin n) :
    wirtDelBar (fun w ↦ ∑ i ∈ s, f i w) z a = ∑ i ∈ s, wirtDelBar (f i) z a := by
  simp only [wirtDelBar, fderiv_fun_sum hf, sum_apply, Finset.smul_sum, ← Finset.sum_add_distrib]

theorem wirtDel_mul {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin n) :
    wirtDel (fun w ↦ f w * g w) z a = wirtDel f z a * g z + f z * wirtDel g z a := by
  have h := fderiv_fun_mul hf hg
  simp only [wirtDel, h, add_apply, smul_apply, smul_eq_mul]
  ring

theorem wirtDelBar_mul {f g : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (a : Fin n) :
    wirtDelBar (fun w ↦ f w * g w) z a = wirtDelBar f z a * g z + f z * wirtDelBar g z a := by
  have h := fderiv_fun_mul hf hg
  simp only [wirtDelBar, h, add_apply, smul_apply, smul_eq_mul]
  ring

theorem contDiffAt_wirtDel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ (k + 1) f z) (a : Fin n) :
    ContDiffAt ℝ k (fun w ↦ wirtDel f w a) z := by
  have hd : ContDiffAt ℝ k (fderiv ℝ f) z := hf.fderiv_right le_rfl
  have h1 : ContDiffAt ℝ k (fun w ↦ fderiv ℝ f w (stdReVec a)) z := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ k (fun w ↦ fderiv ℝ f w (stdImVec a)) z := hd.clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ k (fun w ↦ Complex.I • fderiv ℝ f w (stdImVec a)) z :=
    ((ContinuousLinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ).contDiff.contDiffAt.comp z h2
  exact ((ContinuousLinearMap.lsmul ℂ ℂ (2⁻¹ : ℂ)).restrictScalars ℝ).contDiff.contDiffAt.comp z
    (h1.sub hI)

theorem contDiffAt_wirtDelBar {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} {k : ℕ∞ω}
    (hf : ContDiffAt ℝ (k + 1) f z) (a : Fin n) :
    ContDiffAt ℝ k (fun w ↦ wirtDelBar f w a) z := by
  have hd : ContDiffAt ℝ k (fderiv ℝ f) z := hf.fderiv_right le_rfl
  have h1 : ContDiffAt ℝ k (fun w ↦ fderiv ℝ f w (stdReVec a)) z := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ k (fun w ↦ fderiv ℝ f w (stdImVec a)) z := hd.clm_apply contDiffAt_const
  have hI : ContDiffAt ℝ k (fun w ↦ Complex.I • fderiv ℝ f w (stdImVec a)) z :=
    ((ContinuousLinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ).contDiff.contDiffAt.comp z h2
  exact ((ContinuousLinearMap.lsmul ℂ ℂ (2⁻¹ : ℂ)).restrictScalars ℝ).contDiff.contDiffAt.comp z
    (h1.add hI)

theorem fderiv_ofReal_apply {f : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (v : Fin n → ℂ) :
    fderiv ℝ (fun w ↦ (f w : ℂ)) z v = (fderiv ℝ f z v : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using
    congrArg (fun L ↦ L v) h

/-- For a real-valued `C²` function `φ`, `2 ∂_{ā} ∂_b φ` has explicit real/imaginary second
directional derivatives. -/
theorem two_mul_wirtDelBar_wirtDel_ofReal {φ : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) (a b : Fin n) :
    2 * wirtDelBar (fun w ↦ wirtDel (fun u ↦ (φ u : ℂ)) w b) z a =
      ((2⁻¹ : ℝ) * (fderiv ℝ (fun w ↦ fderiv ℝ φ w (stdReVec b)) z (stdReVec a) +
          fderiv ℝ (fun w ↦ fderiv ℝ φ w (stdImVec b)) z (stdImVec a)) : ℂ) +
        Complex.I * ((2⁻¹ : ℝ) * (fderiv ℝ (fun w ↦ fderiv ℝ φ w (stdReVec b)) z (stdImVec a) -
          fderiv ℝ (fun w ↦ fderiv ℝ φ w (stdImVec b)) z (stdReVec a)) : ℂ) := by
  have hφ1 : ∀ᶠ w in nhds z, DifferentiableAt ℝ φ w :=
    (hφ.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)).mono fun w hw ↦ hw.differentiableAt (by simp)
  have hφ_ev : (fun w ↦ wirtDel (fun u ↦ (φ u : ℂ)) w b) =ᶠ[nhds z]
      fun w ↦ (2⁻¹ : ℂ) * ((fderiv ℝ φ w (stdReVec b) : ℂ) -
        Complex.I * (fderiv ℝ φ w (stdImVec b) : ℂ)) :=
    hφ1.mono fun w hw ↦ by
      simp only [wirtDel, fderiv_ofReal_apply hw, smul_eq_mul]
  rw [wirtDelBar_congr_of_eventuallyEq hφ_ev a]
  have hd_dir (v : Fin n → ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ φ w v) z :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hd_dirC (v : Fin n → ℂ) : DifferentiableAt ℝ (fun w ↦ (fderiv ℝ φ w v : ℂ)) z :=
    Complex.ofRealCLM.differentiableAt.comp z (hd_dir v)
  have h_re := fderiv_ofReal_apply (hd_dir (stdReVec b))
  have h_im := fderiv_ofReal_apply (hd_dir (stdImVec b))
  have hsub : DifferentiableAt ℝ
      (fun w ↦ (fderiv ℝ φ w (stdReVec b) : ℂ) - Complex.I * (fderiv ℝ φ w (stdImVec b) : ℂ)) z :=
    (hd_dirC _).sub ((differentiableAt_const Complex.I).mul (hd_dirC _))
  have hnegI : DifferentiableAt ℝ
      (fun w ↦ (-Complex.I) • (fderiv ℝ φ w (stdImVec b) : ℂ)) z :=
    ((ContinuousLinearMap.lsmul ℂ ℂ (-Complex.I)).restrictScalars ℝ).differentiableAt.comp z
      (hd_dirC _)
  rw [show (fun w ↦ (2⁻¹ : ℂ) * ((fderiv ℝ φ w (stdReVec b) : ℂ) -
      Complex.I * (fderiv ℝ φ w (stdImVec b) : ℂ))) =
    fun w ↦ (2⁻¹ : ℂ) • ((fderiv ℝ φ w (stdReVec b) : ℂ) -
      Complex.I * (fderiv ℝ φ w (stdImVec b) : ℂ)) from rfl,
    wirtDelBar_const_smul (2⁻¹ : ℂ) hsub a]
  have hsub_add : (fun w ↦ (fderiv ℝ φ w (stdReVec b) : ℂ) -
      Complex.I * (fderiv ℝ φ w (stdImVec b) : ℂ)) =
    fun w ↦ (fderiv ℝ φ w (stdReVec b) : ℂ) + (-Complex.I) • (fderiv ℝ φ w (stdImVec b) : ℂ) := by
    ext w; simp [sub_eq_add_neg]
  rw [hsub_add, wirtDelBar_add (hd_dirC _) hnegI a,
    wirtDelBar_const_smul (-Complex.I) (hd_dirC _) a]
  simp only [wirtDelBar, h_re, h_im, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Schwarz symmetry: `∂_{ā} ∂_b f = ∂_b ∂_{ā} f` for `C²` functions. -/
theorem wirtDelBar_wirtDel_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : (Fin n → ℂ) → F} {z : Fin n → ℂ} (hf : ContDiffAt ℝ 2 f z) (a b : Fin n) :
    wirtDelBar (fun w ↦ wirtDel f w b) z a = wirtDel (fun w ↦ wirtDelBar f w a) z b := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  have h2 (u v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w v) z u = fderiv ℝ (fderiv ℝ f) z u v := by
    have hD : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hL : HasFDerivAt (fun w ↦ (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ f w))
        ((ContinuousLinearMap.apply ℝ F v).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
      (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp z hD.hasFDerivAt
    exact congrArg (fun L ↦ L u) hL.fderiv
  have hdd (v : Fin n → ℂ) : DifferentiableAt ℝ (fun w ↦ fderiv ℝ f w v) z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const v)
  have hdd_smul (c : ℂ) (v : Fin n → ℂ) :
      DifferentiableAt ℝ (fun w ↦ c • fderiv ℝ f w v) z :=
    ((ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ).differentiableAt.comp z (hdd v)
  have hsw (u v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ f w v) z u = fderiv ℝ (fun w ↦ fderiv ℝ f w u) z v := by
    rw [h2 u v, h2 v u]; exact hsymm.eq u v
  have hL1 : (fun w ↦ wirtDel f w b) =
      fun w ↦ (2⁻¹ : ℂ) •
        (fderiv ℝ f w (stdReVec b) + (-Complex.I) • fderiv ℝ f w (stdImVec b)) := by
    ext w; simp [wirtDel, sub_eq_add_neg]
  have hR1 : (fun w ↦ wirtDelBar f w a) =
      fun w ↦ (2⁻¹ : ℂ) • (fderiv ℝ f w (stdReVec a) + Complex.I • fderiv ℝ f w (stdImVec a)) := by
    ext w; rfl
  rw [hL1, hR1,
    wirtDelBar_const_smul (2⁻¹ : ℂ) ((hdd _).fun_add (hdd_smul _ _)) a,
    wirtDelBar_add (hdd _) (hdd_smul _ _) a,
    wirtDelBar_const_smul (-Complex.I) (hdd _) a,
    wirtDel_const_smul (2⁻¹ : ℂ) ((hdd _).fun_add (hdd_smul _ _)) b,
    wirtDel_add (hdd _) (hdd_smul _ _) b,
    wirtDel_const_smul Complex.I (hdd _) b]
  simp only [wirtDel, wirtDelBar, hsw (stdReVec a) (stdReVec b), hsw (stdImVec a) (stdReVec b),
    hsw (stdReVec a) (stdImVec b), hsw (stdImVec a) (stdImVec b),
    smul_add, smul_sub, smul_smul, neg_mul, mul_neg]
  module

/-- Wirtinger derivative of `log g` for a positive real function `g`. -/
theorem wirtDel_ofReal_log {g : (Fin n → ℂ) → ℝ} {z : Fin n → ℂ}
    (hg : DifferentiableAt ℝ g z) (hpos : 0 < g z) (a : Fin n) :
    wirtDel (fun w ↦ (Real.log (g w) : ℂ)) z a =
      (g z : ℂ)⁻¹ * wirtDel (fun w ↦ (g w : ℂ)) z a := by
  have hlog : DifferentiableAt ℝ (fun w ↦ Real.log (g w)) z :=
    (Real.differentiableAt_log hpos.ne').comp z hg
  have hderiv (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ Real.log (g w)) z v = (g z)⁻¹ * fderiv ℝ g z v := by
    have h := ((Real.hasDerivAt_log hpos.ne').hasFDerivAt.comp z hg.hasFDerivAt).fderiv
    simpa [Function.comp_def, ContinuousLinearMap.comp_apply, mul_comm] using
      congrArg (fun L ↦ L v) h
  simp only [wirtDel, fderiv_ofReal_apply hlog, fderiv_ofReal_apply hg, hderiv,
    Complex.ofReal_mul, Complex.ofReal_inv, smul_eq_mul]
  ring

/-- Derivative of `X ↦ det (1 + X)` at `0` is `trace`. -/
private theorem hasFDerivAt_det_one_add :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det)
      (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap 0 := by
  have hleib : (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det) =
      fun X ↦ ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℂ) *
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + X (σ i) i) := by
    ext X
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hleib]
  let entryL (i j : Fin n) : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
    (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j |>.comp
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ Fin n → ℂ) i)).toContinuousLinearMap
  have hterm (σ : Equiv.Perm (Fin n)) :
      HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦
          ∏ i : Fin n, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + X (σ i) i))
        (if σ = 1 then (Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap else 0) 0 := by
    have hproj (i : Fin n) :
        HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦
            (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i + X (σ i) i)
          (entryL (σ i) i) 0 :=
      ((hasFDerivAt_const ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i)
        (0 : Matrix (Fin n) (Fin n) ℂ)).fun_add (entryL (σ i) i).hasFDerivAt).congr_fderiv
        (by ext H; change (0 : ℂ) + H (σ i) i = H (σ i) i; exact zero_add _)
    have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin n)))
      (fun i _ ↦ hproj i)
    refine hprod.congr_fderiv ?_
    ext H
    rw [FunLike.coe_sum, Finset.sum_apply]
    split_ifs with hσ
    · subst hσ
      change (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, ((1 : Matrix (Fin n) (Fin n) ℂ) j j + 0)) * H i i) =
        ∑ i : Fin n, H i i
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.one_apply_eq, add_zero, Finset.prod_const_one, one_mul]
    · change (∑ i : Fin n,
        (∏ j ∈ Finset.univ.erase i, ((1 : Matrix (Fin n) (Fin n) ℂ) (σ j) j + 0)) * H (σ i) i) = 0
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hne : ∃ j : Fin n, σ j ≠ j := by
        by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
      obtain ⟨j, hj⟩ := hne
      have h2 : ∃ k ∈ Finset.univ.erase i, σ k ≠ k := by
        by_cases hji : j = i
        · refine ⟨σ j, Finset.mem_erase.mpr ⟨hji ▸ hj, Finset.mem_univ _⟩, ?_⟩
          intro heq; exact hj (σ.injective heq)
        · exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩, hj⟩
      obtain ⟨k, hk, hσk⟩ := h2
      have hzero : ∏ l ∈ Finset.univ.erase i,
          ((1 : Matrix (Fin n) (Fin n) ℂ) (σ l) l + 0) = 0 :=
        Finset.prod_eq_zero hk (by rw [Matrix.one_apply_ne hσk, add_zero])
      rw [hzero, zero_mul]
  have hsum := HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    fun σ _ ↦ (hterm σ).const_mul (Equiv.Perm.sign σ : ℂ)
  refine hsum.congr_fderiv ?_
  ext H
  rw [FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp only [↓reduceIte, map_one, Units.val_one, Int.cast_one]
    change (1 : ℂ) * H.trace = H.trace
    exact one_mul _
  · intro σ _ hσ
    simp only [hσ, ↓reduceIte]
    change (Equiv.Perm.sign σ : ℂ) * (0 : ℂ) = 0
    exact mul_zero _
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- **Jacobi's determinant formula** for the Wirtinger derivative `∂_a`:
`∂_a (det A) = (det A) * trace (A⁻¹ * ∂_a A)` whenever `det (A z) ≠ 0`. -/
theorem wirtDel_det_eq_det_mul_trace {A : (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {z : Fin n → ℂ} (hA : DifferentiableAt ℝ A z) (hdet : (A z).det ≠ 0) (a : Fin n) :
    wirtDel (fun w ↦ (A w).det) z a =
      (A z).det * ((A z)⁻¹ * Matrix.of (fun i j ↦ wirtDel (fun w ↦ A w i j) z a)).trace := by
  have hunit : IsUnit (A z).det := isUnit_iff_ne_zero.mpr hdet
  have hmul : (fun w ↦ (A w).det) =
      fun w ↦ (A z).det * (1 + (A z)⁻¹ * (A w - A z)).det := by
    ext w
    rw [← Matrix.det_mul, mul_add, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit,
      one_mul, add_sub_cancel]
  let L_inv : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearMap.mulLeft ℂ (A z)⁻¹).toContinuousLinearMap.restrictScalars ℝ
  have hinner : HasFDerivAt (fun w ↦ (A z)⁻¹ * (A w - A z))
      (L_inv.comp (fderiv ℝ A z)) z := by
    have hsub : HasFDerivAt (fun w ↦ A w - A z) (fderiv ℝ A z) z :=
      hA.hasFDerivAt.sub_const (A z)
    exact L_inv.hasFDerivAt.comp z hsub
  have h0 : (A z)⁻¹ * (A z - A z) = 0 := by simp
  have hcomp : HasFDerivAt (fun w ↦ (1 + (A z)⁻¹ * (A w - A z)).det)
      (((Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ).comp
        (L_inv.comp (fderiv ℝ A z))) z := by
    have h1 := (hasFDerivAt_det_one_add (n := n)).restrictScalars ℝ
    rw [← h0] at h1
    exact HasFDerivAt.comp (g := fun X : Matrix (Fin n) (Fin n) ℂ ↦ (1 + X).det)
      (f := fun w ↦ (A z)⁻¹ * (A w - A z)) z h1 hinner
  have hfderiv : fderiv ℝ (fun w ↦ (A w).det) z =
      ((ContinuousLinearMap.lsmul ℂ ℂ (A z).det).restrictScalars ℝ).comp
        ((((Matrix.traceLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.restrictScalars ℝ).comp
          (L_inv.comp (fderiv ℝ A z)))) := by
    rw [hmul]
    exact (((ContinuousLinearMap.lsmul ℂ ℂ (A z).det).restrictScalars ℝ).hasFDerivAt.comp z
      hcomp).fderiv
  have hentry (i j : Fin n) (v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ A w i j) z v = (fderiv ℝ A z v) i j := by
    let P0 : Matrix (Fin n) (Fin n) ℂ →L[ℂ] ℂ :=
      (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) j |>.comp
        (LinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ Fin n → ℂ) i)).toContinuousLinearMap
    let P : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ := P0.restrictScalars ℝ
    exact congrArg (fun L ↦ L v) (P.hasFDerivAt.comp z hA.hasFDerivAt).fderiv
  have hmat : Matrix.of (fun i j ↦ wirtDel (fun w ↦ A w i j) z a) =
      (2⁻¹ : ℂ) • (fderiv ℝ A z (stdReVec a) - Complex.I • fderiv ℝ A z (stdImVec a)) := by
    ext i j
    simp only [Matrix.of_apply, wirtDel, hentry, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  rw [hmat, wirtDel, hfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.lsmul_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.traceLinearMap_apply, L_inv, LinearMap.mulLeft_apply, smul_eq_mul,
    Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub]
  ring

end WirtingerCalculus

/-! ### Part 3: Hermitian matrix representation and determinant–volume identity -/

section HermitianMatrix

variable {n : ℕ} {U : Opens (Fin n → ℂ)}

/-- Hermitian matrix representation of a smooth real `2`-form `α` on `U ⊆ Fin n → ℂ`:
`(hermMat α z)_{a b} = α_z(e_a, i e_b) + i α_z(e_a, e_b)`. -/
def hermMat (α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun a b ↦
    (α.eval₂ z (stdReVec a) (stdImVec b) : ℂ) +
      Complex.I * (α.eval₂ z (stdReVec a) (stdReVec b) : ℂ)

@[simp] theorem hermMat_apply (α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) (a b : Fin n) :
    hermMat α z a b = (α.eval₂ z (stdReVec a) (stdImVec b) : ℂ) +
      Complex.I * (α.eval₂ z (stdReVec a) (stdReVec b) : ℂ) := rfl

@[simp] theorem hermMat_add (α β : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) :
    hermMat (α + β) z = hermMat α z + hermMat β z := by
  ext a b
  have h1 := SmoothBundleForm.eval₂_add α β z (stdReVec a) (stdImVec b)
  have h2 := SmoothBundleForm.eval₂_add α β z (stdReVec a) (stdReVec b)
  simp only [hermMat_apply, h1, h2, Matrix.add_apply, Complex.ofReal_add]
  ring

@[simp] theorem hermMat_neg (α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) :
    hermMat (-α) z = -hermMat α z := by
  ext a b
  have h1 := SmoothBundleForm.eval₂_neg α z (stdReVec a) (stdImVec b)
  have h2 := SmoothBundleForm.eval₂_neg α z (stdReVec a) (stdReVec b)
  simp only [hermMat_apply, h1, h2, Matrix.neg_apply, Complex.ofReal_neg]
  ring

@[simp] theorem hermMat_sub (α β : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) :
    hermMat (α - β) z = hermMat α z - hermMat β z := by
  rw [sub_eq_add_neg, hermMat_add, hermMat_neg, ← sub_eq_add_neg]

/-- Constant coordinate vector field on an open subset `U ⊆ Fin n → ℂ`. -/
def constVF (v : Fin n → ℂ) : Π z : U, TangentSpace 𝓘(ℝ, Fin n → ℂ) z := fun _ ↦ v

@[simp] theorem constVF_apply (v : Fin n → ℂ) (z : U) : constVF (U := U) v z = v := rfl

private lemma mpullback_constVF (v : Fin n → ℂ) :
    VectorField.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (Subtype.val : U → Fin n → ℂ)
      (fun _ : Fin n → ℂ ↦ v : Π y : Fin n → ℂ, TangentSpace 𝓘(ℝ, Fin n → ℂ) y) =
      constVF (U := U) v := by
  let V : Π y : Fin n → ℂ, TangentSpace 𝓘(ℝ, Fin n → ℂ) y := fun _ ↦ v
  funext z
  have hval : mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (Subtype.val : U → Fin n → ℂ) z =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℂ)) z).toContinuousLinearMap :=
    TauCeti.Manifold.mfderiv_subtype_val z
  change VectorField.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
    (Subtype.val : U → Fin n → ℂ) V z = constVF (U := U) v z
  rw [VectorField.mpullback_apply, hval, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.coe_coe, TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply]
  rfl

/-- Constant coordinate vector fields on `U ⊆ Fin n → ℂ` are smooth sections of `TU`. -/
theorem contMDiff_constVF (v : Fin n → ℂ) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ).tangent ∞
      (fun z : U ↦ (⟨z, constVF (U := U) v z⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U)) := by
  have heq : (fun z : U ↦ (⟨z, constVF (U := U) v z⟩ : TangentBundle 𝓘(ℝ, Fin n → ℂ) U)) =
      fun z : U ↦ (⟨z, VectorField.mpullback 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (Subtype.val : U → Fin n → ℂ)
        (fun _ : Fin n → ℂ ↦ v : Π y : Fin n → ℂ, TangentSpace 𝓘(ℝ, Fin n → ℂ) y) z⟩ :
        TangentBundle 𝓘(ℝ, Fin n → ℂ) U) := by
    rw [mpullback_constVF]
  rw [heq]
  exact ((contMDiff_vectorSpace_iff_contDiff (n := ∞)).2
    (contDiff_const (c := v))).mpullback_vectorField
    (contMDiff_subtype_val.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top))
    (fun z ↦ by
      rw [TauCeti.Manifold.mfderiv_subtype_val]
      exact ContinuousLinearMap.isInvertible_equiv) (by simp)

/-- Constant coordinate vector fields on `U ⊆ Fin n → ℂ` have vanishing Lie bracket. -/
@[simp] theorem mlieBracket_constVF (u v : Fin n → ℂ) (z : U) :
    mlieBracket 𝓘(ℝ, Fin n → ℂ) (constVF u) (constVF v) z = 0 := by
  rw [← mpullback_constVF, ← mpullback_constVF]
  have h := mpullback_mlieBracket (I := 𝓘(ℝ, Fin n → ℂ)) (I' := 𝓘(ℝ, Fin n → ℂ))
    (f := (Subtype.val : U → Fin n → ℂ))
    (V := fun _ : Fin n → ℂ ↦ u) (W := fun _ : Fin n → ℂ ↦ v)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (((contMDiffAt_vectorSpace_iff_contDiffAt (n := 1)).2
      contDiffAt_const).mdifferentiableAt one_ne_zero)
    (contMDiff_subtype_val.contMDiffAt (n := ∞) (x := z)) (by simp)
  rw [← h]
  simp only [VectorField.mpullback, mlieBracket_const_model_space, map_zero]

/-- Smoothness of each entry of `hermMat α` on `U`. -/
theorem contMDiff_hermMat_entry (α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (a b : Fin n) :
    ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : U ↦ hermMat α z a b) := by
  have h1 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞
      (fun z : U ↦ α.eval₂ z (stdReVec a) (stdImVec b)) :=
    SmoothForm.contMDiff_apply α (contMDiff_constVF _) (contMDiff_constVF _)
  have h2 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) ∞
      (fun z : U ↦ α.eval₂ z (stdReVec a) (stdReVec b)) :=
    SmoothForm.contMDiff_apply α (contMDiff_constVF _) (contMDiff_constVF _)
  have hc1 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : U ↦ (α.eval₂ z (stdReVec a) (stdImVec b) : ℂ)) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp h1
  have hc2 : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : U ↦ Complex.I * (α.eval₂ z (stdReVec a) (stdReVec b) : ℂ)) :=
    (((ContinuousLinearMap.lsmul ℂ ℂ Complex.I).restrictScalars ℝ).contDiff.contMDiff.comp
      (Complex.ofRealCLM.contDiff.contMDiff.comp h2))
  exact hc1.add hc2

/-- Smoothness of `extZero (fun z ↦ hermMat α z)` at every point of `U`. -/
theorem contDiffAt_extZero_hermMat (α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U) (z : U) :
    ContDiffAt ℝ ∞ (extZero (hermMat α)) z.1 := by
  refine contDiffAt_pi.mpr fun a ↦ contDiffAt_pi.mpr fun b ↦ ?_
  have hab : ContDiffAt ℝ ∞ (extZero (fun y : U ↦ hermMat α y a b)) z.1 :=
    contDiffAt_extZero_of_contMDiffAt (contMDiff_hermMat_entry α a b z)
  refine hab.congr_of_eventuallyEq ?_
  filter_upwards [U.isOpen.mem_nhds z.2] with w hw
  simp [extZero_of_mem _ hw]

/-- The Hermitian matrix of a `J`-invariant `2`-form is Hermitian. -/
theorem hermMat_isHermitian {α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U)) (z : U) :
    (hermMat α z).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, hermMat_apply, star_add, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  have hinv : α.eval₂ z (stdImVec b) (-stdReVec a) = α.eval₂ z (stdReVec b) (stdImVec a) := by
    have h := SmoothTwoForm.invariant_iff.mp hα z (stdReVec b) (stdImVec a)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply,
      I_smul_stdReVec, I_smul_stdImVec] at h
    exact h
  have hneg : α.eval₂ z (stdImVec b) (-stdReVec a) = -α.eval₂ z (stdImVec b) (stdReVec a) :=
    SmoothBundleForm.eval₂_neg_right α z (stdImVec b) (stdReVec a)
  have hswap1 : α.eval₂ z (stdImVec b) (stdReVec a) = -α.eval₂ z (stdReVec a) (stdImVec b) :=
    SmoothBundleForm.eval₂_swap α z (stdImVec b) (stdReVec a)
  have hswap2 : α.eval₂ z (stdReVec b) (stdReVec a) = -α.eval₂ z (stdReVec a) (stdReVec b) :=
    SmoothBundleForm.eval₂_swap α z (stdReVec b) (stdReVec a)
  have heq1 : α.eval₂ z (stdReVec b) (stdImVec a) = α.eval₂ z (stdReVec a) (stdImVec b) := by
    rw [← hinv, hneg, hswap1, neg_neg]
  rw [heq1, hswap2, Complex.ofReal_neg]
  ring

/-- Sesquilinear evaluation of `hermMat α z` on vectors `u, v : Fin n → ℂ`. -/
theorem dotProduct_star_hermMat_mulVec {α : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U))
    (z : U) (u v : Fin n → ℂ) :
    star u ⬝ᵥ (hermMat α z *ᵥ v) =
      (α.eval₂ z u (Complex.I • v) : ℂ) + Complex.I * (α.eval₂ z u v : ℂ) := by
  have hdecomp (w : Fin n → ℂ) :
      w = ∑ a : Fin n, ((w a).re • stdReVec a + (w a).im • stdImVec a) := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp only [Pi.add_apply, Pi.smul_apply, stdReVec_apply, stdImVec_apply, ↓reduceIte,
        Complex.real_smul, mul_one, Complex.re_add_im]
    · intro a _ hak
      simp only [Pi.add_apply, Pi.smul_apply, stdReVec_apply, stdImVec_apply, hak.symm, ↓reduceIte,
        smul_zero, add_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hu := hdecomp u
  have hv := hdecomp v
  have hIv : Complex.I • v = ∑ b : Fin n, ((v b).re • stdImVec b + (-(v b).im) • stdReVec b) := by
    conv_lhs => rw [hv]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_add, smul_comm Complex.I ((v b).re : ℝ), smul_comm Complex.I ((v b).im : ℝ),
      I_smul_stdReVec, I_smul_stdImVec, smul_neg, ← neg_smul]
  let B : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ (α.eval₂ z x y : ℝ))
      (fun x₁ x₂ y ↦ SmoothBundleForm.eval₂_add_left α z x₁ x₂ y)
      (fun r x y ↦ SmoothBundleForm.eval₂_smul_left α z r x y)
      (fun x y₁ y₂ ↦ SmoothBundleForm.eval₂_add_right α z x y₁ y₂)
      (fun r x y ↦ SmoothBundleForm.eval₂_smul_right α z r x y)
  have hinv_im_im (a b : Fin n) : B (stdImVec a) (stdImVec b) = B (stdReVec a) (stdReVec b) := by
    have h := SmoothTwoForm.invariant_iff.mp hα z (stdReVec a) (stdReVec b)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply,
      I_smul_stdReVec, I_smul_stdReVec] at h
    exact h
  have hinv_im_re (a b : Fin n) : B (stdImVec a) (stdReVec b) = -B (stdReVec a) (stdImVec b) := by
    have h := SmoothTwoForm.invariant_iff.mp hα z (stdReVec a) (stdImVec b)
    rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
      SmoothAlmostComplexStructure.ofComplexManifold_apply,
      I_smul_stdReVec, I_smul_stdImVec] at h
    have hneg : α.eval₂ z (stdImVec a) (-stdReVec b) = -α.eval₂ z (stdImVec a) (stdReVec b) :=
      SmoothBundleForm.eval₂_neg_right α z (stdImVec a) (stdReVec b)
    change α.eval₂ z (stdImVec a) (stdReVec b) = -α.eval₂ z (stdReVec a) (stdImVec b)
    linarith [h, hneg]
  have hB (x y : Fin n → ℂ) : B x y = α.eval₂ z x y := rfl
  have heval1 : (α.eval₂ z u (Complex.I • v) : ℝ) =
      ∑ a : Fin n, ∑ b : Fin n,
        (((u a).re * (v b).re + (u a).im * (v b).im) * α.eval₂ z (stdReVec a) (stdImVec b) +
         ((u a).im * (v b).re - (u a).re * (v b).im) * α.eval₂ z (stdReVec a) (stdReVec b)) := by
    change B u (Complex.I • v) = _
    conv_lhs => rw [hu, hIv]
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hinv_im_im, hinv_im_re, hB, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  have heval2 : (α.eval₂ z u v : ℝ) =
      ∑ a : Fin n, ∑ b : Fin n,
        (((u a).re * (v b).re + (u a).im * (v b).im) * α.eval₂ z (stdReVec a) (stdReVec b) +
         ((u a).re * (v b).im - (u a).im * (v b).re) * α.eval₂ z (stdReVec a) (stdImVec b)) := by
    change B u v = _
    conv_lhs => rw [hu, hv]
    simp only [map_sum, LinearMap.sum_apply, map_add, LinearMap.add_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, hinv_im_im, hinv_im_re, hB, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [heval1, heval2]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, hermMat_apply,
    Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

/-- The Hermitian matrix of a Kähler form is positive definite. -/
theorem hermMat_posDef {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.IsKahlerForm (Fin n → ℂ)) (z : U) :
    (hermMat σ z).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hermMat_isHermitian hσ.invariant z, fun v hv ↦ ?_⟩
  have h0 : σ.eval₂ z v v = 0 := SmoothBundleForm.eval₂_self σ z v
  rw [dotProduct_star_hermMat_mulVec hσ.invariant z v v, h0,
    Complex.ofReal_zero, mul_zero, add_zero]
  have hpos := SmoothTwoForm.tames_iff.mp hσ.tames z v hv
  rw [SmoothAlmostComplexStructure.ofComplexManifold_apply] at hpos
  exact RCLike.pos_iff.mpr ⟨by simpa using hpos, by simp⟩

/-- Two `J`-invariant `2`-forms agree at `z` iff their Hermitian matrices agree at `z`. -/
theorem eval₂_eq_of_hermMat_eq {α β : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hα : α.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U))
    (hβ : β.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U))
    {z : U} (heq : hermMat α z = hermMat β z) (u v : Fin n → ℂ) :
    α.eval₂ z u v = β.eval₂ z u v := by
  have h1 := dotProduct_star_hermMat_mulVec hα z u v
  have h2 := dotProduct_star_hermMat_mulVec hβ z u v
  rw [heq] at h1
  have h3 := h1.symm.trans h2
  have him := congrArg Complex.im h3
  simpa using him

/-- Explicit Hermitian matrix of `i∂∂̄ φ`:
`(hermMat (realIDelDelBar φ) z)_{a b} = 2 ∂_{ā} ∂_b φ(z)`. -/
theorem hermMat_realIDelDelBar (φ : C^∞⟮𝓘(ℝ, Fin n → ℂ), U; 𝓘(ℝ, ℝ), ℝ⟯) (z : U) (a b : Fin n) :
    hermMat (realIDelDelBar (Fin n → ℂ) φ) z a b =
      2 * wirtDelBar (fun w ↦ wirtDel (fun u ↦ (extZero (F := ℝ) (φ : U → ℝ) u : ℂ)) w b)
        z.1 a := by
  have hφ : ContDiffAt ℝ 2 (extZero (φ : U → ℝ)) z.1 :=
    contDiffAt_extZero_of_contMDiffAt ((φ.contMDiff.of_le (by simp)).contMDiffAt)
  have hext (u v : Fin n → ℂ) :
      (realIDelDelBar (Fin n → ℂ) φ).eval₂ z u v =
        (2⁻¹ : ℝ) * (fderiv ℝ (fun w ↦ fderiv ℝ (extZero (φ : U → ℝ)) w (Complex.I • u)) z.1 v -
          fderiv ℝ (fun w ↦ fderiv ℝ (extZero (φ : U → ℝ)) w (Complex.I • v)) z.1 u) := by
    have hU := (contMDiff_constVF (U := U) u z).mdifferentiableAt (by simp)
    have hV := (contMDiff_constVF (U := U) v z).mdifferentiableAt (by simp)
    let ut : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := u
    let vt : TangentSpace 𝓘(ℝ, Fin n → ℂ) z := v
    change (realIDelDelBar (Fin n → ℂ) φ).eval₂ z ut vt = _
    rw [SmoothBundleForm.eval₂_apply, coe_realIDelDelBar]
    have h1 := SmoothForm.mextDeriv_apply_one (φ := realHalfDC (Fin n → ℂ) φ) hU hV
    rw [mlieBracket_constVF] at h1
    change (mextDeriv (realHalfDC (Fin n → ℂ) φ).1 z ![u, v]) = _
    have hzero : (realHalfDC (Fin n → ℂ) φ).1 z ![0] = 0 := by
      rw [realHalfDC_apply]; dsimp only; rw [map_zero, map_zero, mul_zero]
    rw [show (![u, v] : Fin 2 → TangentSpace 𝓘(ℝ, Fin n → ℂ) z) =
        ![constVF (U := U) u z, constVF (U := U) v z] from rfl, h1, hzero, sub_zero]
    have hfun (w : Fin n → ℂ) :
        (fun y : U ↦ (realHalfDC (Fin n → ℂ) φ).1 y ![constVF (U := U) w y]) =
          (-(2⁻¹ : ℝ)) • fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℂ) φ y (constVF (Complex.I • w) y) := by
      funext y
      rw [realHalfDC_apply, Pi.smul_apply, smul_eq_mul]
      have hJ : SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U y
          (constVF (U := U) w y) = constVF (U := U) (Complex.I • w) y :=
        SmoothAlmostComplexStructure.ofComplexManifold_apply (E := Fin n → ℂ) (M := U) y w
      rw [hJ]
    have hmd_d (w : Fin n → ℂ) :
        MDifferentiableAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ)
          (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℂ) φ y (constVF (Complex.I • w) y)) z := by
      have hsmooth : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (extZero (φ : U → ℝ)) y (Complex.I • w))
          z.1 :=
        (hφ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      have hmd_sub : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ) 1
          ((fun y ↦ fderiv ℝ (extZero (φ : U → ℝ)) y (Complex.I • w)) ∘ Subtype.val) z :=
        (contMDiffAt_iff_contDiffAt.mpr hsmooth).comp z contMDiff_subtype_val.contMDiffAt
      have heq_f : (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℂ) φ y (constVF (Complex.I • w) y)) =
          (fun y ↦ fderiv ℝ (extZero (φ : U → ℝ)) y (Complex.I • w)) ∘ Subtype.val :=
        funext fun y ↦ mvfderiv_eq_fderiv_extZero (φ.contMDiff.mdifferentiableAt (by simp)) _
      rw [heq_f]
      exact hmd_sub.mdifferentiableAt one_ne_zero
    have heq_ev (w : Fin n → ℂ) :
        extZero (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℂ) φ y (constVF (Complex.I • w) y)) =ᶠ[nhds z.1]
          fun y ↦ fderiv ℝ (extZero (φ : U → ℝ)) y (Complex.I • w) := by
      filter_upwards [U.isOpen.mem_nhds z.2] with y hy
      rw [extZero_of_mem _ hy]
      exact mvfderiv_eq_fderiv_extZero (φ.contMDiff.mdifferentiableAt (by simp)) (Complex.I • w)
    rw [hfun v, hfun u, mvfderiv_const_smul_field, mvfderiv_const_smul_field,
      smul_apply, smul_apply]
    have hdv := mvfderiv_eq_fderiv_extZero (hmd_d v) u
    have hdu := mvfderiv_eq_fderiv_extZero (hmd_d u) v
    rw [(heq_ev v).fderiv_eq] at hdv
    rw [(heq_ev u).fderiv_eq] at hdu
    change -(2⁻¹ : ℝ) • mvfderiv 𝓘(ℝ, Fin n → ℂ)
        (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℂ) φ y (constVF (Complex.I • v) y)) z u -
      -(2⁻¹ : ℝ) • mvfderiv 𝓘(ℝ, Fin n → ℂ)
        (fun y : U ↦ mvfderiv 𝓘(ℝ, Fin n → ℂ) φ y (constVF (Complex.I • u) y)) z v = _
    rw [hdv, hdu]
    simp only [smul_eq_mul]
    ring
  have hsymm (u v : Fin n → ℂ) :
      fderiv ℝ (fun w ↦ fderiv ℝ (extZero (φ : U → ℝ)) w v) z.1 u =
        fderiv ℝ (fun w ↦ fderiv ℝ (extZero (φ : U → ℝ)) w u) z.1 v := by
    have h2 (x y : Fin n → ℂ) :
        fderiv ℝ (fun w ↦ fderiv ℝ (extZero (φ : U → ℝ)) w y) z.1 x =
          fderiv ℝ (fderiv ℝ (extZero (φ : U → ℝ))) z.1 x y := by
      have hD : DifferentiableAt ℝ (fderiv ℝ (extZero (φ : U → ℝ))) z.1 :=
        (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      exact congrArg (fun L ↦ L x)
        ((ContinuousLinearMap.apply ℝ ℝ y).hasFDerivAt.comp z.1 hD.hasFDerivAt).fderiv
    rw [h2 u v, h2 v u]
    exact (hφ.isSymmSndFDerivAt (by simp)).eq u v
  rw [hermMat_apply, hext (stdReVec a) (stdImVec b), hext (stdReVec a) (stdReVec b),
    two_mul_wirtDelBar_wirtDel_ofReal hφ a b]
  simp only [I_smul_stdReVec, I_smul_stdImVec]
  have hneg : (fun w ↦ fderiv ℝ (extZero (φ : U → ℝ)) w (-stdReVec b)) =
      fun w ↦ -(fderiv ℝ (extZero (φ : U → ℝ)) w (stdReVec b)) := by
    ext w; rw [map_neg]
  rw [hneg, fderiv_fun_neg, neg_apply,
    hsymm (stdImVec b) (stdImVec a), hsymm (stdReVec b) (stdImVec a)]
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_neg,
    Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

/-- **Determinant–volume identity** in holomorphic coordinates:
`σ^n(e_0, i e_0, …, e_{n-1}, i e_{n-1}) = n! * (det H_σ).re`. -/
theorem wedgePow_interleaveStd_eq_factorial_mul_det_re
    {σ : SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) U}
    (hσ : σ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) U)) (z : U) :
    (σ.wedgePow n).1 z (interleaveStd n) = (n.factorial : ℝ) * (hermMat σ z).det.re := by
  have hH : (hermMat σ z).IsHermitian := hermMat_isHermitian hσ z
  let Umat := hH.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.eigenvalues
  let f : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    LinearEquiv.ofLinearMap
      (Matrix.mulVecLin (Umat : Matrix (Fin n) (Fin n) ℂ))
      (Matrix.mulVecLin (star (Umat : Matrix (Fin n) (Fin n) ℂ)))
      (by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          LinearMap.id_apply, Unitary.mul_star_self_of_mem Umat.2, Matrix.one_mulVec])
      (by
        apply LinearMap.ext; intro v
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
          LinearMap.id_apply, Unitary.star_mul_self_of_mem Umat.2, Matrix.one_mulVec])
  let b : Module.Basis (Fin n × Fin 2) ℝ (Fin n → ℂ) :=
    (stdRealBasis n).map (f.restrictScalars ℝ)
  have hf_re (j : Fin n) : b (j, 0) = (hH.eigenvectorBasis j : Fin n → ℂ) := by
    simp only [b, Module.Basis.map_apply, LinearEquiv.restrictScalars_apply, stdRealBasis_zero]
    change (Umat : Matrix (Fin n) (Fin n) ℂ) *ᵥ Pi.single j (1 : ℂ) = _
    exact hH.eigenvectorUnitary_mulVec j
  have hf_im (j : Fin n) : b (j, 1) = Complex.I • (hH.eigenvectorBasis j : Fin n → ℂ) := by
    rw [← hf_re j]
    simp only [b, Module.Basis.map_apply, LinearEquiv.restrictScalars_apply, stdRealBasis_one,
      stdRealBasis_zero, ← I_smul_stdReVec, map_smul]
  have hpair (j k : Fin n) :
      (σ.eval₂ z (b (j, 0)) (b (k, 1)) : ℂ) + Complex.I * (σ.eval₂ z (b (j, 0)) (b (k, 0)) : ℂ) =
        if j = k then (lam j : ℂ) else 0 := by
    rw [hf_im k, ← hf_re k, ← dotProduct_star_hermMat_mulVec hσ z (b (j, 0)) (b (k, 0)),
      hf_re j, hf_re k, hH.mulVec_eigenvectorBasis k, dotProduct_smul,
      dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j k]
    by_cases hjk : j = k
    · subst hjk; simp [lam]
    · simp [hjk]
  let ιT : (Fin n → ℂ) →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) z :=
    ContinuousLinearMap.mk
      { toFun := fun v : Fin n → ℂ ↦ (v : TangentSpace 𝓘(ℝ, Fin n → ℂ) z)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      continuous_id
  let α : (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ := (σ.1 z).compContinuousLinearMap ιT
  have hα_eval (u v : Fin n → ℂ) : α ![u, v] = σ.eval₂ z u v := by
    change (σ.1 z) (ιT ∘ ![u, v]) = σ.eval₂ z (ιT u) (ιT v)
    rw [SmoothBundleForm.eval₂_apply]
    congr 1
  have hdiag : IsDiagTwoForm b α lam := by
    refine ⟨fun j k ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
    · rw [hα_eval]
      have him := congrArg Complex.im (hpair j k)
      split_ifs at him <;> simpa using him
    · rw [hα_eval]
      have hinv := SmoothTwoForm.invariant_iff.mp hσ z (b (j, 0)) (b (k, 0))
      rw [SmoothAlmostComplexStructure.ofComplexManifold_apply,
        SmoothAlmostComplexStructure.ofComplexManifold_apply] at hinv
      have h1 : Complex.I • b (j, 0) = b (j, 1) := by rw [hf_re j, hf_im j]
      have h2 : Complex.I • b (k, 0) = b (k, 1) := by rw [hf_re k, hf_im k]
      have h11 : σ.eval₂ z (b (j, 1)) (b (k, 1)) = σ.eval₂ z (b (j, 0)) (b (k, 0)) := by
        simpa only [h1, h2] using hinv
      rw [h11]
      have him := congrArg Complex.im (hpair j k)
      split_ifs at him <;> simpa using him
    · rw [hα_eval]
      have hre := congrArg Complex.re (hpair j k)
      split_ifs at hre with hjk
      · subst hjk; simpa using hre
      · simpa [hjk] using hre
  have hwp := wedgePow_apply_interleave_of_isDiag b hdiag
  let eIdx : Fin n × Fin 2 ≃ Fin (2 * n) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))
  let B₀ : Module.Basis (Fin (2 * n)) ℝ (Fin n → ℂ) := (stdRealBasis n).reindex eIdx
  have hB₀ : (B₀ : Fin (2 * n) → (Fin n → ℂ)) = interleaveStd n := by
    funext r
    simp only [B₀, Module.Basis.coe_reindex, Function.comp_apply, eIdx, Equiv.symm_trans_apply,
      finCongr_symm, finCongr_apply, interleaveStd, interleave_apply]
  have hBb : interleave b = (f.restrictScalars ℝ) ∘ B₀ := by
    funext r
    rw [Function.comp_apply, hB₀, interleave_apply, interleaveStd, interleave_apply]
    rfl
  have hdet_change : (α.wedgePow n) (interleave b) =
      LinearMap.det ((f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) *
        (α.wedgePow n) (interleaveStd n) := by
    have hsm := congrArg (fun g : (Fin n → ℂ) [⋀^Fin (2 * n)]→ₗ[ℝ] ℝ ↦ g (interleave b))
      ((α.wedgePow n).toAlternatingMap.eq_smul_basis_det B₀)
    simp only [smul_apply, smul_eq_mul, ContinuousAlternatingMap.coe_toAlternatingMap] at hsm
    rw [mul_comm ((α.wedgePow n) ⇑B₀)] at hsm
    rw [hsm, hB₀, hBb]
    have hcomp : (f.restrictScalars ℝ) ∘ ⇑B₀ =
        ((f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) ∘ ⇑B₀ := rfl
    rw [hcomp, Module.Basis.det_comp_basis]
    simp only [Module.Basis.equiv_refl, LinearEquiv.refl_toLinearMap, LinearMap.comp_id]
  have hdet_f_one :
      LinearMap.det ((f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)).restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq]
    have hdetC : LinearMap.det (f : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) =
        (Umat : Matrix (Fin n) (Fin n) ℂ).det := by
      change LinearMap.det (Matrix.toLin' (Umat : Matrix (Fin n) (Fin n) ℂ)) = _
      exact LinearMap.det_toLin' _
    rw [hdetC]
    have hU : (star (Umat : Matrix (Fin n) (Fin n) ℂ)) * (Umat : Matrix (Fin n) (Fin n) ℂ) = 1 :=
      Unitary.star_mul_self_of_mem Umat.2
    have hdetU := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose, Matrix.det_conjTranspose]
      at hdetU
    have hnorm : (Complex.normSq (Umat : Matrix (Fin n) (Fin n) ℂ).det : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simpa only [RCLike.star_def, Complex.star_def] using hdetU
    exact Complex.ofReal_injective hnorm
  rw [hdet_f_one, one_mul] at hdet_change
  have hα_pow : (α.wedgePow n) (interleaveStd n) = ((σ.1 z).wedgePow n) (interleaveStd n) := by
    have h1 := congrArg (fun g : (Fin n → ℂ) [⋀^Fin (2 * n)]→L[ℝ] ℝ ↦ g (interleaveStd n))
      (ContinuousAlternatingMap.wedgePow_compContinuousLinearMap (σ.1 z) ιT n)
    exact h1.symm
  rw [SmoothForm.wedgePow_apply, ← hα_pow, ← hdet_change, hwp, hH.det_eq_prod_eigenvalues]
  congr 1
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_prod, Complex.ofReal_re]
  rfl

end HermitianMatrix

end TauCeti

end
